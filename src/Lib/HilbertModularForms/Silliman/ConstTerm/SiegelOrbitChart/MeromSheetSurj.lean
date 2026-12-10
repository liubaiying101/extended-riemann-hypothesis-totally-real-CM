module

public import Lib.HilbertModularForms.Silliman.Rationality.AugComplexModel
public import Lib.HilbertModularForms.Silliman.Rationality.ComplexSheetSurjectivity
import Lib.HilbertModularForms.Silliman.Rationality.ClopenSheetSurjectivity
import Lib.HilbertModularForms.Silliman.Rationality.ComplexGAGAEngine
import Lib.HilbertModularForms.Silliman.Rationality.HolomorphicRootBranches
import Lib.HilbertModularForms.Silliman.Rationality.SiegelClosedRange
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Group

/-!
# Meromorphic Clopen Sheet Surjectivity (`MeromSheetSurj`)

Adapts Step 1 of `ComplexSheetSurjectivity` (`sheet_subset_eq_univ_of_clopen_irreducible`) to a
meromorphic `Γ₀`-invariant coordinate `α_holo = A_num / D_α` whose denominator `D_α` is only
guaranteed nonzero on `{f₀ ≠ 0 ∧ (monicDiscriminant R e * B_bad)(x) ≠ 0}`.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField NumberField.InfinitePlace Polynomial Topology
  UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.Rationality
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section MeromSheetSurj

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma unique_simple_root_branch' {g e : ℕ}
    {R : (MvPolynomial (Fin g) ℂ)[X]} (hR_monic : R.Monic) (hR_deg : R.natDegree = e)
    {x₀ : Fin g → ℂ} (hΔ : MvPolynomial.eval x₀ (monicDiscriminant R e) ≠ 0)
    {r₁ r₂ : (Fin g → ℂ) → ℂ} (hr₁ : ContinuousAt r₁ x₀) (hr₂ : ContinuousAt r₂ x₀)
    (heq₀ : r₁ x₀ = r₂ x₀)
    (hroot₁ : ∀ᶠ x in 𝓝 x₀, (R.map (MvPolynomial.eval x)).eval (r₁ x) = 0)
    (hroot₂ : ∀ᶠ x in 𝓝 x₀, (R.map (MvPolynomial.eval x)).eval (r₂ x) = 0) :
    ∀ᶠ x in 𝓝 x₀, r₁ x = r₂ x := by
  obtain ⟨W, hW_nhds, ρ, hρ_diff, hρ_inj, hρ_split⟩ :=
    exists_holomorphic_root_branches R hR_monic hR_deg x₀ hΔ
  have hroot0 := hroot₁.self_of_nhds
  rw [hρ_split x₀ (mem_of_mem_nhds hW_nhds), Polynomial.eval_prod] at hroot0
  obtain ⟨j₀, -, hj₀⟩ := Finset.prod_eq_zero_iff.mp hroot0
  have hj₀_eq : r₁ x₀ = ρ x₀ j₀ := sub_eq_zero.mp (by simpa using hj₀)
  have hne_ev : ∀ j : Fin e, j ≠ j₀ → ∀ᶠ x in 𝓝 x₀, r₁ x ≠ ρ x j ∧ r₂ x ≠ ρ x j := fun j hj ↦ by
    have hρc : ContinuousAt (fun x ↦ ρ x j) x₀ := (hρ_diff j).continuousOn.continuousAt hW_nhds
    have hne1 : r₁ x₀ ≠ ρ x₀ j := hj₀_eq ▸ fun h ↦ hj (hρ_inj x₀ (mem_of_mem_nhds hW_nhds) h.symm)
    have h1 := (hr₁.sub hρc).eventually_ne (sub_ne_zero.mpr hne1) |>.mono fun _ h ↦ sub_ne_zero.mp h
    have h2 := (hr₂.sub hρc).eventually_ne (sub_ne_zero.mpr (heq₀ ▸ hne1)) |>.mono fun _ h ↦ sub_ne_zero.mp h
    exact h1.and h2
  have hall_ne : ∀ᶠ x in 𝓝 x₀, ∀ j : Fin e, j ≠ j₀ → r₁ x ≠ ρ x j ∧ r₂ x ≠ ρ x j :=
    Filter.eventually_all.mpr fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; exact Filter.Eventually.of_forall fun _ h ↦ (h rfl).elim
      · exact (hne_ev j hj).mono fun _ hx _ ↦ hx
  filter_upwards [hW_nhds, hroot₁, hroot₂, hall_ne] with x hxW h1 h2 hne
  have hpick : ∀ a : ℂ, (R.map (MvPolynomial.eval x)).eval a = 0 →
      (∀ j : Fin e, j ≠ j₀ → a ≠ ρ x j) → a = ρ x j₀ := fun a ha hna ↦ by
    rw [hρ_split x hxW, Polynomial.eval_prod] at ha
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp ha
    have haj : a = ρ x j := sub_eq_zero.mp (by simpa using hj)
    exact if hjj₀ : j = j₀ then hjj₀ ▸ haj else (hna j hjj₀ haj).elim
  exact (hpick (r₁ x) h1 fun j hj ↦ (hne j hj).1).trans
    (hpick (r₂ x) h2 fun j hj ↦ (hne j hj).2).symm

/-- Clopen sheet surjectivity for a meromorphic `Γ₀`-invariant quotient `A_num / D_α` whose
denominator `D_α` vanishes at worst inside `{f₀ = 0} ∪ {(monicDiscriminant R e * B_bad)(x) = 0}`. -/
theorem exists_merom_sheet_surj
    (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    {Γ₀ : Subgroup (GL (Fin 2) F)} (hΓ₀_le : Γ₀ ≤ GammaPrincipal P 𝔪 c)
    [(Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)).FiniteIndex]
    {f₀ : HolomorphicHalfSpaceRing F}
    {f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F}
    (hno_common : ∀ τ, f₀.1 τ ≠ 0 ∨ ∃ k, (f_basis k).1 τ ≠ 0)
    (hx_inv : ∀ γ ∈ Γ₀, ∀ τ, f₀.1 τ ≠ 0 →
      f₀.1 (γ • τ) ≠ 0 ∧ ∀ k, (f_basis k).1 (γ • τ) / f₀.1 (γ • τ) = (f_basis k).1 τ / f₀.1 τ)
    (A_num D_α : HolomorphicHalfSpaceRing F)
    (hα_inv : ∀ γ ∈ Γ₀, ∀ τ, f₀.1 τ ≠ 0 → D_α.1 τ ≠ 0 →
      D_α.1 (γ • τ) ≠ 0 ∧ A_num.1 (γ • τ) / D_α.1 (γ • τ) = A_num.1 τ / D_α.1 τ)
    {e : ℕ} (he_pos : 0 < e) (R : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X])
    (hR_monic : R.Monic) (hR_deg : R.natDegree = e)
    (hR_irred : Irreducible (R.map (algebraMap (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
      (FractionRing (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)))))
    (B_bad : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ) (hB_bad : B_bad ≠ 0)
    (hD_bad : ∀ τ, f₀.1 τ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) (monicDiscriminant R e * B_bad) ≠ 0 →
      D_α.1 τ ≠ 0)
    (hR_ann : ∀ τ, f₀.1 τ ≠ 0 → D_α.1 τ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) (monicDiscriminant R e * B_bad) ≠ 0 →
      (R.map (MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ))).eval (A_num.1 τ / D_α.1 τ) = 0)
    (himm : ∀ τ, f₀.1 τ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) (monicDiscriminant R e * B_bad) ≠ 0 →
      AnalyticAt ℂ (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z)) (finOfHalfSpace τ) ∧
        ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ] (Fin (Fintype.card (InfinitePlace F)) → ℂ),
          HasFDerivAt (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
            (D : _ →L[ℂ] _) (finOfHalfSpace τ))
    (hne : ∃ τ₀, f₀.1 τ₀ ≠ 0 ∧
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ₀ / f₀.1 τ₀) (monicDiscriminant R e * B_bad) ≠ 0)
    (hcusp : ∀ δ ∈ GL2Plus F, ∀ z : ℕ → HilbertHalfSpace F, Tendsto z atTop (atImInfty (F := F)) →
      ∀ x, MvPolynomial.eval x (monicDiscriminant R e * B_bad) ≠ 0 →
        ¬ ((∀ n, f₀.1 (δ⁻¹ • z n) ≠ 0) ∧
          Tendsto (fun n k ↦ (f_basis k).1 (δ⁻¹ • z n) / f₀.1 (δ⁻¹ • z n)) atTop (𝓝 x))) :
    ∀ x₀, MvPolynomial.eval x₀ (monicDiscriminant R e * B_bad) ≠ 0 → ∀ α₀ : ℂ,
      (R.map (MvPolynomial.eval x₀)).eval α₀ = 0 →
      ∃ τ₀, f₀.1 τ₀ ≠ 0 ∧ D_α.1 τ₀ ≠ 0 ∧
        (fun k ↦ (f_basis k).1 τ₀ / f₀.1 τ₀) = x₀ ∧ A_num.1 τ₀ / D_α.1 τ₀ = α₀ := by
  let g := Fintype.card (InfinitePlace F)
  let xMap : HilbertHalfSpace F → (Fin g → ℂ) := fun τ k ↦ (f_basis k).1 τ / f₀.1 τ
  let xFin : (Fin g → ℂ) → (Fin g → ℂ) := fun z ↦ xMap (halfSpaceOfFin z)
  let U_open : Set (Fin g → ℂ) := halfSpaceFinSet F ∩ {z | f₀.1 (halfSpaceOfFin z) ≠ 0}
  have hU_open : IsOpen U_open :=
    ((continuous_of_holomorphicHalfSpaceRing f₀).comp_continuousOn continuousOn_halfSpaceOfFin).isOpen_inter_preimage
      isOpen_halfSpaceFinSet isOpen_ne
  let B_good := monicDiscriminant R e * B_bad
  let Ω : Set (Fin g → ℂ) := {x | MvPolynomial.eval x B_good ≠ 0}
  have hΩ_open : IsOpen Ω := isOpen_ne.preimage (mvPoly_eval_contDiff B_good).continuous
  let α_holo : HilbertHalfSpace F → ℂ := fun τ ↦ A_num.1 τ / D_α.1 τ
  let S : (Fin g → ℂ) → Set ℂ := fun x ↦
    {α | ∃ τ : HilbertHalfSpace F, f₀.1 τ ≠ 0 ∧ D_α.1 τ ≠ 0 ∧ xMap τ = x ∧ α_holo τ = α}
  refine sheet_subset_eq_univ_of_clopen_irreducible he_pos R hR_monic hR_deg hR_irred B_bad hB_bad S
    (fun x hx α ⟨τ, hf0, hD, hxτ, hατ⟩ ↦ by subst hxτ hατ; exact hR_ann τ hf0 hD hx)
    (by rcases hne with ⟨τ₀, hf0, hΩ0⟩
        exact ⟨xMap τ₀, hΩ0, α_holo τ₀, τ₀, hf0, hD_bad τ₀ hf0 hΩ0, rfl, rfl⟩)
    fun x₀ hx₀ W hW r hr_diff hr_root ↦ ⟨?hopen, ?hclosed⟩
  · rintro ⟨τ₀, hf0₀, hD₀, hxτ₀, hατ₀⟩
    have hτ₀_mem : finOfHalfSpace τ₀ ∈ U_open :=
      ⟨finOfHalfSpace_mem τ₀, by simpa [halfSpaceOfFin_finOfHalfSpace] using hf0₀⟩
    have hτ₀_x : xFin (finOfHalfSpace τ₀) = x₀ := by
      simpa [xFin, halfSpaceOfFin_finOfHalfSpace] using hxτ₀
    have himm₀ := himm τ₀ hf0₀ (by
      have heq : (fun k ↦ (f_basis k).1 τ₀ / f₀.1 τ₀) = x₀ := hxτ₀
      rwa [heq])
    obtain ⟨W₁, hW₁_nhds, τ', hτ'_0, hτ'_diff, hτ'_prop⟩ :=
      exists_local_holomorphic_inverse_sheets (e := 1) hU_open xFin x₀ (fun _ ↦ finOfHalfSpace τ₀)
        (fun _ ↦ hτ₀_mem) (fun _ ↦ hτ₀_x) (fun _ ↦ himm₀.1) (fun _ ↦ himm₀.2)
    let α' : (Fin g → ℂ) → ℂ := fun x ↦ α_holo (halfSpaceOfFin (τ' x 0))
    have hα'_0 : α' x₀ = r x₀ := by
      dsimp only [α']; rw [hτ'_0 0, halfSpaceOfFin_finOfHalfSpace, hατ₀]
    have hα'_cont : ContinuousAt α' x₀ := by
      have hτ'_c : ContinuousAt (fun x ↦ τ' x 0) x₀ := (hτ'_diff 0).continuousOn.continuousAt hW₁_nhds
      have hhs : ContinuousAt (halfSpaceOfFin (F := F)) (finOfHalfSpace τ₀) :=
        continuousOn_halfSpaceOfFin.continuousAt (isOpen_halfSpaceFinSet.mem_nhds (finOfHalfSpace_mem τ₀))
      have hα_at : ContinuousAt (fun z ↦ α_holo (halfSpaceOfFin z)) (τ' x₀ 0) := by
        rw [hτ'_0 0]
        refine ((continuous_of_holomorphicHalfSpaceRing A_num).continuousAt.comp hhs).div
          ((continuous_of_holomorphicHalfSpaceRing D_α).continuousAt.comp hhs) ?_
        simpa [halfSpaceOfFin_finOfHalfSpace] using hD₀
      exact ContinuousAt.comp (g := fun z ↦ α_holo (halfSpaceOfFin z)) (f := fun x ↦ τ' x 0) hα_at hτ'_c
    have hα'_root : ∀ᶠ x in 𝓝 x₀, (R.map (MvPolynomial.eval x)).eval (α' x) = 0 := by
      filter_upwards [hW₁_nhds, hΩ_open.mem_nhds hx₀] with x hxW₁ hxΩ
      have hmem := (hτ'_prop 0 x hxW₁).1
      have hfx : xMap (halfSpaceOfFin (τ' x 0)) = x := (hτ'_prop 0 x hxW₁).2
      have hΩ' : MvPolynomial.eval (xMap (halfSpaceOfFin (τ' x 0))) B_good ≠ 0 := by rwa [hfx]
      have hrt := hR_ann (halfSpaceOfFin (τ' x 0)) hmem.2 (hD_bad _ hmem.2 hΩ') hΩ'
      change (R.map (MvPolynomial.eval (xMap (halfSpaceOfFin (τ' x 0))))).eval (α' x) = 0 at hrt
      rwa [hfx] at hrt
    have hΔ₀ : MvPolynomial.eval x₀ (monicDiscriminant R e) ≠ 0 := fun h0 ↦ hx₀ (by simp [map_mul, h0])
    have heq_ev := unique_simple_root_branch' hR_monic hR_deg hΔ₀
      hα'_cont (hr_diff.continuousOn.continuousAt hW) hα'_0 hα'_root (Filter.Eventually.mono hW hr_root)
    filter_upwards [hW₁_nhds, hΩ_open.mem_nhds hx₀, heq_ev] with x hxW₁ hxΩ hrx
    have hmem := (hτ'_prop 0 x hxW₁).1
    have hfx : xMap (halfSpaceOfFin (τ' x 0)) = x := (hτ'_prop 0 x hxW₁).2
    have hxΩ' : MvPolynomial.eval (fun k ↦ (f_basis k).1 (halfSpaceOfFin (τ' x 0)) /
        f₀.1 (halfSpaceOfFin (τ' x 0))) (monicDiscriminant R e * B_bad) ≠ 0 := by
      have heq : (fun k ↦ (f_basis k).1 (halfSpaceOfFin (τ' x 0)) / f₀.1 (halfSpaceOfFin (τ' x 0))) = x := hfx
      rw [heq]; exact hxΩ
    exact ⟨halfSpaceOfFin (τ' x 0), hmem.2, hD_bad _ hmem.2 hxΩ', hfx, hrx⟩
  · intro hr0_not
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hcl : x₀ ∈ closure {x | x ∈ W ∩ Ω ∧ r x ∈ S x} := mem_closure_iff_frequently.mpr
      ((hnot.and_eventually (Filter.inter_mem hW (hΩ_open.mem_nhds hx₀))).mono fun x ⟨h1, h2⟩ ↦
        ⟨h2, not_not.mp h1⟩)
    obtain ⟨x_seq, hx_prop, hx_tend⟩ := mem_closure_iff_seq_limit.mp hcl
    choose τ hf0_seq hD_seq hx_seq hα_seq using fun n ↦ (hx_prop n).2
    obtain ⟨φ, δ, γ, hφ_mono, hδ_pos, hγ_mem, hcase⟩ :=
      exists_subseq_compact_or_cusp_escape P 𝔪 c hΓ₀_le τ
    have hsub_eq (n : ℕ) : δ⁻¹ • ((δ * γ n) • τ (φ n)) = γ n • τ (φ n) := by rw [← mul_smul]; congr 1; group
    have hsub_f0 (n : ℕ) : f₀.1 (δ⁻¹ • ((δ * γ n) • τ (φ n))) ≠ 0 := by
      rw [hsub_eq n]; exact (hx_inv (γ n) (hγ_mem n) (τ (φ n)) (hf0_seq (φ n))).1
    have hsub_x (n : ℕ) : xMap (δ⁻¹ • ((δ * γ n) • τ (φ n))) = x_seq (φ n) := by
      rw [hsub_eq n]; ext k
      exact ((hx_inv (γ n) (hγ_mem n) (τ (φ n)) (hf0_seq (φ n))).2 k).trans (congrFun (hx_seq (φ n)) k)
    have hx_sub_tend : Tendsto (fun n ↦ xMap (δ⁻¹ • ((δ * γ n) • τ (φ n)))) atTop (𝓝 x₀) := by
      simp_rw [hsub_x]; exact hx_tend.comp hφ_mono.tendsto_atTop
    rcases hcase with ⟨z_lim, hz_lim⟩ | hinf
    · have hact_cont : Continuous (fun z : HilbertHalfSpace F ↦ δ⁻¹ • z) :=
        continuous_pi fun w ↦ (continuous_const_smul (toGLReal w δ⁻¹)).comp (continuous_apply w)
      have hτ_lim := hact_cont.continuousAt.tendsto.comp hz_lim
      obtain ⟨hf0_lim, hx_lim⟩ := f0_ne_zero_of_tendsto_ratios hno_common hτ_lim hsub_f0 hx_sub_tend
      have hD_lim : D_α.1 (δ⁻¹ • z_lim) ≠ 0 := hD_bad _ hf0_lim (by rw [hx_lim]; exact hx₀)
      have hα_lim1 : Tendsto (fun n ↦ α_holo (δ⁻¹ • ((δ * γ n) • τ (φ n)))) atTop
          (𝓝 (α_holo (δ⁻¹ • z_lim))) :=
        (((continuous_of_holomorphicHalfSpaceRing A_num).continuousAt.div
          (continuous_of_holomorphicHalfSpaceRing D_α).continuousAt hD_lim).tendsto).comp hτ_lim
      have hα_lim2 : Tendsto (fun n ↦ α_holo (δ⁻¹ • ((δ * γ n) • τ (φ n)))) atTop (𝓝 (r x₀)) := by
        rw [show (fun n ↦ α_holo (δ⁻¹ • ((δ * γ n) • τ (φ n)))) = fun n ↦ r (x_seq (φ n)) from
          funext fun n ↦ by
            rw [hsub_eq n]; dsimp only [α_holo]
            rw [(hα_inv (γ n) (hγ_mem n) (τ (φ n)) (hf0_seq (φ n)) (hD_seq (φ n))).2]
            exact hα_seq (φ n)]
        exact (hr_diff.continuousOn.continuousAt hW).tendsto.comp (hx_tend.comp hφ_mono.tendsto_atTop)
      exact hr0_not ⟨δ⁻¹ • z_lim, hf0_lim, hD_lim, hx_lim, tendsto_nhds_unique hα_lim1 hα_lim2⟩
    · exact hcusp δ hδ_pos _ hinf x₀ hx₀ ⟨hsub_f0, hx_sub_tend⟩

end MeromSheetSurj

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
