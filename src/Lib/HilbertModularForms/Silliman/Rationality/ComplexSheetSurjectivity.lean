module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
public import Lib.HilbertModularForms.Silliman.Rationality.ClopenSheetSurjectivity
public import Lib.HilbertModularForms.Silliman.Rationality.ComplexGAGAEngine
public import Lib.HilbertModularForms.Silliman.Rationality.DiscriminantPoly
public import Lib.HilbertModularForms.Silliman.Rationality.SiegelClosedRange
import Lib.HilbertModularForms.Silliman.Rationality.HolomorphicRootBranches
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Group

/-!
# Analytic Sheet Surjectivity and Local Holomorphic Lifts on `ℍ^F`

Combines `HolomorphicRootBranches`, `ClopenSheetSurjectivity`, `SiegelClosedRange`, and
`ComplexGAGAEngine.exists_local_holomorphic_inverse_sheets` to discharge the analytic sheet
fields (`αSheet`, `τSheet`, `hSheet_split`, `hSheet_x`, `hSheet_local`) of `S3ComplexModelData`
unconditionally from local immersion, `Γ₀`-invariance, orbit separation, and cusp-escape.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField NumberField.InfinitePlace Polynomial Topology
  UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

section HalfSpaceCoords

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Upper-half-space point attached to `z : Fin (card (InfinitePlace F)) → ℂ`. -/
def halfSpaceOfFin (z : Fin (Fintype.card (InfinitePlace F)) → ℂ) : HilbertHalfSpace F :=
  fun w ↦ UpperHalfPlane.ofComplex (z (Fintype.equivFin (InfinitePlace F) w))

/-- Complex coordinates in `Fin (card (InfinitePlace F)) → ℂ` of `τ : HilbertHalfSpace F`. -/
def finOfHalfSpace (τ : HilbertHalfSpace F) : Fin (Fintype.card (InfinitePlace F)) → ℂ :=
  fun k ↦ (τ ((Fintype.equivFin (InfinitePlace F)).symm k) : ℂ)

/-- Open upper half-space inside `Fin (card (InfinitePlace F)) → ℂ`. -/
def halfSpaceFinSet (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    Set (Fin (Fintype.card (InfinitePlace F)) → ℂ) :=
  {z | ∀ k, 0 < (z k).im}

lemma isOpen_halfSpaceFinSet : IsOpen (halfSpaceFinSet F) := by
  rw [show halfSpaceFinSet F = ⋂ k : Fin (Fintype.card (InfinitePlace F)),
      {z : Fin (Fintype.card (InfinitePlace F)) → ℂ | 0 < (z k).im} by ext z; simp [halfSpaceFinSet]]
  exact isOpen_iInter_of_finite fun k ↦
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply k))

lemma finOfHalfSpace_mem (τ : HilbertHalfSpace F) : finOfHalfSpace τ ∈ halfSpaceFinSet F :=
  fun k ↦ (τ ((Fintype.equivFin (InfinitePlace F)).symm k)).im_pos

omit [NumberField.IsTotallyReal F] in
lemma halfSpaceOfFin_finOfHalfSpace (τ : HilbertHalfSpace F) :
    halfSpaceOfFin (finOfHalfSpace τ) = τ := by
  ext w; simp [halfSpaceOfFin, finOfHalfSpace, UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos]

lemma finOfHalfSpace_halfSpaceOfFin {z : Fin (Fintype.card (InfinitePlace F)) → ℂ}
    (hz : z ∈ halfSpaceFinSet F) : finOfHalfSpace (halfSpaceOfFin z) = z := by
  ext k; simp [finOfHalfSpace, halfSpaceOfFin, UpperHalfPlane.ofComplex_apply_of_im_pos (hz k)]

omit [NumberField.IsTotallyReal F] in
lemma continuous_of_holomorphicHalfSpaceRing (f : HolomorphicHalfSpaceRing F) : Continuous f.1 := by
  have hcomp : Continuous (fun τ : HilbertHalfSpace F ↦ f.1 (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ))) :=
    f.2.continuousOn.comp_continuous
      (continuous_pi fun w ↦ UpperHalfPlane.isOpenEmbedding_coe.continuous.comp (continuous_apply w))
      fun τ w ↦ (τ w).im_pos
  rwa [show f.1 = fun τ : HilbertHalfSpace F ↦ f.1 (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) from
    funext fun τ ↦ congrArg f.1 (funext fun w ↦ (UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos).symm)]

lemma continuousOn_halfSpaceOfFin : ContinuousOn (halfSpaceOfFin (F := F)) (halfSpaceFinSet F) := by
  rw [continuousOn_pi]; intro w
  refine (UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuousOn_iff).mpr ?_
  refine (continuous_apply (Fintype.equivFin (InfinitePlace F) w)).continuousOn.congr fun z hz ↦ ?_
  simp [halfSpaceOfFin, UpperHalfPlane.ofComplex_apply_of_im_pos (hz _)]

omit [NumberField.IsTotallyReal F] in
lemma f0_ne_zero_of_tendsto_ratios {f₀ : HolomorphicHalfSpaceRing F}
    {f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F}
    (hno_common : ∀ τ, f₀.1 τ ≠ 0 ∨ ∃ k, (f_basis k).1 τ ≠ 0)
    {τ : ℕ → HilbertHalfSpace F} {τ_lim : HilbertHalfSpace F}
    (hτ_tend : Tendsto τ atTop (𝓝 τ_lim)) (hf0_ne : ∀ n, f₀.1 (τ n) ≠ 0)
    {x : Fin (Fintype.card (InfinitePlace F)) → ℂ}
    (hx_tend : Tendsto (fun n k ↦ (f_basis k).1 (τ n) / f₀.1 (τ n)) atTop (𝓝 x)) :
    f₀.1 τ_lim ≠ 0 ∧ (fun k ↦ (f_basis k).1 τ_lim / f₀.1 τ_lim) = x := by
  have hf0_t := (continuous_of_holomorphicHalfSpaceRing f₀).continuousAt.tendsto.comp hτ_tend
  have hfb_t (k) := (continuous_of_holomorphicHalfSpaceRing (f_basis k)).continuousAt.tendsto.comp hτ_tend
  have hf0_lim : f₀.1 τ_lim ≠ 0 := fun h0 ↦ by
    have hfb0 (k) : (f_basis k).1 τ_lim = 0 := by
      have hmul : Tendsto (fun n ↦ ((f_basis k).1 (τ n) / f₀.1 (τ n)) * f₀.1 (τ n))
          atTop (𝓝 (x k * 0)) := ((tendsto_pi_nhds.mp hx_tend) k).mul (h0 ▸ hf0_t)
      have hmul' : Tendsto (fun n ↦ (f_basis k).1 (τ n)) atTop (𝓝 0) := by
        rw [mul_zero] at hmul
        exact hmul.congr fun n ↦ div_mul_cancel₀ _ (hf0_ne n)
      exact tendsto_nhds_unique (hfb_t k) hmul'
    rcases hno_common τ_lim with h | ⟨k, hk⟩
    · exact h h0
    · exact hk (hfb0 k)
  exact ⟨hf0_lim, funext fun k ↦
    tendsto_nhds_unique ((hfb_t k).div hf0_t hf0_lim) ((tendsto_pi_nhds.mp hx_tend) k)⟩

end HalfSpaceCoords

section UniqueSimpleRoot

private lemma unique_simple_root_branch {g e : ℕ}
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
  have hpick : ∀ (a : ℂ), (R.map (MvPolynomial.eval x)).eval a = 0 →
      (∀ j : Fin e, j ≠ j₀ → a ≠ ρ x j) → a = ρ x j₀ := fun a ha hna ↦ by
    rw [hρ_split x hxW, Polynomial.eval_prod] at ha
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp ha
    have haj : a = ρ x j := sub_eq_zero.mp (by simpa using hj)
    exact if hjj₀ : j = j₀ then hjj₀ ▸ haj else (hna j hjj₀ haj).elim
  exact (hpick (r₁ x) h1 fun j hj ↦ (hne j hj).1).trans
    (hpick (r₂ x) h2 fun j hj ↦ (hne j hj).2).symm

end UniqueSimpleRoot

section SheetSurjectivity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Unconditional Analytic Sheet Surjectivity & Local Holomorphic Lifts:**
for any finite-index `Γ₀ ≤ GammaPrincipal P 𝔪 c`, base-point-free `(f₀, f_basis)`, `Γ₀`-invariant
primitive coordinate `α_holo`, and monic irreducible `R` over `Frac(ℂ[x₁,…,x_g])`:
local holomorphic immersion + orbit separation + cusp-escape unconditionally construct ALL `e`
sheet lifts `αSheet, τSheet` over `ℂ^g \ V(Δ · B_bad)` together with local holomorphic inverses
satisfying every sheet field (`hSheet_split`, `hSheet_x`, `hSheet_local`) of `S3ComplexModelData`. -/
theorem exists_sheet_lifts_of_immersion_and_cusp_escape
    (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    {Γ₀ : Subgroup (GL (Fin 2) F)} (hΓ₀_le : Γ₀ ≤ GammaPrincipal P 𝔪 c)
    [hΓ₀_fi : (Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)).FiniteIndex]
    {f₀ : HolomorphicHalfSpaceRing F}
    {f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F}
    (hno_common : ∀ τ, f₀.1 τ ≠ 0 ∨ ∃ k, (f_basis k).1 τ ≠ 0)
    (hx_inv : ∀ γ ∈ Γ₀, ∀ τ, f₀.1 τ ≠ 0 →
      f₀.1 (γ • τ) ≠ 0 ∧ ∀ k, (f_basis k).1 (γ • τ) / f₀.1 (γ • τ) = (f_basis k).1 τ / f₀.1 τ)
    (α_holo : HilbertHalfSpace F → ℂ)
    (hα_cont : ∀ τ, f₀.1 τ ≠ 0 → ContinuousAt α_holo τ)
    (hα_an : ∀ τ, f₀.1 τ ≠ 0 → AnalyticAt ℂ (fun z ↦ α_holo (halfSpaceOfFin z)) (finOfHalfSpace τ))
    (hα_inv : ∀ γ ∈ Γ₀, ∀ τ, f₀.1 τ ≠ 0 → α_holo (γ • τ) = α_holo τ)
    {e : ℕ} (he_pos : 0 < e) (R : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X])
    (hR_monic : R.Monic) (hR_deg : R.natDegree = e)
    (hR_irred : Irreducible (R.map (algebraMap (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
      (FractionRing (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)))))
    (B_bad : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ) (hB_bad : B_bad ≠ 0)
    (hR_ann : ∀ τ, f₀.1 τ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) (monicDiscriminant R e * B_bad) ≠ 0 →
      (R.map (MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ))).eval (α_holo τ) = 0)
    (himm : ∀ τ, f₀.1 τ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) (monicDiscriminant R e * B_bad) ≠ 0 →
      AnalyticAt ℂ (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z)) (finOfHalfSpace τ) ∧
        ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ] (Fin (Fintype.card (InfinitePlace F)) → ℂ),
          HasFDerivAt (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
            (D : _ →L[ℂ] _) (finOfHalfSpace τ))
    (hsep_orbit : ∀ τ₁ τ₂, f₀.1 τ₁ ≠ 0 → f₀.1 τ₂ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) (monicDiscriminant R e * B_bad) ≠ 0 →
      (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) = (fun k ↦ (f_basis k).1 τ₂ / f₀.1 τ₂) →
      α_holo τ₁ = α_holo τ₂ → ∃ γ ∈ Γ₀, γ • τ₁ = τ₂)
    (hne : ∃ τ₀, f₀.1 τ₀ ≠ 0 ∧
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ₀ / f₀.1 τ₀) (monicDiscriminant R e * B_bad) ≠ 0)
    (hcusp : ∀ δ ∈ GL2Plus F, ∀ z : ℕ → HilbertHalfSpace F, Tendsto z atTop (atImInfty (F := F)) →
      ∀ x, MvPolynomial.eval x (monicDiscriminant R e * B_bad) ≠ 0 →
        ¬ ((∀ n, f₀.1 (δ⁻¹ • z n) ≠ 0) ∧
          Tendsto (fun n k ↦ (f_basis k).1 (δ⁻¹ • z n) / f₀.1 (δ⁻¹ • z n)) atTop (𝓝 x))) :
    let B_good := monicDiscriminant R e * B_bad
    B_good ≠ 0 ∧
    ∃ (αSheet : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin e → ℂ)
      (τSheet : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin e → HilbertHalfSpace F),
      (∀ x, MvPolynomial.eval x B_good ≠ 0 →
        R.map (MvPolynomial.eval x) = ∏ j : Fin e, (Polynomial.X - Polynomial.C (αSheet x j))) ∧
      (∀ x, MvPolynomial.eval x B_good ≠ 0 → ∀ (j : Fin e)
        (k : Fin (Fintype.card (InfinitePlace F))),
        f₀.1 (τSheet x j) ≠ 0 ∧ (f_basis k).1 (τSheet x j) = x k * f₀.1 (τSheet x j) ∧
        α_holo (τSheet x j) = αSheet x j) ∧
      (∀ x₀, MvPolynomial.eval x₀ B_good ≠ 0 →
        (∀ i j : Fin e, i ≠ j → αSheet x₀ i ≠ αSheet x₀ j) →
        ∃ W ∈ 𝓝 x₀, ∃ (α' : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin e → ℂ)
          (τ' : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin e → (InfinitePlace F → ℂ)),
          (∀ j, DifferentiableOn ℂ (fun x ↦ α' x j) W ∧
            DifferentiableOn ℂ (fun x ↦ τ' x j) W ∧
            ∀ x ∈ W, τ' x j ∈ halfSpaceSet F) ∧
          ∀ x ∈ W, ∃ σ : Equiv.Perm (Fin e), ∀ j,
            α' x j = αSheet x (σ j) ∧
            ∃ γ ∈ Γ₀,
              γ • (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w)) = τSheet x (σ j)) := by
  intro B_good
  let g := Fintype.card (InfinitePlace F)
  let xMap : HilbertHalfSpace F → (Fin g → ℂ) := fun τ k ↦ (f_basis k).1 τ / f₀.1 τ
  let xFin : (Fin g → ℂ) → (Fin g → ℂ) := fun z ↦ xMap (halfSpaceOfFin z)
  let U_open : Set (Fin g → ℂ) := halfSpaceFinSet F ∩ {z | f₀.1 (halfSpaceOfFin z) ≠ 0}
  have hU_open : IsOpen U_open := by
    have hcont_f0 : ContinuousOn (fun z : Fin g → ℂ ↦ f₀.1 (halfSpaceOfFin z)) (halfSpaceFinSet F) :=
      (continuous_of_holomorphicHalfSpaceRing f₀).comp_continuousOn continuousOn_halfSpaceOfFin
    exact hcont_f0.isOpen_inter_preimage isOpen_halfSpaceFinSet isOpen_ne
  have hΔ_ne : monicDiscriminant R e ≠ 0 :=
    monicDiscriminant_ne_zero_of_separable hR_monic hR_deg hR_irred.separable
  have hB_good_ne : B_good ≠ 0 := mul_ne_zero hΔ_ne hB_bad
  let Ω : Set (Fin g → ℂ) := {x | MvPolynomial.eval x B_good ≠ 0}
  have hΩ_open : IsOpen Ω :=
    isOpen_ne.preimage (mvPoly_eval_contDiff B_good).continuous
  -- Step 1: Apply ClopenSheetSurjectivity to `S x = {α | ∃ τ, f₀ τ ≠ 0 ∧ xMap τ = x ∧ α_holo τ = α}`.
  let S : (Fin g → ℂ) → Set ℂ := fun x ↦
    {α | ∃ τ : HilbertHalfSpace F, f₀.1 τ ≠ 0 ∧ xMap τ = x ∧ α_holo τ = α}
  have hS_all : ∀ x ∈ Ω, ∀ α : ℂ, (R.map (MvPolynomial.eval x)).eval α = 0 → α ∈ S x := by
    refine sheet_subset_eq_univ_of_clopen_irreducible he_pos R hR_monic hR_deg hR_irred B_bad hB_bad S
      (fun x hx α ⟨τ, hf0, hxτ, hατ⟩ ↦ by subst hxτ hατ; exact hR_ann τ hf0 hx)
      (by rcases hne with ⟨τ₀, hf0, hΩ0⟩; exact ⟨xMap τ₀, hΩ0, α_holo τ₀, τ₀, hf0, rfl, rfl⟩)
      fun x₀ hx₀ W hW r hr_diff hr_root ↦ ⟨?hopen, ?hclosed⟩
    · rintro ⟨τ₀, hf0₀, hxτ₀, hατ₀⟩
      have hτ₀_mem : finOfHalfSpace τ₀ ∈ U_open :=
        ⟨finOfHalfSpace_mem τ₀, by simpa [halfSpaceOfFin_finOfHalfSpace] using hf0₀⟩
      have hτ₀_x : xFin (finOfHalfSpace τ₀) = x₀ := by
        simpa [xFin, halfSpaceOfFin_finOfHalfSpace] using hxτ₀
      have hxΩ₀ : MvPolynomial.eval (xMap τ₀) B_good ≠ 0 := by rw [hxτ₀]; exact hx₀
      have himm₀ := himm τ₀ hf0₀ hxΩ₀
      obtain ⟨W₁, hW₁_nhds, τ', hτ'_0, hτ'_diff, hτ'_prop⟩ :=
        exists_local_holomorphic_inverse_sheets (e := 1) hU_open xFin x₀ (fun _ ↦ finOfHalfSpace τ₀)
          (fun _ ↦ hτ₀_mem) (fun _ ↦ hτ₀_x) (fun _ ↦ himm₀.1) (fun _ ↦ himm₀.2)
      let α' : (Fin g → ℂ) → ℂ := fun x ↦ α_holo (halfSpaceOfFin (τ' x 0))
      have hα'_0 : α' x₀ = r x₀ := by
        dsimp only [α']; rw [hτ'_0 0, halfSpaceOfFin_finOfHalfSpace, hατ₀]
      have hα'_cont : ContinuousAt α' x₀ := by
        have hτ'_c : ContinuousAt (fun x ↦ τ' x 0) x₀ := (hτ'_diff 0).continuousOn.continuousAt hW₁_nhds
        have hα_at : ContinuousAt (fun z ↦ α_holo (halfSpaceOfFin z)) (τ' x₀ 0) := by
          rw [hτ'_0 0]; exact (hα_an τ₀ hf0₀).continuousAt
        exact ContinuousAt.comp (g := fun z ↦ α_holo (halfSpaceOfFin z)) (f := fun x ↦ τ' x 0)
          hα_at hτ'_c
      have hα'_root : ∀ᶠ x in 𝓝 x₀, (R.map (MvPolynomial.eval x)).eval (α' x) = 0 := by
        filter_upwards [hW₁_nhds, hΩ_open.mem_nhds hx₀] with x hxW₁ hxΩ
        have hmem := (hτ'_prop 0 x hxW₁).1
        have hfx : xMap (halfSpaceOfFin (τ' x 0)) = x := (hτ'_prop 0 x hxW₁).2
        have hrt := hR_ann (halfSpaceOfFin (τ' x 0)) hmem.2 (by change MvPolynomial.eval (xMap _) _ ≠ 0; rwa [hfx])
        change (R.map (MvPolynomial.eval (xMap (halfSpaceOfFin (τ' x 0))))).eval (α' x) = 0 at hrt
        rwa [hfx] at hrt
      have hΔ₀ : MvPolynomial.eval x₀ (monicDiscriminant R e) ≠ 0 := fun h0 ↦ hx₀ (by simp [map_mul, h0])
      have heq_ev := unique_simple_root_branch hR_monic hR_deg hΔ₀
        hα'_cont (hr_diff.continuousOn.continuousAt hW) hα'_0 hα'_root (Filter.Eventually.mono hW hr_root)
      filter_upwards [hW₁_nhds, heq_ev] with x hxW₁ hrx
      exact ⟨halfSpaceOfFin (τ' x 0), (hτ'_prop 0 x hxW₁).1.2, (hτ'_prop 0 x hxW₁).2, hrx⟩
    · intro hr0_not
      by_contra hnot
      rw [Filter.not_eventually] at hnot
      have hcl : x₀ ∈ closure {x | x ∈ W ∩ Ω ∧ r x ∈ S x} :=
        mem_closure_iff_frequently.mpr
          ((hnot.and_eventually (Filter.inter_mem hW (hΩ_open.mem_nhds hx₀))).mono fun x ⟨h1, h2⟩ ↦
            ⟨h2, not_not.mp h1⟩)
      obtain ⟨x_seq, hx_prop, hx_tend⟩ := mem_closure_iff_seq_limit.mp hcl
      choose τ hf0_seq hx_seq hα_seq using fun n ↦ (hx_prop n).2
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
        have hα_lim1 := (hα_cont (δ⁻¹ • z_lim) hf0_lim).tendsto.comp hτ_lim
        have hα_lim2 : Tendsto (fun n ↦ α_holo (δ⁻¹ • ((δ * γ n) • τ (φ n)))) atTop (𝓝 (r x₀)) := by
          rw [show (fun n ↦ α_holo (δ⁻¹ • ((δ * γ n) • τ (φ n)))) = fun n ↦ r (x_seq (φ n)) from
            funext fun n ↦ by rw [hsub_eq n, hα_inv (γ n) (hγ_mem n) (τ (φ n)) (hf0_seq (φ n)), hα_seq (φ n)]]
          exact (hr_diff.continuousOn.continuousAt hW).tendsto.comp (hx_tend.comp hφ_mono.tendsto_atTop)
        exact hr0_not ⟨δ⁻¹ • z_lim, hf0_lim, hx_lim, tendsto_nhds_unique hα_lim1 hα_lim2⟩
      · exact hcusp δ hδ_pos _ hinf x₀ hx₀ ⟨hsub_f0, hx_sub_tend⟩
  -- Step 2: Construct `αSheet` (splitting of `R_x`) and `τSheet` (lifts from `hS_all`).
  have hsplit_ex (x : Fin g → ℂ) : ∃ α : Fin e → ℂ,
      R.map (MvPolynomial.eval x) = ∏ j : Fin e, (Polynomial.X - Polynomial.C (α j)) := by
    let p : ℂ[X] := R.map (MvPolynomial.eval x)
    have hsp : p.Splits := IsAlgClosed.splits p
    have hlen : p.roots.toList.length = e :=
      (Multiset.length_toList p.roots).trans
        ((Polynomial.Splits.natDegree_eq_card_roots hsp).symm.trans (by rw [hR_monic.natDegree_map, hR_deg]))
    refine ⟨fun j ↦ p.roots.toList.get (Fin.cast hlen.symm j), ?_⟩
    have hprod := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (Polynomial.Splits.natDegree_eq_card_roots hsp).symm
    rw [(hR_monic.map _).leadingCoeff, map_one, one_mul] at hprod
    calc R.map (MvPolynomial.eval x) = (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := hprod.symm
      _ = (p.roots.toList.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
          conv_lhs => rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe]
      _ = _ := by
          rw [← List.prod_ofFn]; congr 1
          exact List.ext_get (by simp [hlen]) fun i _ _ ↦ by simp
  choose αSheet hαSheet_split using hsplit_ex
  have hτ_ex (x : Fin g → ℂ) (j : Fin e) : ∃ τ : HilbertHalfSpace F,
      MvPolynomial.eval x B_good ≠ 0 → f₀.1 τ ≠ 0 ∧ xMap τ = x ∧ α_holo τ = αSheet x j := by
    by_cases hx : MvPolynomial.eval x B_good ≠ 0
    · have hroot : (R.map (MvPolynomial.eval x)).eval (αSheet x j) = 0 := by
        rw [hαSheet_split x, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      obtain ⟨τ, hf0, hxτ, hατ⟩ := hS_all x hx (αSheet x j) hroot
      exact ⟨τ, fun _ ↦ ⟨hf0, hxτ, hατ⟩⟩
    · exact ⟨hne.choose, fun h ↦ (hx h).elim⟩
  choose τSheet hτSheet_prop using hτ_ex
  -- Step 3: Local holomorphic inverse sheets via `exists_local_holomorphic_inverse_sheets`.
  refine ⟨hB_good_ne, αSheet, τSheet, fun x _ ↦ hαSheet_split x, fun x hx j k ↦ ?_,
    fun x₀ hx₀ hα₀_inj ↦ ?_⟩
  · obtain ⟨hf0, hxτ, hατ⟩ := hτSheet_prop x j hx
    exact ⟨hf0, (div_eq_iff hf0).mp (congrFun hxτ k), hατ⟩
  · have hprop0 (j : Fin e) := hτSheet_prop x₀ j hx₀
    have himm0 (j : Fin e) := himm (τSheet x₀ j) (hprop0 j).1 (by
      have hxeq : xMap (τSheet x₀ j) = x₀ := (hprop0 j).2.1
      change MvPolynomial.eval (xMap (τSheet x₀ j)) B_good ≠ 0; rwa [hxeq])
    obtain ⟨W₀, hW₀_nhds, τ_fin', hτ_fin'0, hτ_fin'_diff, hτ_fin'_prop⟩ :=
      exists_local_holomorphic_inverse_sheets hU_open xFin x₀
        (fun j ↦ finOfHalfSpace (τSheet x₀ j))
        (fun j ↦ ⟨finOfHalfSpace_mem _, by simpa [halfSpaceOfFin_finOfHalfSpace] using (hprop0 j).1⟩)
        (fun j ↦ by simpa [xFin, halfSpaceOfFin_finOfHalfSpace] using (hprop0 j).2.1)
        (fun j ↦ (himm0 j).1) (fun j ↦ (himm0 j).2)
    let α' : (Fin g → ℂ) → Fin e → ℂ := fun x j ↦ α_holo (halfSpaceOfFin (τ_fin' x j))
    let τ' : (Fin g → ℂ) → Fin e → (InfinitePlace F → ℂ) := fun x j w ↦
      τ_fin' x j (Fintype.equivFin (InfinitePlace F) w)
    have hα'_diff (j : Fin e) : DifferentiableOn ℂ (fun x ↦ α' x j) W₀ := fun x hx ↦ by
      have hmem := (hτ_fin'_prop j x hx).1
      have han := hα_an (halfSpaceOfFin (τ_fin' x j)) hmem.2
      rw [finOfHalfSpace_halfSpaceOfFin hmem.1] at han
      change DifferentiableWithinAt ℂ
        ((fun z : Fin g → ℂ ↦ α_holo (halfSpaceOfFin z)) ∘ fun y ↦ τ_fin' y j) W₀ x
      exact han.differentiableAt.differentiableWithinAt.comp x (hτ_fin'_diff j x hx) (Set.mapsTo_univ _ _)
    have hα'_0 (j : Fin e) : α' x₀ j = αSheet x₀ j := by
      dsimp only [α']; rw [hτ_fin'0 j, halfSpaceOfFin_finOfHalfSpace, (hprop0 j).2.2]
    have hpair_ne : ∀ᶠ x in 𝓝 x₀, ∀ i j : Fin e, i ≠ j → α' x i ≠ α' x j :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
        by_cases hij : i = j
        · subst hij; exact Filter.Eventually.of_forall fun _ h ↦ (h rfl).elim
        · have hne : α' x₀ i ≠ α' x₀ j := by rw [hα'_0 i, hα'_0 j]; exact hα₀_inj i j hij
          exact (((hα'_diff i).continuousOn.continuousAt hW₀_nhds).sub
              ((hα'_diff j).continuousOn.continuousAt hW₀_nhds)).eventually_ne
            (sub_ne_zero.mpr hne) |>.mono fun _ h _ ↦ sub_ne_zero.mp h
    let W : Set (Fin g → ℂ) := W₀ ∩ Ω ∩ {x | ∀ i j : Fin e, i ≠ j → α' x i ≠ α' x j}
    have hW_nhds : W ∈ 𝓝 x₀ :=
      Filter.inter_mem (Filter.inter_mem hW₀_nhds (hΩ_open.mem_nhds hx₀)) hpair_ne
    refine ⟨W, hW_nhds, α', τ', fun j ↦ ⟨(hα'_diff j).mono (fun _ hx ↦ hx.1.1),
        differentiableOn_pi.mpr fun w ↦ (differentiableOn_pi.mp (hτ_fin'_diff j) _).mono (fun _ hx ↦ hx.1.1),
        fun x hx w ↦ (hτ_fin'_prop j x hx.1.1).1.1 _⟩, fun x hx ↦ ?_⟩
    have hmem_sheet (j : Fin e) : ∃ k : Fin e, α' x j = αSheet x k := by
      have hmem := (hτ_fin'_prop j x hx.1.1).1
      have hfx : xMap (halfSpaceOfFin (τ_fin' x j)) = x := (hτ_fin'_prop j x hx.1.1).2
      have hfx_eval : MvPolynomial.eval (xMap (halfSpaceOfFin (τ_fin' x j))) B_good ≠ 0 := by
        rw [hfx]; exact hx.1.2
      have hroot := hR_ann (halfSpaceOfFin (τ_fin' x j)) hmem.2 hfx_eval
      change (R.map (MvPolynomial.eval (xMap (halfSpaceOfFin (τ_fin' x j))))).eval (α' x j) = 0 at hroot
      rw [hfx, hαSheet_split x, Polynomial.eval_prod] at hroot
      obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp hroot
      exact ⟨k, sub_eq_zero.mp (by simpa using hk)⟩
    choose σFun hσFun using hmem_sheet
    have hσ_inj : Function.Injective σFun := fun i j hij ↦ by
      by_contra hne_ij
      exact hx.2 i j hne_ij ((hσFun i).trans (hij ▸ (hσFun j).symm))
    let σ : Equiv.Perm (Fin e) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
    refine ⟨σ, fun j ↦ ⟨hσFun j, ?_⟩⟩
    have hmem := (hτ_fin'_prop j x hx.1.1).1
    have hfx : xMap (halfSpaceOfFin (τ_fin' x j)) = x := (hτ_fin'_prop j x hx.1.1).2
    have hfx_eval : MvPolynomial.eval (xMap (halfSpaceOfFin (τ_fin' x j))) B_good ≠ 0 := by
      rw [hfx]; exact hx.1.2
    have hts := hτSheet_prop x (σ j) hx.1.2
    obtain ⟨γ, hγ, hγ_eq⟩ := hsep_orbit (halfSpaceOfFin (τ_fin' x j)) (τSheet x (σ j))
      hmem.2 hts.1 hfx_eval (hfx.trans hts.2.1.symm) ((hσFun j).trans hts.2.2.symm)
    exact ⟨γ, hγ, hγ_eq⟩

end SheetSurjectivity

end Lib.HilbertModularForms.Silliman.Rationality
