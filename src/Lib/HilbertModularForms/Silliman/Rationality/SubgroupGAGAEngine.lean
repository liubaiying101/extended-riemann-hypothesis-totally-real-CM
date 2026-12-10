module

public import Lib.HilbertModularForms.Silliman.Rationality.ComplexGAGAEngine
public import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupAlgDep
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupInterface
import Lib.HilbertModularForms.Geometry.Engine.RMComponentGAGAHelpers
import Lib.HilbertModularForms.Silliman.Rationality.SheetedCoverConstruction
import Lib.HilbertModularForms.Silliman.Rationality.SubgroupModularRing
import Mathlib.Tactic.Ring

/-!
# Complex GAGA Engine for Subgroup Forms (`SubgroupGAGAEngine`)

Subgroup variant of `ComplexGAGAEngine`: a model `M : S3SubgroupModelData Γ k` for a subgroup `Γ`
with sub-polynomial growth (`HasSubpolyGrowth Γ`) yields a `GAGAComponentBridge` over the
`GradedModularRing` of `ClassicalSubgroupForms Γ`, hence the `ℂ`-linear equivalence
`Γ(M.ℒ.obj, ⊤) ≃ₗ[ℂ] ClassicalSubgroupForms Γ k` (`exists_subgroupGAGA_equiv`), together with the
char-0 descent to any larger group `G ≥ Γ` by invariants (`exists_section_of_invariant`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain Limits NumberField Polynomial
  TauCeti TauCeti.AlgebraicGeometry Topology UpperHalfPlane
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

section SubgroupGAGA

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem slash_eq_of_mem_classicalSubgroupSubmodule {Γ : Subgroup (GL (Fin 2) F)} {k : ℤ}
    {f : HolomorphicHalfSpaceRing F} (hf : f ∈ classicalSubgroupSubmodule Γ k)
    {γ : GL (Fin 2) F} (hγ : γ ∈ Γ) : slash k γ f.1 = f.1 :=
  (mem_classicalSubgroupForms_iff.mp hf).1 γ hγ

theorem slash_natCast_mul_pow_eq {w : ℕ} {γ : GL (Fin 2) F} {φ : HilbertHalfSpace F → ℂ}
    (hφ : slash (w : ℤ) γ φ = φ) (r : ℕ) :
    slash ((r * w : ℕ) : ℤ) γ (fun z ↦ φ z ^ r) = fun z ↦ φ z ^ r := by
  rw [Nat.cast_mul, slash_pow, hφ]

/-- Surjectivity of `M.an` for `M : S3SubgroupModelData Γ k` when `HasSubpolyGrowth Γ`. -/
private theorem an_surjective_of_subgroupModel {Γ : Subgroup (GL (Fin 2) F)} {k : ℤ}
    (hgrowth : HasSubpolyGrowth Γ) (M : S3SubgroupModelData Γ k) :
    Function.Surjective M.an := by
  intro f
  let f' := (classicalSubgroupEquiv Γ k).symm f
  have hnum_mem : f'.1 * M.h_shift ∈
      (subgroupGradedModularRing Γ hgrowth.finiteDim hgrowth.isLittleO).M
        ((M.r_shift * M.w : ℕ) : ℤ) :=
    weight_shift_mem (subgroupGradedModularRing Γ hgrowth.finiteDim hgrowth.isLittleO)
      f'.2 M.hh_shift_mem
  obtain ⟨Q, hQ_ne, hQ_eval⟩ :=
    exists_algDep_of_subpoly_dim (subgroupGradedModularRing Γ hgrowth.finiteDim hgrowth.isLittleO)
      M.hw M.hr_shift_pos M.hf₀_mem M.hf₀_ne M.f_basis M.hf_basis_mem hnum_mem
  have hQ_deg : 1 ≤ Q.natDegree :=
    one_le_natDegree_of_algDep_of_algIndep M.hx_algIndep hQ_ne hQ_eval
  let hSheet : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin M.e → ℂ := fun x j ↦
    (f.1 (M.τSheet x j) * M.h_shift.1 (M.τSheet x j)) / (M.f₀.1 (M.τSheet x j)) ^ M.r_shift
  let Δ := monicDiscriminant M.R M.e
  let Pcov := Δ * M.B_bad * Q.leadingCoeff
  have hQ_sheet : ∀ x, MvPolynomial.eval x Pcov ≠ 0 → ∀ j : Fin M.e,
      (Q.map (MvPolynomial.eval x)).eval (hSheet x j) = 0 := by
    intro x hx j
    have hBx : MvPolynomial.eval x M.B_bad ≠ 0 := fun h0 ↦ hx (by simp [Pcov, map_mul, h0])
    have hf0_ne : M.f₀.1 (M.τSheet x j) ≠ 0 := (M.hSheet_x x hBx j (⟨0, Fintype.card_pos⟩)).1
    have hx_eq : ∀ i, (M.f_basis i).1 (M.τSheet x j) = x i * M.f₀.1 (M.τSheet x j) :=
      fun i ↦ (M.hSheet_x x hBx j i).2
    exact eval_algDep_at_halfSpace M.hf₀_ne hQ_eval hf0_ne hx_eq
  have hlocal_sheet : ∀ x₀, MvPolynomial.eval x₀ Pcov ≠ 0 →
      ∃ W ∈ 𝓝 x₀, ∃ (α' h' : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin M.e → ℂ),
        (∀ j, DifferentiableOn ℂ (fun x ↦ α' x j) W ∧ DifferentiableOn ℂ (fun x ↦ h' x j) W) ∧
        ∀ x ∈ W, ∃ σ : Equiv.Perm (Fin M.e), ∀ j,
          α' x j = M.αSheet x (σ j) ∧ h' x j = hSheet x (σ j) := by
    intro x₀ hx₀
    have hBx₀ : MvPolynomial.eval x₀ M.B_bad ≠ 0 := fun h0 ↦ hx₀ (by simp [Pcov, map_mul, h0])
    have hΔx₀ : MvPolynomial.eval x₀ Δ ≠ 0 := fun h0 ↦ hx₀ (by simp [Pcov, map_mul, h0])
    have hinj₀ : Function.Injective (M.αSheet x₀) :=
      injective_roots_of_eval_monicDiscriminant_ne_zero (M.hSheet_split x₀ hBx₀) hΔx₀
    obtain ⟨W₀, hW₀_nhds, α', τ', hdiff₀, hperm₀⟩ :=
      M.hSheet_local x₀ hBx₀ fun i j hij ↦ hinj₀.ne hij
    have hB_cont : Continuous (fun x : Fin (Fintype.card (InfinitePlace F)) → ℂ ↦
        MvPolynomial.eval x M.B_bad) := by
      induction M.B_bad using MvPolynomial.induction_on with
      | C a => simp [continuous_const]
      | add p q hp hq => simp only [map_add]; exact hp.add hq
      | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply i)
    have hB_ev : ∀ᶠ x in 𝓝 x₀, MvPolynomial.eval x M.B_bad ≠ 0 :=
      hB_cont.continuousAt.eventually_ne hBx₀
    let W : Set (Fin (Fintype.card (InfinitePlace F)) → ℂ) :=
      W₀ ∩ {x | MvPolynomial.eval x M.B_bad ≠ 0}
    have hW_nhds : W ∈ 𝓝 x₀ := Filter.inter_mem hW₀_nhds hB_ev
    let h' : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin M.e → ℂ := fun x j ↦
      (f.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w)) *
        M.h_shift.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w))) /
        (M.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w))) ^ M.r_shift
    refine ⟨W, hW_nhds, α', h', fun j ↦ ⟨(hdiff₀ j).1.mono Set.inter_subset_left, ?_⟩,
      fun x hx ↦ ?_⟩
    · intro x hx
      have hxW₀ : x ∈ W₀ := hx.1
      have hxB : MvPolynomial.eval x M.B_bad ≠ 0 := hx.2
      have hτ_mem : τ' x j ∈ halfSpaceSet F := (hdiff₀ j).2.2 x hxW₀
      have hτ_diff : DifferentiableWithinAt ℂ (fun y ↦ τ' y j) W x :=
        ((hdiff₀ j).2.1.mono Set.inter_subset_left) x hx
      have hcomp_diff (g : HolomorphicHalfSpaceRing F) :
          DifferentiableWithinAt ℂ
            (fun y ↦ g.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' y j w))) W x := by
        let Gfn : (InfinitePlace F → ℂ) → ℂ := fun u ↦ g.1 (fun w ↦ UpperHalfPlane.ofComplex (u w))
        have hg_at : DifferentiableAt ℂ Gfn (τ' x j) :=
          (g.2 (τ' x j) hτ_mem).differentiableAt (isOpen_halfSpaceSet.mem_nhds hτ_mem)
        change DifferentiableWithinAt ℂ (Gfn ∘ fun y ↦ τ' y j) W x
        exact hg_at.differentiableWithinAt.comp x hτ_diff (Set.mapsTo_univ _ _)
      have hf0_ne : M.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w)) ≠ 0 := by
        obtain ⟨σ, hσ⟩ := hperm₀ x hxW₀
        obtain ⟨γ, hγ, hγ_eq⟩ := (hσ j).2
        have hne_s := (M.hSheet_x x hxB (σ j) ⟨0, Fintype.card_pos⟩).1
        have hslash := congr_fun (slash_eq_of_mem_classicalSubgroupSubmodule M.hf₀_mem hγ)
          (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w))
        rw [slash, hγ_eq] at hslash
        rw [← hslash]
        exact mul_ne_zero (automorphyFactor_ne_zero_of_gl (M.w : ℤ) γ _) hne_s
      let numFn : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → ℂ := fun y ↦
        f.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' y j w)) *
          M.h_shift.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' y j w))
      let denFn : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → ℂ := fun y ↦
        (M.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' y j w))) ^ M.r_shift
      have hnum_diff : DifferentiableWithinAt ℂ numFn W x :=
        (hcomp_diff ⟨f.1, (mem_classicalSubgroupForms_iff.mp f.2).2.1⟩).mul (hcomp_diff M.h_shift)
      have hden_diff : DifferentiableWithinAt ℂ denFn W x :=
        (hcomp_diff M.f₀).pow M.r_shift
      have hinv_diff : DifferentiableWithinAt ℂ (fun y ↦ (denFn y)⁻¹) W x :=
        (differentiableAt_inv (show denFn x ≠ 0 from pow_ne_zero M.r_shift hf0_ne)).differentiableWithinAt.comp
          x hden_diff (Set.mapsTo_univ _ _)
      change DifferentiableWithinAt ℂ (fun y ↦ numFn y / denFn y) W x
      simp_rw [div_eq_mul_inv]
      exact hnum_diff.mul hinv_diff
    · obtain ⟨σ, hσ⟩ := hperm₀ x hx.1
      refine ⟨σ, fun j ↦ ⟨(hσ j).1, ?_⟩⟩
      obtain ⟨γ, hγ, hγ_eq⟩ := (hσ j).2
      dsimp only [h', hSheet]
      let τ₁ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ' x j w)
      have hnum_sl : slash ((M.r_shift * M.w : ℕ) : ℤ) γ (fun z ↦ f.1 z * M.h_shift.1 z) =
          fun z ↦ f.1 z * M.h_shift.1 z := by
        have hwt : ((M.r_shift * M.w : ℕ) : ℤ) = k + (((M.r_shift * M.w : ℕ) : ℤ) - k) := by ring
        rw [hwt, slash_add_weight, (mem_classicalSubgroupForms_iff.mp f.2).1 γ hγ,
          slash_eq_of_mem_classicalSubgroupSubmodule M.hh_shift_mem hγ]
      have hden_sl : slash ((M.r_shift * M.w : ℕ) : ℤ) γ (fun z ↦ M.f₀.1 z ^ M.r_shift) =
          fun z ↦ M.f₀.1 z ^ M.r_shift :=
        slash_natCast_mul_pow_eq (slash_eq_of_mem_classicalSubgroupSubmodule M.hf₀_mem hγ) M.r_shift
      have hγ_eq' : γ • τ₁ = M.τSheet x (σ j) := hγ_eq
      have hnum_eq : automorphyFactor ((M.r_shift * M.w : ℕ) : ℤ) γ τ₁ *
            (f.1 (M.τSheet x (σ j)) * M.h_shift.1 (M.τSheet x (σ j))) =
          f.1 τ₁ * M.h_shift.1 τ₁ := by
        simpa [slash, hγ_eq'] using congr_fun hnum_sl τ₁
      have hden_eq : automorphyFactor ((M.r_shift * M.w : ℕ) : ℤ) γ τ₁ *
            (M.f₀.1 (M.τSheet x (σ j)) ^ M.r_shift) =
          M.f₀.1 τ₁ ^ M.r_shift := by
        simpa [slash, hγ_eq'] using congr_fun hden_sl τ₁
      change (f.1 τ₁ * M.h_shift.1 τ₁) / (M.f₀.1 τ₁ ^ M.r_shift) = _
      rw [← hnum_eq, ← hden_eq,
        mul_div_mul_left _ _ (automorphyFactor_ne_zero_of_gl ((M.r_shift * M.w : ℕ) : ℤ) γ τ₁)]
  let D : SheetedCoverData (Fintype.card (InfinitePlace F)) M.e :=
    sheetedCoverData_of_monic_separable M.he_pos M.R M.hR_monic M.hR_deg M.hR_sep
      M.B_bad M.hB_bad M.αSheet hSheet M.hSheet_split Q hQ_deg hQ_sheet hlocal_sheet
  obtain ⟨Q₀, A, hQ₀_ne, hQ₀_eq⟩ := exists_rational_sheet_expr D
  obtain ⟨q, hq_an, hq_loc⟩ := M.rational_compat f D.P Q₀ A D.hP hQ₀_ne hQ₀_eq
  obtain ⟨s, hs, -⟩ := existsUnique_globalSection_of_local_dvd M.ℒ M.e₀ M.hU₀ M.U M.hU_cover M.t q
    fun j _ ↦ by
      obtain ⟨a, b, f_loc, hb_ne, hev_eq, hmul⟩ := hq_loc j
      have : IsDomain Γ(M.Y, M.U j) :=
        Function.Injective.isDomain (M.Y.germToFunctionField (M.U j)).hom
          (M.Y.germToFunctionField_injective (M.U j))
      have := M.hNoeth j
      have := M.hIC j
      have hdvd : b ∣ a :=
        HodgeFrame.dvd_of_codimOne_open_eval (M.hV_open j) (M.evChart j) (M.hevChart_loc j)
          hb_ne f_loc hev_eq fun P' _ hht _ t_el ht ↦ M.hevChart_divisor j P' hht t_el ht
      exact ⟨a, b, hb_ne, hdvd, hmul⟩
  exact ⟨s, hq_an s hs⟩

/-- **Complex GAGA for subgroup forms:** `Γ(M.ℒ.obj, ⊤) ≃ₗ[ℂ] ClassicalSubgroupForms Γ k`. -/
theorem exists_subgroupGAGA_equiv {Γ : Subgroup (GL (Fin 2) F)} {k : ℤ}
    (hgrowth : HasSubpolyGrowth Γ) (M : S3SubgroupModelData Γ k) :
    ∃ e : Γ(M.ℒ.obj, ⊤) ≃ₗ[ℂ] ClassicalSubgroupForms Γ k, ∀ s, e s = M.an s :=
  ⟨LinearEquiv.ofBijective M.an ⟨M.an_injective, an_surjective_of_subgroupModel hgrowth M⟩,
    fun _ ↦ rfl⟩

/-- **Char-0 descent by invariants:** for any group `G ≥ Γ`, every `G`-form of weight `k` is the
analytification of a (unique) global section, whose analytification is `G`-invariant. -/
theorem exists_section_of_invariant {Γ G : Subgroup (GL (Fin 2) F)} {k : ℤ}
    (hgrowth : HasSubpolyGrowth Γ) (M : S3SubgroupModelData Γ k) (hΓG : Γ ≤ G)
    {φ : HilbertHalfSpace F → ℂ} (hφ : φ ∈ ClassicalSubgroupForms G k) :
    ∃! s : Γ(M.ℒ.obj, ⊤), (M.an s).1 = φ := by
  obtain ⟨e, he⟩ := exists_subgroupGAGA_equiv hgrowth M
  refine ⟨e.symm ⟨φ, classicalSubgroupForms_anti hΓG k hφ⟩, ?_, fun s hs ↦ ?_⟩
  · change (M.an (e.symm ⟨φ, classicalSubgroupForms_anti hΓG k hφ⟩)).1 = φ
    rw [← he, e.apply_symm_apply]
  · exact M.an_injective (Subtype.ext (hs.trans (by rw [← he, e.apply_symm_apply])))

end SubgroupGAGA

end Lib.HilbertModularForms.Silliman.Rationality
