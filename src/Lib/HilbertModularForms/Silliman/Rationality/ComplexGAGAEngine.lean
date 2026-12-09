module

public import Lib.HilbertModularForms.Geometry.Engine.GAGA.GAGACoverBridge
public import Lib.HilbertModularForms.Silliman.Rationality.CodimOneCurveReg
public import Lib.HilbertModularForms.Silliman.Rationality.Interface
public import Lib.HilbertModularForms.Silliman.Rationality.SheetedCoverConstruction
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Engine.RMComponentGAGAHelpers
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Henselian.Basic

/-!
# Complex GAGA Sheet-to-Global Engine (`ComponentGAGAData.sheet_to_global`)

Combines:
1. `DiscriminantPoly` (exact Newton–Vandermonde discriminant for monic separable `R`),
2. `SheetedCoverConstruction` (`sheetedCoverData_of_monic_separable` + `eval_algDep_at_halfSpace`),
3. `CodimOneCurveReg` (convex straight-line codimension-1 analytic regularity),
4. `GAGASheetBridge.exists_rational_sheet_expr` + `RMComponentGAGAHelpers.existsUnique_globalSection_of_local_dvd`,
5. `routeCppGAGAPkg_of_componentInput`

to prove `ComponentGAGAData.sheet_to_global` on any `S3ComplexModelData` and upgrade
componentwise models into `RouteCppGAGAPkg P p k 𝔫 AlgSections` for `2 ≤ [F : ℚ]`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField NumberField.InfinitePlace Polynomial TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

section ComponentGAGA

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma automorphyFactor_ne_zero {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (k : ℤ) (γ : GL (Fin 2) F) (z : HilbertHalfSpace F) :
    automorphyFactor k γ z ≠ 0 := by
  have hnorm_ne : (Algebra.norm ℚ (γ.det : F) : ℝ) ≠ 0 := by
    rw [Rat.cast_ne_zero]
    exact (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr γ.det.ne_zero
  have hdet_ne : detNormFactor k γ ≠ 0 := by
    rw [detNormFactor, Complex.ofReal_ne_zero]
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hnorm_ne) _).ne'
  exact mul_ne_zero hdet_ne (Finset.prod_ne_zero_iff.mpr fun w _ ↦
    zpow_ne_zero (-k) (UpperHalfPlane.denom_ne_zero _ _))

private lemma slash_pow_eq {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {w : ℕ} {γ : GL (Fin 2) F} {φ : HilbertHalfSpace F → ℂ}
    (hφ : slash (w : ℤ) γ φ = φ) (r : ℕ) :
    slash ((r * w : ℕ) : ℤ) γ (fun z ↦ φ z ^ r) = fun z ↦ φ z ^ r := by
  induction r with
  | zero =>
    ext z
    simp only [Nat.zero_mul, Nat.cast_zero, pow_zero, slash, automorphyFactor, detNormFactor]
    simp
  | succ r ih =>
    have hmul : (fun z ↦ φ z ^ (r + 1)) = fun z ↦ φ z ^ r * φ z := by ext z; rw [pow_succ]
    have hwt : (((r + 1) * w : ℕ) : ℤ) = ((r * w : ℕ) : ℤ) + (w : ℤ) := by push_cast; ring
    rw [hmul, hwt, slash_add_weight, ih, hφ]

private lemma slash_eq_of_mem_classicalPrincipalSubmodule {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} {f : HolomorphicHalfSpaceRing F}
    (hf : f ∈ classicalPrincipalSubmodule P k 𝔪 c) {γ : GL (Fin 2) F}
    (hγ : γ ∈ GammaPrincipal P 𝔪 c) : slash k γ f.1 = f.1 := by
  have hle : (⨅ g ∈ GammaPrincipal P 𝔪 c, (slashLinear k g - LinearMap.id).ker) ≤
      (slashLinear k γ - LinearMap.id).ker := iInf_le_of_le γ (iInf_le _ hγ)
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hf.1.1))

private lemma slash_eq_of_mem_classicalPrincipalForms {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} (f : ClassicalPrincipalForms P k 𝔪 c) {γ : GL (Fin 2) F}
    (hγ : γ ∈ GammaPrincipal P 𝔪 c) : slash k γ f.1 = f.1 := by
  have hle : (⨅ g ∈ GammaPrincipal P 𝔪 c, (slashLinear k g - LinearMap.id).ker) ≤
      (slashLinear k γ - LinearMap.id).ker := iInf_le_of_le γ (iInf_le _ hγ)
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle f.2.1.1))

/-- **Unconditional Discharge of `ComponentGAGAData` (`sheet_to_global`) from `S3ComplexModelData`:**
turns a complex uniformized model `M : S3ComplexModelData P k 𝔪 c` into a complete
`ComponentGAGAData F P k 𝔪 c` (and hence a `ℂ`-linear isomorphism
`Γ(M.ℒ.obj, ⊤) ≃ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c` via `exists_lagrangeSturmGAGA_equiv`). -/
def componentGAGAData_of_s3Model {P : PolarizationData F} {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} (M : S3ComplexModelData P k 𝔪 c) :
    ComponentGAGAData F P k 𝔪 c where
  AlgSections := Γ(M.ℒ.obj, ⊤)
  an := M.an
  an_injective := M.an_injective
  w := M.w
  hw := M.hw
  f₀ := M.f₀
  hf₀_mem := M.hf₀_mem
  hf₀_ne := M.hf₀_ne
  f_basis := M.f_basis
  hf_basis_mem := M.hf_basis_mem
  exists_shift := M.exists_shift
  sheet_to_global := fun f r h hr hh hh_ne hQ_ex ↦ by
    rcases hQ_ex with ⟨Q, hQ_ne, hQ_eval⟩
    have hQ_deg : 1 ≤ Q.natDegree :=
      one_le_natDegree_of_algDep_of_algIndep M.hx_algIndep hQ_ne hQ_eval
    let num : HolomorphicHalfSpaceRing F := ⟨f.1, f.2.1.2⟩ * h
    let hSheet : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin M.e → ℂ := fun x j ↦
      (f.1 (M.τSheet x j) * h.1 (M.τSheet x j)) / (M.f₀.1 (M.τSheet x j)) ^ r
    let Δ := monicDiscriminant M.R M.e
    let Pcov := Δ * M.B_bad * Q.leadingCoeff
    have hQ_sheet : ∀ x, MvPolynomial.eval x Pcov ≠ 0 → ∀ j : Fin M.e,
        (Q.map (MvPolynomial.eval x)).eval (hSheet x j) = 0 := by
      intro x hx j
      have hBx : MvPolynomial.eval x M.B_bad ≠ 0 := fun h0 ↦ hx (by simp [Pcov, map_mul, h0])
      have hf0_ne : M.f₀.1 (M.τSheet x j) ≠ 0 := (M.hSheet_x x hBx j (⟨0, Fintype.card_pos⟩)).1
      have hx_eq : ∀ k, (M.f_basis k).1 (M.τSheet x j) = x k * M.f₀.1 (M.τSheet x j) :=
        fun k ↦ (M.hSheet_x x hBx j k).2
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
        | mul_X p k hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply k)
      have hB_ev : ∀ᶠ x in 𝓝 x₀, MvPolynomial.eval x M.B_bad ≠ 0 :=
        hB_cont.continuousAt.eventually_ne hBx₀
      let W : Set (Fin (Fintype.card (InfinitePlace F)) → ℂ) :=
        W₀ ∩ {x | MvPolynomial.eval x M.B_bad ≠ 0}
      have hW_nhds : W ∈ 𝓝 x₀ := Filter.inter_mem hW₀_nhds hB_ev
      let h' : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin M.e → ℂ := fun x j ↦
        (f.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w)) *
          h.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w))) /
          (M.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w))) ^ r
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
          let G : (InfinitePlace F → ℂ) → ℂ := fun u ↦ g.1 (fun w ↦ UpperHalfPlane.ofComplex (u w))
          have hg_at : DifferentiableAt ℂ G (τ' x j) :=
            (g.2 (τ' x j) hτ_mem).differentiableAt (isOpen_halfSpaceSet.mem_nhds hτ_mem)
          change DifferentiableWithinAt ℂ (G ∘ fun y ↦ τ' y j) W x
          exact hg_at.differentiableWithinAt.comp x hτ_diff (Set.mapsTo_univ _ _)
        have hf0_ne : M.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w)) ≠ 0 := by
          obtain ⟨σ, hσ⟩ := hperm₀ x hxW₀
          obtain ⟨γ, hγ, hγ_eq⟩ := (hσ j).2
          have hne_s := (M.hSheet_x x hxB (σ j) ⟨0, Fintype.card_pos⟩).1
          have hslash := congr_fun (slash_eq_of_mem_classicalPrincipalSubmodule M.hf₀_mem hγ)
            (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w))
          rw [slash, hγ_eq] at hslash
          rw [← hslash]
          exact mul_ne_zero (automorphyFactor_ne_zero (M.w : ℤ) γ _) hne_s
        let numFn : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → ℂ := fun y ↦
          f.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' y j w)) *
            h.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' y j w))
        let denFn : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → ℂ := fun y ↦
          (M.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' y j w))) ^ r
        have hnum_diff : DifferentiableWithinAt ℂ numFn W x :=
          (hcomp_diff ⟨f.1, f.2.1.2⟩).mul (hcomp_diff h)
        have hden_diff : DifferentiableWithinAt ℂ denFn W x :=
          (hcomp_diff M.f₀).pow r
        have hinv_diff : DifferentiableWithinAt ℂ (fun y ↦ (denFn y)⁻¹) W x :=
          (differentiableAt_inv (show denFn x ≠ 0 from pow_ne_zero r hf0_ne)).differentiableWithinAt.comp
            x hden_diff (Set.mapsTo_univ _ _)
        change DifferentiableWithinAt ℂ (fun y ↦ numFn y / denFn y) W x
        simp_rw [div_eq_mul_inv]
        exact hnum_diff.mul hinv_diff
      · obtain ⟨σ, hσ⟩ := hperm₀ x hx.1
        refine ⟨σ, fun j ↦ ⟨(hσ j).1, ?_⟩⟩
        obtain ⟨γ, hγ, hγ_eq⟩ := (hσ j).2
        dsimp only [h', hSheet]
        let τ₁ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ' x j w)
        have hnum_sl : slash ((r * M.w : ℕ) : ℤ) γ (fun z ↦ f.1 z * h.1 z) = fun z ↦ f.1 z * h.1 z := by
          have hwt : ((r * M.w : ℕ) : ℤ) = k + (((r * M.w : ℕ) : ℤ) - k) := by ring
          rw [hwt, slash_add_weight, slash_eq_of_mem_classicalPrincipalForms f hγ,
            slash_eq_of_mem_classicalPrincipalSubmodule hh hγ]
        have hden_sl : slash ((r * M.w : ℕ) : ℤ) γ (fun z ↦ M.f₀.1 z ^ r) = fun z ↦ M.f₀.1 z ^ r :=
          slash_pow_eq (slash_eq_of_mem_classicalPrincipalSubmodule M.hf₀_mem hγ) r
        have hγ_eq' : γ • τ₁ = M.τSheet x (σ j) := hγ_eq
        have hnum_eq : automorphyFactor ((r * M.w : ℕ) : ℤ) γ τ₁ * (f.1 (M.τSheet x (σ j)) * h.1 (M.τSheet x (σ j))) =
            f.1 τ₁ * h.1 τ₁ := by
          simpa [slash, hγ_eq'] using congr_fun hnum_sl τ₁
        have hden_eq : automorphyFactor ((r * M.w : ℕ) : ℤ) γ τ₁ * (M.f₀.1 (M.τSheet x (σ j)) ^ r) =
            M.f₀.1 τ₁ ^ r := by
          simpa [slash, hγ_eq'] using congr_fun hden_sl τ₁
        change (f.1 τ₁ * h.1 τ₁) / (M.f₀.1 τ₁ ^ r) = _
        rw [← hnum_eq, ← hden_eq,
          mul_div_mul_left _ _ (automorphyFactor_ne_zero ((r * M.w : ℕ) : ℤ) γ τ₁)]
    let D : SheetedCoverData (Fintype.card (InfinitePlace F)) M.e :=
      sheetedCoverData_of_monic_separable M.he_pos M.R M.hR_monic M.hR_deg M.hR_sep
        M.B_bad M.hB_bad M.αSheet hSheet M.hSheet_split Q hQ_deg hQ_sheet hlocal_sheet
    obtain ⟨Q₀, A, hQ₀_ne, hQ₀_eq⟩ := exists_rational_sheet_expr D
    obtain ⟨q, hq_an, hq_loc⟩ := M.rational_compat f r h hr hh hh_ne D.P Q₀ A D.hP hQ₀_ne hQ₀_eq
    obtain ⟨s, hs, -⟩ := existsUnique_globalSection_of_local_dvd M.ℒ M.e₀ M.hU₀ M.U M.hU_cover M.t q
      fun j _ ↦ by
        obtain ⟨a, b, f_loc, hb_ne, hev_eq, hmul⟩ := hq_loc j
        have : IsDomain Γ(M.Y, M.U j) :=
          Function.Injective.isDomain (M.Y.germToFunctionField (M.U j)).hom
            (M.Y.germToFunctionField_injective (M.U j))
        have := M.hNoeth j
        have := M.hIC j
        have hdvd : b ∣ a :=
          dvd_of_codimOne_halfSpace_eval (M.evChart j) (M.hevChart_inj j) hb_ne f_loc hev_eq
            fun P' _ hht _ t_el ht ↦ M.hevChart_divisor j P' hht t_el ht
        exact ⟨a, b, hb_ne, hdvd, hmul⟩
    exact ⟨s, hq_an s hs⟩

/-- Complex GAGA equivalence `Γ(M.ℒ.obj, ⊤) ≃ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c` directly from
`S3ComplexModelData`. -/
theorem exists_complexGAGA_equiv_of_s3Model {P : PolarizationData F} {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} (M : S3ComplexModelData P k 𝔪 c) :
    ∃ e : Γ(M.ℒ.obj, ⊤) ≃ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c,
      ∀ s, e s = M.an s :=
  exists_lagrangeSturmGAGA_equiv (componentGAGAData_of_s3Model M)

/-- Componentwise `S3ComplexModelData` upgrades directly to `S10`'s `RouteCppGAGAPkg P p k 𝔫`
for `2 ≤ [F : ℚ]`. -/
def routeCppGAGAPkg_of_s3Models (hF : 2 ≤ Module.finrank ℚ F)
    {P : PolarizationData F} {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {AlgSections : Type*} [AddCommGroup AlgSections] [Module ℂ AlgSections]
    (anComp : AlgSections →ₗ[ℂ] (NarrowClassGroup F → HilbertHalfSpace F → ℂ))
    (anComp_holo : ∀ s c, IsHolomorphic (anComp s c))
    (anComp_gamma : ∀ s c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (anComp s c) = anComp s c)
    (anComp_injective : Function.Injective anComp)
    (𝔪 : NarrowClassGroup F → (Ideal (𝓞 F))⁰)
    (hmn : ∀ c, (𝔪 c).1 ≤ 𝔫.1)
    (models : ∀ c : NarrowClassGroup F, S3ComplexModelData P k (𝔪 c) c)
    (liftComp :
      (∀ c : NarrowClassGroup F,
        {x : Γ((models c).ℒ.obj, ⊤) //
          ∀ γ ∈ Gamma P 𝔫 c, slash k γ ((models c).an x).1 = ((models c).an x).1}) →
      AlgSections)
    (anComp_liftComp : ∀ x c, anComp (liftComp x) c = ((models c).an (x c).1).1)
    (algQExp : AlgSections →ₗ[ℂ] QExpansion F ℂ)
    (hqExp : ∀ s, qExp P k (ofComponents P k 𝔫 (anComp s)) = algQExp s)
    (algDiamond : idealsPrimeTo (narrowRayModulus 𝔫) → AlgSections →ₗ[ℂ] AlgSections)
    (hdiamond : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) s,
      diamond 𝔫 𝔞 (ofComponents P k 𝔫 (anComp s)) =
        ofComponents P k 𝔫 (anComp (algDiamond 𝔞 s)))
    (algNormConst : CuspRep F → AlgSections →ₗ[ℂ] ℂ)
    (hnormConst : ∀ s (𝒜 : CuspRep F),
      normConstTerm P k 𝔫 (ofComponents P k 𝔫 (anComp s)) 𝒜 = algNormConst 𝒜 s)
    (algConstMap : AlgSections →ₗ[ℂ] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ))
    (hconstMap : ∀ s, constTermMap P p k 𝔫 (ofComponents P k 𝔫 (anComp s)) = algConstMap s) :
    RouteCppGAGAPkg P p k 𝔫 AlgSections :=
  routeCppGAGAPkg_of_componentInput hF
    { anComp := anComp
      anComp_holo := anComp_holo
      anComp_gamma := anComp_gamma
      anComp_injective := anComp_injective
      𝔪 := 𝔪
      hmn := hmn
      compGAGA := fun c ↦ componentGAGAData_of_s3Model (models c)
      liftComp := liftComp
      anComp_liftComp := anComp_liftComp
      algQExp := algQExp
      hqExp := hqExp
      algDiamond := algDiamond
      hdiamond := hdiamond
      algNormConst := algNormConst
      hnormConst := hnormConst
      algConstMap := algConstMap
      hconstMap := hconstMap }

end ComponentGAGA

section LocalInverseSheets

/-- Local holomorphic sheet-inverse builder via `ContDiffAt.to_localInverse`:
given a map `F : (Fin g → ℂ) → (Fin g → ℂ)` analytic with invertible complex derivative at `e`
preimages `τ_j` of `x₀` inside an open set `U_open`, produces a common open neighborhood `W ∈ 𝓝 x₀`
and `e` local holomorphic inverses `τ'_j : W → U_open` with `F (τ'_j x) = x` and `τ'_j x₀ = τ_j`. -/
theorem exists_local_holomorphic_inverse_sheets {g e : ℕ}
    {U_open : Set (Fin g → ℂ)} (hU_open : IsOpen U_open)
    (F : (Fin g → ℂ) → (Fin g → ℂ)) (x₀ : Fin g → ℂ)
    (τ : Fin e → (Fin g → ℂ)) (hτ_mem : ∀ j, τ j ∈ U_open) (hτ_eq : ∀ j, F (τ j) = x₀)
    (hF_an : ∀ j, AnalyticAt ℂ F (τ j))
    (hF_diff : ∀ j, ∃ D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ),
      HasFDerivAt F (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) (τ j)) :
    ∃ W ∈ 𝓝 x₀, ∃ τ' : (Fin g → ℂ) → Fin e → (Fin g → ℂ),
      (∀ j, τ' x₀ j = τ j) ∧
      (∀ j, DifferentiableOn ℂ (fun x ↦ τ' x j) W) ∧
      (∀ j, ∀ x ∈ W, τ' x j ∈ U_open ∧ F (τ' x j) = x) := by
  choose D hD using hF_diff
  have hcd (j : Fin e) : ContDiffAt ℂ (1 : ℕ∞) F (τ j) := (hF_an j).contDiffAt
  let invF (j : Fin e) : (Fin g → ℂ) → (Fin g → ℂ) := (hcd j).localInverse (hD j) one_ne_zero
  have hinv_at (j : Fin e) : invF j x₀ = τ j := by
    rw [← hτ_eq j]; exact (hcd j).localInverse_apply_image (hD j) one_ne_zero
  have hinv_cd (j : Fin e) : ContDiffAt ℂ (1 : ℕ∞) (invF j) x₀ := by
    rw [← hτ_eq j]; exact (hcd j).to_localInverse (hD j) one_ne_zero
  have hinv_ev (j : Fin e) :
      ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℂ (invF j) x ∧ invF j x ∈ U_open ∧ F (invF j x) = x := by
    have hdiff_ev : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℂ (invF j) x :=
      ((hinv_cd j).eventually (by simp)).mono fun x hx ↦ hx.differentiableAt one_ne_zero
    have hmem_ev : ∀ᶠ x in 𝓝 x₀, invF j x ∈ U_open :=
      (hinv_cd j).continuousAt.eventually (by rw [hinv_at j]; exact hU_open.mem_nhds (hτ_mem j))
    have hrinv_ev : ∀ᶠ x in 𝓝 x₀, F (invF j x) = x := by
      rw [← hτ_eq j]
      exact ((hcd j).hasStrictFDerivAt (hD j) one_ne_zero).eventually_right_inverse
    exact hdiff_ev.and (hmem_ev.and hrinv_ev)
  have hall : ∀ᶠ x in 𝓝 x₀, ∀ j : Fin e,
      DifferentiableAt ℂ (invF j) x ∧ invF j x ∈ U_open ∧ F (invF j x) = x :=
    Filter.eventually_all.mpr hinv_ev
  obtain ⟨W, hW_nhds, hW⟩ := Filter.eventually_iff_exists_mem.mp hall
  exact ⟨W, hW_nhds, fun x j ↦ invF j x, hinv_at,
    fun j x hx ↦ (hW x hx j).1.differentiableWithinAt,
    fun j x hx ↦ (hW x hx j).2⟩

end LocalInverseSheets

end Lib.HilbertModularForms.Silliman.Rationality
