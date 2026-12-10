module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitSegreQuotient
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitCoreGroup
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalInvariance
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalSubgroup
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-!
# Orbit Group `OrbitG0`, Coordinate `Proj` Inclusion, and Principal Invariance

Shared components for the base orbit closure `Z_{c₀}` and the torsion orbit closure
`U'_{c₀}` for `M : S7CommonGlobalModels P p m_aux hpm` and any nonzero ideal `𝔫` (even or odd):
1. `projSigmaCoordIncl`: closed immersion `Proj R[X_{τ a}] ↪ Proj R[X_{Σ b, τ b}]` over `Spec R`.
2. `OrbitG0 M 𝔫 c₀ := diamondOrbitSubgroup P 𝔫 c₀ ⧸ orbitCore M 𝔫 c₀`, finite quotient group
   surjecting onto `diamondStab 𝔫` via `orbitG0Proj M 𝔫 c₀`.
3. `etaU_and_torsion_eq_of_mk_eq`: exact invariance of `(M.X c_q).ηU`, every `absNorm 𝔫`-torsion
   point in `(M.X c_q).A_U`, and `(M.C0_aug c_q).point` under `orbitCore M 𝔫 c₀`.
4. `analyticAt_gl2Plus_mobius`: complex analyticity of the `GL₂⁺(F)` Möbius action on
   `halfSpaceSet F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MvPolynomial NumberField
  NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.Variety
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Coordinate-Inclusion Closed Immersion on `Proj R[X_t]` -/

section ProjSigmaIncl

variable (R : Type) [CommRing R] {α : Type} [DecidableEq α] (τ : α → Type)

/-- Surjective homogeneous `R`-algebra map `R[X_{Σ b, τ b}] ↠ R[X_{τ a}]` killing coordinates
outside fiber `a`. -/
def projSigmaCoordAlgHom (a : α) : MvPolynomial (Σ b, τ b) R →ₐ[R] MvPolynomial (τ a) R :=
  MvPolynomial.aeval fun s : Σ b, τ b ↦ if h : s.1 = a then MvPolynomial.X (h ▸ s.2) else 0

lemma projSigmaCoordAlgHom_surjective (a : α) :
    Function.Surjective (projSigmaCoordAlgHom R τ a) := fun q ↦
  ⟨MvPolynomial.rename (fun t : τ a ↦ (⟨a, t⟩ : Σ b, τ b)) q, by
    induction q using MvPolynomial.induction_on with
    | C r => simp [projSigmaCoordAlgHom]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p t hp =>
      rw [map_mul, map_mul, hp, MvPolynomial.rename_X]
      simp [projSigmaCoordAlgHom]⟩

/-- Graded ring hom `R[X_{Σ b, τ b}] →+*ᵍ R[X_{τ a}]` preserving degree. -/
def projSigmaCoordGradedHom (a : α) :
    homogeneousSubmodule (Σ b, τ b) R →+*ᵍ homogeneousSubmodule (τ a) R where
  toRingHom := (projSigmaCoordAlgHom R τ a).toRingHom
  map_mem {n p} hp := by
    classical
    rw [mem_homogeneousSubmodule] at hp ⊢
    induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => simpa using MvPolynomial.isHomogeneous_zero (τ a) R n
    | add _ _ _ _ hp hq => simpa [map_add] using hp.add hq
    | monomial d r hr =>
      change (projSigmaCoordAlgHom R τ a (MvPolynomial.monomial d r)).IsHomogeneous n
      rw [projSigmaCoordAlgHom, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      have hprod : (d.prod fun s k ↦
          (if h : s.1 = a then (MvPolynomial.X (h ▸ s.2) : MvPolynomial (τ a) R) else 0) ^ k).IsHomogeneous
          (∑ s ∈ d.support, d s) := by
        rw [Finsupp.prod]
        refine Finset.induction_on d.support (by simp [MvPolynomial.isHomogeneous_one]) ?_
        intro s S hs hS
        rw [Finset.prod_insert hs, Finset.sum_insert hs]
        have hf : (if h : s.1 = a then (MvPolynomial.X (h ▸ s.2) : MvPolynomial (τ a) R) else 0).IsHomogeneous 1 := by
          split_ifs
          · exact MvPolynomial.isHomogeneous_X R _
          · exact MvPolynomial.isHomogeneous_zero (τ a) R 1
        simpa [mul_one] using (hf.pow (d s)).mul hS
      have hdeg : ∑ s ∈ d.support, d s = n := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hr
      rw [hdeg] at hprod
      simpa using (MvPolynomial.isHomogeneous_C (τ a) r).mul hprod

/-- Closed immersion `Proj R[X_{τ a}] ↪ Proj R[X_{Σ b, τ b}]` over `Spec R`. -/
def projSigmaCoordIncl (a : α) :
    Proj (homogeneousSubmodule (τ a) R) ⟶ Proj (homogeneousSubmodule (Σ b, τ b) R) :=
  Proj.map (projSigmaCoordGradedHom R τ a)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (projSigmaCoordAlgHom_surjective R τ a))

instance isClosedImmersion_projSigmaCoordIncl (a : α) :
    IsClosedImmersion (projSigmaCoordIncl R τ a) :=
  Proj.isClosedImmersion_map _ _ (projSigmaCoordAlgHom_surjective R τ a)

theorem projSigmaCoordIncl_toSpecCoeff (a : α) :
    projSigmaCoordIncl R τ a ≫ Proj.toSpecCoeff (homogeneousSubmodule (Σ b, τ b) R) =
      Proj.toSpecCoeff (homogeneousSubmodule (τ a) R) :=
  Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext <| by
    change MvPolynomial.aeval _ (MvPolynomial.C r) = MvPolynomial.C r
    simp

end ProjSigmaIncl

/-! ### 2. Concrete Finite Orbit Group `OrbitG0` and Principal Invariance -/

section OrbitGroupAndInvariance

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Coset space `NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫` indexing a `Cl⁺(F)²`-orbit. -/
abbrev OrbitQ (𝔫 : (Ideal (𝓞 F))⁰) : Type := NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫

/-- Principal congruence unit subgroup `H_c ≤ Gamma P 𝔫 c` attached to `M` at class `c`. -/
def orbitPrincipalSubgroup (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : Subgroup (GL (Fin 2) F) :=
  rmPrincipalUnitCong P (M.he c) odd_one (M.hr c) (M.i c) 𝔫

lemma orbitPrincipalSubgroup_le_Gamma (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : orbitPrincipalSubgroup M 𝔫 c ≤ Gamma P 𝔫 c :=
  rmPrincipalUnitCong_le_Gamma P (M.he c) odd_one (M.hr c) (M.i c) 𝔫

/-- Normal finite-index core `Γ_core ◁ diamondOrbitSubgroup P 𝔫 c₀` for `M`. -/
def orbitCore (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Subgroup (diamondOrbitSubgroup P 𝔫 c₀) :=
  orbitCoreSubgroup P 𝔫 c₀ (orbitPrincipalSubgroup M 𝔫)

instance orbitCore_normal (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : (orbitCore M 𝔫 c₀).Normal :=
  inferInstanceAs (orbitCoreSubgroup P 𝔫 c₀ _).Normal

instance orbitCore_finiteIndex (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : (orbitCore M 𝔫 c₀).FiniteIndex :=
  finiteIndex_orbitCoreSubgroup P 𝔫 c₀ (orbitPrincipalSubgroup_le_Gamma M 𝔫)
    fun c ↦ finiteIndex_rmPrincipalUnitCong_in_Gamma P (M.he c) odd_one (M.hr c) (M.i c) 𝔫

/-- Finite orbit quotient group `G₀(c₀) := diamondOrbitSubgroup P 𝔫 c₀ ⧸ orbitCore M 𝔫 c₀`. -/
abbrev OrbitG0 (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Type :=
  diamondOrbitSubgroup P 𝔫 c₀ ⧸ orbitCore M 𝔫 c₀

instance finite_orbitG0 (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Finite (OrbitG0 M 𝔫 c₀) :=
  Subgroup.finite_quotient_of_finiteIndex

instance finite_orbitQ (𝔫 : (Ideal (𝓞 F))⁰) : Finite (OrbitQ 𝔫) := by
  have : Finite (NarrowRayClassGroup 𝔫) := finite_rayClassGroup (narrowRayModulus 𝔫)
  exact Quotient.finite _

/-- Chosen coset representative in `diamondOrbitSubgroup P 𝔫 c₀` for `g : OrbitG0 M 𝔫 c₀`. -/
def orbitG0Rep (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (g : OrbitG0 M 𝔫 c₀) : diamondOrbitSubgroup P 𝔫 c₀ :=
  (QuotientGroup.mk_surjective g).choose

@[simp]
theorem mk_orbitG0Rep (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (g : OrbitG0 M 𝔫 c₀) :
    (QuotientGroup.mk (orbitG0Rep M 𝔫 c₀ g) : OrbitG0 M 𝔫 c₀) = g :=
  (QuotientGroup.mk_surjective g).choose_spec

/-- Surjection `OrbitG0 M 𝔫 c₀ ↠ diamondStab 𝔫`. -/
def orbitG0Proj (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : OrbitG0 M 𝔫 c₀ →* diamondStab 𝔫 :=
  orbitQuotProj P 𝔫 c₀ (orbitPrincipalSubgroup_le_Gamma M 𝔫)

theorem orbitG0Proj_surjective (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Function.Surjective (orbitG0Proj M 𝔫 c₀) :=
  orbitQuotProj_surjective P 𝔫 c₀ (orbitPrincipalSubgroup_le_Gamma M 𝔫)

/-- Chosen `GL₂⁺(F)` matrix `ρ_q * orbitG0Rep g` attached to `(g, q) : OrbitG0 × OrbitQ`. -/
def orbitElem (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (g : OrbitG0 M 𝔫 c₀) (q : OrbitQ 𝔫) : GL (Fin 2) F :=
  orbitRep P 𝔫 c₀ q * (orbitG0Rep M 𝔫 c₀ g : GL (Fin 2) F)

theorem orbitElem_mem_GL2Plus (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (g : OrbitG0 M 𝔫 c₀) (q : OrbitQ 𝔫) :
    orbitElem M 𝔫 c₀ g q ∈ GL2Plus F :=
  (GL2Plus F).mul_mem (orbitRep_mem_GL2Plus P 𝔫 c₀ q) (orbitG0Rep M 𝔫 c₀ g).2.1

theorem gl2_mul_smul (γ₁ γ₂ : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    (γ₁ * γ₂) • τ = γ₁ • γ₂ • τ := by
  ext w; simp [smul_apply, map_mul, mul_smul]

/-- Totally positive scalar matrices act trivially on `ℍ^F`. -/
theorem posCongrScalar_smul_eq (𝔫 : (Ideal (𝓞 F))⁰) {s : GL (Fin 2) F}
    (hs : s ∈ posCongrScalarSubgroup 𝔫) (τ : HilbertHalfSpace F) :
    s • τ = τ := by
  rcases hs with ⟨a, rfl⟩
  ext w
  have ha_ne_r : realEmb w ((a : Fˣ) : F) ≠ 0 := (map_ne_zero (realEmb w)).mpr (a : Fˣ).ne_zero
  have hdet : 0 < ((toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ))).det : ℝ) := by
    have hdet_eq : ((toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ))).det : ℝ) =
        realEmb w ((a : Fˣ) : F) ^ 2 := by
      simp [toGLReal, Matrix.GeneralLinearGroup.scalar, sq]
    rw [hdet_eq]; exact sq_pos_of_ne_zero ha_ne_r
  change ((toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ)) • τ w : UpperHalfPlane) : ℂ) = (τ w : ℂ)
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet (τ w)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, Matrix.GeneralLinearGroup.scalar, ha_ne_r]

/-- Exact invariance of `ηU`, all `absNorm 𝔫`-torsion points in `A_U`, and `C0_aug.point` when
two elements of `diamondOrbitSubgroup P 𝔫 c₀` have the same class in `OrbitG0 M 𝔫 c₀`. -/
theorem etaU_and_torsion_eq_of_mk_eq (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {γ₁ γ₂ : diamondOrbitSubgroup P 𝔫 c₀}
    (hmk : (QuotientGroup.mk γ₁ : OrbitG0 M 𝔫 c₀) = QuotientGroup.mk γ₂)
    (q : OrbitQ 𝔫) (τ : HilbertHalfSpace F) :
    let c_q := orbitClass 𝔫 c₀ q
    let τ₁ := (orbitRep P 𝔫 c₀ q * (γ₁ : GL (Fin 2) F)) • τ
    let τ₂ := (orbitRep P 𝔫 c₀ q * (γ₂ : GL (Fin 2) F)) • τ
    (M.X c_q).ηU τ₁ = (M.X c_q).ηU τ₂ ∧
    (∀ u : Fin 2 → F, (Ideal.absNorm 𝔫.1 : F) • u ∈
        polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F) →
      (((M.X c_q).u τ₁).expMap (rmPeriodMap τ₁ u)).left ≫ ((M.X c_q).toFamily ((M.X c_q).ηU τ₁)).left =
      (((M.X c_q).u τ₂).expMap (rmPeriodMap τ₂ u)).left ≫ ((M.X c_q).toFamily ((M.X c_q).ηU τ₂)).left) ∧
    (M.C0_aug c_q).point τ₁ = (M.C0_aug c_q).point τ₂ := by
  intro c_q τ₁ τ₂
  have hmem : γ₁ * γ₂⁻¹ ∈ orbitCore M 𝔫 c₀ := by
    have h1 : γ₁⁻¹ * γ₂ ∈ orbitCore M 𝔫 c₀ := QuotientGroup.eq.mp hmk
    have h2 : γ₂⁻¹ * γ₁ ∈ orbitCore M 𝔫 c₀ := by
      simpa [mul_inv_rev] using (orbitCore M 𝔫 c₀).inv_mem h1
    have h3 := (orbitCore_normal M 𝔫 c₀).conj_mem _ h2 γ₂
    simpa [mul_assoc] using h3
  obtain ⟨s, hs, γ_q, hγ_q, hconj⟩ :=
    orbitCoreSubgroup_conj_decomp P 𝔫 c₀ (orbitPrincipalSubgroup M 𝔫) hmem q
  have hτ₁_eq : τ₁ = γ_q • τ₂ := by
    have hmat : orbitRep P 𝔫 c₀ q * (γ₁ : GL (Fin 2) F) =
        s * γ_q * (orbitRep P 𝔫 c₀ q * (γ₂ : GL (Fin 2) F)) := by
      rw [← hconj]
      change orbitRep P 𝔫 c₀ q * (γ₁ : GL (Fin 2) F) =
        orbitRep P 𝔫 c₀ q * ((γ₁ : GL (Fin 2) F) * (γ₂ : GL (Fin 2) F)⁻¹) *
          (orbitRep P 𝔫 c₀ q)⁻¹ * (orbitRep P 𝔫 c₀ q * (γ₂ : GL (Fin 2) F))
      simp [mul_assoc]
    dsimp only [τ₁, τ₂]
    rw [hmat, gl2_mul_smul, gl2_mul_smul, posCongrScalar_smul_eq 𝔫 hs]
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  have hinv := rm_moebius_invariance_of_mem_rmPrincipalUnitCong P (M.he c_q) odd_one (M.hr c_q)
    (M.hr3 c_q) (M.hpad c_q) (M.i c_q) 𝔫 (M.isUnit_card_base c_q) (M.X c_q) hγ_q τ₂
  rw [← hτ₁_eq] at hinv
  refine ⟨hinv.1, hinv.2, Over.OverMorphism.ext ?_⟩
  rw [← rmAugNullMapToC0_comp_ηU (M.X c_q) (M.C0_aug c_q) τ₁,
    ← rmAugNullMapToC0_comp_ηU (M.X c_q) (M.C0_aug c_q) τ₂, hinv.1]

/-- Möbius action on `halfSpaceSet F` is complex-analytic. -/
theorem analyticAt_gl2Plus_mobius {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    AnalyticAt ℂ
      (fun z : InfinitePlace F → ℂ ↦
        fun w : InfinitePlace F ↦ ((γ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)) τ₀ := by
  refine AnalyticAt.pi fun w ↦ ?_
  let g := toGLReal w γ
  have hdet : 0 < (g.det : ℝ) := toGLReal_det_pos hγ w
  have hden₀ : (g.1 1 0 : ℂ) * τ₀ w + (g.1 1 1 : ℂ) ≠ 0 := by
    have hτw : ((UpperHalfPlane.ofComplex (τ₀ w) : UpperHalfPlane) : ℂ) = τ₀ w :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hτ₀ w))
    simpa [UpperHalfPlane.denom, hτw] using
      UpperHalfPlane.denom_ne_zero g (UpperHalfPlane.ofComplex (τ₀ w))
  have han : AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦
      ((g.1 0 0 : ℂ) * z w + (g.1 0 1 : ℂ)) / ((g.1 1 0 : ℂ) * z w + (g.1 1 1 : ℂ))) τ₀ :=
    (analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) w).analyticAt τ₀) |>.add analyticAt_const).div
      (analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) w).analyticAt τ₀) |>.add analyticAt_const)
      hden₀
  refine han.congr ?_
  filter_upwards [isOpen_halfSpaceSet.mem_nhds hτ₀] with z hz
  have hzw : ((UpperHalfPlane.ofComplex (z w) : UpperHalfPlane) : ℂ) = z w :=
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz w))
  rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, hzw]

end OrbitGroupAndInvariance

end Lib.HilbertModularForms.Silliman.ConstTerm
