module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLin
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AdelicCoords
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.AuxSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.PrimeToPDiamond
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionTransfer.MoebiusLattice
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitLattice
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diamond Representatives in `OrbitG0` for `OrbitHodgeLinInput`

For `U : TrueSetup P p 𝔫`, `c₀ : NarrowClassGroup F`, and `h : OrbitG0 U.G 𝔫 c₀`:
1. `orbDiaIdeal U 𝔫 c₀ h`: nonzero integral ideal `diaRep p 𝔫 d` (whose `absNorm` is a unit on
   any scheme over `Spec (.of U.G.OGlob)`).
2. `orbDiaSub U 𝔫 c₀ h : diamondOrbitSubgroup P 𝔫 c₀` & `orbDiaMat`: scalar-rescaled lift of
   `orbitG0Rep U.G 𝔫 c₀ h⁻¹` whose `diamondOrbitIdeal` is `orbDiaIdeal U 𝔫 c₀ h`.
3. `orbDiaMat_lat`, `orbDiaMat_smul_eq`, `orbDia_one_decomp`, `orbDia_mul_decomp`: exact
   inputs needed to instantiate `OrbitHodgeLinInput`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti.GlobalNumberFields TauCeti.HilbertModular TauCeti.NumberFieldArithmetic
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst

section OrbitDiamondRep

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime]

def orbDiaRayClass {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 U.G 𝔫 c₀) : NarrowRayClassGroup 𝔫 :=
  (diamondOrbitProj P 𝔫 c₀ (orbitG0Rep U.G 𝔫 c₀ h⁻¹)).1

def diaIdealsPrimeTo (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (d : NarrowRayClassGroup 𝔫) :
    idealsPrimeTo (narrowRayModulus 𝔫) :=
  integralIdealsAwayHom F (narrowRayModulus 𝔫).support
    (integralIdealsPrimeToInclusion (narrowRayModulus_dvd_levelMulNat (prime_ne_zero p) 𝔫)
      (diaRepData p 𝔫 d))

def orbDiaIdealsPrimeTo {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 U.G 𝔫 c₀) : idealsPrimeTo (narrowRayModulus 𝔫) :=
  diaIdealsPrimeTo p 𝔫 (orbDiaRayClass U c₀ h)

theorem orbDiaIdealsPrimeTo_coe {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 U.G 𝔫 c₀) :
    (((orbDiaIdealsPrimeTo U c₀ h : idealsPrimeTo (narrowRayModulus 𝔫)) :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
      (diaRep p 𝔫 (orbDiaRayClass U c₀ h) : FractionalIdeal (𝓞 F)⁰ F) := by
  dsimp only [orbDiaIdealsPrimeTo, diaIdealsPrimeTo]
  rw [coe_integralIdealsAwayHom, coe_integralIdealsPrimeToInclusion]; rfl

private lemma rayClassMk_orbDiaIdealsPrimeTo {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 U.G 𝔫 c₀) :
    rayClassMk (narrowRayModulus 𝔫) (orbDiaIdealsPrimeTo U c₀ h) = orbDiaRayClass U c₀ h := by
  dsimp only [orbDiaIdealsPrimeTo, diaIdealsPrimeTo]
  rw [← idealClass_apply]
  exact idealClass_diaRep p 𝔫 (orbDiaRayClass U c₀ h)

lemma exists_orbDiaSub_aux {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 U.G 𝔫 c₀) :
    ∃ γ_sub : diamondOrbitSubgroup P 𝔫 c₀,
      (∀ τ : HilbertHalfSpace F, (γ_sub : GL (Fin 2) F) • τ =
        (orbitG0Rep U.G 𝔫 c₀ h⁻¹ : GL (Fin 2) F) • τ) ∧
      QuotientGroup.mk (s := orbitCore U.G 𝔫 c₀) γ_sub = h⁻¹ ∧
      diamondOrbitIdeal P 𝔫 c₀ γ_sub = orbDiaIdealsPrimeTo U c₀ h := by
  let k₀ := orbitG0Rep U.G 𝔫 c₀ h⁻¹
  let 𝔞 := diamondOrbitIdeal P 𝔫 c₀ k₀
  let 𝔟' := orbDiaIdealsPrimeTo U c₀ h
  have hray : 𝔟' * 𝔞⁻¹ ∈ ray (narrowRayModulus 𝔫) := by
    rw [← rayClassMk_eq_one_iff, map_mul, map_inv, rayClassMk_orbDiaIdealsPrimeTo]
    exact mul_inv_cancel (diamondOrbitProj P 𝔫 c₀ k₀).1
  obtain ⟨x, hx, hxI⟩ := mem_ray_iff.mp hray
  let a : congruenceSubgroup (narrowRayModulus 𝔫) :=
    ⟨x⁻¹, inv_mem (mem_congruenceSubgroup.mpr hx)⟩
  let s_gl : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ)
  have hs_mem : s_gl ∈ posCongrScalarSubgroup 𝔫 := ⟨a, rfl⟩
  let s : diamondOrbitSubgroup P 𝔫 c₀ :=
    ⟨s_gl, posCongrScalarSubgroup_le_diamondOrbitSubgroup P 𝔫 c₀ hs_mem⟩
  have hs_core : s ∈ orbitCore U.G 𝔫 c₀ :=
    posCongrScalarSubgroup_le_orbitCoreSubgroup P 𝔫 c₀ (orbitPrincipalSubgroup U.G 𝔫) hs_mem
  have ha_id : rayHom (narrowRayModulus 𝔫) a⁻¹ = 𝔟' * 𝔞⁻¹ := by
    apply Subtype.ext; apply Units.ext; simpa [a] using hxI
  refine ⟨s * k₀, fun τ ↦ ?_, ?_, ?_⟩
  · change (s_gl * (k₀ : GL (Fin 2) F)) • τ = (k₀ : GL (Fin 2) F) • τ
    rw [mul_smul, posCongrScalar_smul_eq 𝔫 hs_mem]
  · rw [← mk_orbitG0Rep U.G 𝔫 c₀ h⁻¹, QuotientGroup.eq]
    have : (s * k₀)⁻¹ * k₀ = k₀⁻¹ * s⁻¹ * k₀ := by group
    rw [this]
    have hnorm := (orbitCore_normal U.G 𝔫 c₀).conj_mem _ (inv_mem hs_core) k₀⁻¹
    simpa [inv_inv] using hnorm
  · rw [map_mul, diamondOrbitIdeal_posCongrScalar P 𝔫 c₀ a, ha_id, inv_mul_cancel_right]

/-- Integral ideal `diaRep p 𝔫 (orbDiaRayClass U 𝔫 c₀ h)` attached to `h : OrbitG0 U.G 𝔫 c₀`. -/
def orbDiaIdeal {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 U.G 𝔫 c₀) : Ideal (𝓞 F) :=
  diaRep p 𝔫 (orbDiaRayClass U c₀ h)

theorem orbDiaIdeal_ne_bot {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 U.G 𝔫 c₀) : orbDiaIdeal U c₀ h ≠ ⊥ := diaRep_ne_bot p 𝔫 _

theorem isUnit_absNorm_orbDiaIdeal_over_OGlob {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) {W : Scheme.{0}} (sW : W ⟶ Spec (.of U.G.OGlob))
    (h : OrbitG0 U.G 𝔫 c₀) : IsUnit ((Ideal.absNorm (orbDiaIdeal U c₀ h) : ℕ) : Γ(W, ⊤)) :=
  isUnit_absNorm_diaRep_over_OGlob U sW _

/-- Diamond-orbit subgroup lift of `h⁻¹` whose diamond ideal is `orbDiaIdeal U c₀ h`. -/
def orbDiaSub {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 U.G 𝔫 c₀) : diamondOrbitSubgroup P 𝔫 c₀ :=
  (exists_orbDiaSub_aux U c₀ h).choose

/-- Underlying `GL₂⁺(F)` matrix of `orbDiaSub U c₀ h`. -/
def orbDiaMat {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 U.G 𝔫 c₀) : GL (Fin 2) F := (orbDiaSub U c₀ h : GL (Fin 2) F)

theorem orbDiaMat_mem_GL2Plus {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 U.G 𝔫 c₀) : orbDiaMat U c₀ h ∈ GL2Plus F :=
  (orbDiaSub U c₀ h).2.1

theorem orbDiaMat_smul_eq {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 U.G 𝔫 c₀) (τ : HilbertHalfSpace F) :
    orbDiaMat U c₀ h • τ = (orbitG0Rep U.G 𝔫 c₀ h⁻¹ : GL (Fin 2) F) • τ :=
  (exists_orbDiaSub_aux U c₀ h).choose_spec.1 τ

theorem orbDiaSub_mk {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 U.G 𝔫 c₀) :
    QuotientGroup.mk (s := orbitCore U.G 𝔫 c₀) (orbDiaSub U c₀ h) = h⁻¹ :=
  (exists_orbDiaSub_aux U c₀ h).choose_spec.2.1

theorem diamondOrbitIdeal_orbDiaSub {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 U.G 𝔫 c₀) :
    diamondOrbitIdeal P 𝔫 c₀ (orbDiaSub U c₀ h) = orbDiaIdealsPrimeTo U c₀ h :=
  (exists_orbDiaSub_aux U c₀ h).choose_spec.2.2

theorem orbDiaMat_lat {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 U.G 𝔫 c₀) (v : Fin 2 → F) :
    v ∈ polarizationLattice ((P.t c₀) : FractionalIdeal (𝓞 F)⁰ F) ↔
      v ᵥ* ((orbDiaMat U c₀ h)⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
        orbDiaIdeal U c₀ h • polarizationLattice ((P.t c₀) : FractionalIdeal (𝓞 F)⁰ F) := by
  let γ₀ := orbDiaSub U c₀ h
  obtain ⟨u, hu, heq⟩ := Classical.choose_spec γ₀.2.2
  have h𝔟 : Classical.choose γ₀.2.2 = orbDiaIdealsPrimeTo U c₀ h :=
    diamondOrbitIdeal_orbDiaSub U c₀ h
  let s' : 𝔸ᶠ[𝓞 F, F]ˣ := primeToIdele 𝔫 (orbDiaIdealsPrimeTo U c₀ h)
  have heq' : componentRep P c₀ * scalarGL s' = diagEmb (orbDiaMat U c₀ h)⁻¹ * componentRep P c₀ * u := by
    simpa only [γ₀, orbDiaMat, s', h𝔟] using heq
  have hdecomp : diagEmb (orbDiaMat U c₀ h) * componentRep P c₀ =
      componentRep P c₀ * u * (scalarGL s')⁻¹ := by
    have h1 := congrArg (fun z ↦ diagEmb (orbDiaMat U c₀ h) * z * (scalarGL s')⁻¹) heq'
    have hL : diagEmb (orbDiaMat U c₀ h) * (componentRep P c₀ * scalarGL s') * (scalarGL s')⁻¹ =
        diagEmb (orbDiaMat U c₀ h) * componentRep P c₀ := by simp [mul_assoc]
    have hR : diagEmb (orbDiaMat U c₀ h) * (diagEmb (orbDiaMat U c₀ h)⁻¹ * componentRep P c₀ * u) *
        (scalarGL s')⁻¹ = componentRep P c₀ * u * (scalarGL s')⁻¹ := by
      simp only [← mul_assoc]; rw [← map_mul diagEmb, mul_inv_cancel, map_one, one_mul]
    exact hL.symm.trans (h1.trans hR)
  have hto := toAdel_moebius_eq P c₀ c₀ hdecomp one_ne_zero v
  have hv_eq : toAdel P c₀ (v ᵥ* ((orbDiaMat U c₀ h)⁻¹ : Matrix (Fin 2) (Fin 2) F)) =
      (s' : 𝔸ᶠ[𝓞 F, F]) • (toAdel P c₀ v ᵥ*
        ((u⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
    rw [← Matrix.coe_units_inv]
    have hto' : toAdel P c₀ (v ᵥ* ↑(orbDiaMat U c₀ h)⁻¹) =
        ((unitEmbedding (𝓞 F) F (Units.mk0 (1 : F) one_ne_zero) *
          P.ϖ c₀ * (P.ϖ c₀)⁻¹ * s' : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) •
          (toAdel P c₀ v ᵥ* ((u⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
      simpa only [Nat.cast_one, one_smul] using hto
    rw [hto']; congr 1
    exact congrArg Units.val (by simp [Units.mk0_one, map_one, one_mul, mul_inv_cancel])
  obtain ⟨hu_int, -, -, -⟩ := mem_level1_iff.mp hu
  obtain ⟨hu_inv_int, -, -, -⟩ := mem_level1_iff.mp ((K1 𝔫).inv_mem hu)
  let 𝔞_u : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    FractionalIdeal.mk0 F ⟨orbDiaIdeal U c₀ h, mem_nonZeroDivisors_of_ne_zero (orbDiaIdeal_ne_bot U c₀ h)⟩
  have ht_id : toFractionalIdeal s' = 𝔞_u := by
    apply Units.ext; rw [toFractionalIdeal_primeToIdele, orbDiaIdealsPrimeTo_coe]; rfl
  have h_inv_smul : (toAdel P c₀ v ᵥ*
        ((u⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) =
      ((s'⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) •
        toAdel P c₀ (v ᵥ* ((orbDiaMat U c₀ h)⁻¹ : Matrix (Fin 2) (Fin 2) F)) := by
    rw [hv_eq, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have hvec : (∀ j, (toAdel P c₀ v ᵥ*
        ((u⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) j ∈
          integralAdeles (𝓞 F) F) ↔
      (∀ i, toAdel P c₀ v i ∈ integralAdeles (𝓞 F) F) := by
    constructor
    · intro hx i
      have hinv : (toAdel P c₀ v ᵥ*
          ((u⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) ᵥ*
          (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = toAdel P c₀ v := by
        rw [Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.vecMul_one]
      have hx' : ∀ j, toAdel P c₀ v 0 * ((u⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
            Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 j +
          toAdel P c₀ v 1 * ((u⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
            Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 j ∈ integralAdeles (𝓞 F) F :=
        fun j ↦ by simpa only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hx j
      rw [← hinv]; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      exact add_mem (mul_mem (hx' 0) (hu_int 0 i)) (mul_mem (hx' 1) (hu_int 1 i))
    · intro hx j
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      exact add_mem (mul_mem (hx 0) (hu_inv_int 0 j)) (mul_mem (hx 1) (hu_inv_int 1 j))
  rw [mem_polarizationLattice_iff_toAdel, ← hvec, mem_ideal_smul_polarizationLattice_iff,
    ← Matrix.coe_units_inv, h_inv_smul, Fin.forall_fin_two]
  refine and_congr ?_ ?_
  · rw [Pi.smul_apply, smul_eq_mul, toAdel, Matrix.cons_val_zero,
      ← mem_finiteAdelicIdeal_iff s' ht_id, algebraMap_mem_finiteAdelicIdeal_iff]; simp [𝔞_u]
  · have htp : toFractionalIdeal (s' * P.ϖ c₀) = 𝔞_u * polarizationCoordinateIdeal (P.t c₀) := by
      rw [map_mul, ht_id, P.toFractionalIdeal_ϖ c₀]
    have hinv_tp : (((s'⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          (((P.ϖ c₀)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) =
        (((s' * P.ϖ c₀)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) := by
      rw [← Units.val_mul, mul_comm s'⁻¹ (P.ϖ c₀)⁻¹, ← mul_inv_rev]
    rw [Pi.smul_apply, smul_eq_mul, toAdel, Matrix.cons_val_one, Matrix.cons_val_zero,
      ← mul_assoc, hinv_tp, ← mem_finiteAdelicIdeal_iff (s' * P.ϖ c₀) htp,
      algebraMap_mem_finiteAdelicIdeal_iff]
    simp [𝔞_u, coe_polarizationCoordinateIdeal]

omit [NumberField.IsTotallyReal F] in
private lemma diamondOrbitIdeal_mem_gamma {𝔫 : (Ideal (𝓞 F))⁰}
    (c₀ : NarrowClassGroup F) (γ : diamondOrbitSubgroup P 𝔫 c₀)
    (hγ : (γ : GL (Fin 2) F) ∈ Gamma P 𝔫 c₀) :
    diamondOrbitIdeal P 𝔫 c₀ γ = 1 := by
  obtain ⟨_, k, hk, hgk⟩ := hγ
  have h1K : scalarGL (primeToIdele 𝔫 1) ∈ K1 𝔫 :=
    scalarGL_mem_K1_of_idele_one 𝔫 (by rw [toFractionalIdeal_primeToIdele]; rfl)
      (fun v hv ↦ primeToIdele_apply_eq_one 𝔫 1 hv)
  refine diamondOrbitIdeal_eq γ (mul_mem hk h1K) ?_
  have hinv : diagEmb (γ : GL (Fin 2) F)⁻¹ = componentRep P c₀ * k⁻¹ * (componentRep P c₀)⁻¹ := by
    have hgk' : diagEmb (γ : GL (Fin 2) F) = componentRep P c₀ * k * (componentRep P c₀)⁻¹ := by
      simpa [MulAut.conj_apply] using hgk.symm
    rw [map_inv, hgk']; simp [mul_assoc]
  change componentRep P c₀ * scalarGL (primeToIdele 𝔫 1) =
    diagEmb (γ : GL (Fin 2) F)⁻¹ * componentRep P c₀ * (k * scalarGL (primeToIdele 𝔫 1))
  rw [hinv]; simp [mul_assoc]

private lemma exists_totPos_ratio_of_congrSubgroup {𝔫 : (Ideal (𝓞 F))⁰}
    (a : congruenceSubgroup (narrowRayModulus 𝔫)) :
    ∃ α β : 𝓞 F, NumberField.IsTotallyPositive (α : F) ∧
      NumberField.IsTotallyPositive (β : F) ∧
      ((β : F) / (α : F)) = ((a : Fˣ) : F) ∧
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) *
          ((toPrincipalIdeal (𝓞 F) F (a : Fˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
            FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨q, hq0, hq_mem⟩ :=
    natMul_mem_fractional (one_ne_zero (α := FractionalIdeal (𝓞 F)⁰ F)) ((a : Fˣ) : F)
  obtain ⟨β, hβ⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hq_mem
  have ha_pos : NumberField.IsTotallyPositive ((a : Fˣ) : F) := by
    rw [NumberField.isTotallyPositive_iff]; intro w _
    exact (isCongrOne_iff.mp (mem_congruenceSubgroup.mp a.2)).2 ⟨w, IsTotallyReal.isReal w⟩
      (by simp [narrowRayModulus, mem_narrowModulus_infinitePart])
  have hα_pos : NumberField.IsTotallyPositive ((q : 𝓞 F) : F) := by
    rw [NumberField.isTotallyPositive_iff]; intro w _; simp only [map_natCast]; positivity
  have hβ_pos : NumberField.IsTotallyPositive (β : F) := by
    rw [NumberField.isTotallyPositive_iff]; intro w hw
    change 0 < realEmb w (algebraMap (𝓞 F) F β)
    rw [hβ, map_mul, map_natCast]
    exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)) (NumberField.isTotallyPositive_iff.mp ha_pos w hw)
  have hdiv : (β : F) / ((q : 𝓞 F) : F) = ((a : Fˣ) : F) := by
    have hβ' : (β : F) = (q : F) * ((a : Fˣ) : F) := hβ
    rw [show ((q : 𝓞 F) : F) = (q : F) from rfl, hβ', mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq0)]
  refine ⟨(q : 𝓞 F), β, hα_pos, hβ_pos, hdiv, ?_⟩
  rw [coe_toPrincipalIdeal, ← map_mul (FractionalIdeal.spanSingleton (𝓞 F)⁰)]
  exact congrArg (FractionalIdeal.spanSingleton (𝓞 F)⁰) hβ

theorem totPos_ne_zero {x : F} (hx : NumberField.IsTotallyPositive x) : x ≠ 0 := by
  intro h0
  have := NumberField.isTotallyPositive_iff.mp hx (Classical.arbitrary (InfinitePlace F))
    (IsTotallyReal.isReal _)
  simp [h0] at this

private lemma coeIdeal_mul_toPrincipalIdeal_of_diamond {𝔫 : (Ideal (𝓞 F))⁰}
    (U : TrueSetup P p 𝔫) (c₀ : NarrowClassGroup F)
    {g₁ g₂ : diamondOrbitSubgroup P 𝔫 c₀}
    {a : congruenceSubgroup (narrowRayModulus 𝔫)}
    {γ_c : GL (Fin 2) F}
    (hγc : γ_c ∈ orbitPrincipalSubgroup U.G 𝔫 c₀)
    (hrel : (g₁ : GL (Fin 2) F) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ) * γ_c * (g₂ : GL (Fin 2) F)) :
    (((diamondOrbitIdeal P 𝔫 c₀ g₁ : idealsPrimeTo (narrowRayModulus 𝔫)) :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) *
      ((toPrincipalIdeal (𝓞 F) F (a : Fˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
        FractionalIdeal (𝓞 F)⁰ F) =
      (((diamondOrbitIdeal P 𝔫 c₀ g₂ : idealsPrimeTo (narrowRayModulus 𝔫)) :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  let s_sub : diamondOrbitSubgroup P 𝔫 c₀ :=
    ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ),
      posCongrScalarSubgroup_le_diamondOrbitSubgroup P 𝔫 c₀ ⟨a, rfl⟩⟩
  let γ_sub : diamondOrbitSubgroup P 𝔫 c₀ :=
    ⟨γ_c, Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ (orbitPrincipalSubgroup_le_Gamma U.G 𝔫 c₀ hγc)⟩
  have hsub : g₁ = s_sub * γ_sub * g₂ := Subtype.ext hrel
  have hid := congrArg (diamondOrbitIdeal P 𝔫 c₀) hsub
  rw [map_mul, map_mul, diamondOrbitIdeal_posCongrScalar P 𝔫 c₀ a,
    diamondOrbitIdeal_mem_gamma c₀ γ_sub (orbitPrincipalSubgroup_le_Gamma U.G 𝔫 c₀ hγc),
    mul_one] at hid
  have hcoe := congrArg (fun I : idealsPrimeTo (narrowRayModulus 𝔫) ↦
    ((I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) hid
  simp only [Subgroup.coe_mul, Units.val_mul, coe_rayHom] at hcoe
  rw [hcoe, mul_assoc, mul_comm (((diamondOrbitIdeal P 𝔫 c₀ g₂ : idealsPrimeTo (narrowRayModulus 𝔫)) :
      (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F),
    ← mul_assoc, ← Units.val_mul, ← map_mul, Subgroup.coe_inv, inv_mul_cancel,
    map_one, Units.val_one, one_mul]

theorem orbDia_one_decomp {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) :
    ∃ (α₁ β₁ : 𝓞 F) (hα : NumberField.IsTotallyPositive (α₁ : F))
      (hβ : NumberField.IsTotallyPositive (β₁ : F)),
      orbDiaIdeal U c₀ 1 * Ideal.span {β₁} = Ideal.span {α₁} ∧
      ∃ γ_c ∈ rmPrincipalUnitCong P (U.G.he c₀) odd_one (U.G.hr c₀) (U.G.i c₀) 𝔫,
        orbDiaMat U c₀ 1 =
          Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.mk0 ((β₁ : F) / (α₁ : F))
              (div_ne_zero (totPos_ne_zero hβ) (totPos_ne_zero hα))) * γ_c := by
  have hker : orbDiaSub U c₀ 1 ∈ orbitCore U.G 𝔫 c₀ := by
    rw [← QuotientGroup.eq_one_iff, orbDiaSub_mk, inv_one]
  obtain ⟨s, ⟨a, rfl⟩, γ_c, hγ_c, hEq⟩ :=
    orbitCoreSubgroup_conj_decomp P 𝔫 c₀ (orbitPrincipalSubgroup U.G 𝔫) hker 1
  rw [orbitClass_one] at hγ_c
  rw [orbitRep_one, one_mul, inv_one, mul_one] at hEq
  obtain ⟨α₁, β₁, hα₁, hβ₁, hdiv, hfr⟩ := exists_totPos_ratio_of_congrSubgroup a
  have hrel : (orbDiaSub U c₀ 1 : GL (Fin 2) F) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ) * γ_c *
        ((1 : diamondOrbitSubgroup P 𝔫 c₀) : GL (Fin 2) F) := by
    simpa [mul_one] using hEq
  have hcoe := coeIdeal_mul_toPrincipalIdeal_of_diamond U c₀ hγ_c hrel
  rw [diamondOrbitIdeal_orbDiaSub, orbDiaIdealsPrimeTo_coe, map_one, Subgroup.coe_one,
    Units.val_one] at hcoe
  have hspan_fr :
      ((orbDiaIdeal U c₀ 1 * Ideal.span {β₁} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) =
        ((Ideal.span {α₁} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp only [orbDiaIdeal]
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.coeIdeal_span_singleton, hfr, ← mul_assoc,
      mul_comm _ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (α₁ : F)), mul_assoc, hcoe, mul_one]
  refine ⟨α₁, β₁, hα₁, hβ₁, FractionalIdeal.coeIdeal_injective hspan_fr, γ_c, hγ_c, ?_⟩
  rw [show Units.mk0 ((β₁ : F) / (α₁ : F)) (div_ne_zero (totPos_ne_zero hβ₁) (totPos_ne_zero hα₁)) = (a : Fˣ) from Units.ext hdiv]
  exact hEq

theorem orbDia_mul_decomp {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫) (c₀ : NarrowClassGroup F)
    (h₁ h₂ : OrbitG0 U.G 𝔫 c₀) :
    ∃ (α β : 𝓞 F) (hα : NumberField.IsTotallyPositive (α : F)) (hβ : NumberField.IsTotallyPositive (β : F)),
      orbDiaIdeal U c₀ (h₁ * h₂) * Ideal.span {β} = orbDiaIdeal U c₀ h₁ * orbDiaIdeal U c₀ h₂ * Ideal.span {α} ∧
      ∃ γ_c ∈ rmPrincipalUnitCong P (U.G.he c₀) odd_one (U.G.hr c₀) (U.G.i c₀) 𝔫,
        orbDiaMat U c₀ (h₁ * h₂) = Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.mk0 ((β : F) / (α : F)) (div_ne_zero (totPos_ne_zero hβ) (totPos_ne_zero hα))) *
          γ_c * (orbDiaMat U c₀ h₂ * orbDiaMat U c₀ h₁) := by
  let g₁ := orbDiaSub U c₀ (h₁ * h₂); let g₂ := orbDiaSub U c₀ h₂ * orbDiaSub U c₀ h₁
  have hker : g₁ * g₂⁻¹ ∈ orbitCore U.G 𝔫 c₀ := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      show QuotientGroup.mk (s := orbitCore U.G 𝔫 c₀) g₁ = (h₁ * h₂)⁻¹ from orbDiaSub_mk U c₀ _,
      show QuotientGroup.mk (s := orbitCore U.G 𝔫 c₀) g₂ = h₂⁻¹ * h₁⁻¹ from by
        change QuotientGroup.mk (orbDiaSub U c₀ h₂ * orbDiaSub U c₀ h₁) = _
        rw [QuotientGroup.mk_mul, orbDiaSub_mk, orbDiaSub_mk]]
    group
  obtain ⟨s, ⟨a, rfl⟩, γ_c, hγ_c, hEq⟩ :=
    orbitCoreSubgroup_conj_decomp P 𝔫 c₀ (orbitPrincipalSubgroup U.G 𝔫) hker 1
  rw [orbitClass_one] at hγ_c; rw [orbitRep_one, one_mul, inv_one, mul_one] at hEq
  have hrel : (g₁ : GL (Fin 2) F) = Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ) * γ_c * (g₂ : GL (Fin 2) F) := by
    simpa [g₁, g₂, mul_assoc] using congrArg (· * (g₂ : GL (Fin 2) F)) hEq
  obtain ⟨α, β, hα, hβ, hdiv, hfr⟩ := exists_totPos_ratio_of_congrSubgroup a
  have hcoe := coeIdeal_mul_toPrincipalIdeal_of_diamond U c₀ hγ_c hrel
  have hg2_coe : (((diamondOrbitIdeal P 𝔫 c₀ g₂ : idealsPrimeTo (narrowRayModulus 𝔫)) :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
      (orbDiaIdeal U c₀ h₂ : FractionalIdeal (𝓞 F)⁰ F) * (orbDiaIdeal U c₀ h₁ : FractionalIdeal (𝓞 F)⁰ F) := by
    change (((diamondOrbitIdeal P 𝔫 c₀ (orbDiaSub U c₀ h₂ * orbDiaSub U c₀ h₁) :
        idealsPrimeTo (narrowRayModulus 𝔫)) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = _
    rw [map_mul, Subgroup.coe_mul, Units.val_mul, diamondOrbitIdeal_orbDiaSub,
      diamondOrbitIdeal_orbDiaSub, orbDiaIdealsPrimeTo_coe, orbDiaIdealsPrimeTo_coe]; rfl
  rw [show diamondOrbitIdeal P 𝔫 c₀ g₁ = orbDiaIdealsPrimeTo U c₀ (h₁ * h₂) from
      diamondOrbitIdeal_orbDiaSub U c₀ _, orbDiaIdealsPrimeTo_coe, hg2_coe] at hcoe
  have hspan_fr :
      ((orbDiaIdeal U c₀ (h₁ * h₂) * Ideal.span {β} : Ideal (𝓞 F)) :
          FractionalIdeal (𝓞 F)⁰ F) =
        ((orbDiaIdeal U c₀ h₁ * orbDiaIdeal U c₀ h₂ * Ideal.span {α} : Ideal (𝓞 F)) :
          FractionalIdeal (𝓞 F)⁰ F) := by
    simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
    dsimp only [orbDiaIdeal] at hcoe ⊢
    rw [hfr, ← mul_assoc, mul_comm _ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F)),
      mul_assoc, hcoe]; ring
  refine ⟨α, β, hα, hβ, FractionalIdeal.coeIdeal_injective hspan_fr, γ_c, hγ_c, ?_⟩
  rw [show Units.mk0 ((β : F) / (α : F)) (div_ne_zero (totPos_ne_zero hβ) (totPos_ne_zero hα)) = (a : Fˣ) from Units.ext hdiv]
  exact hrel

end OrbitDiamondRep

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
