module

public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionTransfer.MoebiusLattice
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitLattice
import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberIsogeny
import Lib.Shimura.ArcExtension

/-!
# Complex Möbius Ideal Isogeny with Exact Kernel `A[𝔞]`

Given `γ ∈ GL₂⁺(F)` and a nonzero integral ideal `𝔞` of `𝓞 F` satisfying the lattice relation
`∀ v, v ∈ polarizationLattice P₀ ↔ v ᵥ* γ⁻¹ ∈ 𝔞 • polarizationLattice P₀`:
1. `rmMoebiusMap_mem_rmLattice_iff_forall_rmIntAction`: on `V_F`,
   `rmMoebiusMap 1 γ τ z ∈ rmLattice P₀ (γ • τ) ↔ ∀ a ∈ 𝔞, rmIntAction a z ∈ rmLattice P₀ τ`;
2. `rm_moebius_ideal_isogeny_ker_iff`: any fiber morphism `φ` realizing `rmMoebiusMap 1 γ τ`
   has exact `ℂ`-point kernel `x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0`;
3. `exists_rm_moebius_ideal_isogeny`: constructs over `Spec ℂ` the algebraic `𝓞 F`-linear isogeny
   `φ : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU (γ • τ))` realizing `rmMoebiusMap 1 γ τ` together with
   its dual `φ_dual` realizing `rmMoebiusMap (Ideal.absNorm 𝔞 : F) γ⁻¹ (γ • τ)`, satisfying
   `φ ≫ φ_dual = Ideal.absNorm 𝔞 • 𝟙`, `φ_dual ≫ φ = Ideal.absNorm 𝔞 • 𝟙`, and exact kernel `A[𝔞]`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField NumberField.InfinitePlace Over TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  New New.LineBundle New.ThetaTori New.Variety
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

section MoebiusKernel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Multiplication by any nonzero `c ∈ 𝓞 F` is injective on `RMComplexSpace F`. -/
theorem rmIntAction_injective_of_ne_zero {c : 𝓞 F} (hc : c ≠ 0) :
    Function.Injective (rmIntAction c) := by
  intro u v huv
  ext w
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have h0 : (realEmb w (c : F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr hcF)
  have hw := congrFun huv w
  simp only [rmIntAction, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul] at hw
  exact mul_left_cancel₀ h0 hw

omit [NumberField.IsTotallyReal F] in
/-- If `𝔞 ≠ ⊥` is an integral ideal and `a • w ∈ 𝔞 • polarizationLattice P₀` for every `a ∈ 𝔞`,
then `w ∈ polarizationLattice P₀`. -/
theorem mem_polarizationLattice_of_forall_smul_mem_ideal_smul
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) {w : Fin 2 → F}
    (hw : ∀ a ∈ 𝔞, a • w ∈ 𝔞 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)) :
    w ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) := by
  refine mem_polarizationLattice.mpr ⟨?_, ?_⟩
  · refine mem_fractionalIdeal_of_forall_mul_mem h𝔞 fun a ha ↦ ?_
    have h0 := (mem_ideal_smul_polarizationLattice_iff 𝔞 (P₀ : FractionalIdeal (𝓞 F)⁰ F) (a • w)).mp
      (hw a ha) |>.1
    simpa only [Pi.smul_apply, Algebra.smul_def, mul_one] using h0
  · refine mem_fractionalIdeal_of_forall_mul_mem h𝔞 fun a ha ↦ ?_
    have h1 := (mem_ideal_smul_polarizationLattice_iff 𝔞 (P₀ : FractionalIdeal (𝓞 F)⁰ F) (a • w)).mp
      (hw a ha) |>.2
    simpa only [Pi.smul_apply, Algebra.smul_def] using h1

omit [NumberField.IsTotallyReal F] in
/-- Under `v ∈ L ↔ v ᵥ* γ⁻¹ ∈ 𝔞 • L`, scaling the inverse row action `w ↦ w ᵥ* γ` by
`Ideal.absNorm 𝔞` preserves `polarizationLattice P₀`. -/
theorem absNorm_smul_vecMul_mem_polarizationLattice
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {γ : GL (Fin 2) F} {𝔞 : Ideal (𝓞 F)}
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    {w : Fin 2 → F} (hw : w ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)) :
    (Ideal.absNorm 𝔞 : F) • (w ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) ∈
      polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [hlat, Matrix.smul_vecMul, Matrix.vecMul_vecMul]
  have hmul : (γ : Matrix (Fin 2) (Fin 2) F) * (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) = 1 := by
    rw [← Matrix.coe_units_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [hmul, Matrix.vecMul_one]
  have hsm : (Ideal.absNorm 𝔞 : F) • w = (Ideal.absNorm 𝔞 : 𝓞 F) • w := by
    ext i; simp [Algebra.smul_def]
  rw [hsm]
  exact Submodule.smul_mem_smul (Ideal.absNorm_mem 𝔞) hw

/-- Complex lattice characterization of the kernel of `rmMoebiusMap 1 γ τ`: a vector `z ∈ V_F`
maps into `rmLattice P₀ (γ • τ)` iff `rmIntAction a z ∈ rmLattice P₀ τ` for every `a ∈ 𝔞`. -/
theorem rmMoebiusMap_mem_rmLattice_iff_forall_rmIntAction
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥)
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    (τ : HilbertHalfSpace F) (z : RMComplexSpace F) :
    rmMoebiusMap 1 γ τ z ∈ rmLattice P₀ (γ • τ) ↔
      ∀ a ∈ 𝔞, rmIntAction a z ∈ rmLattice P₀ τ := by
  have hγ_inv : γ⁻¹ ∈ GL2Plus F := (GL2Plus F).inv_mem hγ
  constructor
  · rintro ⟨w, hw, hzw⟩ a ha
    have hz_eq : z = rmPeriodMap τ (w ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) := by
      have h1 := congrArg (rmMoebiusMap 1 γ⁻¹ (γ • τ)) hzw
      have hR : rmMoebiusMap 1 γ⁻¹ (γ • τ) (rmMoebiusMap 1 γ τ z) = z := by
        ext p; rw [rmMoebiusMap_inv_comp 1 1 hγ]; simp
      have hL := rmMoebiusMap_rmPeriodMap 1 hγ_inv (γ • τ) w
      rw [inv_smul_smul, one_smul] at hL
      have hinv : ((γ⁻¹ : GL (Fin 2) F)⁻¹ : Matrix (Fin 2) (Fin 2) F) =
          (γ : Matrix (Fin 2) (Fin 2) F) := by
        rw [← Matrix.coe_units_inv, inv_inv]
      rw [hinv] at hL
      exact hR.symm.trans (h1.symm.trans hL)
    rw [hz_eq, rmIntAction_rmPeriodMap]
    refine ⟨fun i ↦ (a : F) * (w ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) i, ?_, rfl⟩
    have hsm : (fun i ↦ (a : F) * (w ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) i) =
        (a : F) • (w ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) := rfl
    change (fun i ↦ (a : F) * (w ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) i) ∈
      polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)
    rw [hsm, hlat, Matrix.smul_vecMul, Matrix.vecMul_vecMul]
    have hmul : (γ : Matrix (Fin 2) (Fin 2) F) * (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) = 1 := by
      rw [← Matrix.coe_units_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hmul, Matrix.vecMul_one]
    have hsm' : (a : F) • w = a • w := by ext i; simp [Algebra.smul_def]
    rw [hsm']
    exact Submodule.smul_mem_smul ha hw
  · intro hz
    obtain ⟨a₀, ha₀, ha₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔞
    obtain ⟨u, _, hu_eq⟩ := hz a₀ ha₀
    let v : Fin 2 → F := ((a₀ : F)⁻¹) • u
    have ha₀F : (a₀ : F) ≠ 0 := by exact_mod_cast ha₀0
    have hz_eq : z = rmPeriodMap τ v := by
      refine rmIntAction_injective_of_ne_zero ha₀0 ?_
      rw [← hu_eq, rmIntAction_rmPeriodMap]
      congr 1
      ext i
      simp [v, mul_inv_cancel_left₀ ha₀F]
    rw [hz_eq, rmMoebiusMap_rmPeriodMap 1 hγ, one_smul]
    refine ⟨v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F), ?_, rfl⟩
    refine mem_polarizationLattice_of_forall_smul_mem_ideal_smul h𝔞 fun a ha ↦ ?_
    obtain ⟨u', hu', hu'_eq⟩ := hz a ha
    rw [hz_eq, rmIntAction_rmPeriodMap] at hu'_eq
    have hav : a • v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) := by
      have h1 : (fun i ↦ (a : F) * v i) = a • v := by ext i; simp [Algebra.smul_def]
      rw [← h1, ← rmPeriodMap_injective τ hu'_eq]
      exact hu'
    have h2 := (hlat (a • v)).mp hav
    have h3 : (a • v) ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) =
        a • (v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) := by
      change ((a : F) • v) ᵥ* _ = (a : F) • (v ᵥ* _)
      exact Matrix.smul_vecMul (a : F) v _
    rwa [h3] at h2

/-- Self-pullback of the RM Riemann form along `rmMoebiusMap s γ τ`: there exist `q ≠ 0` and
totally positive `a ∈ 𝓞 F` with `q · E(F u, F v) = E(a · u, v)`. -/
theorem exists_nat_rmAutomorphyForm_moebius_self
    (e : F) (N : ℕ) {s : ℕ} (hs : s ≠ 0)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F) :
    ∃ (q : ℕ) (a : 𝓞 F), q ≠ 0 ∧ NumberField.IsTotallyPositive (a : F) ∧
      ∀ u v : RMComplexSpace F,
        (q : ℝ) * (rmAutomorphyForm e N (γ • τ)).riemannForm
            (rmMoebiusMap (s : F) γ τ u) (rmMoebiusMap (s : F) γ τ v) =
          (rmAutomorphyForm e N τ).riemannForm (rmIntAction a u) v := by
  let lam : F := (s : F) ^ 2 / (γ.det : F)
  have hlam_pos : NumberField.IsTotallyPositive lam := by
    rw [NumberField.isTotallyPositive_iff]
    intro w hw
    have hd : 0 < realEmb w (γ.det : F) :=
      NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ) w hw
    have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    change 0 < realEmb w lam
    simp only [lam, map_div₀, map_pow, map_natCast]
    positivity
  obtain ⟨q, hq0, hq_mem⟩ :=
    natMul_mem_fractional (one_ne_zero (α := FractionalIdeal (𝓞 F)⁰ F)) lam
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hq_mem
  have ha_pos : NumberField.IsTotallyPositive (a : F) := by
    rw [NumberField.isTotallyPositive_iff]
    intro w hw
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
    have hl : 0 < realEmb w lam := NumberField.isTotallyPositive_iff.mp hlam_pos w hw
    change 0 < realEmb w (algebraMap (𝓞 F) F a)
    rw [ha, map_mul, map_natCast]
    exact mul_pos hq_pos hl
  refine ⟨q, a, hq0, ha_pos, fun u v ↦ ?_⟩
  have hform (x y : RMComplexSpace F) :
      ((q : ℝ) : ℂ) * rmAutomorphyForm e N (γ • τ)
          (rmMoebiusMap (s : F) γ τ x) (rmMoebiusMap (s : F) γ τ y) =
        rmAutomorphyForm e N τ (rmIntAction a x) y := by
    simp only [rmAutomorphyForm_apply, rmMoebiusMap, rmIntAction, ContinuousLinearMap.pi_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hdet_pos : 0 < ((toGLReal w γ).det : ℝ) := toGLReal_det_pos hγ w
    have hdet_eq : ((toGLReal w γ).det : ℝ) = realEmb w (γ.det : F) := by
      change ((realEmb w).mapMatrix (γ : Matrix (Fin 2) (Fin 2) F)).det =
        realEmb w (γ : Matrix (Fin 2) (Fin 2) F).det
      rw [RingHom.map_det]
    have him : ((γ • τ) w).im =
        realEmb w (γ.det : F) * (τ w).im /
          Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) := by
      rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hdet_pos, hdet_eq]
    have hden_ne : UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 :=
      UpperHalfPlane.denom_ne_zero _ _
    have hden_conj_ne : starRingEnd ℂ (UpperHalfPlane.denom (toGLReal w γ) (τ w)) ≠ 0 :=
      (map_ne_zero (starRingEnd ℂ)).mpr hden_ne
    have hns_ne : (Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hden_ne).ne'
    have hns_eq : starRingEnd ℂ (UpperHalfPlane.denom (toGLReal w γ) (τ w)) *
        UpperHalfPlane.denom (toGLReal w γ) (τ w) =
        (Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have htau_ne : ((τ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (τ w).im_pos.ne'
    have hdet_ne : (realEmb w (γ.det : F) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hdet_eq ▸ hdet_pos).ne'
    have ha_w : (realEmb w (a : F) : ℂ) =
        (q : ℂ) * ((s : ℂ) ^ 2 / (realEmb w (γ.det : F) : ℂ)) := by
      have h1 := congrArg (realEmb w) ha
      simp only [lam, map_mul, map_div₀, map_pow, map_natCast] at h1
      exact_mod_cast h1
    rw [him, map_mul, map_div₀, map_mul, Complex.conj_ofReal, map_natCast, Complex.conj_ofReal,
      ha_w]
    push_cast
    field_simp [hden_ne, hden_conj_ne, htau_ne, hdet_ne, hns_ne]
    rw [← hns_eq]
    ring
  rw [New.riemannForm_def, New.riemannForm_def, ← mul_div_assoc, ← Complex.im_ofReal_mul, mul_sub,
    hform u v, hform v u, rmAutomorphyForm_rmIntAction_adj e N τ a v u]

/-- Exact `ℂ`-point kernel characterization: any fiber morphism `φ` realizing
`rmMoebiusMap 1 γ τ` has kernel `A[𝔞] = {x | ∀ a ∈ 𝔞, a • x = 0}`. -/
theorem rm_moebius_ideal_isogeny_ker_iff
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥)
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    (τ : HilbertHalfSpace F)
    (φ : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU (γ • τ)))
    (hφ_exp : ∀ z : RMComplexSpace F,
      (X.u τ).expMap z ≫ φ = (X.u (γ • τ)).expMap (rmMoebiusMap 1 γ τ z))
    (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU τ)) :
    x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0 := by
  obtain ⟨z, rfl⟩ := (X.u τ).surjective x
  rw [hφ_exp z, ← (X.u (γ • τ)).eq_zero_iff, X.u_lattice (γ • τ),
    rmMoebiusMap_mem_rmLattice_iff_forall_rmIntAction hγ h𝔞 hlat τ z]
  refine forall₂_congr fun a _ ↦ ?_
  rw [← X.u_smul τ a z, ← (X.u τ).eq_zero_iff, X.u_lattice τ]

/-- **Stage 1b main theorem**: for `γ ∈ GL₂⁺(F)` and a nonzero integral ideal `𝔞` of `𝓞 F` with
`∀ v, v ∈ L ↔ v ᵥ* γ⁻¹ ∈ 𝔞 • L`, constructs over `Spec ℂ` the algebraic `𝓞 F`-linear isogeny
`φ : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU (γ • τ))` realizing `rmMoebiusMap 1 γ τ`, together with
its dual `φ_dual` of exponent `Ideal.absNorm 𝔞 ≠ 0` and exact `ℂ`-point kernel `A[𝔞]`. -/
theorem exists_rm_moebius_ideal_isogeny
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} (hpad : RMHasPadding F r 1) {i : ℕ}
    [Fintype (RMLevelIndex P₀ e (r * r * n))]
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex P₀ e (r * r * n)) : O))
    {C : RMLevelClosure P₀ he hn hr (by omega) i ιO}
    (X : RMConcreteFamily P₀ he hn hr (by omega) i ιO C)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥)
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    (τ : HilbertHalfSpace F) :
    ∃ (φ : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU (γ • τ)))
      (φ_dual : X.fiber (X.ηU (γ • τ)) ⟶ X.fiber (X.ηU τ)),
      Ideal.absNorm 𝔞 ≠ 0 ∧
      IsAdditive φ ∧ IsAdditive φ_dual ∧
      (∀ d : 𝓞 F, (d • 𝟙 (X.fiber (X.ηU τ))) ≫ φ = φ ≫ (d • 𝟙 (X.fiber (X.ηU (γ • τ))))) ∧
      (∀ d : 𝓞 F,
        (d • 𝟙 (X.fiber (X.ηU (γ • τ)))) ≫ φ_dual = φ_dual ≫ (d • 𝟙 (X.fiber (X.ηU τ)))) ∧
      (∀ z : RMComplexSpace F,
        (X.u τ).expMap z ≫ φ = (X.u (γ • τ)).expMap (rmMoebiusMap 1 γ τ z)) ∧
      (∀ z : RMComplexSpace F,
        (X.u (γ • τ)).expMap z ≫ φ_dual =
          (X.u τ).expMap (rmMoebiusMap (Ideal.absNorm 𝔞 : F) γ⁻¹ (γ • τ) z)) ∧
      φ ≫ φ_dual = Ideal.absNorm 𝔞 • 𝟙 (X.fiber (X.ηU τ)) ∧
      φ_dual ≫ φ = Ideal.absNorm 𝔞 • 𝟙 (X.fiber (X.ηU (γ • τ))) ∧
      (∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU τ),
        x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0) := by
  have hM0 : Ideal.absNorm 𝔞 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔞
  have hγ_inv : γ⁻¹ ∈ GL2Plus F := (GL2Plus F).inv_mem hγ
  have hF1_lat : ∀ l ∈ rmLattice P₀ τ, rmMoebiusMap 1 γ τ l ∈ rmLattice P₀ (γ • τ) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [rmMoebiusMap_rmPeriodMap 1 hγ, one_smul]
    exact ⟨_, show _ ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) from
      Submodule.smul_le_right ((hlat v).mp hv), rfl⟩
  have hF2_lat : ∀ l ∈ rmLattice P₀ (γ • τ),
      rmMoebiusMap (Ideal.absNorm 𝔞 : F) γ⁻¹ (γ • τ) l ∈ rmLattice P₀ τ := by
    rintro _ ⟨w, hw, rfl⟩
    have h := rmMoebiusMap_rmPeriodMap (Ideal.absNorm 𝔞 : F) hγ_inv (γ • τ) w
    rw [inv_smul_smul] at h
    have hinv : ((γ⁻¹ : GL (Fin 2) F)⁻¹ : Matrix (Fin 2) (Fin 2) F) =
        (γ : Matrix (Fin 2) (Fin 2) F) := by rw [← Matrix.coe_units_inv, inv_inv]
    rw [h, hinv]
    exact ⟨_, absNorm_smul_vecMul_mem_polarizationLattice hlat hw, rfl⟩
  obtain ⟨q₁, a₁, hq₁, ha₁_pos, hriem₁⟩ :=
    exists_nat_rmAutomorphyForm_moebius_self e (r * r * n) one_ne_zero hγ τ
  obtain ⟨q₂, a₂, hq₂, ha₂_pos, hriem₂⟩ :=
    exists_nat_rmAutomorphyForm_moebius_self e (r * r * n) hM0 hγ_inv (γ • τ)
  obtain ⟨φ, hφ_add, hφ_lin, hφ_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3) hpad hT X X τ (γ • τ)
      (rmMoebiusMap 1 γ τ) hF1_lat (rmMoebiusMap_smul _ _ _) hq₁ ha₁_pos
      (by simpa using hriem₁)
  obtain ⟨φ_dual, hφd_add, hφd_lin, hφd_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3) hpad hT X X (γ • τ) τ
      (rmMoebiusMap (Ideal.absNorm 𝔞 : F) γ⁻¹ (γ • τ)) hF2_lat (rmMoebiusMap_smul _ _ _)
      hq₂ ha₂_pos (by simpa [inv_smul_smul] using hriem₂)
  have hcomp1 (z : RMComplexSpace F) :
      rmMoebiusMap (Ideal.absNorm 𝔞 : F) γ⁻¹ (γ • τ) (rmMoebiusMap 1 γ τ z) =
        Ideal.absNorm 𝔞 • z := by
    ext w
    rw [rmMoebiusMap_inv_comp _ _ hγ, one_mul, map_natCast, Complex.ofReal_natCast,
      Pi.smul_apply, nsmul_eq_mul]
  have hcomp2 (z : RMComplexSpace F) :
      rmMoebiusMap 1 γ τ (rmMoebiusMap (Ideal.absNorm 𝔞 : F) γ⁻¹ (γ • τ) z) =
        Ideal.absNorm 𝔞 • z := by
    ext w
    rw [rmMoebiusMap_comp_inv _ _ hγ, one_mul, map_natCast, Complex.ofReal_natCast,
      Pi.smul_apply, nsmul_eq_mul]
  have hunit {Y : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
      toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
    apply OverMorphism.ext; simp [ValuativeArc.genericPt]
  have h12 : φ ≫ φ_dual = Ideal.absNorm 𝔞 • 𝟙 (X.fiber (X.ηU τ)) := by
    refine (isSeparatingFamily_atGeneric_of_surjective (X.u τ).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]
    rw [← Category.assoc, hφ_exp, hφd_exp, hcomp1, map_nsmul, comp_nsmul, Category.comp_id]
  have h21 : φ_dual ≫ φ = Ideal.absNorm 𝔞 • 𝟙 (X.fiber (X.ηU (γ • τ))) := by
    refine (isSeparatingFamily_atGeneric_of_surjective (X.u (γ • τ)).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]
    rw [← Category.assoc, hφd_exp, hφ_exp, hcomp2, map_nsmul, comp_nsmul, Category.comp_id]
  exact ⟨φ, φ_dual, hM0, hφ_add, hφd_add, hφ_lin, hφd_lin, hφ_exp, hφd_exp, h12, h21,
    rm_moebius_ideal_isogeny_ker_iff X hγ h𝔞 hlat τ φ hφ_exp⟩

end MoebiusKernel

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
