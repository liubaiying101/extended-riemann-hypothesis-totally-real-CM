module

public import Lib.HilbertModularForms.Silliman.DegreeOne.BaseChangeGlobalSec
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTarget
public import Lib.HilbertModularForms.Silliman.DegreeOne.RatCuspLabelBridge
public import Lib.HilbertModularForms.Silliman.DegreeOne.RatCuspLabelHelpers
public import Lib.HilbertModularForms.Silliman.DegreeOne.RatPrimeToIdele
public import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Base-Changed Boundary Module Identification for `B_loc` (`g = 1`)

Identifies `R' ⊗[B.RLoc] ResMod (baseTopHom _ _) (B_loc C hcop_pe k)` with
`Gamma1CuspsUnram pe m → R'` compatibly with the `cuspKappa`-twisted diamond action `ρB_loc`,
and proves `bLocTensorEquiv_symm_isotypic` transporting elements of `C_pkChar p w 𝔫 R' ψ'`
to `ψZ`-isotypic elements of `R' ⊗[B.RLoc] B_loc k`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section BdryTensorBridge

attribute [local instance] trivMulActionFinTwo

variable {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m] {hm : 0 < m}
  {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}

lemma yMidGlobalSectionsEquiv_baseTopHom (B : RLocCyclotomicBridge p hm hcop E)
    (hcop_pe : Nat.Coprime m pe) (c : B.RLoc) :
    yMidGlobalSectionsEquiv B hcop_pe (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)) c) = c := by
  rw [baseTopHom_eq_appTop]
  exact (yMidGlobalSectionsEquiv B hcop_pe).apply_symm_apply c

lemma bdryBaseHom_baseTopHom {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) (c : B.RLoc) :
    bdryBaseHom C hcop_pe (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)) c) =
      Pi.constRingHom (CuspOrbits pe m) B.RLoc c := by
  let f : CommRingCat.of B.RLoc ⟶ CommRingCat.of (bdryRing B pe) :=
    CommRingCat.ofHom (Pi.constRingHom (CuspOrbits pe m) B.RLoc)
  have hcomp : (Scheme.ΓSpecIso (.of B.RLoc)).inv ≫
      (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)).appTop ≫
      (iBdry C hcop_pe).appTop ≫
      (Scheme.ΓSpecIso (.of (bdryRing B pe))).hom = f := by
    rw [← Category.assoc _ (iBdry C hcop_pe).appTop, ← Scheme.Hom.comp_appTop,
      iBdry_over C hcop_pe]
    change (Scheme.ΓSpecIso (.of B.RLoc)).inv ≫
      (Spec.map f).appTop ≫ (Scheme.ΓSpecIso (.of (bdryRing B pe))).hom = f
    rw [Scheme.ΓSpecIso_naturality f, Iso.inv_hom_id_assoc]
  rw [baseTopHom_eq_appTop, bdryBaseHom]
  exact ConcreteCategory.congr_hom hcomp c

/-- `B.RLoc`-linear identification of `ResMod (baseTopHom _ _) (B_loc C hcop_pe k)` with
`Gamma1CuspsUnram pe m → B.RLoc`. -/
def bLocResEquiv {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) (k : ℕ) :
    ResMod (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe))) (B_loc C hcop_pe k) ≃ₗ[B.RLoc]
      (Gamma1CuspsUnram pe m → B.RLoc) where
  toFun φ := φ
  invFun φ := φ
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c φ := funext fun u ↦ by
    change bdryBaseHom C hcop_pe (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)) c)
        (cuspOrbitProj pe m u) * φ u = c * φ u
    rw [bdryBaseHom_baseTopHom C hcop_pe c]; rfl

/-- `R'`-linear identification `R' ⊗[B.RLoc] B_loc k ≃ₗ[R'] (Gamma1CuspsUnram pe m → R')`. -/
def bLocTensorEquiv {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) (k : ℕ)
    (R' : Type) [CommRing R'] [Algebra B.RLoc R'] :
    (R' ⊗[B.RLoc] ResMod (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe))) (B_loc C hcop_pe k)) ≃ₗ[R']
      (Gamma1CuspsUnram pe m → R') := by
  classical
  let M := ResMod (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe))) (B_loc C hcop_pe k)
  let e := bLocResEquiv C hcop_pe k
  let toL : (R' ⊗[B.RLoc] M) →ₗ[B.RLoc] (Gamma1CuspsUnram pe m → R') :=
    TensorProduct.lift (LinearMap.mk₂ B.RLoc
      (fun (r : R') (φ : M) u ↦ r * algebraMap B.RLoc R' (e φ u))
      (fun r₁ r₂ φ ↦ funext fun u ↦ add_mul r₁ r₂ _)
      (fun c r φ ↦ funext fun u ↦ by
        simp only [Algebra.smul_def, Pi.smul_apply, mul_assoc])
      (fun r φ₁ φ₂ ↦ funext fun u ↦ by
        simp only [map_add, Pi.add_apply, mul_add])
      (fun c r φ ↦ funext fun u ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
        ring))
  let invF : (Gamma1CuspsUnram pe m → R') → (R' ⊗[B.RLoc] M) :=
    fun v ↦ ∑ u : Gamma1CuspsUnram pe m, v u ⊗ₜ[B.RLoc] e.symm (Pi.single u (1 : B.RLoc))
  refine
    { toFun := toL
      invFun := invF
      left_inv := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul r φ =>
          have hφ : e φ = ∑ u : Gamma1CuspsUnram pe m,
              e φ u • Pi.single (M := fun _ ↦ B.RLoc) u (1 : B.RLoc) := by
            funext w
            rw [Finset.sum_apply, Finset.sum_eq_single w]
            · simp [Pi.single_eq_same]
            · intro u _ huw; simp [Pi.single_eq_of_ne huw.symm]
            · intro hw; exact False.elim (hw (Finset.mem_univ w))
          change ∑ u : Gamma1CuspsUnram pe m,
              (r * algebraMap B.RLoc R' (e φ u)) ⊗ₜ[B.RLoc] e.symm (Pi.single u 1) = r ⊗ₜ[B.RLoc] φ
          calc ∑ u : Gamma1CuspsUnram pe m,
                (r * algebraMap B.RLoc R' (e φ u)) ⊗ₜ[B.RLoc] e.symm (Pi.single u 1)
              = ∑ u : Gamma1CuspsUnram pe m,
                  (e φ u • r) ⊗ₜ[B.RLoc] e.symm (Pi.single u 1) :=
                Finset.sum_congr rfl fun u _ ↦ by rw [Algebra.smul_def, mul_comm r]
            _ = ∑ u : Gamma1CuspsUnram pe m,
                  r ⊗ₜ[B.RLoc] (e φ u • e.symm (Pi.single u 1)) :=
                Finset.sum_congr rfl fun u _ ↦ TensorProduct.smul_tmul (e φ u) r _
            _ = r ⊗ₜ[B.RLoc] (∑ u : Gamma1CuspsUnram pe m, e φ u • e.symm (Pi.single u 1)) :=
                (map_sum (TensorProduct.mk B.RLoc R' M r) _ _).symm
            _ = r ⊗ₜ[B.RLoc] e.symm (e φ) := by
                congr 1; conv_rhs => rw [hφ, map_sum]
                exact Finset.sum_congr rfl fun u _ ↦ (e.symm.map_smul _ _).symm
            _ = r ⊗ₜ[B.RLoc] φ := by rw [e.symm_apply_apply]
        | add x y ihx ihy =>
          change ∑ u, toL (x + y) u ⊗ₜ[B.RLoc] e.symm (Pi.single u 1) = x + y
          simp only [toL.map_add, Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) ihx ihy
      right_inv := fun v ↦ funext fun w ↦ by
        dsimp only [invF]
        rw [map_sum, Finset.sum_apply, Finset.sum_eq_single w]
        · change v w * algebraMap B.RLoc R' (Pi.single (M := fun _ ↦ B.RLoc) w 1 w) = v w
          simp
        · intro u _ huw
          change v u * algebraMap B.RLoc R' (Pi.single (M := fun _ ↦ B.RLoc) u 1 w) = 0
          simp [Pi.single_eq_of_ne huw.symm]
        · intro hw; exact False.elim (hw (Finset.mem_univ w))
      map_add' := toL.map_add
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply]
        induction x using TensorProduct.inductionOn with
        | tmul r φ =>
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          funext u
          change (c * r) * algebraMap B.RLoc R' (e φ u) =
            c * (r * algebraMap B.RLoc R' (e φ u))
          exact mul_assoc c r _
        | add x y ihx ihy =>
          rw [smul_add, toL.map_add, toL.map_add, smul_add, ihx, ihy] }

lemma bLocTensorEquiv_tmul {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) (k : ℕ)
    (R' : Type) [CommRing R'] [Algebra B.RLoc R'] (r : R')
    (φ : ResMod (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe))) (B_loc C hcop_pe k))
    (u : Gamma1CuspsUnram pe m) :
    bLocTensorEquiv C hcop_pe k R' (r ⊗ₜ[B.RLoc] φ) u = r * algebraMap B.RLoc R' (φ u) := rfl

lemma bLocTensorEquiv_action {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (k : ℕ)
    (R' : Type) [CommRing R'] [Algebra B.RLoc R'] (a : (ZMod (pe * m))ˣ)
    (b' : R' ⊗[B.RLoc] ResMod (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe))) (B_loc C hcop_pe k))
    (u : Gamma1CuspsUnram pe m) :
    bLocTensorEquiv C hcop_pe k R'
        ((resModLinearMap (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)))
          (ρB_loc C hcop_pe hpe k a)).baseChange R' b') u =
      (cuspKappa a u : ℤ) • bLocTensorEquiv C hcop_pe k R' b' (a⁻¹ • u) := by
  induction b' using TensorProduct.inductionOn with
  | tmul r φ =>
    rw [LinearMap.baseChange_tmul, bLocTensorEquiv_tmul, bLocTensorEquiv_tmul]
    change r * algebraMap B.RLoc R' ((cuspKappa a u : ℤ) • φ (a⁻¹ • u)) =
      (cuspKappa a u : ℤ) • (r * algebraMap B.RLoc R' (φ (a⁻¹ • u)))
    rw [zsmul_eq_mul, map_mul, map_intCast, zsmul_eq_mul]; ring
  | add x y ihx ihy =>
    simp only [map_add, Pi.add_apply, smul_add, ihx, ihy]

/-- Convert `v' ∈ C_pkChar p w 𝔫 R' ψ'` (`Odd w`) to a `ψZ`-isotypic element of
`R' ⊗[B.RLoc] B_loc k`. -/
lemma bLocTensorEquiv_symm_isotypic {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) {𝔫 : (Ideal (𝓞 ℚ))⁰} (hN : Ideal.absNorm 𝔫.1 = pe * m)
    {w : ℤ} (hw : Odd w) (k : ℕ) (R' : Type) [CommRing R'] [Algebra B.RLoc R']
    (ψ' : NarrowRayClassGroup 𝔫 →* R'ˣ)
    {v' : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ] → R'} (hv' : v' ∈ C_pkChar p w 𝔫 R' ψ')
    (a : (ZMod (pe * m))ˣ) :
    (resModLinearMap (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)))
      (ρB_loc C hcop_pe hpe k a)).baseChange R'
        ((bLocTensorEquiv C hcop_pe k R').symm (fun z ↦ v' (sl2zToAdelicGL z.rep))) =
      (ψ' ((ratNarrowRayEquivZModOfEq 𝔫 hN).symm a) : R') •
        (bLocTensorEquiv C hcop_pe k R').symm (fun z ↦ v' (sl2zToAdelicGL z.rep)) := by
  set b' := (bLocTensorEquiv C hcop_pe k R').symm (fun z ↦ v' (sl2zToAdelicGL z.rep))
  apply (bLocTensorEquiv C hcop_pe k R').injective
  funext z
  rw [bLocTensorEquiv_action, map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [b', LinearEquiv.apply_symm_apply]
  obtain ⟨𝔞, h𝔞⟩ := rayClassMk_surjective (narrowRayModulus 𝔫)
    ((ratNarrowRayEquivZModOfEq 𝔫 hN).symm a)
  have ha : ratNarrowRayEquivZModOfEq 𝔫 hN (rayClassMk (narrowRayModulus 𝔫) 𝔞) = a := by
    rw [h𝔞, MulEquiv.apply_symm_apply]
  have hdia := (Submodule.mem_iInf _).1 hv'.2 𝔞
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hdia
  have hev := congrFun hdia (sl2zToAdelicGL z.rep)
  rw [diamondCusp_sl2zToAdelicGL hpe hN hw hv'.1 𝔞 z, ha, h𝔞] at hev
  exact hev

end BdryTensorBridge

end Lib.HilbertModularForms.Silliman.DegreeOne
