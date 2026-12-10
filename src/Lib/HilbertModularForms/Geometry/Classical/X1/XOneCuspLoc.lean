module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspCharts
public import Lib.HilbertModularForms.Geometry.Classical.X1.YOneFiveTorsion
import Mathlib.Tactic.Lemma

/-!
# Localization Equivalences Between Cusp Charts and `Y₁(5)`

Constructs `O`-algebra equivalences `yOneFiveEquivLoc₁`, `yOneFiveEquivLoc₂`, `yOneFiveEquivLoc₃`
from `yOneFiveRing O` to `Localization.Away (cuspParamᵢ O)` and identifies `(cuspCurveᵢ O)` over
the localization with `tateNormalForm (1 + b) b` (via a `VariableChange` for `i = 3`).
-/

@[expose] public section

noncomputable section

open TauCeti.AlgebraicGeometry Polynomial

namespace Lib.HilbertModularForms.Geometry.Classical.X1

def locAwayDoubleFwd {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    (r p q : R)
    (hr : IsUnit (algebraMap (Localization.Away p)
      (Localization.Away (algebraMap R (Localization.Away p) q)) (algebraMap R (Localization.Away p) r))) :
    Localization.Away r →ₐ[O] Localization.Away (algebraMap R (Localization.Away p) q) :=
  let Rp := Localization.Away p
  let B := Localization.Away (algebraMap R Rp q)
  let g : R →+* B := (algebraMap Rp B).comp (algebraMap R Rp)
  { toRingHom := IsLocalization.Away.lift r (g := g) hr
    commutes' := fun o ↦ by
      change IsLocalization.Away.lift r (g := g) hr (algebraMap R (Localization.Away r) (algebraMap O R o)) =
        algebraMap O B o
      rw [IsLocalization.Away.lift_eq]
      change algebraMap Rp B (algebraMap R Rp (algebraMap O R o)) = algebraMap O B o
      rw [← IsScalarTower.algebraMap_apply O R Rp, ← IsScalarTower.algebraMap_apply O Rp B] }

lemma locAwayDoubleFwd_apply {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    (r p q : R)
    (hr : IsUnit (algebraMap (Localization.Away p)
      (Localization.Away (algebraMap R (Localization.Away p) q)) (algebraMap R (Localization.Away p) r)))
    (x : R) :
    locAwayDoubleFwd (O := O) r p q hr (algebraMap R (Localization.Away r) x) =
      algebraMap (Localization.Away p) (Localization.Away (algebraMap R (Localization.Away p) q))
        (algebraMap R (Localization.Away p) x) := by
  dsimp only [locAwayDoubleFwd]
  exact IsLocalization.Away.lift_eq r hr x

def locAwayDoubleEquiv {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    (r p q : R)
    (hr : IsUnit (algebraMap (Localization.Away p)
      (Localization.Away (algebraMap R (Localization.Away p) q)) (algebraMap R (Localization.Away p) r)))
    (hp : IsUnit (algebraMap R (Localization.Away r) p))
    (hq : IsUnit (algebraMap R (Localization.Away r) q)) :
    Localization.Away r ≃ₐ[O] Localization.Away (algebraMap R (Localization.Away p) q) := by
  let A := Localization.Away r
  let Rp := Localization.Away p
  let B := Localization.Away (algebraMap R Rp q)
  have _ : IsScalarTower O R B := IsScalarTower.of_algebraMap_eq' rfl
  let fwd : A →ₐ[O] B := locAwayDoubleFwd r p q hr
  have hp' : IsUnit ((IsScalarTower.toAlgHom O R A) p) := hp
  let rToA : Rp →ₐ[O] A := IsLocalization.Away.liftAlgHom p hp'
  have hrToA (x : R) : rToA (algebraMap R Rp x) = algebraMap R A x := by
    dsimp only [rToA]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
  let bwd : B →ₐ[O] A := IsLocalization.Away.liftAlgHom (algebraMap R Rp q) (f := rToA) (by
    change IsUnit (rToA (algebraMap R Rp q)); rw [hrToA]; exact hq)
  have hbwd (x : R) : bwd (algebraMap Rp B (algebraMap R Rp x)) = rToA (algebraMap R Rp x) := by
    dsimp only [bwd]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (.powers (algebraMap R Rp q))
    apply IsLocalization.ringHom_ext (.powers p)
    apply RingHom.ext; intro x
    change fwd (bwd (algebraMap Rp B (algebraMap R Rp x))) = _
    rw [hbwd, hrToA]; exact locAwayDoubleFwd_apply r p q hr x
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (.powers r)
    apply RingHom.ext; intro x
    change bwd (fwd (algebraMap R A x)) = _
    rw [locAwayDoubleFwd_apply r p q hr x, hbwd, hrToA]; rfl

lemma locAwayDoubleEquiv_apply_algebraMap {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    (r p q : R)
    (hr : IsUnit (algebraMap (Localization.Away p)
      (Localization.Away (algebraMap R (Localization.Away p) q)) (algebraMap R (Localization.Away p) r)))
    (hp : IsUnit (algebraMap R (Localization.Away r) p))
    (hq : IsUnit (algebraMap R (Localization.Away r) q)) (x : R) :
    locAwayDoubleEquiv (O := O) r p q hr hp hq (algebraMap R (Localization.Away r) x) =
      algebraMap (Localization.Away p) (Localization.Away (algebraMap R (Localization.Away p) q))
        (algebraMap R (Localization.Away p) x) :=
  locAwayDoubleFwd_apply (O := O) r p q hr x

def yOneFiveEquivLoc₁ (O : Type) [CommRing O] :
    yOneFiveRing O ≃ₐ[O] Localization.Away (cuspParam₁ O) := by
  let p : Polynomial O := Polynomial.X ^ 2 + 11 * Polynomial.X - 1
  let q : Polynomial O := Polynomial.X
  have h15_u := IsLocalization.Away.algebraMap_isUnit (S := yOneFiveRing O) (yOneFivePoly O)
  have hp_u : IsUnit (algebraMap (Polynomial O) (yOneFiveRing O) p) := by
    dsimp only [yOneFivePoly] at h15_u; rw [map_mul, map_pow] at h15_u
    exact isUnit_of_mul_isUnit_right h15_u
  have hq_u : IsUnit (algebraMap (Polynomial O) (yOneFiveRing O) q) := isUnit_yOneFiveParam O
  have hr_u : IsUnit (algebraMap (cuspBase₁ O) (Localization.Away (cuspParam₁ O))
      (algebraMap (Polynomial O) (cuspBase₁ O) (yOneFivePoly O))) := by
    dsimp only [yOneFivePoly]; rw [map_mul, map_mul, map_pow, map_pow]
    have hp1 := (IsLocalization.Away.algebraMap_isUnit (S := cuspBase₁ O) p).map
      (algebraMap (cuspBase₁ O) (Localization.Away (cuspParam₁ O)))
    have hq1 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (cuspParam₁ O))
      (cuspParam₁ O)
    exact (hq1.pow 5).mul hp1
  exact locAwayDoubleEquiv (yOneFivePoly O) p q hr_u hp_u hq_u

def yOneFiveEquivLoc₂ (O : Type) [CommRing O] :
    yOneFiveRing O ≃ₐ[O] Localization.Away (cuspParam₂ O) := by
  let p : Polynomial O := Polynomial.X
  let q : Polynomial O := Polynomial.X ^ 2 + 11 * Polynomial.X - 1
  have h15_u := IsLocalization.Away.algebraMap_isUnit (S := yOneFiveRing O) (yOneFivePoly O)
  have hq_u : IsUnit (algebraMap (Polynomial O) (yOneFiveRing O) q) := by
    dsimp only [yOneFivePoly] at h15_u; rw [map_mul, map_pow] at h15_u
    exact isUnit_of_mul_isUnit_right h15_u
  have hp_u : IsUnit (algebraMap (Polynomial O) (yOneFiveRing O) p) := isUnit_yOneFiveParam O
  have hr_u : IsUnit (algebraMap (cuspBase₂ O) (Localization.Away (cuspParam₂ O))
      (algebraMap (Polynomial O) (cuspBase₂ O) (yOneFivePoly O))) := by
    dsimp only [yOneFivePoly]; rw [map_mul, map_mul, map_pow, map_pow]
    have hp2 := (IsLocalization.Away.algebraMap_isUnit (S := cuspBase₂ O) p).map
      (algebraMap (cuspBase₂ O) (Localization.Away (cuspParam₂ O)))
    have hq2 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (cuspParam₂ O))
      (cuspParam₂ O)
    exact (hp2.pow 5).mul hq2
  exact locAwayDoubleEquiv (yOneFivePoly O) p q hr_u hp_u hq_u

def yOneFiveToLoc₃ (O : Type) [CommRing O] :
    yOneFiveRing O →ₐ[O] Localization.Away (cuspParam₃ O) := by
  let R₃ := cuspBase₃ O
  let L₃ := Localization.Away (cuspParam₃ O)
  let s : L₃ := algebraMap R₃ L₃ (cuspParam₃ O)
  have hs_u : IsUnit s := IsLocalization.Away.algebraMap_isUnit (S := L₃) (cuspParam₃ O)
  let b : L₃ := (hs_u.unit⁻¹ : L₃ˣ)
  have hbs : b * s = 1 := hs_u.unit.inv_mul
  let polyToL₃ : Polynomial O →ₐ[O] L₃ := Polynomial.aeval b
  have hdisc_L₃ : IsUnit (polyToL₃ (Polynomial.X ^ 2 + 11 * Polynomial.X - 1)) := by
    have h11 : polyToL₃ (Polynomial.X ^ 2 + 11 * Polynomial.X - 1) =
        b ^ 2 * algebraMap R₃ L₃ (algebraMap (Polynomial O) R₃
          (1 + 11 * Polynomial.X - Polynomial.X ^ 2)) := by
      simp only [polyToL₃, map_sub, map_add, map_pow, map_mul, map_one, map_ofNat, Polynomial.aeval_X]
      change b ^ 2 + 11 * b - 1 = b ^ 2 * (1 + 11 * s - s ^ 2)
      linear_combination -11 * b * hbs + (b * s + 1) * hbs
    rw [h11]
    exact (hs_u.unit⁻¹.isUnit.pow 2).mul
      ((IsLocalization.Away.algebraMap_isUnit (S := R₃) (1 + 11 * Polynomial.X - Polynomial.X ^ 2)).map
        (algebraMap R₃ L₃))
  have h5_L₃ : IsUnit (polyToL₃ (yOneFivePoly O)) := by
    dsimp only [yOneFivePoly]; rw [map_mul, map_pow]
    have hx : polyToL₃ Polynomial.X = b := Polynomial.aeval_X b
    rw [hx]; exact (hs_u.unit⁻¹.isUnit.pow 5).mul hdisc_L₃
  exact IsLocalization.Away.liftAlgHom (yOneFivePoly O) (f := polyToL₃) h5_L₃

lemma yOneFiveToLoc₃_param (O : Type) [CommRing O] :
    yOneFiveToLoc₃ O (yOneFiveParam O) =
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (cuspParam₃ O))
        (cuspParam₃ O)).unit⁻¹ : (Localization.Away (cuspParam₃ O))ˣ) := by
  dsimp only [yOneFiveToLoc₃, yOneFiveParam]
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; simp

def yOneFiveEquivLoc₃ (O : Type) [CommRing O] :
    yOneFiveRing O ≃ₐ[O] Localization.Away (cuspParam₃ O) := by
  let R₃ := cuspBase₃ O
  let L₃ := Localization.Away (cuspParam₃ O)
  let s : L₃ := algebraMap R₃ L₃ (cuspParam₃ O)
  have hs_u : IsUnit s := IsLocalization.Away.algebraMap_isUnit (S := L₃) (cuspParam₃ O)
  let b : L₃ := (hs_u.unit⁻¹ : L₃ˣ)
  have hbs : b * s = 1 := hs_u.unit.inv_mul
  let fwd : yOneFiveRing O →ₐ[O] L₃ := yOneFiveToLoc₃ O
  let b₀ : yOneFiveRing O := yOneFiveParam O
  let hb₀_u : IsUnit b₀ := isUnit_yOneFiveParam O
  let s₀ : yOneFiveRing O := (hb₀_u.unit⁻¹ : (yOneFiveRing O)ˣ)
  have hsb₀ : s₀ * b₀ = 1 := hb₀_u.unit.inv_mul
  let polyToY15 : Polynomial O →ₐ[O] yOneFiveRing O := Polynomial.aeval s₀
  have hdisc_Y15 : IsUnit (polyToY15 (1 + 11 * Polynomial.X - Polynomial.X ^ 2)) := by
    have h11 : polyToY15 (1 + 11 * Polynomial.X - Polynomial.X ^ 2) =
        s₀ ^ 2 * algebraMap (Polynomial O) (yOneFiveRing O)
          (Polynomial.X ^ 2 + 11 * Polynomial.X - 1) := by
      simp only [polyToY15, map_sub, map_add, map_one, map_mul, map_ofNat, map_pow, Polynomial.aeval_X]
      change 1 + 11 * s₀ - s₀ ^ 2 = s₀ ^ 2 * (b₀ ^ 2 + 11 * b₀ - 1)
      linear_combination -(s₀ * b₀ + 1) * hsb₀ - 11 * s₀ * hsb₀
    rw [h11]
    have h15_u := IsLocalization.Away.algebraMap_isUnit (S := yOneFiveRing O) (yOneFivePoly O)
    dsimp only [yOneFivePoly] at h15_u; rw [map_mul, map_pow] at h15_u
    exact (hb₀_u.unit⁻¹.isUnit.pow 2).mul (isUnit_of_mul_isUnit_right h15_u)
  let r3ToY15 : R₃ →ₐ[O] yOneFiveRing O :=
    IsLocalization.Away.liftAlgHom (1 + 11 * Polynomial.X - Polynomial.X ^ 2) (f := polyToY15) hdisc_Y15
  have hr3 (x : Polynomial O) : r3ToY15 (algebraMap (Polynomial O) R₃ x) = polyToY15 x := by
    dsimp only [r3ToY15]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
  have hs0_u : IsUnit (r3ToY15 (cuspParam₃ O)) := by
    dsimp only [cuspParam₃]; rw [hr3]
    have hx : polyToY15 Polynomial.X = s₀ := Polynomial.aeval_X s₀
    rw [hx]; exact hb₀_u.unit⁻¹.isUnit
  let bwd : L₃ →ₐ[O] yOneFiveRing O := IsLocalization.Away.liftAlgHom (cuspParam₃ O) hs0_u
  have hfwd_b : fwd b₀ = b := yOneFiveToLoc₃_param O
  have hbwd_s : bwd s = s₀ := by
    dsimp only [bwd, s]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    change r3ToY15 (algebraMap (Polynomial O) R₃ Polynomial.X) = s₀
    rw [hr3]; simp [polyToY15]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (.powers (cuspParam₃ O))
    apply IsLocalization.ringHom_ext (R := Polynomial O) (.powers (1 + 11 * Polynomial.X - Polynomial.X ^ 2))
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext; intro o
      simp only [RingHom.coe_comp, Function.comp_apply]
      change fwd (bwd (algebraMap R₃ L₃ (algebraMap (Polynomial O) R₃ (Polynomial.C o)))) =
        algebraMap R₃ L₃ (algebraMap (Polynomial O) R₃ (Polynomial.C o))
      have ho : algebraMap (Polynomial O) R₃ (Polynomial.C o) = algebraMap O R₃ o :=
        (IsScalarTower.algebraMap_apply O (Polynomial O) R₃ o).symm
      rw [ho, ← IsScalarTower.algebraMap_apply O R₃ L₃]
      change fwd (bwd (algebraMap O L₃ o)) = algebraMap O L₃ o
      rw [bwd.commutes, fwd.commutes]
    · change fwd (bwd s) = s
      rw [hbwd_s]
      calc fwd s₀ = fwd s₀ * (b * s) := by rw [hbs, mul_one]
        _ = (fwd s₀ * fwd b₀) * s := by rw [hfwd_b, mul_assoc]
        _ = fwd (s₀ * b₀) * s := by rw [← map_mul]
        _ = s := by rw [hsb₀, map_one, one_mul]
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (.powers (yOneFivePoly O))
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext; intro o
      simp only [RingHom.coe_comp, Function.comp_apply]
      change bwd (fwd (algebraMap (Polynomial O) (yOneFiveRing O) (Polynomial.C o))) =
        algebraMap (Polynomial O) (yOneFiveRing O) (Polynomial.C o)
      have ho : algebraMap (Polynomial O) (yOneFiveRing O) (Polynomial.C o) =
          algebraMap O (yOneFiveRing O) o :=
        (IsScalarTower.algebraMap_apply O (Polynomial O) (yOneFiveRing O) o).symm
      rw [ho]
      change bwd (fwd (algebraMap O (yOneFiveRing O) o)) = algebraMap O (yOneFiveRing O) o
      rw [fwd.commutes, bwd.commutes]
    · change bwd (fwd b₀) = b₀
      rw [hfwd_b]
      calc bwd b = bwd b * (s₀ * b₀) := by rw [hsb₀, mul_one]
        _ = (bwd b * bwd s) * b₀ := by rw [hbwd_s, mul_assoc]
        _ = bwd (b * s) * b₀ := by rw [← map_mul]
        _ = b₀ := by rw [hbs, map_one, one_mul]

lemma cuspCurve₁_map_eq (O : Type) [CommRing O] :
    (WeierstrassCurve.tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).map
        (yOneFiveEquivLoc₁ O : yOneFiveRing O →+* Localization.Away (cuspParam₁ O)) =
      (cuspCurve₁ O).map (algebraMap (cuspBase₁ O) (Localization.Away (cuspParam₁ O))) := by
  have hb : (yOneFiveEquivLoc₁ O) (yOneFiveParam O) =
      algebraMap (cuspBase₁ O) (Localization.Away (cuspParam₁ O)) (cuspParam₁ O) := by
    dsimp only [yOneFiveEquivLoc₁, yOneFiveParam]
    exact locAwayDoubleEquiv_apply_algebraMap _ _ _ _ _ _ (Polynomial.X : Polynomial O)
  dsimp only [WeierstrassCurve.tateNormalForm, cuspCurve₁]
  ext <;> simp [hb]

lemma cuspCurve₂_map_eq (O : Type) [CommRing O] :
    (WeierstrassCurve.tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).map
        (yOneFiveEquivLoc₂ O : yOneFiveRing O →+* Localization.Away (cuspParam₂ O)) =
      (cuspCurve₂ O).map (algebraMap (cuspBase₂ O) (Localization.Away (cuspParam₂ O))) := by
  have hb : (yOneFiveEquivLoc₂ O) (yOneFiveParam O) =
      algebraMap (cuspBase₂ O) (Localization.Away (cuspParam₂ O))
        (algebraMap (Polynomial O) (cuspBase₂ O) Polynomial.X) := by
    dsimp only [yOneFiveEquivLoc₂, yOneFiveParam]
    exact locAwayDoubleEquiv_apply_algebraMap _ _ _ _ _ _ (Polynomial.X : Polynomial O)
  dsimp only [WeierstrassCurve.tateNormalForm, cuspCurve₂]
  ext <;> simp [hb]

lemma cuspCurve₃_eq_variableChange (O : Type) [CommRing O] :
    let L₃ := Localization.Away (cuspParam₃ O)
    let u_s : L₃ˣ := (IsLocalization.Away.algebraMap_isUnit (S := L₃) (cuspParam₃ O)).unit
    let C₃ : WeierstrassCurve.VariableChange L₃ := ⟨u_s⁻¹, 0, 0, 0⟩
    C₃ • ((WeierstrassCurve.tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).map
        (yOneFiveEquivLoc₃ O : yOneFiveRing O →+* L₃)) =
      (cuspCurve₃ O).map (algebraMap (cuspBase₃ O) L₃) := by
  intro L₃ u_s C₃
  let s : L₃ := algebraMap (cuspBase₃ O) L₃ (cuspParam₃ O)
  have hs_eq : (u_s : L₃) = s := rfl
  have hb : (yOneFiveEquivLoc₃ O) (yOneFiveParam O) = ((u_s⁻¹ : L₃ˣ) : L₃) := by
    change yOneFiveToLoc₃ O (yOneFiveParam O) = _; exact yOneFiveToLoc₃_param O
  have hsb : s * ((u_s⁻¹ : L₃ˣ) : L₃) = 1 := mul_comm _ s ▸ u_s.inv_mul
  rw [WeierstrassCurve.variableChange_def]
  dsimp only [WeierstrassCurve.tateNormalForm, cuspCurve₃]
  ext <;> simp [C₃, hb, hs_eq]
  · linear_combination hsb
  · linear_combination s * hsb
  · linear_combination s ^ 2 * hsb

end Lib.HilbertModularForms.Geometry.Classical.X1
