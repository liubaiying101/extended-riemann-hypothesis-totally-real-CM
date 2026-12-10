module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.BaseHelpers
import Lib.HilbertModularForms.Geometry.Classical.X1.YOneModel
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.YOneForgetSurj
import Mathlib.Tactic.Lemma

/-!
# Ring Homomorphism `yOneForgetLeftRingHom` and `j`-Invariant on `Y₁(5)_O`

Defines `yOneForgetLeftRingHom` (injective by `surjective_yOneForgetLeft`), `jUniv`, and
proves the explicit polynomial identities for `c₄`, `c₆`, and `j - 1728` on `Y₁(5)_O`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial WeierstrassCurve
  TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section ForgetLeftRing

/-- Ring homomorphism `yOneBaseRing O M' →+* yOneBaseRing O (5 * M')` induced by `yOneForgetLeft`. -/
def yOneForgetLeftRingHom (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (hM'4 : 4 ≤ M') (_hM' : IsUnit (M' : O)) :
    letI := neZero_five_mul M'
    yOneBaseRing O M' →+* yOneBaseRing O (5 * M') :=
  (yOneForgetLeft (Spec (.of O)) hM'4).appTop.hom

lemma yOneForgetLeftRingHom_comp_base (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) (r : O) :
    let : NeZero (5 * M') := neZero_five_mul M'
    yOneForgetLeftRingHom O hM'4 hM' (baseToYOneRingHom O M' r) = baseToYOneRingHom O (5 * M') r := by
  let : NeZero (5 * M') := neZero_five_mul M'
  have hstr : yOneForgetLeft (Spec (.of O)) hM'4 ≫ (EllObj.yOne (Spec (.of O)) M').structureMap =
      (EllObj.yOne (Spec (.of O)) (5 * M')).structureMap :=
    (yOneForgetLeftObj (Spec (.of O)) hM'4).base_structureMap
  have hcomp : (Scheme.ΓSpecIso (.of O)).inv ≫ (EllObj.yOne (Spec (.of O)) (5 * M')).structureMap.appTop =
      ((Scheme.ΓSpecIso (.of O)).inv ≫ (EllObj.yOne (Spec (.of O)) M').structureMap.appTop) ≫
        (yOneForgetLeft (Spec (.of O)) hM'4).appTop := by
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, hstr]
  exact (congrArg (fun φ ↦ φ.hom r) hcomp).symm

lemma injective_yOneForgetLeftRingHom (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    [Algebra ℤ_[2] O] {M' : ℕ} [NeZero M'] (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')] :
    let : NeZero (5 * M') := neZero_five_mul M'
    Function.Injective (yOneForgetLeftRingHom O hM'4 hM') := by
  let : NeZero (5 * M') := neZero_five_mul M'
  let f := yOneForgetLeft (Spec (.of O)) hM'4
  have hsurj : Surjective f :=
    surjective_yOneForgetLeft (Spec (.of O)) hM'4
      (spec_residueField_ne_zero_of_isUnit (isUnit_five_padicInt O))
      (spec_residueField_ne_zero_of_isUnit hM')
  have h5M' : IsUnit ((5 * M' : ℕ) : O) := by
    push_cast; exact (isUnit_five_padicInt O).mul hM'
  have _ : IsAffine (EllObj.yOne (Spec (.of O)) M').base :=
    EllObj.isAffine_yOne_base _ M' (spec_residueField_ne_zero_of_isUnit hM')
  have _ : IsAffine (EllObj.yOne (Spec (.of O)) (5 * M')).base :=
    EllObj.isAffine_yOne_base _ (5 * M') (spec_residueField_ne_zero_of_isUnit h5M')
  let p₀ : (EllObj.yOne (Spec (.of O)) M').base :=
    (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨q₀, hq₀⟩ := f.surjective p₀
  let q_spec := (EllObj.yOne (Spec (.of O)) (5 * M')).base.isoSpec.hom q₀
  have h_comap : Ideal.comap (yOneForgetLeftRingHom O hM'4 hM') q_spec.asIdeal = ⊥ := by
    have hnat := Scheme.isoSpec_hom_naturality f
    have h1 := congrArg (· q₀) hnat
    simp only [Scheme.Hom.comp_apply] at h1
    rw [hq₀] at h1
    have h2 : (Spec.map f.appTop) q_spec = ⟨⊥, Ideal.isPrime_bot⟩ := by
      dsimp only [q_spec]; rw [h1]; dsimp only [p₀]
      change ((EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv ≫
          (EllObj.yOne (Spec (.of O)) M').base.isoSpec.hom) ⟨⊥, Ideal.isPrime_bot⟩ = _
      rw [Iso.inv_hom_id]; rfl
    exact congrArg PrimeSpectrum.asIdeal h2
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro x hx
  have hx_mem : x ∈ Ideal.comap (yOneForgetLeftRingHom O hM'4 hM') q_spec.asIdeal := by
    rw [Ideal.mem_comap, hx]; exact Ideal.zero_mem _
  rwa [h_comap, Ideal.mem_bot] at hx_mem

end ForgetLeftRing

section JInvariantYOneFive

/-- Universal `j`-invariant on `Y₁(N)_O`. -/
def jUniv (O : Type) [CommRing O] (N : ℕ) [NeZero N] : yOneBaseRing O N :=
  (EllObj.yOne (Spec (.of O)) N).curve.j

lemma yOneForgetLeftRingHom_jUniv (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let : NeZero (5 * M') := neZero_five_mul M'
    yOneForgetLeftRingHom O hM'4 hM' (jUniv O M') = jUniv O (5 * M') := by
  let : NeZero (5 * M') := neZero_five_mul M'
  let k := yOneForgetLeftObj (Spec (.of O)) hM'4
  exact EllipticCurveGeom.appTop_j_of_isPullback k.isPullback k.zero_total

lemma yOneFiveToYOneRingHom_j (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    yOneFiveToYOneRingHom O h5M hM'
        (tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).j =
      jUniv O M' := by
  let h5 := h5_unit O h5M hM'
  let e₅ := yOneFiveIso O h5
  let W₅ := tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)
  let S₅ := yOneFiveEllObj O
  let k_S₅ : S₅ ⟶ EllObj.yOne (Spec (.of O)) 5 :=
    (EllObj.existsUnique_hom_yOne (B := Spec (.of O)) (N := 5) (by omega)
      (isOfNaiveExactOrder_yOneFivePoint O)).choose
  have hinv_j : e₅.inv.appTop.hom ((EllObj.yOne (Spec (.of O)) 5).curve.j) = S₅.curve.j :=
    EllipticCurveGeom.appTop_j_of_isPullback k_S₅.isPullback k_S₅.zero_total
  have hS5_j : S₅.curve.j = (Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv W₅.j :=
    WeierstrassCurve.j_toEllipticCurveGeom W₅
  have hhom_j : (EllObj.yOne (Spec (.of O)) 5).curve.j =
      e₅.hom.appTop ((Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv W₅.j) := by
    have hcomp : e₅.inv.appTop ≫ e₅.hom.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
    calc (EllObj.yOne (Spec (.of O)) 5).curve.j
        = (e₅.inv.appTop ≫ e₅.hom.appTop) ((EllObj.yOne (Spec (.of O)) 5).curve.j) := by
          rw [hcomp]; rfl
      _ = e₅.hom.appTop (e₅.inv.appTop ((EllObj.yOne (Spec (.of O)) 5).curve.j)) := rfl
      _ = _ := by rw [hinv_j, hS5_j]
  let k₅M := yOneForgetFiveObj (Spec (.of O)) h5M
  have h5M_j : (yOneForgetFive (Spec (.of O)) h5M).appTop.hom
      ((EllObj.yOne (Spec (.of O)) 5).curve.j) = jUniv O M' :=
    EllipticCurveGeom.appTop_j_of_isPullback k₅M.isPullback k₅M.zero_total
  rw [← h5M_j, hhom_j]
  rfl

def c4FivePoly (O : Type) [CommRing O] : Polynomial O :=
  X ^ 4 + 12 * X ^ 3 + 14 * X ^ 2 - 12 * X + 1

def c6FivePoly (O : Type) [CommRing O] : Polynomial O :=
  -X ^ 6 - 18 * X ^ 5 - 75 * X ^ 4 - 75 * X ^ 2 + 18 * X - 1

lemma tateFive_c4 (O : Type) [CommRing O] :
    (tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).c₄ =
      algebraMap (Polynomial O) (yOneFiveRing O) (c4FivePoly O) := by
  rw [c4FivePoly, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃, tateNormalForm_a₄]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, yOneFiveParam]
  ring

lemma tateFive_c6 (O : Type) [CommRing O] :
    (tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).c₆ =
      algebraMap (Polynomial O) (yOneFiveRing O) (c6FivePoly O) := by
  rw [c6FivePoly, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃,
    tateNormalForm_a₄, tateNormalForm_a₆]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, yOneFiveParam]
  ring

lemma tateFive_mul_j (O : Type) [CommRing O] :
    (algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O)) *
        (tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).j =
      (algebraMap (Polynomial O) (yOneFiveRing O) (c4FivePoly O)) ^ 3 := by
  let W := tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)
  have hΔ : W.Δ = algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O) := by
    rw [yOneFiveDelta_eq]
    simp [yOneFivePoly, yOneFiveParam, map_ofNat]
  rw [← hΔ, ← tateFive_c4, WeierstrassCurve.j, ← mul_assoc, ← WeierstrassCurve.coe_Δ',
    Units.mul_inv, one_mul]

lemma tateFive_mul_j_sub_1728 (O : Type) [CommRing O] :
    (algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O)) *
        ((tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).j - 1728) =
      (algebraMap (Polynomial O) (yOneFiveRing O) (c6FivePoly O)) ^ 2 := by
  let W := tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)
  have h1728 : W.c₄ ^ 3 - W.c₆ ^ 2 =
      1728 * algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O) := by
    rw [tateFive_c4, tateFive_c6, ← map_pow, ← map_pow, ← map_sub]
    have hpoly : c4FivePoly O ^ 3 - c6FivePoly O ^ 2 = 1728 * (-yOneFivePoly O) := by
      simp only [c4FivePoly, c6FivePoly, yOneFivePoly]; ring
    rw [hpoly, map_mul]
    simp [map_ofNat]
  calc (algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O)) * (W.j - 1728)
      = (algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O)) * W.j -
          1728 * algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O) := by ring
    _ = W.c₄ ^ 3 - (W.c₄ ^ 3 - W.c₆ ^ 2) := by rw [tateFive_mul_j, ← tateFive_c4, ← h1728]
    _ = W.c₆ ^ 2 := by ring
    _ = (algebraMap (Polynomial O) (yOneFiveRing O) (c6FivePoly O)) ^ 2 := by rw [tateFive_c6]

end JInvariantYOneFive

end Lib.HilbertModularForms.Geometry.Classical.X1
