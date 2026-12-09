module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferProduct
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.Existence
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferLocalConic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Away-from-`v₀` finite-adelic splitting isomorphism for `D_{v₀}`

Constructs `AwaySplitIso D v₀` (`quatAwaySubgroup D v₀ ≃* gl2AwaySubgroup v₀` as a homeomorphic
`MulEquiv` compatible with local splittings away from `v₀`) whenever `D` splits at every finite
place `w ≠ v₀`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

/-- Away-from-`v₀` adelic splitting isomorphism for a quaternion algebra split away from `v₀`. -/
structure AwaySplitIso (D : QuatAlg F) (v₀ : New.FinPlace F) where
  toMulEquiv : quatAwaySubgroup D v₀ ≃* gl2AwaySubgroup v₀
  localSplit : ∀ w : New.FinPlace F, w ≠ v₀ →
    D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)
  map_evalAt : ∀ (w : New.FinPlace F) (hw : w ≠ v₀) (g : quatAwaySubgroup D v₀),
    Matrix.GeneralLinearGroup.map (New.evalAt w) (toMulEquiv g).1 =
      Units.map (localSplit w hw).toMonoidHom (D.evalAt w g.1)
  isHomeomorph : IsHomeomorph toMulEquiv

private lemma exists_away_conic (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hsplit : ∀ w : New.FinPlace F, w ≠ v₀ → D.IsSplitAtFinPlace w) :
    ∃ x y : New.𝔸f F,
      New.evalAt v₀ x = 0 ∧ New.evalAt v₀ y = 0 ∧
      ∀ w : New.FinPlace F, w ≠ v₀ →
        algebraMap F (New.LocField w) D.a * (New.evalAt w x) ^ 2 +
          algebraMap F (New.LocField w) D.b * (New.evalAt w y) ^ 2 = 1 := by
  have hunit_ev (c : F) (hc : c ≠ 0) :
      ∀ᶠ w : New.FinPlace F in Filter.cofinite, Valued.v (algebraMap F (New.LocField w) c) = 1 := by
    filter_upwards [eventually_valued_coe_units_apply_eq_one (unitEmbedding (𝓞 F) F (Units.mk0 c hc))] with w hw
    have hcoe : ((unitEmbedding (𝓞 F) F (Units.mk0 c hc) : New.𝔸f F) w) =
        algebraMap F (New.LocField w) c := FiniteAdeleRing.algebraMap_apply (𝓞 F) F c w
    rwa [← hcoe]
  have hgood := (hunit_ev 2 two_ne_zero).and ((hunit_ev D.a D.ha).and (hunit_ev D.b D.hb))
  have hpair (w : New.FinPlace F) : ∃ p : New.LocField w × New.LocField w,
      (w = v₀ → p = (0, 0)) ∧
      (w ≠ v₀ → algebraMap F (New.LocField w) D.a * p.1 ^ 2 +
          algebraMap F (New.LocField w) D.b * p.2 ^ 2 = 1) ∧
      ((Valued.v (algebraMap F (New.LocField w) 2) = 1 ∧
          Valued.v (algebraMap F (New.LocField w) D.a) = 1 ∧
          Valued.v (algebraMap F (New.LocField w) D.b) = 1) →
        p.1 ∈ New.LocInt w ∧ p.2 ∈ New.LocInt w) := by
    by_cases hw : w = v₀
    · exact ⟨(0, 0), fun _ ↦ rfl, fun h ↦ absurd hw h, fun _ ↦ ⟨zero_mem _, zero_mem _⟩⟩
    · by_cases hv : Valued.v (algebraMap F (New.LocField w) 2) = 1 ∧
          Valued.v (algebraMap F (New.LocField w) D.a) = 1 ∧
          Valued.v (algebraMap F (New.LocField w) D.b) = 1
      · obtain ⟨x, y, hxy⟩ := exists_local_conic_int D w hv.1 hv.2.1 hv.2.2
        exact ⟨(x, y), fun h ↦ absurd h hw, fun _ ↦ hxy, fun _ ↦ ⟨x.property, y.property⟩⟩
      · obtain ⟨x₀, y₀, hxy₀⟩ := (D.isSplitAtFinPlace_iff w).mp (hsplit w hw)
        exact ⟨(x₀, y₀), fun h ↦ absurd h hw, fun _ ↦ hxy₀, fun hv' ↦ absurd hv' hv⟩
  choose p hp₀ hp₁ hp₂ using hpair
  refine ⟨⟨fun w ↦ (p w).1, hgood.mono fun w hw ↦ (hp₂ w hw).1⟩,
    ⟨fun w ↦ (p w).2, hgood.mono fun w hw ↦ (hp₂ w hw).2⟩,
    congrArg Prod.fst (hp₀ v₀ rfl), congrArg Prod.snd (hp₀ v₀ rfl), fun w hw ↦ hp₁ w hw⟩

/-- Constructs `AwaySplitIso D v₀` for any quaternion algebra `D` split at all finite places `w ≠ v₀`. -/
theorem exists_awaySplitIso_ramAt_one (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hsplit : ∀ w : New.FinPlace F, w ≠ v₀ → D.IsSplitAtFinPlace w) :
    Nonempty (AwaySplitIso D v₀) := by
  let _ := isTopologicalRing_adelicRing D
  obtain ⟨x, y, hxv, hyv, hxy_w⟩ := exists_away_conic D v₀ hsplit
  let a : New.𝔸f F := algebraMap F (New.𝔸f F) D.a
  let b : New.𝔸f F := algebraMap F (New.𝔸f F) D.b
  let ua := (D.ha.isUnit.map (algebraMap F (New.𝔸f F))).unit
  let ub := (D.hb.isUnit.map (algebraMap F (New.𝔸f F))).unit
  let u2 := (New.isUnit_natCast_finAdele (E := F) two_ne_zero).unit
  let half : New.𝔸f F := (u2⁻¹ : (New.𝔸f F)ˣ)
  let inv_ab : New.𝔸f F := ((ua * ub)⁻¹ : (New.𝔸f F)ˣ)
  have hcv (c : F) (w : New.FinPlace F) :
      New.evalAt w (algebraMap F (New.𝔸f F) c) = algebraMap F (New.LocField w) c :=
    FiniteAdeleRing.algebraMap_apply (𝓞 F) F c w
  let φ : ∀ (w : New.FinPlace F) (hw : w ≠ v₀),
      D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w) := fun w hw ↦
    quatSplitOfConic ((map_ne_zero _).mpr D.ha) ((map_ne_zero _).mpr D.hb) (hxy_w w hw)
  let toF (q : D.AdelicRing) : Matrix (Fin 2) (Fin 2) (New.𝔸f F) :=
    !![q.re + a * x * q.imI + b * y * q.imJ, a * b * (-y * q.imI + x * q.imJ + q.imK);
      -y * q.imI + x * q.imJ - q.imK, q.re - a * x * q.imI - b * y * q.imJ]
  let invF (M : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) : D.AdelicRing :=
    let u := (M 0 0 - M 1 1) * half
    let w := (M 0 1 * inv_ab + M 1 0) * half
    ⟨(M 0 0 + M 1 1) * half, x * u - b * y * w, y * u + a * x * w, (M 0 1 * inv_ab - M 1 0) * half⟩
  have htoF_w (w : New.FinPlace F) (hw : w ≠ v₀) (q : D.AdelicRing) :
      (toF q).map (New.evalAt w) = φ w hw (quatMap (New.evalAt w) q) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.map_apply, toF, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] <;> rfl
  have hinvF_w (w : New.FinPlace F) (hw : w ≠ v₀) (M : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) :
      quatMap (New.evalAt w) (invF M) = (φ w hw).symm (M.map (New.evalAt w)) := by
    have h2w : New.evalAt w half = (2 : New.LocField w)⁻¹ := by
      have h : New.evalAt w (2 : New.𝔸f F) * New.evalAt w half = 1 := by
        have h1 : (2 : New.𝔸f F) * half = 1 := by rw [← Nat.cast_ofNat]; exact u2.mul_inv
        simpa [map_mul] using congrArg (New.evalAt w) h1
      rw [show New.evalAt w (2 : New.𝔸f F) = 2 from map_ofNat _ 2] at h
      exact eq_inv_of_mul_eq_one_right h
    have habw : New.evalAt w inv_ab =
        (algebraMap F (New.LocField w) D.a * algebraMap F (New.LocField w) D.b)⁻¹ := by
      have h : a * b * inv_ab = 1 := by
        change (ua : New.𝔸f F) * (ub : New.𝔸f F) * inv_ab = 1
        rw [← Units.val_mul]; exact (ua * ub).mul_inv
      have h' := congrArg (New.evalAt w) h
      simp only [map_mul, map_one, a, b, hcv] at h'
      exact eq_inv_of_mul_eq_one_right h'
    apply (φ w hw).injective
    rw [(φ w hw).apply_symm_apply, ← htoF_w w hw]
    have hxy' : algebraMap F (New.LocField w) D.a * (New.evalAt w x) ^ 2 +
        algebraMap F (New.LocField w) D.b * (New.evalAt w y) ^ 2 = 1 := hxy_w w hw
    have hu2' : (2 : New.LocField w) * New.evalAt w half = 1 := by rw [h2w, mul_inv_cancel₀ two_ne_zero]
    have hab' : (algebraMap F (New.LocField w) D.a * algebraMap F (New.LocField w) D.b) *
        New.evalAt w inv_ab = 1 := by
      rw [habw, mul_inv_cancel₀ (mul_ne_zero ((map_ne_zero _).mpr D.ha) ((map_ne_zero _).mpr D.hb))]
    refine Matrix.ext fun i j ↦ ?_
    match i, j with
    | 0, 0 =>
      change New.evalAt w ((invF M).re + a * x * (invF M).imI + b * y * (invF M).imJ) =
        New.evalAt w (M 0 0)
      dsimp only [invF, a, b]
      simp only [map_add, map_sub, map_mul, hcv]
      linear_combination ((New.evalAt w (M 0 0) - New.evalAt w (M 1 1)) * New.evalAt w half) * hxy' +
        New.evalAt w (M 0 0) * hu2'
    | 0, 1 =>
      change New.evalAt w (a * b * (-y * (invF M).imI + x * (invF M).imJ + (invF M).imK)) =
        New.evalAt w (M 0 1)
      dsimp only [invF, a, b]
      simp only [map_add, map_sub, map_mul, map_neg, hcv]
      linear_combination (algebraMap F (New.LocField w) D.a * algebraMap F (New.LocField w) D.b) *
          ((New.evalAt w (M 0 1) * New.evalAt w inv_ab + New.evalAt w (M 1 0)) * New.evalAt w half) * hxy' +
        (algebraMap F (New.LocField w) D.a * algebraMap F (New.LocField w) D.b) *
          New.evalAt w (M 0 1) * New.evalAt w inv_ab * hu2' + New.evalAt w (M 0 1) * hab'
    | 1, 0 =>
      change New.evalAt w (-y * (invF M).imI + x * (invF M).imJ - (invF M).imK) =
        New.evalAt w (M 1 0)
      dsimp only [invF, a, b]
      simp only [map_add, map_sub, map_mul, map_neg, hcv]
      linear_combination ((New.evalAt w (M 0 1) * New.evalAt w inv_ab + New.evalAt w (M 1 0)) *
          New.evalAt w half) * hxy' + New.evalAt w (M 1 0) * hu2'
    | 1, 1 =>
      change New.evalAt w ((invF M).re - a * x * (invF M).imI - b * y * (invF M).imJ) =
        New.evalAt w (M 1 1)
      dsimp only [invF, a, b]
      simp only [map_add, map_sub, map_mul, hcv]
      linear_combination -((New.evalAt w (M 0 0) - New.evalAt w (M 1 1)) * New.evalAt w half) * hxy' +
        New.evalAt w (M 1 1) * hu2'
  have htoF_v₀ (q : D.AdelicRing) (hq : quatMap (New.evalAt v₀) q = 1) :
      (toF q).map (New.evalAt v₀) = 1 := by
    have hre : New.evalAt v₀ q.re = 1 := congrArg QuaternionAlgebra.re hq
    have hi : New.evalAt v₀ q.imI = 0 := congrArg QuaternionAlgebra.imI hq
    have hj : New.evalAt v₀ q.imJ = 0 := congrArg QuaternionAlgebra.imJ hq
    have hk : New.evalAt v₀ q.imK = 0 := congrArg QuaternionAlgebra.imK hq
    refine Matrix.ext fun i j ↦ ?_
    match i, j with
    | 0, 0 =>
      change New.evalAt v₀ (q.re + a * x * q.imI + b * y * q.imJ) = 1
      simp only [map_add, map_mul, hre, hi, hj, mul_zero, add_zero]
    | 0, 1 =>
      change New.evalAt v₀ (a * b * (-y * q.imI + x * q.imJ + q.imK)) = 0
      simp only [map_mul, map_add, hi, hj, hk, mul_zero, add_zero]
    | 1, 0 =>
      change New.evalAt v₀ (-y * q.imI + x * q.imJ - q.imK) = 0
      simp only [map_sub, map_add, map_mul, hi, hj, hk, mul_zero, add_zero, sub_zero]
    | 1, 1 =>
      change New.evalAt v₀ (q.re - a * x * q.imI - b * y * q.imJ) = 1
      simp only [map_sub, map_mul, hre, hi, hj, mul_zero, sub_zero]
  have hinvF_v₀ (M : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) (hM : M.map (New.evalAt v₀) = 1) :
      quatMap (New.evalAt v₀) (invF M) = 1 := by
    have h2v : New.evalAt v₀ half = (2 : New.LocField v₀)⁻¹ := by
      have h : New.evalAt v₀ (2 : New.𝔸f F) * New.evalAt v₀ half = 1 := by
        have h1 : (2 : New.𝔸f F) * half = 1 := by rw [← Nat.cast_ofNat]; exact u2.mul_inv
        simpa [map_mul] using congrArg (New.evalAt v₀) h1
      rw [show New.evalAt v₀ (2 : New.𝔸f F) = 2 from map_ofNat _ 2] at h
      exact eq_inv_of_mul_eq_one_right h
    have h00 : New.evalAt v₀ (M 0 0) = 1 := congrFun (congrFun hM 0) 0
    have h01 : New.evalAt v₀ (M 0 1) = 0 := congrFun (congrFun hM 0) 1
    have h10 : New.evalAt v₀ (M 1 0) = 0 := congrFun (congrFun hM 1) 0
    have h11 : New.evalAt v₀ (M 1 1) = 1 := congrFun (congrFun hM 1) 1
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · change New.evalAt v₀ ((M 0 0 + M 1 1) * half) = 1
      rw [map_mul, map_add, h00, h11, h2v, one_add_one_eq_two, mul_inv_cancel₀ two_ne_zero]
    · change New.evalAt v₀ (x * ((M 0 0 - M 1 1) * half) - b * y * ((M 0 1 * inv_ab + M 1 0) * half)) = 0
      simp only [map_sub, map_mul, hxv, hyv]; ring
    · change New.evalAt v₀ (y * ((M 0 0 - M 1 1) * half) + a * x * ((M 0 1 * inv_ab + M 1 0) * half)) = 0
      simp only [map_add, map_mul, hyv, hxv]; ring
    · change New.evalAt v₀ ((M 0 1 * inv_ab - M 1 0) * half) = 0
      rw [map_mul, map_sub, map_mul, h01, h10, zero_mul, sub_zero, zero_mul]
  have htoF_mul (p q : D.AdelicRing) (hp : quatMap (New.evalAt v₀) p = 1)
      (hq : quatMap (New.evalAt v₀) q = 1) : toF (p * q) = toF p * toF q := by
    refine New.matrix_ext_evalAt fun w ↦ ?_
    by_cases hw : w = v₀
    · subst hw; rw [Matrix.map_mul, htoF_v₀ (p * q) (by rw [map_mul, hp, hq, mul_one]),
        htoF_v₀ p hp, htoF_v₀ q hq, mul_one]
    · rw [Matrix.map_mul, htoF_w w hw, htoF_w w hw, htoF_w w hw, map_mul]; exact map_mul (φ w hw) _ _
  have hinvF_mul (M N : Matrix (Fin 2) (Fin 2) (New.𝔸f F))
      (hM : M.map (New.evalAt v₀) = 1) (hN : N.map (New.evalAt v₀) = 1) :
      invF (M * N) = invF M * invF N := by
    have hw_eq (w : New.FinPlace F) :
        quatMap (New.evalAt w) (invF (M * N)) = quatMap (New.evalAt w) (invF M * invF N) := by
      by_cases hw' : w = v₀
      · subst hw'; rw [map_mul, hinvF_v₀ (M * N) (by rw [Matrix.map_mul, hM, hN, mul_one]),
          hinvF_v₀ M hM, hinvF_v₀ N hN, mul_one]
      · rw [map_mul, hinvF_w w hw', hinvF_w w hw', hinvF_w w hw', Matrix.map_mul, map_mul]
        rfl
    refine QuaternionAlgebra.ext
      (by ext1 w; exact congrArg QuaternionAlgebra.re (hw_eq w))
      (by ext1 w; exact congrArg QuaternionAlgebra.imI (hw_eq w))
      (by ext1 w; exact congrArg QuaternionAlgebra.imJ (hw_eq w))
      (by ext1 w; exact congrArg QuaternionAlgebra.imK (hw_eq w))
  have hleft (q : D.AdelicRing) (hq : quatMap (New.evalAt v₀) q = 1) : invF (toF q) = q := by
    have hw_eq (w : New.FinPlace F) : quatMap (New.evalAt w) (invF (toF q)) = quatMap (New.evalAt w) q := by
      by_cases hw : w = v₀
      · subst hw; rw [hinvF_v₀ (toF q) (htoF_v₀ q hq), hq]
      · rw [hinvF_w w hw, htoF_w w hw]; exact (φ w hw).symm_apply_apply _
    refine QuaternionAlgebra.ext
      (by ext1 w; exact congrArg QuaternionAlgebra.re (hw_eq w))
      (by ext1 w; exact congrArg QuaternionAlgebra.imI (hw_eq w))
      (by ext1 w; exact congrArg QuaternionAlgebra.imJ (hw_eq w))
      (by ext1 w; exact congrArg QuaternionAlgebra.imK (hw_eq w))
  have hright (M : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) (hM : M.map (New.evalAt v₀) = 1) :
      toF (invF M) = M := New.matrix_ext_evalAt fun w ↦ by
    by_cases hw : w = v₀
    · subst hw; rw [htoF_v₀ (invF M) (hinvF_v₀ M hM), hM]
    · rw [htoF_w w hw, hinvF_w w hw]; exact (φ w hw).apply_symm_apply _
  have htoF_one : toF 1 = 1 := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [toF]
  have hinvF_one : invF 1 = 1 := by simpa [htoF_one] using hleft 1 (map_one _)
  let toU (q : quatAwaySubgroup D v₀) : gl2AwaySubgroup v₀ :=
    let hqi : quatMap (New.evalAt v₀) q.1.inv = 1 :=
      congrArg Units.val (show D.evalAt v₀ q.1⁻¹ = 1 by rw [map_inv, q.2, inv_one])
    ⟨⟨toF q.1.1, toF q.1.inv,
      by rw [← htoF_mul _ _ (congrArg Units.val q.2) hqi, q.1.val_inv, htoF_one],
      by rw [← htoF_mul _ _ hqi (congrArg Units.val q.2), q.1.inv_val, htoF_one]⟩,
      Units.ext (htoF_v₀ q.1.1 (congrArg Units.val q.2))⟩
  let invU (M : gl2AwaySubgroup v₀) : quatAwaySubgroup D v₀ :=
    let hMi : M.1.inv.map (New.evalAt v₀) = 1 :=
      congrArg Units.val (show Matrix.GeneralLinearGroup.map (New.evalAt v₀) M.1⁻¹ = 1 by
        rw [map_inv, M.2, inv_one])
    ⟨⟨invF M.1.1, invF M.1.inv,
      by rw [← hinvF_mul _ _ (congrArg Units.val M.2) hMi, M.1.val_inv, hinvF_one],
      by rw [← hinvF_mul _ _ hMi (congrArg Units.val M.2), M.1.inv_val, hinvF_one]⟩,
      Units.ext (hinvF_v₀ M.1.1 (congrArg Units.val M.2))⟩
  let eMul : quatAwaySubgroup D v₀ ≃* gl2AwaySubgroup v₀ :=
    { toFun := toU
      invFun := invU
      left_inv q := Subtype.ext (Units.ext (hleft q.1.1 (congrArg Units.val q.2)))
      right_inv M := Subtype.ext (Units.ext (hright M.1.1 (congrArg Units.val M.2)))
      map_mul' p q := Subtype.ext (Units.ext (htoF_mul p.1.1 q.1.1 (congrArg Units.val p.2) (congrArg Units.val q.2))) }
  obtain ⟨hre, himI, himJ, himK⟩ := continuous_iff_quat.mp (continuous_id : Continuous (id : D.AdelicRing → _))
  have hcont_to : Continuous toF := continuous_matrix fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp [toF] <;> fun_prop
  have hcont_inv : Continuous invF := by
    rw [continuous_iff_quat]
    exact ⟨by dsimp [invF]; fun_prop, by dsimp [invF]; fun_prop, by dsimp [invF]; fun_prop, by dsimp [invF]; fun_prop⟩
  refine ⟨⟨eMul, φ, fun w hw g ↦ Units.ext (htoF_w w hw g.1.1), ?_⟩⟩
  rw [isHomeomorph_iff_exists_inverse]
  exact ⟨Continuous.subtype_mk ((Units.continuous_iff (f := fun q : quatAwaySubgroup D v₀ ↦ (toU q).1)).mpr
      ⟨hcont_to.comp (Units.continuous_val.comp continuous_subtypeVal),
       hcont_to.comp (Units.continuous_val.comp (continuous_inv.comp continuous_subtypeVal))⟩) _,
    invU, fun q ↦ eMul.left_inv q, fun M ↦ eMul.right_inv M,
    Continuous.subtype_mk ((Units.continuous_iff (f := fun M : gl2AwaySubgroup v₀ ↦ (invU M).1)).mpr
      ⟨hcont_inv.comp (Units.continuous_val.comp continuous_subtypeVal),
       hcont_inv.comp (Units.continuous_val.comp (continuous_inv.comp continuous_subtypeVal))⟩) _⟩

end Lib.HilbertGalois.SJL