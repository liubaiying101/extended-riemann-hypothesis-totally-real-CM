module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.BaseHelpers
import Lib.HilbertModularForms.Geometry.Classical.X1.YOnePullbackHelpers
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# Surjectivity of `Y₁(5 * M')_B ⟶ Y₁(M')_B`

Proves `surjective_yOneForgetLeft`: when `5` and `M'` are invertible on `B` and `4 ≤ M'`,
`yOneForgetLeft B hM'4` is surjective on underlying topological spaces.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory WeierstrassCurve TauCeti
  TauCeti.AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Classical.X1

private lemma exists_five_div_torsion {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (W : WeierstrassCurve Ω) [W.IsElliptic] (M' : ℕ) (_hM'1 : 1 ≤ M')
    (h5Ω : ((5 : ℕ) : Ω) ≠ 0) (hM'Ω : (M' : Ω) ≠ 0)
    (P : W.toAffine.Point) (hPM' : (M' : ℤ) • P = 0) :
    ∃ Q : W.toAffine.Point, (5 : ℤ) • Q = P ∧ ((5 * M' : ℕ) : ℤ) • Q = 0 := by
  let G := AddSubgroup.torsionBy W.toAffine.Point ((5 * M' : ℕ) : ℤ)
  let H := AddSubgroup.torsionBy W.toAffine.Point (M' : ℤ)
  have h5M'Ω : (((5 * M' : ℕ) : ℤ) : Ω) ≠ 0 := by
    push_cast; exact mul_ne_zero h5Ω hM'Ω
  have hcardG : Nat.card G = (5 * M') ^ 2 := by
    have h := W.natCard_torsionBy (n := ((5 * M' : ℕ) : ℤ)) (by simpa using h5M'Ω)
    simpa [G, Int.natAbs_mul] using h
  have hcardH : Nat.card H = M' ^ 2 := by
    have h := W.natCard_torsionBy (n := (M' : ℤ)) (by simpa using hM'Ω)
    simpa [H] using h
  have _ : Finite G := Nat.finite_of_card_ne_zero (by rw [hcardG]; positivity)
  have _ : Finite H := Nat.finite_of_card_ne_zero (by rw [hcardH]; positivity)
  let φ : G →+ H :=
    { toFun := fun Q ↦ ⟨(5 : ℤ) • Q.1, by
        change (M' : ℤ) • ((5 : ℤ) • Q.1) = 0
        have hQ : ((5 * M' : ℕ) : ℤ) • Q.1 = 0 := Q.2
        rw [← mul_zsmul, mul_comm (M' : ℤ) 5]
        rw [Nat.cast_mul] at hQ
        exact hQ⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp) }
  let K₅ := AddSubgroup.torsionBy W.toAffine.Point (5 : ℤ)
  have hker_eq : φ.ker.toSubgroup ≃ K₅ :=
    { toFun := fun Q ↦ ⟨Q.1.1, by
        have h := ((AddMonoidHom.mem_ker (f := φ)).mp Q.2)
        exact congrArg Subtype.val h⟩
      invFun := fun Q ↦ ⟨⟨Q.1, by
        have hQ : (5 : ℤ) • Q.1 = 0 := Q.2
        change ((5 * M' : ℕ) : ℤ) • Q.1 = 0
        push_cast; rw [mul_comm (5 : ℤ) M', mul_zsmul, hQ, zsmul_zero]⟩,
        (AddMonoidHom.mem_ker (f := φ)).mpr (Subtype.ext Q.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcardK₅ : Nat.card K₅ = 25 := by
    have h := W.natCard_torsionBy (n := (5 : ℤ)) (by simpa using h5Ω)
    simpa [K₅] using h
  have hcard_ker : Nat.card φ.ker = 25 := (Nat.card_congr hker_eq).trans hcardK₅
  have hcard_rng : Nat.card φ.range = M' ^ 2 := by
    have hmul : Nat.card (G ⧸ φ.ker) * Nat.card φ.ker = Nat.card G := by
      have hi := AddSubgroup.card_mul_index φ.ker
      rw [mul_comm, φ.ker.index_eq_card] at hi
      exact hi
    have hq : Nat.card (G ⧸ φ.ker) = Nat.card φ.range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
    rw [hq, hcard_ker, hcardG] at hmul
    have h25 : 25 * Nat.card φ.range = 25 * (M' ^ 2) := by
      calc 25 * Nat.card φ.range = Nat.card φ.range * 25 := mul_comm _ _
        _ = (5 * M') ^ 2 := hmul
        _ = 25 * M' ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h25
  have hsurj : Function.Surjective φ := by
    have h_univ : (φ.range : Set H) = Set.univ := by
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ Set.finite_univ
      rw [Set.ncard_univ, Set.ncard_def, hcardH, ← hcard_rng]
      rfl
    intro y
    have hy : y ∈ (φ.range : Set H) := h_univ ▸ Set.mem_univ y
    exact hy
  obtain ⟨Q, hQ⟩ := hsurj ⟨P, hPM'⟩
  exact ⟨Q.1, congrArg Subtype.val hQ, Q.2⟩

private lemma exists_exactOrder_five_mul_of_exactOrder {Ω : Type} [Field Ω]
    [IsSepClosed Ω] (W : WeierstrassCurve Ω) [W.IsElliptic] (M' : ℕ) (hM'1 : 1 ≤ M')
    (h5Ω : ((5 : ℕ) : Ω) ≠ 0) (hM'Ω : (M' : Ω) ≠ 0)
    (P : W.toAffine.Point) (hPM' : (M' : ℤ) • P = 0)
    (hP_lt : ∀ k : ℕ, 0 < k → k < M' → (k : ℤ) • P ≠ 0) :
    ∃ R : W.toAffine.Point,
      (5 : ℤ) • R = P ∧ ((5 * M' : ℕ) : ℤ) • R = 0 ∧
        ∀ k : ℕ, 0 < k → k < 5 * M' → (k : ℤ) • R ≠ 0 := by
  have hordP : addOrderOf P = M' := by
    refine addOrderOf_eq_iff (by omega) |>.mpr ⟨by simpa using hPM', fun k hk hk0 ↦ ?_⟩
    simpa using hP_lt k hk0 hk
  by_cases h5M : 5 ∣ M'
  · obtain ⟨R, h5R, h5M'R⟩ := exists_five_div_torsion W M' hM'1 h5Ω hM'Ω P hPM'
    refine ⟨R, h5R, h5M'R, fun k hk0 hk5M' h0 ↦ ?_⟩
    have hdvd_k : addOrderOf R ∣ k := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simpa using h0)
    have hM'_dvd : M' ∣ addOrderOf R := by
      rw [← hordP, addOrderOf_dvd_iff_nsmul_eq_zero]
      have hR_ord : ((addOrderOf R : ℕ) : ℤ) • R = 0 := by simp
      change (addOrderOf R) • P = 0
      rw [show (addOrderOf R) • P = ((addOrderOf R : ℕ) : ℤ) • ((5 : ℤ) • R) by
        rw [h5R]; simp]
      rw [← mul_zsmul, mul_comm, mul_zsmul, hR_ord, zsmul_zero]
    obtain ⟨d', hd'⟩ := dvd_trans h5M hM'_dvd
    have hM'_dvd' : M' ∣ d' := by
      rw [← hordP, addOrderOf_dvd_iff_nsmul_eq_zero]
      have hR_ord : ((addOrderOf R : ℕ) : ℤ) • R = 0 := by simp
      rw [hd'] at hR_ord
      push_cast at hR_ord
      rw [mul_comm (5 : ℤ) _, mul_zsmul] at hR_ord
      have hR' : (d' : ℤ) • ((5 : ℤ) • R) = 0 := hR_ord
      rw [h5R] at hR'
      simpa using hR'
    have h5M'_dvd : 5 * M' ∣ addOrderOf R := by
      rw [hd']; exact Nat.mul_dvd_mul_left 5 hM'_dvd'
    have hle : 5 * M' ≤ k := Nat.le_of_dvd hk0 (dvd_trans h5M'_dvd hdvd_k)
    omega
  · have hcop : Nat.Coprime 5 M' := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5M
    have hab := Nat.gcd_eq_gcd_ab 5 M'
    rw [hcop, Nat.cast_one] at hab
    norm_num at hab
    let K₅ := AddSubgroup.torsionBy W.toAffine.Point (5 : ℤ)
    have hcardK₅ : Nat.card K₅ = 25 := by
      have h := W.natCard_torsionBy (n := (5 : ℤ)) (by simpa using h5Ω)
      simpa [K₅] using h
    have _ : Finite K₅ := Nat.finite_of_card_ne_zero (by rw [hcardK₅]; norm_num)
    have hQ₅_ex : ∃ Q₅ : K₅, Q₅ ≠ 0 := by
      by_contra h
      push Not at h
      have hsub : Subsingleton K₅ := ⟨fun a b ↦ (h a).trans (h b).symm⟩
      have := Fintype.ofFinite K₅
      have hle := Fintype.card_le_one_iff_subsingleton.mpr hsub
      rw [Nat.card_eq_fintype_card] at hcardK₅
      omega
    obtain ⟨Q₅, hQ₅_ne⟩ := hQ₅_ex
    have h5Q₅ : (5 : ℤ) • Q₅.1 = 0 := Q₅.2
    have hQ₅0 : Q₅.1 ≠ 0 := fun h0 ↦ hQ₅_ne (Subtype.ext h0)
    have hordQ₅ : addOrderOf Q₅.1 = 5 := by
      have h5Q₅' : 5 • Q₅.1 = 0 := by simp [← natCast_zsmul]
      have hd : addOrderOf Q₅.1 ∣ 5 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h5Q₅'
      rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ hd with h1 | h5
      · exfalso; apply hQ₅0
        rw [← one_nsmul Q₅.1, ← h1]
        exact addOrderOf_nsmul_eq_zero Q₅.1
      · exact h5
    let a : ℤ := Nat.gcdA 5 M'
    let b : ℤ := Nat.gcdB 5 M'
    let R : W.toAffine.Point := Q₅.1 + a • P
    have h5R : (5 : ℤ) • R = P := by
      dsimp only [R]
      rw [zsmul_add, h5Q₅, zero_add, ← mul_zsmul]
      have h1 : (5 : ℤ) * a = 1 - M' * b := by linarith
      rw [h1, sub_zsmul, one_zsmul, mul_comm (M' : ℤ) b, mul_zsmul, hPM', zsmul_zero]
      simp
    have h5M'R : ((5 * M' : ℕ) : ℤ) • R = 0 := by
      push_cast; rw [mul_comm (5 : ℤ) M', mul_zsmul, h5R, hPM']
    refine ⟨R, h5R, h5M'R, fun k hk0 hk5M' hkR ↦ ?_⟩
    have hM'_dvd : M' ∣ k := by
      rw [← hordP, addOrderOf_dvd_iff_nsmul_eq_zero]
      have hk5 : (5 : ℤ) • ((k : ℤ) • R) = 0 := by rw [hkR, zsmul_zero]
      rw [← mul_zsmul, mul_comm (5 : ℤ) k, mul_zsmul, h5R] at hk5
      simpa using hk5
    have h5_dvd : 5 ∣ k := by
      have hMk : ((M' : ℕ) : ℤ) • ((k : ℤ) • R) = 0 := by rw [hkR, zsmul_zero]
      have hM'R : (M' : ℤ) • R = (M' : ℤ) • Q₅.1 := by
        dsimp only [R]
        rw [zsmul_add, ← mul_zsmul, mul_comm (M' : ℤ) a, mul_zsmul, hPM', zsmul_zero, add_zero]
      rw [← mul_zsmul, mul_comm (M' : ℤ) k, mul_zsmul, hM'R, ← mul_zsmul] at hMk
      have hdvd_Mk : 5 ∣ M' * k := by
        rw [← hordQ₅, addOrderOf_dvd_iff_nsmul_eq_zero]
        simpa [mul_comm M' k, ← natCast_zsmul] using hMk
      exact hcop.dvd_of_dvd_mul_left hdvd_Mk
    have h5M'_dvd : 5 * M' ∣ k := hcop.mul_dvd_of_dvd_of_dvd h5_dvd hM'_dvd
    have hle : 5 * M' ≤ k := Nat.le_of_dvd hk0 h5M'_dvd
    omega

/-- `yOneForgetLeft B hM'4 : Y₁(5 * M')_B ⟶ Y₁(M')_B` is surjective when `5` and `M'` are
invertible on `B`. -/
theorem surjective_yOneForgetLeft (B : Scheme.{0}) {M' : ℕ} [NeZero M'] (hM'4 : 4 ≤ M')
    (hres5 : ∀ b : B, ((5 : ℕ) : B.residueField b) ≠ 0)
    (hresM' : ∀ b : B, (M' : B.residueField b) ≠ 0) :
    let : NeZero (5 * M') := neZero_five_mul M'
    Surjective (yOneForgetLeft B hM'4) := by
  let : NeZero (5 * M') := neZero_five_mul M'
  refine ⟨fun s ↦ ?_⟩
  let X := EllObj.yOne B M'
  let X₅ := EllObj.yOne B (5 * M')
  let κ := X.base.residueField s
  let Ω := AlgebraicClosure κ
  let pt : Spec (.of Ω) ⟶ X.base :=
    Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) ≫ X.base.fromSpecResidueField s
  have hpt_base : pt.base default = s := by
    dsimp only [pt]
    rw [Scheme.Hom.comp_apply]
    have hdef : (Spec.map (CommRingCat.ofHom (algebraMap κ Ω))).base default = default :=
      Subsingleton.elim _ _
    rw [hdef]
    exact X.base.fromSpecResidueField_apply s default
  let T_Ω := X.baseChangeFunctor.obj (Over.mk pt)
  let hT_hom := X.baseChangeFunctorHom (Over.mk pt)
  let k_U := hT_hom ≫ EllObj.yOneι B M'
  let e_base : T_Ω.base ≅ Spec (.of Ω) := eqToIso (EllObj.baseChangeFunctor_obj_base X (Over.mk pt))
  let f_U : Spec (.of Ω) ⟶ Spec (.of (ULift.{0} UniversalTate.Ring)) :=
    e_base.inv ≫ k_U.base ≫ prod.snd
  let φ : ULift.{0} UniversalTate.Ring →+* Ω := (Spec.preimage f_U).hom
  have hf_U_eq : Spec.map (CommRingCat.ofHom φ) = f_U := Spec.map_preimage f_U
  let W : WeierstrassCurve Ω := UniversalTate.curveULift.map φ
  have _ : W.IsElliptic := inferInstance
  let g_W_U : W.toEllipticCurveGeom.carrier ⟶ UniversalTate.curveGeom.{0}.carrier :=
    W.toEllipticCurveGeomIso.hom ≫ UniversalTate.curveULift.projModelBaseChange φ ≫
      (UniversalTate.curveULift.toEllipticCurveGeomIso).inv
  have hg_W_T_pb : IsPullback g_W_U W.toEllipticCurveGeom.structureMap
      UniversalTate.curveGeom.{0}.structureMap (e_base.inv ≫ k_U.base ≫ prod.snd) := by
    change IsPullback g_W_U W.toEllipticCurveGeom.structureMap
      UniversalTate.curveGeom.{0}.structureMap f_U
    rw [← hf_U_eq]
    exact UniversalTate.curveULift.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ
  have h0_W : W.toEllipticCurveGeom.zero ≫ g_W_U = f_U ≫ UniversalTate.curveGeom.{0}.zero := by
    rw [← hf_U_eq]
    exact UniversalTate.curveULift.zero_toEllipticCurveGeomIso_hom_projModelBaseChange φ
  let g_T_U : T_Ω.curve.carrier ⟶ UniversalTate.curveGeom.{0}.carrier :=
    k_U.total ≫ EllObj.prodCurveProj B UniversalTate.curveGeom.{0}
  have hg_T_U : IsPullback g_T_U T_Ω.curve.structureMap UniversalTate.curveGeom.{0}.structureMap
      (k_U.base ≫ prod.snd) :=
    k_U.isPullback.paste_horiz (EllObj.isPullback_prodCurveProj B UniversalTate.curveGeom.{0})
  have h0_T_U : T_Ω.curve.zero ≫ g_T_U = (k_U.base ≫ prod.snd) ≫ UniversalTate.curveGeom.{0}.zero := by
    dsimp only [g_T_U]
    rw [← Category.assoc, k_U.zero_total, Category.assoc,
      EllObj.zero_prodCurveProj B UniversalTate.curveGeom.{0}, ← Category.assoc]
  have hg_T_pb : IsPullback g_T_U (T_Ω.curve.structureMap ≫ e_base.hom)
      UniversalTate.curveGeom.{0}.structureMap (e_base.inv ≫ k_U.base ≫ prod.snd) := by
    refine IsPullback.of_iso hg_T_U (Iso.refl _) (Iso.refl _) e_base (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp
  let isoWT : W.toEllipticCurveGeom.carrier ≅ T_Ω.curve.carrier :=
    hg_W_T_pb.isoIsPullback _ _ hg_T_pb
  have hiso_fst : isoWT.hom ≫ g_T_U = g_W_U := hg_W_T_pb.isoIsPullback_hom_fst _ _ hg_T_pb
  have hiso_snd : isoWT.hom ≫ T_Ω.curve.structureMap ≫ e_base.hom =
      W.toEllipticCurveGeom.structureMap := hg_W_T_pb.isoIsPullback_hom_snd _ _ hg_T_pb
  have hiso_str : isoWT.hom ≫ T_Ω.curve.structureMap = W.toEllipticCurveGeom.structureMap ≫ e_base.inv := by
    rw [Iso.eq_comp_inv]; simpa [Category.assoc] using hiso_snd
  have hiso_zero : W.toEllipticCurveGeom.zero ≫ isoWT.hom = e_base.inv ≫ T_Ω.curve.zero := by
    refine hg_T_pb.hom_ext ?_ ?_
    · calc (W.toEllipticCurveGeom.zero ≫ isoWT.hom) ≫ g_T_U
          = W.toEllipticCurveGeom.zero ≫ g_W_U := by rw [Category.assoc, hiso_fst]
        _ = e_base.inv ≫ (k_U.base ≫ prod.snd) ≫ UniversalTate.curveGeom.zero := by
            rw [h0_W]; dsimp only [f_U]; simp only [Category.assoc]
        _ = e_base.inv ≫ T_Ω.curve.zero ≫ g_T_U := by rw [h0_T_U]
        _ = (e_base.inv ≫ T_Ω.curve.zero) ≫ g_T_U := (Category.assoc _ _ _).symm
    · simp only [Category.assoc, hiso_snd, W.toEllipticCurveGeom.zero_comp,
        T_Ω.curve.zero_comp_assoc, Iso.inv_hom_id]
  have hbase_inv : e_base.inv ≫ hT_hom.base = pt := by
    rw [EllObj.baseChangeFunctorHom_base]
    dsimp only [e_base]
    simp only [eqToIso.inv]
    rfl
  let W_obj : EllObj B :=
    { base := Spec (.of Ω)
      structureMap := pt ≫ X.structureMap
      curve := W.toEllipticCurveGeom }
  let e_WT_obj : W_obj ≅ T_Ω :=
    { hom :=
        { base := e_base.inv
          base_structureMap := by
            dsimp only [W_obj]
            rw [← hT_hom.base_structureMap, ← Category.assoc, hbase_inv]
          total := isoWT.hom
          isPullback := IsPullback.of_horiz_isIso ⟨hiso_str⟩
          zero_total := hiso_zero }
      inv :=
        { base := e_base.hom
          base_structureMap := by
            dsimp only [W_obj]
            rw [← hbase_inv, Category.assoc, Iso.hom_inv_id_assoc, hT_hom.base_structureMap]
          total := isoWT.inv
          isPullback := IsPullback.of_horiz_isIso ⟨by
            rw [Iso.inv_comp_eq, ← Category.assoc, hiso_str, Category.assoc, Iso.inv_hom_id,
              Category.comp_id]⟩
          zero_total := by
            rw [← cancel_mono isoWT.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
              Category.assoc, hiso_zero, ← Category.assoc, Iso.hom_inv_id, Category.id_comp] }
      hom_inv_id := EllObj.hom_ext (by simp)
      inv_hom_id := EllObj.hom_ext (by simp) }
  let P_T := EllipticCurveGeom.pointsPullback hT_hom.isPullback hT_hom.zero_total
    (EllObj.yOnePoint (B := B) (N := M'))
  let P_W : 𝟙_ (Over (Spec (.of Ω))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
    EllipticCurveGeom.pointsPullback e_WT_obj.hom.isPullback e_WT_obj.hom.zero_total P_T
  have hPW_ord : W.toEllipticCurveGeom.IsOfNaiveExactOrder P_W M' :=
    isOfNaiveExactOrder_pointsPullback_self _ _
      (isOfNaiveExactOrder_pointsPullback_self _ _ EllObj.isOfNaiveExactOrder_yOnePoint)
  let P₀ : W.toAffine.Point := (W.toEllipticCurveGeomPointsMulEquiv P_W).toAdd
  have hP₀_M' : (M' : ℤ) • P₀ = 0 := by
    have h1 : P_W ^ M' = 1 := (EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hPW_ord).1
    have h2 := congrArg (fun z ↦ (W.toEllipticCurveGeomPointsMulEquiv z).toAdd) h1
    simpa [P₀, map_pow, zpow_natCast] using h2
  have hP₀_lt : ∀ k : ℕ, 0 < k → k < M' → (k : ℤ) • P₀ ≠ 0 := by
    intro k hk0 hkM' hk
    have h1 : P_W ^ k = 1 := W.toEllipticCurveGeomPointsMulEquiv.injective (by
      apply Multiplicative.toAdd.injective
      simpa [P₀, map_pow] using hk)
    let pt₁ : ↥(𝟙_ (Over (Spec (.of Ω)))).left :=
      (CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (.of Ω))))).left.base
        (default : Spec (.of Ω))
    exact ((EllipticCurveGeom.isEmpty_equalizer_one_iff _).mp
      ((EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hPW_ord).2 k hk0 hkM'))
        pt₁ (congrArg (fun z ↦ z.left.base pt₁) h1)
  have h5Ω : ((5 : ℕ) : Ω) ≠ 0 := fun h0 ↦
    residueField_natCast_ne_zero B (pt ≫ X.structureMap) hres5 default (by
      have f : Ω →+* (Spec (.of Ω)).residueField default :=
        CommRingCat.Hom.hom (Spec.preimage ((Spec (.of Ω)).fromSpecResidueField default))
      calc ((5 : ℕ) : (Spec (.of Ω)).residueField default)
          = f ((5 : ℕ) : Ω) := (map_natCast f 5).symm
        _ = f 0 := congrArg f h0
        _ = 0 := map_zero f)
  have hM'Ω : (M' : Ω) ≠ 0 := fun h0 ↦
    residueField_natCast_ne_zero B (pt ≫ X.structureMap) hresM' default (by
      have f : Ω →+* (Spec (.of Ω)).residueField default :=
        CommRingCat.Hom.hom (Spec.preimage ((Spec (.of Ω)).fromSpecResidueField default))
      calc (M' : (Spec (.of Ω)).residueField default)
          = f (M' : Ω) := (map_natCast f M').symm
        _ = f 0 := congrArg f h0
        _ = 0 := map_zero f)
  obtain ⟨R₀, h5R₀, h5M'R₀, hR₀_lt⟩ :=
    exists_exactOrder_five_mul_of_exactOrder W M' (by omega) h5Ω hM'Ω P₀ hP₀_M' hP₀_lt
  let R_W : 𝟙_ (Over (Spec (.of Ω))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
    W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd R₀)
  have hRW_ord : W_obj.curve.IsOfNaiveExactOrder R_W (5 * M') := by
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq]
    have h_mul : orderOf (Multiplicative.ofAdd R₀) = 5 * M' := by
      refine orderOf_eq_iff (by positivity) |>.mpr ⟨?_, fun k hk hk0 ↦ ?_⟩
      · change Multiplicative.ofAdd (((5 * M' : ℕ) : ℤ) • R₀) = 1
        rw [h5M'R₀]; rfl
      · intro hk1
        exact hR₀_lt k hk0 hk
          (by simpa [toAdd_pow, toAdd_ofAdd, natCast_zsmul] using
            congrArg Multiplicative.toAdd hk1)
    simpa [W_obj, R_W, MulEquiv.orderOf_eq] using h_mul
  let k₅ : W_obj ⟶ X₅ :=
    Classical.choose (EllObj.existsUnique_hom_yOne (B := B) (N := 5 * M') (by omega) hRW_ord)
  have hk₅_pt : EllipticCurveGeom.pointsPullback (k₅ ≫ EllObj.yOneι B (5 * M')).isPullback
      (k₅ ≫ EllObj.yOneι B (5 * M')).zero_total (EllObj.universalTatePoint B) = R_W :=
    (Classical.choose_spec
      (EllObj.existsUnique_hom_yOne (B := B) (N := 5 * M') (by omega) hRW_ord)).1
  have hk₅_left : k₅ ≫ yOneForgetLeftObj B hM'4 = e_WT_obj.hom ≫ hT_hom := by
    refine (EllObj.existsUnique_hom_yOne (B := B) (N := M') hM'4 hPW_ord).unique ?_ ?_
    · rw [Category.assoc, EllipticCurveGeom.pointsPullback_comp
        (yOneForgetLeftObj B hM'4 ≫ EllObj.yOneι B M').isPullback
        (yOneForgetLeftObj B hM'4 ≫ EllObj.yOneι B M').zero_total
        k₅.isPullback k₅.zero_total (EllObj.universalTatePoint B),
        yOneForgetLeftObj_pullback B hM'4,
        (EllipticCurveGeom.pointsPullback k₅.isPullback k₅.zero_total).map_pow,
        pointsPullback_yOneι_eq_yOnePoint B (by omega : 4 ≤ 5 * M') k₅, hk₅_pt]
      apply W.toEllipticCurveGeomPointsMulEquiv.injective
      apply Multiplicative.toAdd.injective
      simp only [R_W, map_pow, MulEquiv.apply_symm_apply, toAdd_pow, toAdd_ofAdd]
      exact h5R₀
    · rw [← pointsPullback_yOneι_eq_yOnePoint B hM'4 (e_WT_obj.hom ≫ hT_hom),
        EllipticCurveGeom.pointsPullback_comp hT_hom.isPullback hT_hom.zero_total
          e_WT_obj.hom.isPullback e_WT_obj.hom.zero_total EllObj.yOnePoint]
  have hbase_eq : k₅.base ≫ yOneForgetLeft B hM'4 = pt := by
    have hb := congrArg EllObj.Hom.base hk₅_left
    change k₅.base ≫ yOneForgetLeft B hM'4 = e_WT_obj.hom.base ≫ hT_hom.base at hb
    exact hb.trans hbase_inv
  refine ⟨k₅.base default, ?_⟩
  rw [← Scheme.Hom.comp_apply, hbase_eq, hpt_base]

end Lib.HilbertModularForms.Geometry.Classical.X1
