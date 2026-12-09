module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.BaseChangeYOne
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.FieldPoints
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Universal `Y₁(N)` Tate-Curve Ring Homomorphism and Injectivity

Given a field-valued `(W, P)` of exact order `N ≥ 4` over a `FractionRing O`-field `F`,
constructs `yOneHomOfExactOrder : yOneBaseRing K₀ N →+* F` sending `jUniv K₀ N ↦ W.j`, and proves
injectivity when `(W.j - 1728)⁻¹ = algebraMap (PowerSeries O) F (X ^ e * w)` with `e ≠ 0`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing PowerSeries TauCeti
open TauCeti.AlgebraicGeometry WeierstrassCurve

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section UniversalYOneHom

lemma k0ToFracPowO_inj (O : Type) [CommRing O] [IsDomain O] :
    Function.Injective ((algebraMap (PowerSeries O) (FractionRing (PowerSeries O))).comp
      (PowerSeries.C : O →+* PowerSeries O)) :=
  (IsFractionRing.injective (PowerSeries O) _).comp PowerSeries.C_injective

def k0ToFracPowO (O : Type) [CommRing O] [IsDomain O] :
    FractionRing O →+* FractionRing (PowerSeries O) :=
  IsFractionRing.lift (k0ToFracPowO_inj O)

lemma k0ToFracPowO_algebraMap (O : Type) [CommRing O] [IsDomain O] (r : O) :
    k0ToFracPowO O (algebraMap O (FractionRing O) r) =
      algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) (PowerSeries.C r) :=
  IsFractionRing.lift_algebraMap (k0ToFracPowO_inj O) r

lemma injective_k0ToFracPowO (O : Type) [CommRing O] [IsDomain O] :
    Function.Injective (k0ToFracPowO O) :=
  RingHom.injective (k0ToFracPowO O)

lemma baseChangeFracIso_algebraMap (O : Type) [CommRing O] [IsDomain O]
    [Algebra ℤ_[2] O] [CharZero O] {M' : ℕ} [NeZero M'] (hM'4 : 4 ≤ M')
    (hM' : IsUnit (M' : O)) [IsDomain (yOneBaseRing O M')] (y : yOneBaseRing O M') :
    let K₀ := FractionRing O
    have _ : IsDomain (yOneBaseRing K₀ M') := isIntegral_yOne_fracBase O hM'4
    baseChangeFracIso O hM'4 hM' (algebraMap (yOneBaseRing O M') (xOneField O M') y) =
      algebraMap (yOneBaseRing K₀ M') (xOneField K₀ M')
        (baseChangeYOneRingHom (algebraMap O K₀) hM'4 y) := by
  dsimp only [baseChangeFracIso]
  let K₀ := FractionRing O
  have _ : IsDomain (yOneBaseRing K₀ M') := isIntegral_yOne_fracBase O hM'4
  let φ := baseChangeYOneRingHom (algebraMap O K₀) hM'4
  let g : yOneBaseRing O M' →+* xOneField K₀ M' :=
    (algebraMap (yOneBaseRing K₀ M') (xOneField K₀ M')).comp φ
  have hg : Function.Injective g :=
    (IsFractionRing.injective _ _).comp (baseChangeYOneRingHom_frac_injective O hM'4 hM')
  exact IsFractionRing.lift_algebraMap (A := yOneBaseRing O M') (K := xOneField O M') (g := g) hg y

lemma j_eq_of_eq {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve F}
    [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) : W₁.j = W₂.j := by
  subst h; rfl

/-- A field-valued `(W, P)` of exact order `N ≥ 4` over a `K₀`-field `F` induces a `K₀`-algebra
homomorphism `yOneBaseRing K₀ N →+* F` sending `jUniv K₀ N` to `W.j`. -/
def yOneHomOfExactOrder {K₀ F : Type} [Field K₀] [Field F] [DecidableEq F]
    (φK : K₀ →+* F) {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (W : WeierstrassCurve F) [W.IsElliptic] (P : W.toAffine.Point)
    (hWP : (⟨W, P⟩ : PointedWeierstrassCurve F) ∈ PointedWeierstrassCurve.exactOrder F N) :
    { g : yOneBaseRing K₀ N →+* F //
      (∀ r : K₀, g (baseToYOneRingHom K₀ N r) = φK r) ∧
      g (jUniv K₀ N) = W.j } := by
  let coeffs := (⟨W, P⟩ : PointedWeierstrassCurve F).tateNormalFormCoeffs
  have hmem : coeffs ∈ PointedWeierstrassCurve.tateNormalFormExactOrder F N :=
    PointedWeierstrassCurve.tateNormalFormCoeffs_mem_tateNormalFormExactOrder hN hWP
  let p_y1 : Spec (.of F) ⟶ UniversalTate.yOne.{0} N :=
    (UniversalTate.yOnePointsEquiv F N).symm ⟨coeffs, hmem⟩
  let k_prod : Spec (.of F) ⟶ Spec (.of K₀) ⨯ UniversalTate.yOne.{0} N :=
    Limits.prod.lift (Spec.map (CommRingCat.ofHom φK)) p_y1
  let k_base : Spec (.of F) ⟶ (EllObj.yOne (Spec (.of K₀)) N).base :=
    k_prod ≫ (yOneBaseIsoProd (Spec (.of K₀)) hN).hom
  let g : yOneBaseRing K₀ N →+* F :=
    (k_base.appTop ≫ (Scheme.ΓSpecIso (.of F)).hom).hom
  refine ⟨g, fun r ↦ ?_, ?_⟩
  · have hcomp : k_base ≫ (EllObj.yOne (Spec (.of K₀)) N).structureMap =
        Spec.map (CommRingCat.ofHom φK) := by
      dsimp only [k_base, k_prod, yOneBaseIsoProd]
      rw [Category.assoc, (yOneObjIsoProd (Spec (.of K₀)) hN).hom.base_structureMap,
        Limits.prod.lift_fst]
    have happ : (Scheme.ΓSpecIso (.of K₀)).inv ≫
        (EllObj.yOne (Spec (.of K₀)) N).structureMap.appTop ≫ k_base.appTop =
        (Scheme.ΓSpecIso (.of K₀)).inv ≫ (Spec.map (CommRingCat.ofHom φK)).appTop := by
      rw [← Scheme.Hom.comp_appTop, hcomp]
    have h1 := congrArg (fun m : CommRingCat.of K₀ ⟶ CommRingCat.of F ↦ m.hom r)
      (congrArg (· ≫ (Scheme.ΓSpecIso (.of F)).hom) happ)
    have hlhs : ((Scheme.ΓSpecIso (.of K₀)).inv ≫
        (EllObj.yOne (Spec (.of K₀)) N).structureMap.appTop ≫ k_base.appTop ≫
          (Scheme.ΓSpecIso (.of F)).hom).hom r = g (baseToYOneRingHom K₀ N r) := rfl
    have hrhs : ((Scheme.ΓSpecIso (.of K₀)).inv ≫ (Spec.map (CommRingCat.ofHom φK)).appTop ≫
        (Scheme.ΓSpecIso (.of F)).hom).hom r = φK r := by
      have hspec : (Scheme.ΓSpecIso (.of K₀)).inv ≫ (Spec.map (CommRingCat.ofHom φK)).appTop =
          CommRingCat.ofHom φK ≫ (Scheme.ΓSpecIso (.of F)).inv := by
        simp
      rw [← Category.assoc, hspec, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl
    rw [Category.assoc, Category.assoc] at h1
    exact hlhs.symm.trans (h1.trans hrhs)
  · have hj1 : (yOneBaseIsoProd (Spec (.of K₀)) hN).hom.appTop (jUniv K₀ N) =
        (yOneProdObj (Spec (.of K₀)) N).curve.j :=
      EllipticCurveGeom.appTop_j_of_isPullback
        (yOneObjIsoProd (Spec (.of K₀)) hN).hom.isPullback
        (yOneObjIsoProd (Spec (.of K₀)) hN).hom.zero_total
    let g_X : (yOneProdObj (Spec (.of K₀)) N).curve.carrier ⟶
        UniversalTate.curveGeom.{0}.carrier :=
      EllObj.prodCurveProj (Spec (.of K₀)) (universalYOneCurve N) ≫ yOneProdProj N
    have hg_X : IsPullback g_X (yOneProdObj (Spec (.of K₀)) N).curve.structureMap
        UniversalTate.curveGeom.{0}.structureMap
        (Limits.prod.snd ≫ UniversalTate.yOneι.{0} N) :=
      (EllObj.isPullback_prodCurveProj _ _).paste_horiz (isPullback_yOneProdProj N)
    have h0_X : (yOneProdObj (Spec (.of K₀)) N).curve.zero ≫ g_X =
        (Limits.prod.snd ≫ UniversalTate.yOneι.{0} N) ≫ UniversalTate.curveGeom.{0}.zero := by
      dsimp only [g_X]
      rw [← Category.assoc, EllObj.zero_prodCurveProj, Category.assoc, zero_yOneProdProj,
        ← Category.assoc]
    have hj2 : (Limits.prod.snd ≫ UniversalTate.yOneι.{0} N).appTop UniversalTate.curveGeom.{0}.j =
        (yOneProdObj (Spec (.of K₀)) N).curve.j :=
      EllipticCurveGeom.appTop_j_of_isPullback hg_X h0_X
    let φU : ULift.{0} WeierstrassCurve.UniversalTate.Ring →+* F :=
      WeierstrassCurve.UniversalTate.liftULift
        (PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder hmem)
    have hspec : k_prod ≫ Limits.prod.snd ≫ UniversalTate.yOneι.{0} N =
        Spec.map (CommRingCat.ofHom φU) := by
      dsimp only [k_prod]
      rw [← Category.assoc, Limits.prod.lift_snd]
      exact UniversalTate.yOnePointsEquiv_symm_comp_yOneι ⟨coeffs, hmem⟩
    have hg_j : g (jUniv K₀ N) =
        ((Scheme.ΓSpecIso (.of F)).hom.hom)
          ((Spec.map (CommRingCat.ofHom φU)).appTop.hom UniversalTate.curveGeom.{0}.j) := by
      have happ_j : k_base.appTop (jUniv K₀ N) =
          (Spec.map (CommRingCat.ofHom φU)).appTop.hom UniversalTate.curveGeom.{0}.j := by
        dsimp only [k_base]
        rw [Scheme.Hom.comp_appTop]
        change k_prod.appTop.hom ((yOneBaseIsoProd (Spec (.of K₀)) hN).hom.appTop (jUniv K₀ N)) = _
        rw [hj1, ← hj2]
        change (k_prod ≫ Limits.prod.snd ≫ UniversalTate.yOneι.{0} N).appTop.hom
          UniversalTate.curveGeom.{0}.j = _
        rw [hspec]
      exact congrArg ((Scheme.ΓSpecIso (.of F)).hom.hom) happ_j
    have hcurve_j : UniversalTate.curveGeom.{0}.j =
        (Scheme.ΓSpecIso (.of (ULift.{0} WeierstrassCurve.UniversalTate.Ring))).inv.hom
          WeierstrassCurve.UniversalTate.curveULift.j :=
      WeierstrassCurve.j_toEllipticCurveGeom WeierstrassCurve.UniversalTate.curveULift
    have hnat : ((Scheme.ΓSpecIso (.of F)).hom.hom)
          ((Spec.map (CommRingCat.ofHom φU)).appTop.hom
            ((Scheme.ΓSpecIso (.of (ULift.{0} WeierstrassCurve.UniversalTate.Ring))).inv.hom
              WeierstrassCurve.UniversalTate.curveULift.j)) =
        φU WeierstrassCurve.UniversalTate.curveULift.j := by
      have hnat' : (Scheme.ΓSpecIso (.of (ULift.{0} WeierstrassCurve.UniversalTate.Ring))).inv ≫
          (Spec.map (CommRingCat.ofHom φU)).appTop ≫ (Scheme.ΓSpecIso (.of F)).hom =
          CommRingCat.ofHom φU := by
        rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φU),
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact congrArg (fun m : CommRingCat.of _ ⟶ CommRingCat.of F ↦
        m.hom WeierstrassCurve.UniversalTate.curveULift.j) hnat'
    have hmap_W : WeierstrassCurve.UniversalTate.curveULift.map φU =
        WeierstrassCurve.tateNormalForm coeffs.1 coeffs.2 := by
      simp [φU]
    have _ : (WeierstrassCurve.tateNormalForm coeffs.1 coeffs.2).IsElliptic :=
      ⟨PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder hmem⟩
    have hj_tnf : φU WeierstrassCurve.UniversalTate.curveULift.j =
        (WeierstrassCurve.tateNormalForm coeffs.1 coeffs.2).j := by
      rw [← WeierstrassCurve.map_j (W := WeierstrassCurve.UniversalTate.curveULift) (f := φU)]
      exact j_eq_of_eq hmap_W
    have hj_W : (WeierstrassCurve.tateNormalForm coeffs.1 coeffs.2).j = W.j := by
      obtain ⟨hb, C, hC⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm ⟨W, P⟩
        (nsmul_ne_zero_of_lt_addOrderOf two_ne_zero
          (((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hWP).2 ▸ by omega))
        (nsmul_ne_zero_of_lt_addOrderOf (by decide)
          (((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hWP).2 ▸ by omega))
      have hCw : C • W = WeierstrassCurve.tateNormalForm coeffs.1 coeffs.2 := by
        simpa [PointedWeierstrassCurve.tateNormalForm_def] using
          congrArg PointedWeierstrassCurve.curve hC
      exact (j_eq_of_eq hCw.symm).trans (W.variableChange_j C)
    rw [hg_j, hcurve_j, hnat, hj_tnf, hj_W]

lemma injective_yOneHom_of_jSub_inv (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[2] O] [CharZero O] {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    {e : ℕ} (he : e ≠ 0) (w : PowerSeries O)
    (g : yOneBaseRing (FractionRing O) N →+* FractionRing (PowerSeries O))
    (hgK : ∀ r : FractionRing O, g (baseToYOneRingHom (FractionRing O) N r) = k0ToFracPowO O r)
    (hgj : g (jUniv (FractionRing O) N) - 1728 ≠ 0)
    (hinv : (g (jUniv (FractionRing O) N) - 1728)⁻¹ =
      algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) (X ^ e * w)) :
    Function.Injective g := by
  classical
  let K₀ := FractionRing O
  have _ : IsDomain (yOneBaseRing K₀ N) := isIntegral_yOne_fracBase O hN
  let P := Polynomial K₀
  let ψN : P →+* yOneBaseRing K₀ N :=
    Polynomial.eval₂RingHom (baseToYOneRingHom K₀ N) (jUniv K₀ N - 1728)
  let ψN_F : P →+* FractionRing (PowerSeries O) :=
    Polynomial.eval₂RingHom (k0ToFracPowO O) (g (jUniv K₀ N) - 1728)
  have hcomp : g.comp ψN = ψN_F := by
    apply Polynomial.ringHom_ext
    · intro r; simp only [RingHom.comp_apply, ψN, ψN_F, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C]; exact hgK r
    · simp [ψN, ψN_F, map_sub, map_ofNat]
  have hinj_ψF : Function.Injective ψN_F := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    let d := p.natDegree
    let u := algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) (X ^ e * w)
    have hgu : (g (jUniv K₀ N) - 1728) * u = 1 := by
      dsimp only [u]; rw [← hinv, mul_inv_cancel₀ hgj]
    have hsum : ψN_F p = ∑ i ∈ Finset.range (d + 1),
        k0ToFracPowO O (p.coeff i) * (g (jUniv K₀ N) - 1728) ^ i := by
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    have hsum0 : ∑ i ∈ Finset.range (d + 1),
        k0ToFracPowO O (p.coeff i) * u ^ (d - i) = 0 := by
      have h0 : ψN_F p * u ^ d = 0 := by rw [hp, zero_mul]
      rw [hsum, Finset.sum_mul] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      symm
      calc k0ToFracPowO O (p.coeff i) * (g (jUniv K₀ N) - 1728) ^ i * u ^ d
          = k0ToFracPowO O (p.coeff i) * (g (jUniv K₀ N) - 1728) ^ i *
              (u ^ i * u ^ (d - i)) := by
            rw [← pow_add, Nat.add_sub_of_le hid]
        _ = k0ToFracPowO O (p.coeff i) * ((g (jUniv K₀ N) - 1728) * u) ^ i * u ^ (d - i) := by
            rw [mul_pow]; ring
        _ = k0ToFracPowO O (p.coeff i) * u ^ (d - i) := by rw [hgu, one_pow, mul_one]
    have hnum : ∀ i : ℕ, ∃ num den : O, den ≠ 0 ∧
        algebraMap O K₀ num / algebraMap O K₀ den = p.coeff i := fun i ↦ by
      obtain ⟨num, den, hden, heq⟩ := IsFractionRing.div_surjective (A := O) (p.coeff i)
      exact ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, heq⟩
    choose num den hden_ne heq_nd using hnum
    let c : O := ∏ j ∈ Finset.range (d + 1), den j
    let a : ℕ → O := fun i ↦ num i * ∏ j ∈ (Finset.range (d + 1)).erase i, den j
    have ha_eq : ∀ i ∈ Finset.range (d + 1),
        algebraMap O K₀ c * p.coeff i = algebraMap O K₀ (a i) := fun i hi ↦ by
      have hc_eq : c = (∏ j ∈ (Finset.range (d + 1)).erase i, den j) * den i := by
        rw [mul_comm]
        exact (Finset.mul_prod_erase (Finset.range (d + 1)) den hi).symm
      have hdi0 : algebraMap O K₀ (den i) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective O K₀)).mpr (hden_ne i)
      rw [hc_eq, map_mul, ← heq_nd i]
      dsimp only [a]
      rw [map_mul]
      field_simp [hdi0]
    have hclear : algebraMap (PowerSeries O) (FractionRing (PowerSeries O))
        (∑ i ∈ Finset.range (d + 1),
          PowerSeries.C (a i) * (X ^ e * w) ^ (d - i)) = 0 := by
      rw [map_sum]
      have h0 : k0ToFracPowO O (algebraMap O K₀ c) *
          (∑ i ∈ Finset.range (d + 1), k0ToFracPowO O (p.coeff i) * u ^ (d - i)) = 0 := by
        rw [hsum0, mul_zero]
      rw [Finset.mul_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hai := ha_eq i hi
      rw [map_mul, map_pow, ← mul_assoc, ← map_mul, ← k0ToFracPowO_algebraMap, ← hai, map_mul]
    have hps0 : ∑ i ∈ Finset.range (d + 1),
        PowerSeries.C (a i) * (X ^ e * w) ^ (d - i) = 0 :=
      IsFractionRing.injective (PowerSeries O) _ (hclear.trans (map_zero _).symm)
    have hcc := congrArg PowerSeries.constantCoeff hps0
    rw [map_zero, map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at hcc
    · simp only [Nat.sub_self, pow_zero, mul_one, constantCoeff_C] at hcc
      have had := ha_eq d (Finset.mem_range.mpr (Nat.lt_succ_self d))
      rw [hcc, map_zero] at had
      have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden_ne j
      have hKc0 : algebraMap O K₀ c ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective O K₀)).mpr hc0
      exact Polynomial.leadingCoeff_ne_zero.mpr hp0 ((mul_eq_zero.mp had).resolve_left hKc0)
    · intro i hi
      have hid : i < d := Finset.mem_range.mp hi
      have hsub_pos : 0 < d - i := Nat.sub_pos_of_lt hid
      simp [he, hsub_pos.ne']
  have hfin : ψN.Finite := ringHomFinite_yOneBase_over_jSub_field K₀ O (algebraMap O K₀) hN
  let _ : Algebra P (yOneBaseRing K₀ N) := ψN.toAlgebra
  have _ : Module.Finite P (yOneBaseRing K₀ N) := hfin
  have hint : Algebra.IsIntegral P (yOneBaseRing K₀ N) := Algebra.IsIntegral.of_finite P _
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro x hx
  by_contra hx0
  obtain ⟨Q, hQm, hQx⟩ := hint.isIntegral x
  let S : Set ℕ := {n : ℕ | ∃ f : Polynomial P, f ≠ 0 ∧ f.natDegree = n ∧ Polynomial.eval₂ ψN x f = 0}
  have hSne : S.Nonempty := ⟨Q.natDegree, Q, hQm.ne_zero, rfl, hQx⟩
  obtain ⟨f, hf0, _, hfx⟩ := Nat.find_spec hSne
  have hc0 : f.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.mpr h0
    have hq0 : q ≠ 0 := fun hq ↦ hf0 (by simp [hq])
    have hqx : Polynomial.eval₂ ψN x q = 0 := by
      have hmul : x * Polynomial.eval₂ ψN x q = 0 := by
        simpa [Polynomial.eval₂_mul, Polynomial.eval₂_X] using hfx
      exact (mul_eq_zero.mp hmul).resolve_left hx0
    have hlt : q.natDegree < Nat.find hSne := by
      have hqdeg : (Polynomial.X * q).natDegree = q.natDegree + 1 := Polynomial.natDegree_X_mul hq0
      omega
    exact Nat.find_min hSne hlt ⟨q, hq0, rfl, hqx⟩
  have h0 : ψN_F (f.coeff 0) = 0 := by
    have hfeval := congrArg g hfx
    rw [map_zero, Polynomial.hom_eval₂, hcomp, hx, Polynomial.eval₂_at_zero] at hfeval
    exact hfeval
  exact hc0 (hinj_ψF (h0.trans (map_zero ψN_F).symm))

lemma injective_poly_X_pow_mul_unit {k : Type*} [Field k] {e : ℕ} (he : e ≠ 0)
    (w : PowerSeries k) (hw : IsUnit w) :
    Function.Injective (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k)
      (X ^ e * w)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  let m := p.natTrailingDegree
  have hm : p.coeff m ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp0
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1),
      PowerSeries.C (p.coeff i) * (X ^ e * w) ^ i = 0 := by
    simpa [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range] using hp
  have hmle : m ≤ p.natDegree := Polynomial.natTrailingDegree_le_natDegree p
  have hcoeff := congrArg (PowerSeries.coeff (e * m)) hsum
  rw [map_zero, map_sum] at hcoeff
  have hterm : ∀ i ∈ Finset.range (p.natDegree + 1), i ≠ m →
      PowerSeries.coeff (e * m) (PowerSeries.C (p.coeff i) * (X ^ e * w) ^ i) = 0 := by
    intro i _ him
    by_cases him_lt : i < m
    · have hi0 : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_lt_natTrailingDegree him_lt
      simp [hi0]
    · have him_gt : m < i := lt_of_le_of_ne (Nat.le_of_not_lt him_lt) him.symm
      have he_lt : e * m < e * i := Nat.mul_lt_mul_of_pos_left him_gt (Nat.pos_of_ne_zero he)
      have heq : PowerSeries.C (p.coeff i) * (X ^ e * w) ^ i =
          X ^ (e * i) * (PowerSeries.C (p.coeff i) * w ^ i) := by
        rw [mul_pow, ← pow_mul]; ring
      rw [heq, PowerSeries.coeff_X_pow_mul']
      simp [not_le.mpr he_lt]
  rw [Finset.sum_eq_single m (fun i hi him ↦ hterm i hi him)
    (fun hm_nmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmle)) hm_nmem)] at hcoeff
  have hwm : PowerSeries.coeff (e * m) (PowerSeries.C (p.coeff m) * (X ^ e * w) ^ m) =
      p.coeff m * PowerSeries.constantCoeff w ^ m := by
    have heq : PowerSeries.C (p.coeff m) * (X ^ e * w) ^ m =
        X ^ (e * m) * (PowerSeries.C (p.coeff m) * w ^ m) := by
      rw [mul_pow, ← pow_mul]; ring
    rw [heq, PowerSeries.coeff_X_pow_mul']
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  rw [hwm] at hcoeff
  have hwc : PowerSeries.constantCoeff w ≠ 0 :=
    IsUnit.ne_zero (hw.map PowerSeries.constantCoeff)
  exact hm ((mul_eq_zero.mp hcoeff).resolve_right (pow_ne_zero m hwc))

end UniversalYOneHom

end Lib.HilbertModularForms.Geometry.Classical.X1
