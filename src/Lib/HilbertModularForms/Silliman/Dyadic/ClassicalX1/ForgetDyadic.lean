module

public import Lib.HilbertModularForms.Geometry.Classical.X1.YOneBaseIso
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenCurve
public import Mathlib.Tactic.Bound
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspModuliBase
import Lib.HilbertModularForms.Geometry.Classical.X1.YOneModel
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenModel
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Coherent.Basic

/-!
# Dyadic Forgetful Map and Function Field Extension `FractionRing A₀ ↪ L`

For `(O, b, M')` with `K₀ := FractionRing O` and `N := 2 ^ b * M'`:
- constructs `baseChangeYOneRingHom : yOneBaseRing R N →+* yOneBaseRing S N` from `yOne_isPullback_of_ringHom`,
- identifies `fracBaseChangeIso : xOneField O M' ≃+* xOneField K₀ M'`,
- constructs `yOneForgetDyadicRingHom : yOneBaseRing K₀ M' →+* yOneBaseRing K₀ N` (`P ↦ P ^ 2^b`)
  and proves it is injective,
- defines `LOf O b M' := xOneField K₀ N` with `Algebra A₀ L`, `Algebra (FractionRing A₀) L`,
  `IsScalarTower A₀ (FractionRing A₀) L`, and `FiniteDimensional (FractionRing A₀) L`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section DyadicForget

lemma dyadicMul_neZero (b M' : ℕ) [NeZero M'] : NeZero (2 ^ b * M') :=
  ⟨Nat.mul_ne_zero (pow_ne_zero b (by norm_num)) (NeZero.ne M')⟩

lemma isOfNaiveExactOrder_pow_dyadic (B : Scheme.{0}) {b M' : ℕ} [NeZero M']
    (_hb : 1 ≤ b) (_hM'4 : 4 ≤ M') :
    let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
    (EllObj.yOne B (2 ^ b * M')).curve.IsOfNaiveExactOrder
      (EllObj.yOnePoint (B := B) (N := 2 ^ b * M') ^ (2 ^ b)) M' := by
  let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
  have hord := EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := 2 ^ b * M')
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt] at hord ⊢
  refine ⟨?_, fun k hk0 hkM ↦ ?_⟩
  · rw [← pow_mul]; exact hord.1
  · rw [← pow_mul]
    have hpos : 0 < 2 ^ b := pow_pos (by norm_num) b
    exact hord.2 (2 ^ b * k) (Nat.mul_pos hpos hk0) (Nat.mul_lt_mul_of_pos_left hkM hpos)

/-- Forgetful morphism `Y₁(2 ^ b * M')_B ⟶ Y₁(M')_B` classifying `P ^ (2 ^ b)`. -/
def yOneForgetDyadicObj (B : Scheme.{0}) {b M' : ℕ} [NeZero M']
    (hb : 1 ≤ b) (hM'4 : 4 ≤ M') :
    letI := dyadicMul_neZero b M'
    EllObj.yOne B (2 ^ b * M') ⟶ EllObj.yOne B M' :=
  letI := dyadicMul_neZero b M'
  Classical.choose (EllObj.existsUnique_hom_yOne hM'4 (isOfNaiveExactOrder_pow_dyadic B hb hM'4))

/-- Base-change ring hom `yOneBaseRing R N →+* yOneBaseRing S N` along `φ : R →+* S`. -/
def baseChangeYOneRingHom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) :
    yOneBaseRing R N →+* yOneBaseRing S N :=
  ((yOneBaseIsoProd (Spec (.of S)) hN).inv ≫
    Limits.prod.map (Spec.map (CommRingCat.ofHom φ)) (𝟙 (UniversalTate.yOne.{0} N)) ≫
    (yOneBaseIsoProd (Spec (.of R)) hN).hom).appTop.hom

lemma baseChangeYOneRingHom_comp_base {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) (r : R) :
    baseChangeYOneRingHom φ hN (baseToYOneRingHom R N r) = baseToYOneRingHom S N (φ r) := by
  have hp := yOne_isPullback_of_ringHom φ hN
  let p := (yOneBaseIsoProd (Spec (.of S)) hN).inv ≫
    Limits.prod.map (Spec.map (CommRingCat.ofHom φ)) (𝟙 (UniversalTate.yOne.{0} N)) ≫
    (yOneBaseIsoProd (Spec (.of R)) hN).hom
  have hnat : (Spec.map (CommRingCat.ofHom φ)).appTop =
      (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have happ : (EllObj.yOne (Spec (.of R)) N).structureMap.appTop ≫ p.appTop =
      (Spec.map (CommRingCat.ofHom φ)).appTop ≫
        (EllObj.yOne (Spec (.of S)) N).structureMap.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hp.w]
  rw [hnat] at happ
  have hcomp : ((Scheme.ΓSpecIso (.of R)).inv ≫ (EllObj.yOne (Spec (.of R)) N).structureMap.appTop) ≫
      p.appTop =
      CommRingCat.ofHom φ ≫
        ((Scheme.ΓSpecIso (.of S)).inv ≫ (EllObj.yOne (Spec (.of S)) N).structureMap.appTop) := by
    calc ((Scheme.ΓSpecIso (.of R)).inv ≫ (EllObj.yOne (Spec (.of R)) N).structureMap.appTop) ≫
          p.appTop
        = (Scheme.ΓSpecIso (.of R)).inv ≫
            ((EllObj.yOne (Spec (.of R)) N).structureMap.appTop ≫ p.appTop) := Category.assoc _ _ _
      _ = ((Scheme.ΓSpecIso (.of R)).inv ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫
            CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv ≫
            (EllObj.yOne (Spec (.of S)) N).structureMap.appTop := by
          rw [happ]; simp only [Category.assoc]
      _ = _ := by rw [Iso.inv_hom_id, Category.id_comp, ← Category.assoc]
  exact (congrArg (fun f : CommRingCat.of R ⟶ _ ↦ f.hom r) hcomp)

lemma baseChangeYOneRingHom_jUniv {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) :
    baseChangeYOneRingHom φ hN (jUniv R N) = jUniv S N := by
  obtain ⟨gR, hgR, h0R, _⟩ := yOneBase_pullback_universalTate (Spec (.of R)) hN
  obtain ⟨gS, hgS, h0S, _⟩ := yOneBase_pullback_universalTate (Spec (.of S)) hN
  let fR := (yOneBaseIsoProd (Spec (.of R)) hN).inv ≫ prod.snd ≫ UniversalTate.yOneι N
  let fS := (yOneBaseIsoProd (Spec (.of S)) hN).inv ≫ prod.snd ≫ UniversalTate.yOneι N
  let p := (yOneBaseIsoProd (Spec (.of S)) hN).inv ≫
    Limits.prod.map (Spec.map (CommRingCat.ofHom φ)) (𝟙 (UniversalTate.yOne.{0} N)) ≫
    (yOneBaseIsoProd (Spec (.of R)) hN).hom
  have hp_f : p ≫ fR = fS := by
    dsimp only [p, fR, fS]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Limits.prod.map_snd_assoc, Category.id_comp]
  have hR_j : fR.appTop.hom UniversalTate.curveGeom.{0}.j = jUniv R N :=
    EllipticCurveGeom.appTop_j_of_isPullback hgR h0R
  have hS_j : fS.appTop.hom UniversalTate.curveGeom.{0}.j = jUniv S N :=
    EllipticCurveGeom.appTop_j_of_isPullback hgS h0S
  calc baseChangeYOneRingHom φ hN (jUniv R N)
      = p.appTop.hom (fR.appTop.hom UniversalTate.curveGeom.{0}.j) := by rw [hR_j]; rfl
    _ = (p ≫ fR).appTop.hom UniversalTate.curveGeom.{0}.j := by
        rw [Scheme.Hom.comp_appTop]; rfl
    _ = fS.appTop.hom UniversalTate.curveGeom.{0}.j := by rw [hp_f]
    _ = jUniv S N := hS_j

/-- Forgetful ring hom `yOneBaseRing K₀ M' →+* yOneBaseRing K₀ (2 ^ b * M')` (`P ↦ P ^ 2^b`). -/
def yOneForgetDyadicRingHom (K₀ : Type) [Field K₀] [CharZero K₀] {b M' : ℕ} [NeZero M']
    (hb : 1 ≤ b) (hM'4 : 4 ≤ M') :
    letI := dyadicMul_neZero b M'
    yOneBaseRing K₀ M' →+* yOneBaseRing K₀ (2 ^ b * M') :=
  (yOneForgetDyadicObj (Spec (.of K₀)) hb hM'4).base.appTop.hom

lemma yOneForgetDyadicRingHom_comp_base (K₀ : Type) [Field K₀] [CharZero K₀]
    {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'4 : 4 ≤ M') (r : K₀) :
    let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
    yOneForgetDyadicRingHom K₀ hb hM'4 (baseToYOneRingHom K₀ M' r) =
      baseToYOneRingHom K₀ (2 ^ b * M') r := by
  let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
  have hstr : (yOneForgetDyadicObj (Spec (.of K₀)) hb hM'4).base ≫
      (EllObj.yOne (Spec (.of K₀)) M').structureMap =
      (EllObj.yOne (Spec (.of K₀)) (2 ^ b * M')).structureMap :=
    (yOneForgetDyadicObj (Spec (.of K₀)) hb hM'4).base_structureMap
  have hcomp : (Scheme.ΓSpecIso (.of K₀)).inv ≫
      (EllObj.yOne (Spec (.of K₀)) (2 ^ b * M')).structureMap.appTop =
      ((Scheme.ΓSpecIso (.of K₀)).inv ≫ (EllObj.yOne (Spec (.of K₀)) M').structureMap.appTop) ≫
        (yOneForgetDyadicObj (Spec (.of K₀)) hb hM'4).base.appTop := by
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, hstr]
  exact (congrArg (fun φ ↦ φ.hom r) hcomp).symm

lemma yOneForgetDyadicRingHom_jUniv (K₀ : Type) [Field K₀] [CharZero K₀]
    {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'4 : 4 ≤ M') :
    let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
    yOneForgetDyadicRingHom K₀ hb hM'4 (jUniv K₀ M') = jUniv K₀ (2 ^ b * M') := by
  let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
  let k := yOneForgetDyadicObj (Spec (.of K₀)) hb hM'4
  exact EllipticCurveGeom.appTop_j_of_isPullback k.isPullback k.zero_total

lemma injective_polyEval_jSub (K₀ : Type) [Field K₀] [CharZero K₀]
    (O : Type) [CommRing O] [IsDomain O] [Algebra ℤ_[2] O] (hO : O →+* K₀)
    {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) :
    Function.Injective (Polynomial.eval₂RingHom (baseToYOneRingHom K₀ N) (jUniv K₀ N - 1728)) := by
  let : Algebra ℤ_[2] K₀ := Algebra.compHom K₀ (hO.comp (algebraMap ℤ_[2] O))
  have _ : IsDomain (yOneBaseRing K₀ N) := by
    have _ : AlgebraicGeometry.IsIntegral (EllObj.yOne (Spec (.of K₀)) N).base :=
      isIntegral_yOne_field_charZero K₀ hN4
    exact inferInstance
  have hN : IsUnit (N : K₀) := (Nat.cast_ne_zero.mpr (NeZero.ne N)).isUnit
  have hinj := polyToXOneFieldGen_injective K₀ hN4 hN
  intro p q hpq
  apply hinj
  have hcompat : ∀ f : Polynomial K₀, polyToXOneFieldGen K₀ hN4 hN f =
      algebraMap (yOneBaseRing K₀ N) (xOneField K₀ N)
        (Polynomial.eval₂RingHom (baseToYOneRingHom K₀ N) (jUniv K₀ N - 1728) f) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
    | monomial n a =>
      have ha : algebraMap K₀ (xOneField K₀ N) a =
          algebraMap (yOneBaseRing K₀ N) (xOneField K₀ N) (baseToYOneRingHom K₀ N a) := rfl
      have hju : ((xOneGenCoord K₀ hN4 hN : (xOneField K₀ N)ˣ) : xOneField K₀ N) =
          algebraMap (yOneBaseRing K₀ N) (xOneField K₀ N) (jUniv K₀ N - 1728) :=
        xOneGenCoord_val K₀ hN4 hN
      simp only [polyToXOneFieldGen, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X, ha, hju]
  rw [hcompat p, hcompat q, hpq]

lemma ringHomFinite_yOneBase_over_jSub_field (K₀ : Type) [Field K₀] [CharZero K₀]
    (O : Type) [CommRing O] [IsDomain O] [Algebra ℤ_[2] O] (hO : O →+* K₀)
    {M' : ℕ} [NeZero M'] (hM'4 : 4 ≤ M') :
    (Polynomial.eval₂RingHom (baseToYOneRingHom K₀ M') (jUniv K₀ M' - 1728)).Finite := by
  classical
  let : Algebra ℤ_[2] K₀ := Algebra.compHom K₀ (hO.comp (algebraMap ℤ_[2] O))
  let : NeZero (5 * M') := neZero_five_mul M'
  have h5 : IsUnit (5 : K₀) := (by norm_num : (5 : K₀) ≠ 0).isUnit
  have hM' : IsUnit (M' : K₀) := (Nat.cast_ne_zero.mpr (NeZero.ne M')).isUnit
  have h5M' : IsUnit ((5 * M' : ℕ) : K₀) := by push_cast; exact h5.mul hM'
  have _ : IsDomain (yOneBaseRing K₀ M') := by
    have _ : AlgebraicGeometry.IsIntegral (EllObj.yOne (Spec (.of K₀)) M').base :=
      isIntegral_yOne_field_charZero K₀ hM'4
    exact inferInstance
  let φ : Polynomial K₀ →+* yOneBaseRing K₀ M' :=
    Polynomial.eval₂RingHom (baseToYOneRingHom K₀ M') (jUniv K₀ M' - 1728)
  let φ₅ : Polynomial K₀ →+* yOneFiveRing K₀ :=
    Polynomial.eval₂RingHom (algebraMap K₀ (yOneFiveRing K₀))
      ((WeierstrassCurve.tateNormalForm (1 + yOneFiveParam K₀) (yOneFiveParam K₀)).j - 1728)
  let ψ₅ : yOneFiveRing K₀ →+* yOneBaseRing K₀ (5 * M') :=
    yOneFiveToYOneRingHom K₀ (dvd_mul_right 5 M') h5M'
  have hfin5M' : ψ₅.Finite := yOneFiveToYOneRingHom_finite K₀ (dvd_mul_right 5 M') h5M'
  have hfin_comp : (ψ₅.comp φ₅).Finite :=
    hfin5M'.comp (ringHomFinite_yOneFive_over_jSub K₀ h5)
  have hcomp_eq : ψ₅.comp φ₅ = (yOneForgetLeftRingHom K₀ hM'4 hM').comp φ := by
    apply Polynomial.ringHom_ext
    · intro r
      change ψ₅ (φ₅ (C r)) = yOneForgetLeftRingHom K₀ hM'4 hM' (φ (C r))
      simp only [φ₅, φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [yOneFiveToYOneRingHom_comp_algebraMap, yOneForgetLeftRingHom_comp_base]
    · change ψ₅ (φ₅ X) = yOneForgetLeftRingHom K₀ hM'4 hM' (φ X)
      simp only [φ₅, φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [map_sub, map_sub, map_ofNat, map_ofNat, yOneFiveToYOneRingHom_j,
        yOneForgetLeftRingHom_jUniv]
  rw [hcomp_eq] at hfin_comp
  let _ : Algebra (Polynomial K₀) (yOneBaseRing K₀ M') := φ.toAlgebra
  let _ : Algebra (Polynomial K₀) (yOneBaseRing K₀ (5 * M')) :=
    ((yOneForgetLeftRingHom K₀ hM'4 hM').comp φ).toAlgebra
  have hfinB : Module.Finite (Polynomial K₀) (yOneBaseRing K₀ (5 * M')) := hfin_comp
  let g_lin : yOneBaseRing K₀ M' →ₗ[Polynomial K₀] yOneBaseRing K₀ (5 * M') :=
    { toFun := yOneForgetLeftRingHom K₀ hM'4 hM'
      map_add' := map_add _
      map_smul' := fun r a ↦ by
        change yOneForgetLeftRingHom K₀ hM'4 hM' (φ r * a) =
          ((yOneForgetLeftRingHom K₀ hM'4 hM').comp φ) r * yOneForgetLeftRingHom K₀ hM'4 hM' a
        rw [map_mul, RingHom.comp_apply] }
  exact Module.Finite.of_injective g_lin (injective_yOneForgetLeftRingHom K₀ hM'4 hM')

lemma injective_yOneForgetDyadicRingHom (K₀ : Type) [Field K₀] [CharZero K₀]
    (O : Type) [CommRing O] [IsDomain O] [Algebra ℤ_[2] O] (hO : O →+* K₀)
    {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'4 : 4 ≤ M') :
    let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
    Function.Injective (yOneForgetDyadicRingHom K₀ hb hM'4) := by
  classical
  let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
  have hN4 : 4 ≤ 2 ^ b * M' := Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
  have _ : IsDomain (yOneBaseRing K₀ M') := by
    have _ : AlgebraicGeometry.IsIntegral (EllObj.yOne (Spec (.of K₀)) M').base :=
      isIntegral_yOne_field_charZero K₀ hM'4
    exact inferInstance
  let φ := yOneForgetDyadicRingHom K₀ hb hM'4
  let ψM : Polynomial K₀ →+* yOneBaseRing K₀ M' :=
    Polynomial.eval₂RingHom (baseToYOneRingHom K₀ M') (jUniv K₀ M' - 1728)
  let ψN : Polynomial K₀ →+* yOneBaseRing K₀ (2 ^ b * M') :=
    Polynomial.eval₂RingHom (baseToYOneRingHom K₀ (2 ^ b * M')) (jUniv K₀ (2 ^ b * M') - 1728)
  have hcomp : φ.comp ψM = ψN := by
    apply Polynomial.ringHom_ext
    · intro r; simp [φ, ψM, ψN, yOneForgetDyadicRingHom_comp_base]
    · simp [φ, ψM, ψN, yOneForgetDyadicRingHom_jUniv, map_sub, map_ofNat]
  have hfin : ψM.Finite := ringHomFinite_yOneBase_over_jSub_field K₀ O hO hM'4
  let _ : Algebra (Polynomial K₀) (yOneBaseRing K₀ M') := ψM.toAlgebra
  have _ : Module.Finite (Polynomial K₀) (yOneBaseRing K₀ M') := hfin
  have hint : Algebra.IsIntegral (Polynomial K₀) (yOneBaseRing K₀ M') :=
    Algebra.IsIntegral.of_finite _ _
  have hinjψ : Function.Injective ψN := injective_polyEval_jSub K₀ O hO hN4
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro x hx
  by_contra hx0
  obtain ⟨P, hPm, hPx⟩ := hint.isIntegral x
  let S : Set ℕ := {n : ℕ | ∃ f : Polynomial (Polynomial K₀),
    f ≠ 0 ∧ f.natDegree = n ∧ Polynomial.eval₂ ψM x f = 0}
  have hSne : S.Nonempty := ⟨P.natDegree, P, hPm.ne_zero, rfl, hPx⟩
  let m := Nat.find hSne
  obtain ⟨f, hf0, hfdeg, hfx⟩ := Nat.find_spec hSne
  have hc0 : f.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr h0
    have hg0 : g ≠ 0 := fun hg ↦ hf0 (by simp [hg])
    have hgx : Polynomial.eval₂ ψM x g = 0 := by
      have hmul : x * Polynomial.eval₂ ψM x g = 0 := by
        simpa [Polynomial.eval₂_mul, Polynomial.eval₂_X] using hfx
      exact (mul_eq_zero.mp hmul).resolve_left hx0
    have hlt : g.natDegree < m := by
      have hgdeg : (Polynomial.X * g).natDegree = g.natDegree + 1 :=
        Polynomial.natDegree_X_mul hg0
      omega
    exact Nat.find_min hSne hlt ⟨g, hg0, rfl, hgx⟩
  have h0 : ψN (f.coeff 0) = 0 := by
    have hfeval := congrArg φ hfx
    rw [map_zero, Polynomial.hom_eval₂, hcomp, hx, Polynomial.eval₂_at_zero] at hfeval
    exact hfeval
  exact hc0 (hinjψ (h0.trans (map_zero ψN).symm))

end DyadicForget

section BaseFractionAndL

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable [Algebra ℤ_[2] O] [CharZero O]
variable {b M' : ℕ} [NeZero M']

omit [IsDiscreteValuationRing O] [Algebra ℤ_[2] O] in
lemma isIntegral_yOne_fracBase {N : ℕ} [NeZero N] (hN : 4 ≤ N) :
    IsDomain (yOneBaseRing (FractionRing O) N) := by
  have _ : AlgebraicGeometry.IsIntegral (EllObj.yOne (Spec (.of (FractionRing O))) N).base :=
    isIntegral_yOne_field_charZero (FractionRing O) hN
  exact inferInstance

/-- Field embedding `xOneField (FractionRing O) M' →+* xOneField (FractionRing O) (2 ^ b * M')`. -/
def fracForgetDyadicRingHom (hb : 1 ≤ b) (hM'4 : 4 ≤ M') :
    let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
    xOneField (FractionRing O) M' →+* xOneField (FractionRing O) (2 ^ b * M') :=
  let K₀ := FractionRing O
  let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
  have hN4 : 4 ≤ 2 ^ b * M' := Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
  have _ : IsDomain (yOneBaseRing K₀ M') := isIntegral_yOne_fracBase O hM'4
  have _ : IsDomain (yOneBaseRing K₀ (2 ^ b * M')) := isIntegral_yOne_fracBase O hN4
  let g : yOneBaseRing K₀ M' →+* xOneField K₀ (2 ^ b * M') :=
    (algebraMap (yOneBaseRing K₀ (2 ^ b * M')) (xOneField K₀ (2 ^ b * M'))).comp
      (yOneForgetDyadicRingHom K₀ hb hM'4)
  have hg : Function.Injective g :=
    (IsFractionRing.injective (yOneBaseRing K₀ (2 ^ b * M')) (xOneField K₀ (2 ^ b * M'))).comp
      (injective_yOneForgetDyadicRingHom K₀ O (algebraMap O K₀) hb hM'4)
  IsFractionRing.lift (A := yOneBaseRing K₀ M') (K := xOneField K₀ M') (g := g) hg

omit [IsDiscreteValuationRing O] in
lemma fracForgetDyadicRingHom_algebraMap (hb : 1 ≤ b) (hM'4 : 4 ≤ M')
    (y : yOneBaseRing (FractionRing O) M') :
    let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
    have _ : IsDomain (yOneBaseRing (FractionRing O) M') := isIntegral_yOne_fracBase O hM'4
    have _ : IsDomain (yOneBaseRing (FractionRing O) (2 ^ b * M')) :=
      isIntegral_yOne_fracBase O (Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b)))
    fracForgetDyadicRingHom O hb hM'4 (algebraMap _ (xOneField (FractionRing O) M') y) =
      algebraMap _ (xOneField (FractionRing O) (2 ^ b * M'))
        (yOneForgetDyadicRingHom (FractionRing O) hb hM'4 y) := by
  let K₀ := FractionRing O
  let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
  have hN4 : 4 ≤ 2 ^ b * M' := Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
  have _ : IsDomain (yOneBaseRing K₀ M') := isIntegral_yOne_fracBase O hM'4
  have _ : IsDomain (yOneBaseRing K₀ (2 ^ b * M')) := isIntegral_yOne_fracBase O hN4
  let g : yOneBaseRing K₀ M' →+* xOneField K₀ (2 ^ b * M') :=
    (algebraMap (yOneBaseRing K₀ (2 ^ b * M')) (xOneField K₀ (2 ^ b * M'))).comp
      (yOneForgetDyadicRingHom K₀ hb hM'4)
  have hg : Function.Injective g :=
    (IsFractionRing.injective (yOneBaseRing K₀ (2 ^ b * M')) (xOneField K₀ (2 ^ b * M'))).comp
      (injective_yOneForgetDyadicRingHom K₀ O (algebraMap O K₀) hb hM'4)
  exact IsFractionRing.lift_algebraMap (A := yOneBaseRing K₀ M') (K := xOneField K₀ M')
    (g := g) (hg := hg) y

end BaseFractionAndL

end Lib.HilbertModularForms.Geometry.Classical.X1
