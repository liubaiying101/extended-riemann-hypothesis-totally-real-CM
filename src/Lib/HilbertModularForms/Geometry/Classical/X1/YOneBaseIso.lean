module

public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import Mathlib.Tactic.Lemma

/-!
# Base Change Isomorphism `B × Y₁(N) ≅ EllObj.yOne B N`

Proves for any base scheme `B : Scheme.{0}` and `N ≥ 4`:
1. `yOneObjIsoProd`: canonical isomorphism `EllObj.prodCurve B (universalYOneCurve N) ≅ EllObj.yOne B N`
   in `EllObj B` (inducing `yOneBaseIsoProd : B ⨯ UniversalTate.yOne.{0} N ≅ (EllObj.yOne B N).base`).
2. `isClosedImmersion_prod_map_yOneι`: whenever `N` is invertible on `B`,
   `Limits.prod.map (𝟙 B) (UniversalTate.yOneι N)` is a closed immersion.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Classical.X1

/-- Universal elliptic curve over `UniversalTate.yOne N`. -/
abbrev universalYOneCurve (N : ℕ) : EllipticCurveGeom (UniversalTate.yOne.{0} N) :=
  UniversalTate.curveGeom.{0}.baseChange (UniversalTate.yOneι N)

/-- Base-changed `Y₁(N)` object over `B` constructed as `B × UniversalTate.yOne N`. -/
abbrev yOneProdObj (B : Scheme.{0}) (N : ℕ) : EllObj B :=
  EllObj.prodCurve B (universalYOneCurve N)

noncomputable def yOneProdProj (N : ℕ) :
    (universalYOneCurve N).carrier ⟶ UniversalTate.curveGeom.{0}.carrier :=
  (UniversalTate.curveGeom.{0}.baseChangeIso (UniversalTate.yOneι N)).hom ≫ pullback.fst _ _

lemma isPullback_yOneProdProj (N : ℕ) :
    IsPullback (yOneProdProj N) (universalYOneCurve N).structureMap
      UniversalTate.curveGeom.{0}.structureMap (UniversalTate.yOneι N) :=
  UniversalTate.curveGeom.{0}.isPullback_baseChange (UniversalTate.yOneι N)

lemma zero_yOneProdProj (N : ℕ) :
    (universalYOneCurve N).zero ≫ yOneProdProj N =
      UniversalTate.yOneι N ≫ UniversalTate.curveGeom.{0}.zero := by
  simp [yOneProdProj]

noncomputable def yOneObjIsoProd (B : Scheme.{0}) {N : ℕ} [NeZero N] (hN : 4 ≤ N) :
    yOneProdObj B N ≅ EllObj.yOne B N := by
  let P_M := EllipticCurveGeom.pointsPullback
    (isPullback_yOneProdProj N) (zero_yOneProdProj N) UniversalTate.pointHom.{0}
  let P_X : 𝟙_ (Over (yOneProdObj B N).base) ⟶ Over.mk (yOneProdObj B N).curve.structureMap :=
    EllObj.prodCurvePoint B P_M
  let g_X : (yOneProdObj B N).curve.carrier ⟶ UniversalTate.curveGeom.{0}.carrier :=
    EllObj.prodCurveProj B (universalYOneCurve N) ≫ yOneProdProj N
  have hg_X : IsPullback g_X (yOneProdObj B N).curve.structureMap
      UniversalTate.curveGeom.{0}.structureMap (prod.snd ≫ UniversalTate.yOneι N) :=
    (EllObj.isPullback_prodCurveProj B (universalYOneCurve N)).paste_horiz
      (isPullback_yOneProdProj N)
  have h0_X : (yOneProdObj B N).curve.zero ≫ g_X =
      (prod.snd ≫ UniversalTate.yOneι N) ≫ UniversalTate.curveGeom.{0}.zero := by
    dsimp only [g_X]
    rw [← Category.assoc, EllObj.zero_prodCurveProj B (universalYOneCurve N), Category.assoc,
      zero_yOneProdProj N, ← Category.assoc]
  have hP_X : P_X.left ≫ g_X =
      (prod.snd ≫ UniversalTate.yOneι N) ≫ UniversalTate.pointHom.{0}.left := by
    dsimp only [P_X, g_X]
    rw [← Category.assoc, EllObj.prodCurvePoint_left_prodCurveProj, Category.assoc,
      EllipticCurveGeom.pointsPullback_left_comp, ← Category.assoc]
    rfl
  have hPX : (yOneProdObj B N).curve.IsOfNaiveExactOrder P_X N := by
    obtain ⟨hM, hlt⟩ := (EllipticCurveGeom.exists_yOne_iff (E := (yOneProdObj B N).curve)
      (P := P_X) hN).mp ⟨prod.snd, g_X, hg_X, h0_X, hP_X⟩
    exact EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mpr
      ⟨hM, fun k hk0 hkM ↦ (EllipticCurveGeom.isEmpty_equalizer_one_iff _).mpr (hlt k hk0 hkM)⟩
  let φ : yOneProdObj B N ⟶ EllObj.yOne B N :=
    Classical.choose (EllObj.existsUnique_hom_yOne hN hPX)
  have hφ : EllipticCurveGeom.pointsPullback (φ ≫ EllObj.yOneι B N).isPullback
      (φ ≫ EllObj.yOneι B N).zero_total (EllObj.universalTatePoint B) = P_X :=
    (Classical.choose_spec (EllObj.existsUnique_hom_yOne hN hPX)).1
  let Y := EllObj.yOne B N
  have hPY_ord := EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := N)
  have hPY_lt := (EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hPY_ord).2
  let hex := EllipticCurveGeom.existsUnique_yOne hN hPY_ord.pow_eq_one
    fun k hk0 hkM ↦ (EllipticCurveGeom.isEmpty_equalizer_one_iff _).mp (hPY_lt k hk0 hkM)
  let fg_Y := Classical.choose hex
  let f_Y := fg_Y.1; let g_Y := fg_Y.2
  have hgY : IsPullback g_Y Y.curve.structureMap UniversalTate.curveGeom.{0}.structureMap
      (f_Y ≫ UniversalTate.yOneι N) := (Classical.choose_spec hex).1.1
  have h0Y : Y.curve.zero ≫ g_Y =
      (f_Y ≫ UniversalTate.yOneι N) ≫ UniversalTate.curveGeom.{0}.zero :=
    (Classical.choose_spec hex).1.2.1
  have hPY : EllObj.yOnePoint.left ≫ g_Y =
      (f_Y ≫ UniversalTate.yOneι N) ≫ UniversalTate.pointHom.{0}.left :=
    (Classical.choose_spec hex).1.2.2
  let g_Y' : Y.curve.carrier ⟶ (universalYOneCurve N).carrier :=
    (isPullback_yOneProdProj N).lift g_Y (Y.curve.structureMap ≫ f_Y)
      (by rw [hgY.w, Category.assoc])
  have hgY' : IsPullback g_Y' Y.curve.structureMap (universalYOneCurve N).structureMap f_Y :=
    IsPullback.of_right (by simpa [g_Y'] using hgY)
      ((isPullback_yOneProdProj N).lift_snd _ _ _) (isPullback_yOneProdProj N)
  have h0Y' : Y.curve.zero ≫ g_Y' = f_Y ≫ (universalYOneCurve N).zero :=
    (isPullback_yOneProdProj N).hom_ext
      (by rw [Category.assoc, (isPullback_yOneProdProj N).lift_fst, h0Y]
          simp only [Category.assoc, zero_yOneProdProj N])
      (by simp [g_Y'])
  have hPY' : EllObj.yOnePoint.left ≫ g_Y' = f_Y ≫ P_M.left :=
    (isPullback_yOneProdProj N).hom_ext
      (by rw [Category.assoc, (isPullback_yOneProdProj N).lift_fst, hPY, Category.assoc,
            ← EllipticCurveGeom.pointsPullback_left_comp (isPullback_yOneProdProj N)
              (zero_yOneProdProj N) UniversalTate.pointHom.{0},
            Category.assoc])
      (by rw [Category.assoc, (isPullback_yOneProdProj N).lift_snd, ← Category.assoc]
          dsimp only [Y]
          simp [EllipticCurveGeom.left_comp_structureMap])
  let ψ : Y ⟶ yOneProdObj B N := (EllObj.homProdCurveEquiv Y).symm ⟨(f_Y, g_Y'), hgY', h0Y'⟩
  have hψ : EllipticCurveGeom.pointsPullback ψ.isPullback ψ.zero_total P_X = EllObj.yOnePoint := by
    dsimp only [P_X]
    refine (EllObj.pointsPullback_prodCurvePoint_eq_iff ψ P_M EllObj.yOnePoint).mpr ?_
    dsimp only [ψ]; rw [Equiv.apply_symm_apply]; exact hPY'
  let R := ModuliProblem.gammaOneNaiveRepresentableBy (B := B) hN
  have hpull_u {Z : EllObj B} (u : Z ⟶ Y) :
      EllipticCurveGeom.pointsPullback u.isPullback u.zero_total EllObj.yOnePoint =
      EllipticCurveGeom.pointsPullback (u ≫ EllObj.yOneι B N).isPullback
        (u ≫ EllObj.yOneι B N).zero_total (EllObj.universalTatePoint B) := by
    have h1 := congrArg (fun α ↦ (ModuliProblem.naiveLevelEquiv Z α).val (.ofAdd 1))
      (R.homEquiv_comp u (𝟙 Y))
    rw [Category.comp_id, ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv,
      ModuliProblem.naiveLevelEquiv_map, MonoidHom.comp_apply,
      ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id] at h1
    exact h1.symm
  have hψφ : ψ ≫ φ = 𝟙 Y := by
    refine (EllObj.existsUnique_hom_yOne hN hPY_ord).unique ?_ ?_
    · rw [← hpull_u (ψ ≫ φ)]
      have hcomp := EllipticCurveGeom.pointsPullback_comp φ.isPullback φ.zero_total
        ψ.isPullback ψ.zero_total EllObj.yOnePoint
      rw [hpull_u φ, hφ, hψ] at hcomp; exact hcomp
    · rw [← hpull_u (𝟙 Y), EllipticCurveGeom.pointsPullback_id]
  have hφψ : φ ≫ ψ = 𝟙 (yOneProdObj B N) := by
    have hpt : EllipticCurveGeom.pointsPullback (φ ≫ ψ).isPullback (φ ≫ ψ).zero_total P_X = P_X := by
      have hcomp := EllipticCurveGeom.pointsPullback_comp ψ.isPullback ψ.zero_total
        φ.isPullback φ.zero_total P_X
      rw [hψ, hpull_u φ, hφ] at hcomp; exact hcomp
    have hcomp := (EllipticCurveGeom.eq_pointsPullback_iff (φ ≫ ψ).isPullback (φ ≫ ψ).zero_total).mp hpt.symm
    let fg₁ : ((yOneProdObj B N).base ⟶ UniversalTate.yOne N) ×
        ((yOneProdObj B N).curve.carrier ⟶ UniversalTate.curveGeom.{0}.carrier) :=
      ((φ ≫ ψ).base ≫ prod.snd, (φ ≫ ψ).total ≫ g_X)
    let fg₂ : ((yOneProdObj B N).base ⟶ UniversalTate.yOne N) ×
        ((yOneProdObj B N).curve.carrier ⟶ UniversalTate.curveGeom.{0}.carrier) :=
      (prod.snd, g_X)
    have hfg1 : IsPullback fg₁.2 (yOneProdObj B N).curve.structureMap UniversalTate.curveGeom.{0}.structureMap
          (fg₁.1 ≫ UniversalTate.yOneι N) ∧
        (yOneProdObj B N).curve.zero ≫ fg₁.2 =
          (fg₁.1 ≫ UniversalTate.yOneι N) ≫ UniversalTate.curveGeom.{0}.zero ∧
        P_X.left ≫ fg₁.2 = (fg₁.1 ≫ UniversalTate.yOneι N) ≫ UniversalTate.pointHom.{0}.left :=
      ⟨(φ ≫ ψ).isPullback.paste_horiz hg_X,
        by dsimp only [fg₁]; rw [Category.assoc, (φ ≫ ψ).zero_total_assoc, h0_X]
           simp only [Category.assoc],
        by dsimp only [fg₁]; rw [← Category.assoc, hcomp, Category.assoc, hP_X]
           simp only [Category.assoc]⟩
    have heq : fg₁ = fg₂ := (EllipticCurveGeom.existsUnique_yOne hN hPX.pow_eq_one
      (fun k hk0 hkM ↦ (EllipticCurveGeom.isEmpty_equalizer_one_iff _).mp
        ((EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hPX).2 k hk0 hkM))).unique
      hfg1 ⟨hg_X, h0_X, hP_X⟩
    have hfst : (φ ≫ ψ).base ≫ prod.snd = prod.snd := congrArg Prod.fst heq
    have hsnd : (φ ≫ ψ).total ≫ g_X = g_X := congrArg Prod.snd heq
    have hb : (φ ≫ ψ).base = 𝟙 (yOneProdObj B N).base := prod.hom_ext
      (by simpa using (φ ≫ ψ).base_structureMap) (by simpa using hfst)
    refine EllObj.hom_ext ?_
    refine (EllObj.isPullback_prodCurveProj B (universalYOneCurve N)).hom_ext
      ((isPullback_yOneProdProj N).hom_ext ?_ ?_) ?_
    · simpa [Category.assoc, g_X] using hsnd
    · rw [Category.assoc, Category.assoc, (EllObj.isPullback_prodCurveProj B (universalYOneCurve N)).w,
        ← Category.assoc, (φ ≫ ψ).total_structureMap, hb, Category.comp_id,
        EllObj.id_total, Category.id_comp]
    · rw [(φ ≫ ψ).total_structureMap, hb, Category.comp_id, EllObj.id_total, Category.id_comp]
  exact ⟨φ, ψ, hφψ, hψφ⟩

/-- Underlying scheme isomorphism `(B ⨯ UniversalTate.yOne N) ≅ (EllObj.yOne B N).base`. -/
def yOneBaseIsoProd (B : Scheme.{0}) {N : ℕ} [NeZero N] (hN : 4 ≤ N) :
    B ⨯ UniversalTate.yOne.{0} N ≅ (EllObj.yOne B N).base where
  hom := (yOneObjIsoProd B hN).hom.base
  inv := (yOneObjIsoProd B hN).inv.base
  hom_inv_id := by rw [← EllObj.comp_base, Iso.hom_inv_id, EllObj.id_base]
  inv_hom_id := by rw [← EllObj.comp_base, Iso.inv_hom_id, EllObj.id_base]

lemma mono_universalTate_yOneι (N : ℕ) : Mono (UniversalTate.yOneι.{0} N) := by
  rw [UniversalTate.yOneι_def]; infer_instance

lemma mono_prod_map_yOneι (B : Scheme.{0}) (N : ℕ) :
    Mono (Limits.prod.map (𝟙 B) (UniversalTate.yOneι.{0} N)) := by
  have := mono_universalTate_yOneι N
  refine ⟨fun f g h ↦ prod.hom_ext ?_ ?_⟩
  · have := congrArg (· ≫ prod.fst) h
    simpa [Category.assoc, Limits.prod.map_fst] using this
  · have := congrArg (· ≫ prod.snd) h
    rw [Category.assoc, Category.assoc, Limits.prod.map_snd] at this
    exact (cancel_mono (UniversalTate.yOneι.{0} N)).mp this

/-- Whenever `N` is invertible on `B`, `Limits.prod.map (𝟙 B) (UniversalTate.yOneι N)`
is a closed immersion. -/
theorem isClosedImmersion_prod_map_yOneι (B : Scheme.{0}) {N : ℕ} (hN : 4 ≤ N)
    (hres : ∀ b : B, (N : B.residueField b) ≠ 0) :
    IsClosedImmersion (Limits.prod.map (𝟙 B) (UniversalTate.yOneι.{0} N)) := by
  have : NeZero N := ⟨by omega⟩
  let S := (EllObj.universalTate B).base
  let E_S := (EllObj.universalTate B).curve
  let P_S := EllObj.prodCurvePoint B UniversalTate.pointHom.{0}
  let Z := EllipticCurveGeom.naiveExactOrderPreimage N P_S
  let ιZ : Z ⟶ S := EllipticCurveGeom.naiveExactOrderPreimageι N P_S
  have hS : ∀ s : S, (N : S.residueField s) ≠ 0 := fun s ↦ by
    have h1 := hres ((prod.fst : S ⟶ B) s)
    simpa [map_natCast] using
      ((prod.fst : S ⟶ B).residueFieldMap s).hom.injective.ne h1
  have : IsClosedImmersion ιZ :=
    EllipticCurveGeom.isClosedImmersion_naiveExactOrderPreimageι N P_S hS
  have : Mono (Limits.prod.map (𝟙 B) (UniversalTate.yOneι.{0} N)) := mono_prod_map_yOneι B N
  -- Map `B × UniversalTate.yOne N ⟶ Z`
  let P_M := EllipticCurveGeom.pointsPullback
    (isPullback_yOneProdProj N) (zero_yOneProdProj N) UniversalTate.pointHom.{0}
  let P_X : 𝟙_ (Over (yOneProdObj B N).base) ⟶ Over.mk (yOneProdObj B N).curve.structureMap :=
    EllObj.prodCurvePoint B P_M
  let g_X : (yOneProdObj B N).curve.carrier ⟶ UniversalTate.curveGeom.{0}.carrier :=
    EllObj.prodCurveProj B (universalYOneCurve N) ≫ yOneProdProj N
  have hg_X : IsPullback g_X (yOneProdObj B N).curve.structureMap
      UniversalTate.curveGeom.{0}.structureMap (prod.snd ≫ UniversalTate.yOneι N) :=
    (EllObj.isPullback_prodCurveProj B (universalYOneCurve N)).paste_horiz
      (isPullback_yOneProdProj N)
  have h0_X : (yOneProdObj B N).curve.zero ≫ g_X =
      (prod.snd ≫ UniversalTate.yOneι N) ≫ UniversalTate.curveGeom.{0}.zero := by
    dsimp only [g_X]
    rw [← Category.assoc, EllObj.zero_prodCurveProj B (universalYOneCurve N), Category.assoc,
      zero_yOneProdProj N, ← Category.assoc]
  have hP_X : P_X.left ≫ g_X =
      (prod.snd ≫ UniversalTate.yOneι N) ≫ UniversalTate.pointHom.{0}.left := by
    dsimp only [P_X, g_X]
    rw [← Category.assoc, EllObj.prodCurvePoint_left_prodCurveProj, Category.assoc,
      EllipticCurveGeom.pointsPullback_left_comp, ← Category.assoc]
    rfl
  have hPX : (yOneProdObj B N).curve.IsOfNaiveExactOrder P_X N := by
    obtain ⟨hM, hlt⟩ := (EllipticCurveGeom.exists_yOne_iff (E := (yOneProdObj B N).curve)
      (P := P_X) hN).mp ⟨prod.snd, g_X, hg_X, h0_X, hP_X⟩
    exact EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mpr
      ⟨hM, fun k hk0 hkM ↦ (EllipticCurveGeom.isEmpty_equalizer_one_iff _).mpr (hlt k hk0 hkM)⟩
  let k₀ : yOneProdObj B N ⟶ EllObj.universalTate B :=
    (EllObj.homProdCurveEquiv (yOneProdObj B N)).symm
      ⟨(prod.snd ≫ UniversalTate.yOneι N, g_X), hg_X, h0_X⟩
  have hk₀_base : k₀.base = Limits.prod.map (𝟙 B) (UniversalTate.yOneι.{0} N) := by
    apply prod.hom_ext
    · rw [Limits.prod.map_fst, Category.comp_id]; exact k₀.base_structureMap
    · rw [Limits.prod.map_snd, ← EllObj.homProdCurveEquiv_apply_fst k₀]
      exact congrArg (fun x ↦ x.val.1)
        ((EllObj.homProdCurveEquiv (yOneProdObj B N)).apply_symm_apply
          ⟨(prod.snd ≫ UniversalTate.yOneι N, g_X), hg_X, h0_X⟩)
  have hk₀_P : P_X.left ≫ k₀.total = k₀.base ≫ P_S.left := by
    have h1 := ((EllObj.pointsPullback_prodCurvePoint_eq_iff k₀ UniversalTate.pointHom.{0} P_X).mpr
      (by dsimp only [k₀]; rw [Equiv.apply_symm_apply]; exact hP_X))
    exact (EllipticCurveGeom.eq_pointsPullback_iff k₀.isPullback k₀.zero_total).mp h1.symm
  obtain ⟨u, hu⟩ := (EllipticCurveGeom.exists_lift_naiveExactOrderPreimageι_iff N P_S
    (Z := Over.mk k₀.base)
    (x := EllipticCurveGeom.pointsBaseChangeEquiv k₀.isPullback k₀.zero_total P_X) (by
      rw [EllipticCurveGeom.pointsBaseChangeEquiv_left, hk₀_P]; simp only [Over.mk_hom])).mpr
    ((EllipticCurveGeom.isOfNaiveExactOrder_pointsBaseChangeEquiv_iff _ _).mpr hPX)
  -- Map `Z ⟶ B × UniversalTate.yOne N`
  let E_Z := E_S.baseChange ιZ
  let proj_Z : E_Z.carrier ⟶ E_S.carrier := (E_S.baseChangeIso ιZ).hom ≫ pullback.fst _ _
  have hg_EZ : IsPullback proj_Z E_Z.structureMap E_S.structureMap ιZ := E_S.isPullback_baseChange ιZ
  have h0_EZ : E_Z.zero ≫ proj_Z = ιZ ≫ E_S.zero := by simp [E_Z, proj_Z]
  let g_Z : E_Z.carrier ⟶ UniversalTate.curveGeom.{0}.carrier :=
    proj_Z ≫ EllObj.prodCurveProj B UniversalTate.curveGeom.{0}
  have hg_Z : IsPullback g_Z E_Z.structureMap UniversalTate.curveGeom.{0}.structureMap (ιZ ≫ prod.snd) :=
    hg_EZ.paste_horiz (EllObj.isPullback_prodCurveProj B UniversalTate.curveGeom.{0})
  have h0_Z : E_Z.zero ≫ g_Z = (ιZ ≫ prod.snd) ≫ UniversalTate.curveGeom.{0}.zero := by
    dsimp only [g_Z]
    rw [← Category.assoc, h0_EZ, Category.assoc, EllObj.zero_prodCurveProj, ← Category.assoc]
  let P_Z : 𝟙_ (Over Z) ⟶ Over.mk E_Z.structureMap :=
    EllipticCurveGeom.pointsPullback hg_EZ h0_EZ P_S
  have hP_Z_left : P_Z.left ≫ proj_Z = ιZ ≫ P_S.left := by
    dsimp only [P_Z]; rw [EllipticCurveGeom.pointsPullback_left_comp]
  have hP_Z : P_Z.left ≫ g_Z = (ιZ ≫ prod.snd) ≫ UniversalTate.pointHom.{0}.left := by
    dsimp only [g_Z]
    rw [← Category.assoc, hP_Z_left, Category.assoc,
      EllObj.prodCurvePoint_left_prodCurveProj, ← Category.assoc]
    rfl
  have hPZ : E_Z.IsOfNaiveExactOrder P_Z N := by
    rw [← EllipticCurveGeom.isOfNaiveExactOrder_pointsBaseChangeEquiv_iff hg_EZ h0_EZ]
    refine (EllipticCurveGeom.exists_lift_naiveExactOrderPreimageι_iff N P_S (Z := Over.mk ιZ)
      (x := EllipticCurveGeom.pointsBaseChangeEquiv hg_EZ h0_EZ P_Z) ?_).mp ⟨𝟙 Z, Category.id_comp ιZ⟩
    rw [EllipticCurveGeom.pointsBaseChangeEquiv_left, hP_Z_left]; simp only [Over.mk_hom]
  have hPZ_lt := (EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hPZ).2
  obtain ⟨f_Z, hf_Z⟩ := (EllipticCurveGeom.exists_comp_yOneι_eq_iff_of_isPullback hg_Z h0_Z hP_Z N).mpr
    ⟨hPZ.pow_eq_one, fun k hk0 hkN ↦ (EllipticCurveGeom.isEmpty_equalizer_one_iff _).mp
      (hPZ_lt k hk0 hkN)⟩
  let v : Z ⟶ (yOneProdObj B N).base := Limits.prod.lift (ιZ ≫ prod.fst) f_Z
  have hv : v ≫ Limits.prod.map (𝟙 B) (UniversalTate.yOneι.{0} N) = ιZ := by
    apply prod.hom_ext
    · rw [Category.assoc, Limits.prod.map_fst, Category.comp_id, Limits.prod.lift_fst]
    · rw [Category.assoc, Limits.prod.map_snd, ← Category.assoc, Limits.prod.lift_snd, hf_Z]
  have hu' : u ≫ ιZ = Limits.prod.map (𝟙 B) (UniversalTate.yOneι.{0} N) :=
    hu.trans ((Over.mk_hom _).trans hk₀_base)
  have huv : u ≫ v = 𝟙 _ := by
    rw [← cancel_mono (Limits.prod.map (𝟙 B) (UniversalTate.yOneι.{0} N)), Category.assoc, hv,
      Category.id_comp, hu']
  have hvu : v ≫ u = 𝟙 Z := by
    rw [← cancel_mono ιZ, Category.assoc, hu', hv, Category.id_comp]
  have : IsIso u := ⟨v, huv, hvu⟩
  have : IsClosedImmersion ιZ :=
    EllipticCurveGeom.isClosedImmersion_naiveExactOrderPreimageι N P_S hS
  rw [← hu']; infer_instance

end Lib.HilbertModularForms.Geometry.Classical.X1
