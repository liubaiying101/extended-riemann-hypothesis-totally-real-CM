module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistZeroOverlapTop
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent

/-!
# Abstract Chartwise Twist Overlap Square (`g = 1`)

Proves `absChartTwist_overlap_sq` from `absChartTwist_overlap_top` and `absChartTwist_overlap_sq_core`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.SymmetricAlgebra
open scoped nonZeroDivisors TensorProduct

namespace Lib.HilbertModularForms.Silliman.DegreeOne
section AbstractTwistGluing
variable {R_base A_fin A_inf A_ov K : Type}
  [CommRing R_base] [CommRing A_fin] [IsDomain A_fin] [IsIntegrallyClosed A_fin]
  [CommRing A_inf] [IsDomain A_inf] [IsIntegrallyClosed A_inf]
  [CommRing A_ov] [IsDomain A_ov] [IsIntegrallyClosed A_ov]
  [Field K] [Algebra A_fin K] [IsFractionRing A_fin K] [Algebra A_inf K] [IsFractionRing A_inf K]
  [Algebra A_ov K] [IsFractionRing A_ov K] (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
  (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K) (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))] [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]

private lemma absChartTwist_overlap_sq_core {R_base A_ov : Type} [CommRing R_base] [CommRing A_ov]
    {X₀ X_q : Scheme.{0}} {A_q : Type} [CommRing A_q] (hX₀ : X₀ = Spec (.of A_ov)) (hX_q : X_q = Spec (.of A_q))
    (ν₀ : X₀ ⟶ projectiveLine R_base) (ν_q : X_q ⟶ projectiveLine R_base) (r : X₀ ⟶ X_q) (hw : r ≫ ν_q = ν₀) (n : ℕ)
    (D₀ D'₀ : X₀.Modules) (Dq D'q : X_q.Modules) [Dq.IsQuasicoherent]
    (dMap : Dq ⟶ (Scheme.Modules.pushforward r).obj D₀) (dMap' : D'q ⟶ (Scheme.Modules.pushforward r).obj D'₀)
    (φq : (Scheme.Modules.pullback ν_q).obj (𝒪_proj1 R_base (n : ℤ)).obj ⊗ Dq ≅ D'q)
    (φ₀ : (Scheme.Modules.pullback ν₀).obj (𝒪_proj1 R_base (n : ℤ)).obj ⊗ D₀ ≅ D'₀)
    (gen_q : Γ((Scheme.Modules.pullback ν_q).obj (𝒪_proj1 R_base (n : ℤ)).obj, ⊤))
    (hgen_bij : Function.Bijective (LinearMap.toSpanSingleton Γ(X_q, ⊤)
      Γ((Scheme.Modules.pullback ν_q).obj (𝒪_proj1 R_base (n : ℤ)).obj, ⊤) gen_q))
    (htop : ∀ x : Γ(Dq, ⊤),
      let L₀ := (Scheme.Modules.pullback ν₀).obj (𝒪_proj1 R_base (n : ℤ)).obj
      let l_iso := (Scheme.Modules.pullbackComp r ν_q).app (𝒪_proj1 R_base (n : ℤ)).obj ≪≫
        (Scheme.Modules.pullbackCongr hw).app (𝒪_proj1 R_base (n : ℤ)).obj
      let adj := Scheme.Modules.pullbackPushforwardAdjunction r
      let eL := (L₀.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r).symm).op).hom
      let eD := (D₀.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r).symm).op).hom
      let eD' := (D'₀.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r).symm).op).hom
      eD' (dMap'.app ⊤ (φq.hom.app ⊤ ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) _ Dq).hom (gen_q ⊗ₜ x)))) =
        φ₀.hom.app ⊤ ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L₀ D₀).hom
          (eL ((adj.homEquiv _ _ l_iso.hom).app ⊤ gen_q) ⊗ₜ eD (dMap.app ⊤ x)))) :
    let Lq := (Scheme.Modules.pullback ν_q).obj (𝒪_proj1 R_base (n : ℤ)).obj
    let l_iso := (Scheme.Modules.pullbackComp r ν_q).app (𝒪_proj1 R_base (n : ℤ)).obj ≪≫
      (Scheme.Modules.pullbackCongr hw).app (𝒪_proj1 R_base (n : ℤ)).obj
    let d_pb := ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _).symm dMap
    let d'_pb := ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _).symm dMap'
    (Scheme.Modules.pullback r).map φq.hom ≫ d'_pb =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback r) Lq Dq ≫ (l_iso.hom ⊗ₘ d_pb) ≫ φ₀.hom := by
  subst hX₀ hX_q
  intro Lq l_iso d_pb d'_pb; let adj := Scheme.Modules.pullbackPushforwardAdjunction r
  apply (adj.homEquiv _ _).injective; apply (Scheme.Modules.moduleSpecΓFunctor_map_bijective _ _).1
  refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
  let E₀ : FiniteLocallyFreeSheaf (projectiveLine R_base) :=
    (InvertibleSheaf.toFiniteLocallyFree (projectiveLine R_base)).obj (𝒪_proj1 R_base (n : ℤ))
  have _ : (𝒪_proj1 R_base (n : ℤ)).obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent (projectiveLine R_base)).obj E₀).property
  have _ : Lq.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback _ _
  let μp : Γ(Lq, ⊤) ⊗[Γ(Spec (.of A_q), ⊤)] Γ(Dq, ⊤) ≃ₗ[Γ(Spec (.of A_q), ⊤)] Γ(Lq ⊗ Dq, ⊤) :=
    LinearEquiv.ofBijective (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (X := Spec (.of A_q)) ⊤) Lq Dq).hom
      (Scheme.Modules.bijective_μ_sectionsFunctor Lq Dq (isAffineOpen_top _))
  let L₀ := (Scheme.Modules.pullback ν₀).obj (𝒪_proj1 R_base (n : ℤ)).obj
  let eD' := (D'₀.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r).symm).op).hom
  suffices hsec : ∀ s : Γ(Lq ⊗ Dq, ⊤),
      (adj.homEquiv _ _ ((Scheme.Modules.pullback r).map φq.hom ≫ d'_pb)).app ⊤ s =
        (adj.homEquiv _ _ (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback r) Lq Dq ≫
          (l_iso.hom ⊗ₘ d_pb) ≫ φ₀.hom)).app ⊤ s by
    exact ((Scheme.Modules.pushforward r).obj D'₀).moduleSpecΓAddEquiv.injective (by
      rw [Scheme.Modules.Hom.moduleSpecΓAddEquiv_naturality,
        Scheme.Modules.Hom.moduleSpecΓAddEquiv_naturality, hsec])
  intro s
  rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply, adj_homEquiv_δ, Equiv.apply_symm_apply,
    ← μp.apply_symm_apply s]
  generalize μp.symm s = t
  induction t using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  | tmul a x =>
    obtain ⟨c, rfl⟩ := hgen_bij.2 a
    rw [LinearMap.toSpanSingleton_apply, ← TensorProduct.smul_tmul', map_smul,
      Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
    congr 1
    let eL := (L₀.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r).symm).op).hom
    let eD := (D₀.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r).symm).op).hom
    refine (ConcreteCategory.bijective_of_isIso eD').1 ?_
    have hμ_nat : ((adj.homEquiv _ _ l_iso.hom ⊗ₘ dMap).app ⊤) (μp (gen_q ⊗ₜ x)) =
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (X := Spec (.of A_q)) ⊤)
          ((Scheme.Modules.pushforward r).obj L₀) ((Scheme.Modules.pushforward r).obj D₀)).hom
          (((adj.homEquiv _ _ l_iso.hom).app ⊤ gen_q) ⊗ₜ (dMap.app ⊤ x)) := by
      have h := (ConcreteCategory.congr_hom
        (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor (X := Spec (.of A_q)) ⊤)
          (adj.homEquiv _ _ l_iso.hom) dMap) (gen_q ⊗ₜ x)).symm
      exact h.trans (congrArg (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (X := Spec (.of A_q)) ⊤)
        ((Scheme.Modules.pushforward r).obj L₀) ((Scheme.Modules.pushforward r).obj D₀)).hom
        (TensorProduct.map_tmul _ _ gen_q x))
    have hμ_pf := pushforward_μ_app_top_tmul r L₀ D₀
      (eL ((adj.homEquiv _ _ l_iso.hom).app ⊤ gen_q)) (eD (dMap.app ⊤ x))
    have hinv_L := mapIso_eqToIso_cancel L₀ (Scheme.Hom.preimage_top r).symm ((adj.homEquiv _ _ l_iso.hom).app ⊤ gen_q)
    have hinv_D := mapIso_eqToIso_cancel D₀ (Scheme.Hom.preimage_top r).symm (dMap.app ⊤ x)
    dsimp only at hμ_pf; rw [hinv_L, hinv_D] at hμ_pf
    have hnat_φ := NatTrans.naturality_apply φ₀.hom.mapPresheaf
      (eqToIso (Scheme.Hom.preimage_top r).symm).op.hom
      ((Functor.LaxMonoidal.μ (Scheme.Modules.pushforward r) L₀ D₀).app ⊤
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (X := Spec (.of A_q)) ⊤)
          ((Scheme.Modules.pushforward r).obj L₀) ((Scheme.Modules.pushforward r).obj D₀)).hom
          (((adj.homEquiv _ _ l_iso.hom).app ⊤ gen_q) ⊗ₜ (dMap.app ⊤ x))))
    simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hnat_φ
    exact (htop x).trans ((congrArg (φ₀.hom.app ⊤) hμ_pf.symm).trans (hnat_φ.trans
      (congrArg (fun z ↦ eD' (((Scheme.Modules.pushforward r).map φ₀.hom).app ⊤
        ((Functor.LaxMonoidal.μ (Scheme.Modules.pushforward r) L₀ D₀).app ⊤ z))) hμ_nat.symm)))

private lemma absChartTwist_overlap_sq_branch (ν : colimit (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) ⟶ projectiveLine R_base)
    (hpre_fin : (colimit.ι _ .left ≫ ν) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_inf : (colimit.ι _ .right ≫ ν) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (hpre_ov0 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_ov1 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (aFin aFin' : A_fin) (aInf aInf' : A_inf) (j_ov j_ovInv : A_ov) (w n : ℕ) (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1) (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w) (hrel' : algebraMap A_ov K (rFin aFin') = algebraMap A_ov K (rInf aInf') * algebraMap A_ov K j_ov ^ (w + 12 * n)) (haFin : aFin' = aFin) (haInf : algebraMap A_inf K aInf' = algebraMap A_inf K aInf * (algebraMap A_ov K j_ovInv) ^ (12 * n))
    (hcoord_ov : (colimit.ι _ .zero ≫ ν).appLE (Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0))
        ⊤ hpre_ov0.ge (projectiveLine.affineCoordinate R_base 0) = (Scheme.ΓSpecIso (.of A_ov)).inv j_ov)
    (q : WalkingPair) {A_q : Type} [CommRing A_q]
    (hX_q : (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))).obj (.some q) = Spec (.of A_q))
    (hq : ((chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel).obj (.some q)).IsQuasicoherent) :
    let F := span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))
    let D := chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
    let D' := chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel'
    let r := F.map (.init q)
    let hw : r ≫ colimit.ι F (.some q) ≫ ν = colimit.ι F .zero ≫ ν := by rw [← Category.assoc, colimit.w]
    let l_iso := (Scheme.Modules.pullbackComp r _).app _ ≪≫ (Scheme.Modules.pullbackCongr hw).app _
    let d_pb := ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _).symm (D.map (.init q))
    let d'_pb := ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _).symm (D'.map (.init q))
    let φ := absChartTwistIso rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 aFin aFin' aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf
    (Scheme.Modules.pullback r).map (φ (.some q)).hom ≫ d'_pb = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback r) (absChartL rFin rInf ν n (.some q)) (D.obj (.some q)) ≫ (l_iso.hom ⊗ₘ d_pb) ≫ (φ .zero).hom := by
  intro F D D' r hw l_iso d_pb d'_pb φ
  let hdMap : D.obj (.some q) ⟶ (Scheme.Modules.pushforward r).obj (D.obj .zero) := D.map (.init q)
  let hdMap' : D'.obj (.some q) ⟶ (Scheme.Modules.pushforward r).obj (D'.obj .zero) := D'.map (.init q)
  let φq : (Scheme.Modules.pullback (colimit.ι F (.some q) ≫ ν)).obj (𝒪_proj1 R_base (n : ℤ)).obj ⊗ D.obj (.some q) ≅ D'.obj (.some q) := φ (.some q)
  let φ₀ : (Scheme.Modules.pullback (colimit.ι F .zero ≫ ν)).obj (𝒪_proj1 R_base (n : ℤ)).obj ⊗ D.obj .zero ≅ D'.obj .zero := φ .zero
  let g_q : Γ((Scheme.Modules.pullback (colimit.ι F (.some q) ≫ ν)).obj (𝒪_proj1 R_base (n : ℤ)).obj, ⊤) :=
    absChartGen rFin rInf ν hpre_fin hpre_inf hpre_ov0 n (.some q)
  have hb_q : Function.Bijective (LinearMap.toSpanSingleton Γ(F.obj (.some q), ⊤)
      Γ((Scheme.Modules.pullback (colimit.ι F (.some q) ≫ ν)).obj (𝒪_proj1 R_base (n : ℤ)).obj, ⊤) g_q) :=
    absChartGen_bijective rFin rInf ν hpre_fin hpre_inf hpre_ov0 n (.some q)
  have htop_q := absChartTwist_overlap_top rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 hpre_ov1
    aFin aFin' aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf hcoord_ov q
  exact @absChartTwist_overlap_sq_core R_base A_ov _ _ (F.obj .zero) (F.obj (.some q)) A_q _
    rfl hX_q (colimit.ι F .zero ≫ ν) (colimit.ι F (.some q) ≫ ν) r hw n
    (D.obj .zero) (D'.obj .zero) (D.obj (.some q)) (D'.obj (.some q)) hq hdMap hdMap' φq φ₀ g_q hb_q htop_q

theorem absChartTwist_overlap_sq (ν : colimit (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) ⟶ projectiveLine R_base)
    (hpre_fin : (colimit.ι _ .left ≫ ν) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_inf : (colimit.ι _ .right ≫ ν) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (hpre_ov0 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_ov1 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (aFin aFin' : A_fin) (aInf aInf' : A_inf) (j_ov j_ovInv : A_ov) (w n : ℕ) (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1) (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w) (hrel' : algebraMap A_ov K (rFin aFin') = algebraMap A_ov K (rInf aInf') * algebraMap A_ov K j_ov ^ (w + 12 * n)) (haFin : aFin' = aFin) (haInf : algebraMap A_inf K aInf' = algebraMap A_inf K aInf * (algebraMap A_ov K j_ovInv) ^ (12 * n))
    (hcoord_ov : (colimit.ι _ .zero ≫ ν).appLE (Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0))
        ⊤ hpre_ov0.ge (projectiveLine.affineCoordinate R_base 0) = (Scheme.ΓSpecIso (.of A_ov)).inv j_ov) :
    ∀ q : WalkingPair,
  let F := span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))
  let D := chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
  let D' := chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel'
  let r := F.map (.init q)
  let hw : r ≫ colimit.ι F (.some q) ≫ ν = colimit.ι F .zero ≫ ν := by rw [← Category.assoc, colimit.w]
  let l_iso := (Scheme.Modules.pullbackComp r _).app _ ≪≫ (Scheme.Modules.pullbackCongr hw).app _
  let d_pb := ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _).symm (D.map (.init q))
  let d'_pb := ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _).symm (D'.map (.init q))
  let φ := absChartTwistIso rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 aFin aFin' aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf
  (Scheme.Modules.pullback r).map (φ (.some q)).hom ≫ d'_pb = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback r) (absChartL rFin rInf ν n (.some q)) (D.obj (.some q)) ≫ (l_iso.hom ⊗ₘ d_pb) ≫ (φ .zero).hom
  | .left => absChartTwist_overlap_sq_branch rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 hpre_ov1
      aFin aFin' aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf hcoord_ov .left
      (A_q := A_fin) rfl (inferInstanceAs (tilde (R := CommRingCat.of A_fin) _).IsQuasicoherent)
  | .right => absChartTwist_overlap_sq_branch rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 hpre_ov1
      aFin aFin' aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf hcoord_ov .right
      (A_q := A_inf) rfl (inferInstanceAs (tilde (R := CommRingCat.of A_inf) _).IsQuasicoherent)
end AbstractTwistGluing
end Lib.HilbertModularForms.Silliman.DegreeOne
