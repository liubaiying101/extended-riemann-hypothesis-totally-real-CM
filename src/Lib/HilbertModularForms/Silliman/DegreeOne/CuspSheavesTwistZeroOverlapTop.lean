module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesOverlapHelpers
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent

/-!
# Abstract Chartwise Twist Compatibility & Overlap Square (`g = 1`)

Proves chartwise `chartL j ⊗ D.obj j ≅ D'.obj j` and overlap compatibility `absChartTwist_overlap_sq`
for arbitrary `(rFin : A_fin →+* A_ov)`, `(rInf : A_inf →+* A_ov)`, and `ν : colimit F ⟶ projectiveLine R_base`,
completely decoupled from `mkChartBundle` / `LOneK`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.SymmetricAlgebra
open scoped nonZeroDivisors TensorProduct

namespace Lib.HilbertModularForms.Silliman.DegreeOne
section ChartGen
variable {R_base A_fin A_inf A_ov : Type}
  [CommRing R_base] [CommRing A_fin] [CommRing A_inf] [CommRing A_ov]
  (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))] [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]

def absChartL (ν : colimit (span (Spec.map (CommRingCat.ofHom rFin))
    (Spec.map (CommRingCat.ofHom rInf))) ⟶ projectiveLine R_base)
    (n : ℕ) (j : WalkingSpan) :
    ((span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))).obj j).Modules :=
  (Scheme.Modules.pullback (colimit.ι (span (Spec.map (CommRingCat.ofHom rFin))
    (Spec.map (CommRingCat.ofHom rInf))) j ≫ ν)).obj (𝒪_proj1 R_base (n : ℤ)).obj

instance isQuasicoherent_absChartL
    (ν : colimit (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) ⟶ projectiveLine R_base)
    (n : ℕ) (j : WalkingSpan) : (absChartL rFin rInf ν n j).IsQuasicoherent := by
  let E₀ : FiniteLocallyFreeSheaf (projectiveLine R_base) :=
    (InvertibleSheaf.toFiniteLocallyFree (projectiveLine R_base)).obj (𝒪_proj1 R_base (n : ℤ))
  have _ : (𝒪_proj1 R_base (n : ℤ)).obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent (projectiveLine R_base)).obj E₀).property
  exact Scheme.Modules.isQuasicoherent_pullback _ _

def absChartGen (ν : colimit (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) ⟶ projectiveLine R_base)
    (hpre_fin : (colimit.ι _ .left ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_inf : (colimit.ι _ .right ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (hpre_ov0 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (n : ℕ) : (j : WalkingSpan) → Γ(absChartL rFin rInf ν n j, ⊤)
  | .zero => (colimit.ι _ .zero ≫ ν).pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj
      (Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0))
      ⊤ hpre_ov0.ge
      (Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord R_base 0)
        (projectiveLine.coord_mem R_base 0) _ le_rfl)
  | .left => (colimit.ι _ .left ≫ ν).pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj
      (Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0))
      ⊤ hpre_fin.ge
      (Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord R_base 0)
        (projectiveLine.coord_mem R_base 0) _ le_rfl)
  | .right => (colimit.ι _ .right ≫ ν).pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj
      (Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1))
      ⊤ hpre_inf.ge
      (Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord R_base 1)
        (projectiveLine.coord_mem R_base 1) _ le_rfl)

lemma absChartGen_bijective (ν : colimit (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) ⟶ projectiveLine R_base)
    (hpre_fin : (colimit.ι _ .left ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_inf : (colimit.ι _ .right ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (hpre_ov0 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (n : ℕ) (j : WalkingSpan) :
    Function.Bijective (LinearMap.toSpanSingleton
      Γ((span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))).obj j, ⊤)
      Γ(absChartL rFin rInf ν n j, ⊤) (absChartGen rFin rInf ν hpre_fin hpre_inf hpre_ov0 n j)) := by
  match j with
  | .zero => exact pullback_chartGenerator_bijective R_base n 0 _ hpre_ov0
  | .left => exact pullback_chartGenerator_bijective R_base n 0 _ hpre_fin
  | .right => exact pullback_chartGenerator_bijective R_base n 1 _ hpre_inf

end ChartGen
section AbstractTwistGluing
variable {R_base A_fin A_inf A_ov K : Type}
  [CommRing R_base] [CommRing A_fin] [IsDomain A_fin] [IsIntegrallyClosed A_fin]
  [CommRing A_inf] [IsDomain A_inf] [IsIntegrallyClosed A_inf]
  [CommRing A_ov] [IsDomain A_ov] [IsIntegrallyClosed A_ov]
  [Field K] [Algebra A_fin K] [IsFractionRing A_fin K] [Algebra A_inf K] [IsFractionRing A_inf K]
  [Algebra A_ov K] [IsFractionRing A_ov K] (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
  (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K) (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))] [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]

def absChartTwistIso (ν : colimit (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) ⟶ projectiveLine R_base)
    (hpre_fin : (colimit.ι _ .left ≫ ν) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_inf : (colimit.ι _ .right ≫ ν) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (hpre_ov0 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
  (aFin aFin' : A_fin) (aInf aInf' : A_inf) (j_ov j_ovInv : A_ov) (w n : ℕ) (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1) (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w) (hrel' : algebraMap A_ov K (rFin aFin') = algebraMap A_ov K (rInf aInf') * algebraMap A_ov K j_ov ^ (w + 12 * n)) (haFin : aFin' = aFin) (haInf : algebraMap A_inf K aInf' = algebraMap A_inf K aInf * (algebraMap A_ov K j_ovInv) ^ (12 * n)) (j : WalkingSpan) :
    absChartL rFin rInf ν n j ⊗ (chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel).obj j ≅
      (chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel').obj j := by
  have _ : (absChartL rFin rInf ν n j).IsQuasicoherent := isQuasicoherent_absChartL rFin rInf ν n j
  match j with
  | .zero =>
    have _ : ((chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel).obj .zero).IsQuasicoherent := inferInstanceAs (tilde (R := CommRingCat.of A_ov) _).IsQuasicoherent
    have _ : ((chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel').obj .zero).IsQuasicoherent := inferInstanceAs (tilde (R := CommRingCat.of A_ov) _).IsQuasicoherent
    exact affineTensorIsoOfSection (absChartL rFin rInf ν n .zero) _ _
      (absChartGen rFin rInf ν hpre_fin hpre_inf hpre_ov0 n .zero)
      (absChartGen_bijective rFin rInf ν hpre_fin hpre_inf hpre_ov0 n .zero)
      (tildeGlobalLinearEquiv (absRoot12ShiftOv (K := K) rFin haFin))
  | .left =>
    have _ : ((chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel).obj .left).IsQuasicoherent := inferInstanceAs (tilde (R := CommRingCat.of A_fin) _).IsQuasicoherent
    have _ : ((chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel').obj .left).IsQuasicoherent := inferInstanceAs (tilde (R := CommRingCat.of A_fin) _).IsQuasicoherent
    exact affineTensorIsoOfSection (absChartL rFin rInf ν n .left) _ _
      (absChartGen rFin rInf ν hpre_fin hpre_inf hpre_ov0 n .left)
      (absChartGen_bijective rFin rInf ν hpre_fin hpre_inf hpre_ov0 n .left)
      (tildeGlobalLinearEquiv (absRoot12ShiftFin (K := K) haFin))
  | .right =>
    have _ : ((chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel).obj .right).IsQuasicoherent := inferInstanceAs (tilde (R := CommRingCat.of A_inf) _).IsQuasicoherent
    have _ : ((chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel').obj .right).IsQuasicoherent := inferInstanceAs (tilde (R := CommRingCat.of A_inf) _).IsQuasicoherent
    exact affineTensorIsoOfSection (absChartL rFin rInf ν n .right) _ _
      (absChartGen rFin rInf ν hpre_fin hpre_inf hpre_ov0 n .right)
      (absChartGen_bijective rFin rInf ν hpre_fin hpre_inf hpre_ov0 n .right)
      (tildeGlobalLinearEquiv (absRoot12ShiftInf j_ov j_ovInv n hj_mul haInf))

private lemma mapIso_eqToIso_top {X : Scheme.{0}} (M : X.Modules) {U : X.Opens} (h : ⊤ = U)
    {x : Γ(M, U)} {y : Γ(M, ⊤)} (hxy : HEq x y) : (M.presheaf.mapIso (eqToIso h).op).hom x = y := by
  subst h; cases hxy; simp
lemma mapIso_eqToIso_cancel {X : Scheme.{0}} (M : X.Modules) {U V : X.Opens}
    (h : U = V) (x : Γ(M, V)) : (M.presheaf.mapIso (eqToIso h.symm).op).hom ((M.presheaf.mapIso (eqToIso h).op).hom x) = x := by
  subst h; simp
lemma absChartTwist_overlap_top (ν : colimit (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) ⟶ projectiveLine R_base)
    (hpre_fin : (colimit.ι _ .left ≫ ν) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_inf : (colimit.ι _ .right ≫ ν) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (hpre_ov0 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_ov1 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (aFin aFin' : A_fin) (aInf aInf' : A_inf) (j_ov j_ovInv : A_ov) (w n : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w)
    (hrel' : algebraMap A_ov K (rFin aFin') = algebraMap A_ov K (rInf aInf') * algebraMap A_ov K j_ov ^ (w + 12 * n))
    (haFin : aFin' = aFin) (haInf : algebraMap A_inf K aInf' = algebraMap A_inf K aInf * (algebraMap A_ov K j_ovInv) ^ (12 * n))
    (hcoord_ov : (colimit.ι _ .zero ≫ ν).appLE
        (Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0))
        ⊤ hpre_ov0.ge (projectiveLine.affineCoordinate R_base 0) = (Scheme.ΓSpecIso (.of A_ov)).inv j_ov)
    (q : WalkingPair)
    (x : Γ((chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel).obj (.some q), ⊤)) :
    let F := span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))
    let D := chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
    let D' := chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel'
    let r := F.map (.init q)
    let hw : r ≫ colimit.ι F (.some q) ≫ ν = colimit.ι F .zero ≫ ν := by rw [← Category.assoc, colimit.w]
    let l_iso := (Scheme.Modules.pullbackComp r _).app _ ≪≫ (Scheme.Modules.pullbackCongr hw).app _
    let L₀ := absChartL rFin rInf ν n .zero
    let adj := Scheme.Modules.pullbackPushforwardAdjunction r
    let eL := (L₀.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r).symm).op).hom
    let eD := ((D.obj .zero).presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r).symm).op).hom
    let eD' := ((D'.obj .zero).presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r).symm).op).hom
    let gen := absChartGen rFin rInf ν hpre_fin hpre_inf hpre_ov0 n
    let φ := absChartTwistIso rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 aFin aFin' aInf aInf'
      j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf
    eD' ((D'.map (.init q)).app ⊤ ((φ (.some q)).hom.app ⊤
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤)
          (absChartL rFin rInf ν n (.some q)) (D.obj (.some q))).hom (gen (.some q) ⊗ₜ x)))) =
      (φ .zero).hom.app ⊤
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L₀ (D.obj .zero)).hom
          ((eL ((adj.homEquiv _ _ l_iso.hom).app ⊤ (gen (.some q)))) ⊗ₜ
            (eD ((D.map (.init q)).app ⊤ x)))) := by
  intro F D D' r hw l_iso L₀ adj eL eD eD' gen φ
  have _ : L₀.IsQuasicoherent := isQuasicoherent_absChartL rFin rInf ν n .zero
  have _ : (D.obj .zero).IsQuasicoherent := inferInstanceAs (tilde (R := CommRingCat.of A_ov) _).IsQuasicoherent
  have _ : (D'.obj .zero).IsQuasicoherent := inferInstanceAs (tilde (R := CommRingCat.of A_ov) _).IsQuasicoherent
  cases q with
  | left =>
    obtain ⟨x₀, rfl⟩ := (chartTopEquiv A_fin (K := K) aFin).surjective x
    have _ : (absChartL rFin rInf ν n .left).IsQuasicoherent := isQuasicoherent_absChartL rFin rInf ν n .left
    have _ : (D.obj .left).IsQuasicoherent := inferInstanceAs (tilde (R := CommRingCat.of A_fin) _).IsQuasicoherent
    have _ : (D'.obj .left).IsQuasicoherent := inferInstanceAs (tilde (R := CommRingCat.of A_fin) _).IsQuasicoherent
    have hL : eL ((adj.homEquiv _ _ l_iso.hom).app ⊤ (gen .left)) = gen .zero :=
      pullback_unit_comp_pullbackComp_congr_top r (colimit.ι F .left ≫ ν) (colimit.ι F .zero ≫ ν)
        hw (𝒪_proj1 R_base (n : ℤ)).obj hpre_fin hpre_ov0
        (Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord R_base 0)
          (projectiveLine.coord_mem R_base 0) _ le_rfl)
    have h1 : (φ .left).hom.app ⊤ ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤)
          (absChartL rFin rInf ν n .left) (D.obj .left)).hom (gen .left ⊗ₜ chartTopEquiv A_fin (K := K) aFin x₀)) =
        chartTopEquiv A_fin (K := K) aFin' (absRoot12ShiftFin (K := K) haFin x₀) := by
      dsimp only [φ, absChartTwistIso]
      exact (affineTensorIsoOfSection_hom_app_top _ _ _ _ _ _ _).trans (tildeGlobalLinearEquiv_chartTopEquiv _ _)
    have h2 : eD' ((D'.map WalkingSpan.Hom.fst).app ⊤
          (chartTopEquiv A_fin (K := K) aFin' (absRoot12ShiftFin (K := K) haFin x₀))) =
        chartTopEquiv A_ov (K := K) (rFin aFin') (root12RestrictHom rFin hFin aFin' (absRoot12ShiftFin (K := K) haFin x₀)) :=
      mapIso_eqToIso_top (D'.obj .zero) (Scheme.Hom.preimage_top r).symm
        (heq_of_eq (chartGlueData_map_fst_top rFin rInf hFin hInf aFin' aInf' _ _))
    have hD_map : eD ((D.map WalkingSpan.Hom.fst).app ⊤ (chartTopEquiv A_fin (K := K) aFin x₀)) =
        chartTopEquiv A_ov (K := K) (rFin aFin) (root12RestrictHom rFin hFin aFin x₀) :=
      mapIso_eqToIso_top (D.obj .zero) (Scheme.Hom.preimage_top r).symm
        (heq_of_eq (chartGlueData_map_fst_top rFin rInf hFin hInf aFin aInf _ _))
    have h3 : (φ .zero).hom.app ⊤ ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L₀ (D.obj .zero)).hom
          (gen .zero ⊗ₜ chartTopEquiv A_ov (K := K) (rFin aFin) (root12RestrictHom rFin hFin aFin x₀))) =
        chartTopEquiv A_ov (K := K) (rFin aFin') (absRoot12ShiftOv (K := K) rFin haFin (root12RestrictHom rFin hFin aFin x₀)) := by
      dsimp only [φ, absChartTwistIso]
      exact (affineTensorIsoOfSection_hom_app_top _ _ _ _ _ _ _).trans (tildeGlobalLinearEquiv_chartTopEquiv _ _)
    rw [congrArg (fun z ↦ eD' ((D'.map WalkingSpan.Hom.fst).app ⊤ z)) h1, h2, hL, hD_map, h3]
    exact congrArg (chartTopEquiv A_ov (K := K) (rFin aFin')) (Subtype.ext rfl)
  | right =>
    obtain ⟨x₀, rfl⟩ := (chartTopEquiv A_inf (K := K) aInf).surjective x
    have _ : (absChartL rFin rInf ν n .right).IsQuasicoherent := isQuasicoherent_absChartL rFin rInf ν n .right
    have _ : (D.obj .right).IsQuasicoherent := inferInstanceAs (tilde (R := CommRingCat.of A_inf) _).IsQuasicoherent
    have _ : (D'.obj .right).IsQuasicoherent := inferInstanceAs (tilde (R := CommRingCat.of A_inf) _).IsQuasicoherent
    have hR : eL ((adj.homEquiv _ _ l_iso.hom).app ⊤ (gen (.some .right))) =
        (Scheme.ΓSpecIso (.of A_ov)).inv (j_ov ^ n) • gen .zero :=
      pullback_chartGen_one_eq_smul_zero (colimit.ι F .zero ≫ ν) (colimit.ι F (.some .right) ≫ ν)
        r hw hpre_ov0 hpre_ov1 hpre_inf j_ov hcoord_ov n
    have h1 : (φ .right).hom.app ⊤ ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤)
          (absChartL rFin rInf ν n .right) (D.obj .right)).hom (gen .right ⊗ₜ chartTopEquiv A_inf (K := K) aInf x₀)) =
        chartTopEquiv A_inf (K := K) aInf' (absRoot12ShiftInf j_ov j_ovInv n hj_mul haInf x₀) := by
      dsimp only [φ, absChartTwistIso]
      exact (affineTensorIsoOfSection_hom_app_top _ _ _ _ _ _ _).trans (tildeGlobalLinearEquiv_chartTopEquiv _ _)
    have h2 : eD' ((D'.map WalkingSpan.Hom.snd).app ⊤
          (chartTopEquiv A_inf (K := K) aInf' (absRoot12ShiftInf j_ov j_ovInv n hj_mul haInf x₀))) =
        chartTopEquiv A_ov (K := K) (rFin aFin')
          ((root12OverlapEquivAux (rFin aFin') (rInf aInf') j_ov j_ovInv (w + 12 * n) hj_mul hrel')
            (root12RestrictHom rInf hInf aInf' (absRoot12ShiftInf j_ov j_ovInv n hj_mul haInf x₀))) :=
      mapIso_eqToIso_top (D'.obj .zero) (Scheme.Hom.preimage_top r).symm
        (heq_of_eq (chartGlueData_map_snd_top rFin rInf hFin hInf aFin' aInf' _ _))
    have hD_map : eD ((D.map WalkingSpan.Hom.snd).app ⊤ (chartTopEquiv A_inf (K := K) aInf x₀)) =
        chartTopEquiv A_ov (K := K) (rFin aFin)
          ((root12OverlapEquivAux (rFin aFin) (rInf aInf) j_ov j_ovInv w hj_mul hrel) (root12RestrictHom rInf hInf aInf x₀)) :=
      mapIso_eqToIso_top (D.obj .zero) (Scheme.Hom.preimage_top r).symm
        (heq_of_eq (chartGlueData_map_snd_top rFin rInf hFin hInf aFin aInf _ _))
    have h3 : (φ .zero).hom.app ⊤ ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L₀ (D.obj .zero)).hom
          (gen .zero ⊗ₜ chartTopEquiv A_ov (K := K) (rFin aFin)
            ((root12OverlapEquivAux (rFin aFin) (rInf aInf) j_ov j_ovInv w hj_mul hrel) (root12RestrictHom rInf hInf aInf x₀)))) =
        chartTopEquiv A_ov (K := K) (rFin aFin')
          (absRoot12ShiftOv (K := K) rFin haFin
            ((root12OverlapEquivAux (rFin aFin) (rInf aInf) j_ov j_ovInv w hj_mul hrel) (root12RestrictHom rInf hInf aInf x₀))) := by
      dsimp only [φ, absChartTwistIso]
      exact (affineTensorIsoOfSection_hom_app_top _ _ _ _ _ _ _).trans (tildeGlobalLinearEquiv_chartTopEquiv _ _)
    have hlhs := (congrArg (fun z ↦ eD' ((D'.map WalkingSpan.Hom.snd).app ⊤ z)) h1).trans h2
    have hrhs : (φ .zero).hom.app ⊤ ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L₀ (D.obj .zero)).hom
          ((eL ((adj.homEquiv _ _ l_iso.hom).app ⊤ (gen (.some .right)))) ⊗ₜ
            (eD ((D.map (.init .right)).app ⊤ (chartTopEquiv A_inf (K := K) aInf x₀))))) =
        chartTopEquiv A_ov (K := K) (rFin aFin') (j_ov ^ n • (absRoot12ShiftOv (K := K) rFin haFin
          ((root12OverlapEquivAux (rFin aFin) (rInf aInf) j_ov j_ovInv w hj_mul hrel) (root12RestrictHom rInf hInf aInf x₀)))) := by
      let c₀ : Γ(F.obj .zero, ⊤) := (Scheme.ΓSpecIso (.of A_ov)).inv (j_ov ^ n)
      let g₀ : Γ(L₀, ⊤) := gen .zero
      let v₀ := eD ((D.map (.init .right)).app ⊤ (chartTopEquiv A_inf (K := K) aInf x₀))
      have hR' : eL ((adj.homEquiv _ _ l_iso.hom).app ⊤ (gen (.some .right))) = c₀ • g₀ := hR
      refine (congrArg (fun z ↦ (φ .zero).hom.app ⊤
          ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L₀ (D.obj .zero)).hom
            (z ⊗ₜ v₀))) hR').trans ?_
      refine (congrArg (fun t ↦ (φ .zero).hom.app ⊤
          ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L₀ (D.obj .zero)).hom t))
          ((TensorProduct.smul_tmul' (R := Γ(F.obj .zero, ⊤)) c₀ g₀ v₀).symm)).trans ?_
      refine (congrArg ((φ .zero).hom.app ⊤)
          (LinearMap.map_smul (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L₀ (D.obj .zero)).hom
            c₀ (g₀ ⊗ₜ v₀))).trans ?_
      refine (Scheme.Modules.Hom.app_smul (φ .zero).hom c₀ _).trans ?_
      dsimp only [v₀, c₀, g₀]
      rw [hD_map, h3]
      exact chartTopEquiv_smul _ _ _
    refine hlhs.trans ((congrArg (chartTopEquiv A_ov (K := K) (rFin aFin')) (Subtype.ext ?_)).trans hrhs.symm)
    simp only [SetLike.val_smul, Algebra.smul_def, map_pow]
    change x₀.1 * (algebraMap A_ov K j_ov) ^ n = (algebraMap A_ov K j_ov) ^ n * x₀.1
    rw [mul_comm]

end AbstractTwistGluing
end Lib.HilbertModularForms.Silliman.DegreeOne
