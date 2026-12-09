module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalQSeriesAlgClosed
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameGlobQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.ConstEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.FieldAutExt
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ConstHom
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.OrbitCyclotomic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Algebraic Closedness of `M.KGlob` in `K(U_{ab})` and Base-Fixing Automorphisms

1. `isAlgClosedIn_Uab_glob`: `M.KGlob` is algebraically closed in `(M.X c).U_ab.toScheme.functionField`
   for EVERY `M : S7CommonGlobalModels P p m_aux hpm` and `c : NarrowClassGroup F`.
2. `orbitK1_proj_genericPoint`: for a generic parameter `τ₀` of `U'_{c₀, T}` and any factor `j₀`,
   `(M.X (orbitClass 𝔫 c₀ j₀.2)).ηU (orbitElem j₀ • τ₀)` hits the generic point of `(M.X c₁).U_ab`.
3. `exists_sigma_fixing_orbit_base_ne`: if `y ∈ K(U'_{c₀, T})` is algebraic over `M.KGlob` and
   not in `Set.range (orbitK1ConstHom)`, there exists `σ : ℂ ≃ₐ[K_base] ℂ` fixing
   `(M.X c₁).ηU (orbitElem j₀ • τ₀)` and `M.KGlob` while moving `ev_{τ₀}(y)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over Polynomial
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.Variety
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section SigmaBase

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `M.KGlob` is algebraically closed in `(M.X c).U_ab.toScheme.functionField` for every `M`, `c`. -/
theorem isAlgClosedIn_Uab_glob (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
    ∀ (hinj : Function.Injective
        (schemeConstRingHom M ((M.X c).U_ab.ι ≫ (M.C c).scheme.hom))),
      letI : Algebra M.KGlob (M.X c).U_ab.toScheme.functionField :=
        (schemeConstFieldHom M ((M.X c).U_ab.ι ≫ (M.C c).scheme.hom) hinj).toAlgebra
      ∀ x : (M.X c).U_ab.toScheme.functionField, IsAlgebraic M.KGlob x →
        x ∈ Set.range (schemeConstFieldHom M ((M.X c).U_ab.ι ≫ (M.C c).scheme.hom) hinj) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev M.KGlob) := isDomain_formalQSeries
  intro hinj
  let φK : M.KGlob →+* (M.X c).U_ab.toScheme.functionField :=
    schemeConstFieldHom M ((M.X c).U_ab.ι ≫ (M.C c).scheme.hom) hinj
  let : Algebra M.KGlob (M.X c).U_ab.toScheme.functionField := φK.toAlgebra
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev M.KGlob)) :=
    ((algebraMap (FormalQSeries F M_lev M.KGlob) _).comp FormalQSeries.constHom).toAlgebra
  have hq_O (o : M.OGlob) :
      qExp_Uab_glob M c (schemeConstRingHom M ((M.X c).U_ab.ι ≫ (M.C c).scheme.hom) o) =
        algebraMap (FormalQSeries F M_lev M.KGlob) _
          (FormalQSeries.constHom (algebraMap M.OGlob M.KGlob o)) := by
    have hdom : (dominantFunctionFieldMap (M.X c).U_ab.ι).hom ((rmLevelQExpData M c).φO o) =
        schemeConstRingHom M ((M.X c).U_ab.ι ≫ (M.C c).scheme.hom) o := by
      have hC_eq : (rmLevelQExpData M c).φO o = schemeConstRingHom M (M.C c).scheme.hom o := by
        have hsp : Spec.map (CommRingCat.ofHom (rmLevelQExpData M c).φO) =
            Spec.map (CommRingCat.ofHom (schemeConstRingHom M (M.C c).scheme.hom)) := by
          rw [(rmLevelQExpData M c).hφO]
          exact (specMap_toStalkO (M.C c).scheme.hom (genericPoint (M.C c).scheme.left)).symm
        exact RingHom.congr_fun
          (congrArg CommRingCat.Hom.hom (Quiver.Hom.op_inj (Scheme.Spec.map_injective hsp))) o
      rw [hC_eq]
      have hmor : (M.C c).scheme.hom.appTop ≫ (M.C c).scheme.left.germToFunctionField ⊤ ≫
          dominantFunctionFieldMap (M.X c).U_ab.ι =
          ((M.X c).U_ab.ι ≫ (M.C c).scheme.hom).appTop ≫
            (M.X c).U_ab.toScheme.germToFunctionField ⊤ := by
        rw [Scheme.Hom.comp_appTop, Category.assoc]
        congr 1
        exact germToFunctionField_comp_dominantFunctionFieldMap (M.X c).U_ab.ι ⊤
      exact ConcreteCategory.congr_hom hmor ((Scheme.ΓSpecIso (.of M.OGlob)).inv o)
    have hψ : ψ_Uab_to_C M c (schemeConstRingHom M ((M.X c).U_ab.ι ≫ (M.C c).scheme.hom) o) =
        (rmLevelQExpData M c).φO o := by
      rw [← hdom]
      exact RingHom.congr_fun (ψ_Uab_to_C_comp_dominant M c) _
    change qExp_C_glob M c (ψ_Uab_to_C M c _) = _
    rw [hψ]
    exact (rmLevelQExpData M c).hqExp_O o
  have hq_K (k : M.KGlob) :
      qExp_Uab_glob M c (φK k) = algebraMap M.KGlob _ k := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := M.OGlob) k
    rw [map_div₀, map_div₀, map_div₀]
    dsimp only [φK]
    rw [schemeConstFieldHom_algebraMap, schemeConstFieldHom_algebraMap, hq_O a, hq_O b]
    rfl
  let qAlg : (M.X c).U_ab.toScheme.functionField →ₐ[M.KGlob]
      FractionRing (FormalQSeries F M_lev M.KGlob) :=
    { toRingHom := qExp_Uab_glob M c
      commutes' := hq_K }
  intro x hx
  have hx_int : IsIntegral M.KGlob (qAlg x) := by
    obtain ⟨P, hPm, hPx⟩ := hx.isIntegral
    exact ⟨P, hPm, by rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply qAlg,
      Polynomial.aeval_def, hPx, map_zero]⟩
  obtain ⟨k, hk⟩ := isAlgClosedIn_fractionRing_formalQSeries M_lev M.KGlob (qAlg x) hx_int
  refine ⟨k, qAlg.toRingHom.injective ?_⟩
  rw [show qAlg.toRingHom (φK k) = algebraMap M.KGlob _ k from hq_K k]
  exact hk

/-- For any generic parameter `τ₀` of `U'_{c₀, T}` and any factor `j₀ : OrbitG0 × OrbitQ`, the
projected point `(M.X (orbitClass 𝔫 c₀ j₀.2)).ηU (orbitElem j₀ • τ₀)` hits the generic point of
`(M.X c₁).U_ab`. -/
theorem orbitK1_proj_genericPoint (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫)
    (j₀ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) {τ₀ : HilbertHalfSpace F}
    (hτ₀ : letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) :=
        isIntegral_orbitK1Scheme M 𝔫 c₀ T
      ((orbitK1Closure M 𝔫 c₀ T).point τ₀).left specCPt = genericPoint (orbitK1Scheme M 𝔫 c₀ T)) :
    let c₁ := orbitClass 𝔫 c₀ j₀.2
    letI : AlgebraicGeometry.IsIntegral (M.X c₁).U_ab.toScheme := isIntegral_Uab_glob M c₁
    ((M.X c₁).ηU (orbitElem M 𝔫 c₀ j₀.1 j₀.2 • τ₀)) specCPt =
      genericPoint (M.X c₁).U_ab.toScheme := by
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
  let c₁ := orbitClass 𝔫 c₀ j₀.2
  let : AlgebraicGeometry.IsIntegral (M.C c₁).scheme.left := isIntegral_C_glob M c₁
  let : AlgebraicGeometry.IsIntegral (M.X c₁).U_ab.toScheme := isIntegral_Uab_glob M c₁
  let proj : orbitK1Scheme M 𝔫 c₀ T ⟶ (M.X c₁).U_ab.toScheme :=
    ((orbitK1Closure M 𝔫 c₀ T).proj (Sum.inl j₀)).left
  have hproj_pt (τ : HilbertHalfSpace F) :
      ((orbitK1Closure M 𝔫 c₀ T).point τ).left ≫ proj =
        (M.X c₁).ηU (orbitElem M 𝔫 c₀ j₀.1 j₀.2 • τ) :=
    congrArg Over.Hom.left (ReducedClosure.point_comp_proj (orbitK1Closure M 𝔫 c₀ T) τ (Sum.inl j₀))
  have hproj_dom : IsDominant proj := by
    refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)⟩
    have hdense_C : DenseRange fun τ : HilbertHalfSpace F ↦
        ((M.C c₁).point τ).left specCPt :=
      dense_iff_closure_eq.mpr (M.C c₁).isSeparatingFamily.2.closure_range
    rw [mem_closure_iff]
    intro U hU hxU
    let V : Set (M.C c₁).scheme.left := (M.X c₁).U_ab.ι '' U
    have hV_open : IsOpen V := (M.X c₁).U_ab.ι.isOpenEmbedding.isOpenMap U hU
    have hxV : (M.X c₁).U_ab.ι x ∈ V := ⟨x, hxU, rfl⟩
    obtain ⟨_, hτ'V, ⟨τ', rfl⟩⟩ := mem_closure_iff.mp (hdense_C ((M.X c₁).U_ab.ι x)) V hV_open hxV
    obtain ⟨u, huU, hu_eq⟩ := hτ'V
    let τ : HilbertHalfSpace F := (orbitElem M 𝔫 c₀ j₀.1 j₀.2)⁻¹ • τ'
    have hτ_eq : orbitElem M 𝔫 c₀ j₀.1 j₀.2 • τ = τ' := by
      dsimp only [τ]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
    have hη_eq : (M.X c₁).ηU τ' specCPt = u := (M.X c₁).U_ab.ι.isOpenEmbedding.injective <| by
      change ((M.X c₁).ηU τ' ≫ (M.X c₁).U_ab.ι) specCPt = (M.X c₁).U_ab.ι u
      rw [(M.X c₁).ηU_eq, hu_eq]
    refine ⟨u, huU, ((orbitK1Closure M 𝔫 c₀ T).point τ).left specCPt, ?_⟩
    change (((orbitK1Closure M 𝔫 c₀ T).point τ).left ≫ proj) specCPt = u
    rw [hproj_pt τ, hτ_eq, hη_eq]
  dsimp only
  rw [← hproj_pt τ₀, Scheme.Hom.comp_apply, hτ₀]
  exact genericPoint_map_of_isDominant proj

/-- If `y ∈ K(U'_{c₀, T})` is algebraic over `M.KGlob` and not in `Set.range (orbitK1ConstHom)`,
then for any generic `τ₀` and factor `j₀`, there is a subfield `K_base ⊆ ℂ` containing `M.KGlob`
and `σ : ℂ ≃ₐ[K_base] ℂ` fixing `(M.X c₁).ηU (orbitElem j₀ • τ₀)` while moving `ev_{τ₀}(y)`. -/
theorem exists_sigma_fixing_orbit_base_ne (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫)
    (j₀ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) {τ₀ : HilbertHalfSpace F}
    (hτ₀ : letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) :=
        isIntegral_orbitK1Scheme M 𝔫 c₀ T
      ((orbitK1Closure M 𝔫 c₀ T).point τ₀).left specCPt = genericPoint (orbitK1Scheme M 𝔫 c₀ T))
    (y : letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) :=
        isIntegral_orbitK1Scheme M 𝔫 c₀ T
      (orbitK1Scheme M 𝔫 c₀ T).functionField)
    (hy : letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) :=
        isIntegral_orbitK1Scheme M 𝔫 c₀ T
      @IsAlgebraic M.KGlob (orbitK1Scheme M 𝔫 c₀ T).functionField _ _
        (orbitK1ConstHom M 𝔫 c₀ T).toAlgebra y)
    (hy_not : y ∉ Set.range (orbitK1ConstHom M 𝔫 c₀ T)) :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
    let c₁ := orbitClass 𝔫 c₀ j₀.2
    let τ₁ := orbitElem M 𝔫 c₀ j₀.1 j₀.2 • τ₀
    ∃ (K_base : Subfield ℂ) (σ : ℂ ≃ₐ[K_base] ℂ),
      (∀ k : M.KGlob, orbitKGlobToComplex M k ∈ K_base) ∧
      specMap σ.toRingHom ≫ (M.X c₁).ηU τ₁ = (M.X c₁).ηU τ₁ ∧
      σ (genericPtFieldMap ((orbitK1Closure M 𝔫 c₀ T).point τ₀).left hτ₀ y) ≠
        genericPtFieldMap ((orbitK1Closure M 𝔫 c₀ T).point τ₀).left hτ₀ y := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ T).functionField :=
    (orbitK1ConstHom M 𝔫 c₀ T).toAlgebra
  let c₁ := orbitClass 𝔫 c₀ j₀.2
  let τ₁ := orbitElem M 𝔫 c₀ j₀.1 j₀.2 • τ₀
  let : AlgebraicGeometry.IsIntegral (M.X c₁).U_ab.toScheme := isIntegral_Uab_glob M c₁
  have hη₁_gen := orbitK1_proj_genericPoint M 𝔫 c₀ T j₀ hτ₀
  let ev_U : (M.X c₁).U_ab.toScheme.functionField →+* ℂ :=
    (genericPtFieldMap ((M.X c₁).ηU τ₁) hη₁_gen).hom
  let ev_K1 : (orbitK1Scheme M 𝔫 c₀ T).functionField →+* ℂ :=
    (genericPtFieldMap ((orbitK1Closure M 𝔫 c₀ T).point τ₀).left hτ₀).hom
  have hη₁_s : (M.X c₁).ηU τ₁ ≫ (M.X c₁).U_ab.ι ≫ (M.C c₁).scheme.hom =
      Spec.map (CommRingCat.ofHom M.ιO) := by
    rw [← Category.assoc, (M.X c₁).ηU_eq]; exact ((M.C c₁).point τ₁).w
  have hinj_U := schemeConstRingHom_injective M ((M.X c₁).U_ab.ι ≫ (M.C c₁).scheme.hom)
    ((M.X c₁).ηU τ₁) hη₁_gen hη₁_s
  let φK_U : M.KGlob →+* (M.X c₁).U_ab.toScheme.functionField :=
    schemeConstFieldHom M ((M.X c₁).U_ab.ι ≫ (M.C c₁).scheme.hom) hinj_U
  have hev_U_comp : ev_U.comp φK_U = orbitKGlobToComplex M :=
    genericPtFieldMap_comp_schemeConstFieldHom M _ hinj_U ((M.X c₁).ηU τ₁) hη₁_gen hη₁_s
  have hev_K1_comp : ev_K1.comp (orbitK1ConstHom M 𝔫 c₀ T) = orbitKGlobToComplex M :=
    genericPtFieldMap_comp_schemeConstFieldHom M _ _
      ((orbitK1Closure M 𝔫 c₀ T).point τ₀).left hτ₀ (Over.w _)
  let K₀ : Subfield ℂ := (orbitKGlobToComplex M).fieldRange
  let K_base : Subfield ℂ := ev_U.fieldRange
  have hK_le : K₀ ≤ K_base := by
    rintro _ ⟨k, rfl⟩
    exact ⟨φK_U k, RingHom.congr_fun hev_U_comp k⟩
  have hK_closed : ∀ x : ℂ, x ∈ K_base → IsAlgebraic K₀ x → x ∈ K₀ := by
    rintro _ ⟨u, rfl⟩ hx_alg
    let : Algebra M.KGlob (M.X c₁).U_ab.toScheme.functionField := φK_U.toAlgebra
    have hu_alg : IsAlgebraic M.KGlob u := by
      obtain ⟨P, hP0, hPu⟩ := hx_alg
      let eK₀ : M.KGlob ≃+* K₀ := RingEquiv.ofBijective (orbitKGlobToComplex M).rangeRestrict
        ⟨fun a b h ↦ (orbitKGlobToComplex M).injective (congrArg Subtype.val h),
         fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩
      refine ⟨P.map eK₀.symm.toRingHom, (Polynomial.map_ne_zero_iff eK₀.symm.injective).mpr hP0, ?_⟩
      apply ev_U.injective
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
      have hcomp : (ev_U.comp (algebraMap M.KGlob (M.X c₁).U_ab.toScheme.functionField)).comp
          eK₀.symm.toRingHom = algebraMap K₀ ℂ := by
        ext ⟨_, k, rfl⟩
        change ev_U (φK_U (eK₀.symm (eK₀ k))) = orbitKGlobToComplex M k
        rw [RingEquiv.symm_apply_apply]
        exact RingHom.congr_fun hev_U_comp k
      rw [hcomp]
      exact hPu
    obtain ⟨k, hk⟩ := isAlgClosedIn_Uab_glob M c₁ hinj_U u hu_alg
    exact ⟨k, by rw [← hk]; exact (RingHom.congr_fun hev_U_comp k).symm⟩
  have hz₀_alg : IsAlgebraic K₀ (ev_K1 y) := by
    obtain ⟨P, hP0, hPy⟩ := hy
    let eK₀ : M.KGlob →+* K₀ := (orbitKGlobToComplex M).rangeRestrict
    refine ⟨P.map eK₀, (Polynomial.map_ne_zero_iff fun a b h ↦
      (orbitKGlobToComplex M).injective (congrArg Subtype.val h)).mpr hP0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap K₀ ℂ).comp eK₀ = ev_K1.comp (orbitK1ConstHom M 𝔫 c₀ T) := by
      ext k; exact (RingHom.congr_fun hev_K1_comp k).symm
    rw [hcomp, ← Polynomial.hom_eval₂]
    change ev_K1 (Polynomial.aeval y P) = 0
    rw [hPy, map_zero]
  have hz₀_not : ev_K1 y ∉ K₀ := by
    rintro ⟨k, hk⟩
    apply hy_not
    refine ⟨k, ev_K1.injective ?_⟩
    exact (RingHom.congr_fun hev_K1_comp k).trans hk
  obtain ⟨σ, hσ_ne⟩ := exists_sigma_fixing_subfield_ne K₀ K_base hK_le hK_closed hz₀_alg hz₀_not
  refine ⟨K_base, σ, fun k ↦ hK_le ⟨k, rfl⟩, ?_, hσ_ne⟩
  have hfac := specMap_genericPtFieldMap_fromSpecStalk ((M.X c₁).ηU τ₁) hη₁_gen
  have hσ_ev : genericPtFieldMap ((M.X c₁).ηU τ₁) hη₁_gen ≫ CommRingCat.ofHom σ.toRingHom =
      genericPtFieldMap ((M.X c₁).ηU τ₁) hη₁_gen := by
    apply CommRingCat.hom_ext; ext u
    exact σ.commutes ⟨ev_U u, ⟨u, rfl⟩⟩
  rw [← hfac, ← Category.assoc]
  change (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (genericPtFieldMap ((M.X c₁).ηU τ₁) hη₁_gen)) ≫ _ = _
  rw [← Spec.map_comp, hσ_ev]

end SigmaBase

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
