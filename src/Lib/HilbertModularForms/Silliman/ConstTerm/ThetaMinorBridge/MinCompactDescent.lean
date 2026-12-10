module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.QSeriesEval
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitAbelianMatch
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameGlobQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedBirationalData
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherAffine
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspChartLanding
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.HaveI

/-!
# Birational Descent of Minimal-Compactification Sections

1. `qSeriesEvalP3_formalQSeriesOfLe`: transfers `QSeriesEvalP3` along `formalQSeriesOfLe hM ℂ`.
2. `orbAugPt_comp_pab` & `rmAugNullMapToC0_comp_ηU_eq`: complex-point projections from
   `yOrbAbelianComplexPt (g • τ) ≫ orbToAug o k` to `X.U_ab` and `C0_aug`.
3. `descend_minCompact_section_to_C_aug`: descends a section on `ν ⁻¹ᵁ D₊(Sum.inl 0)` across the
   birational open `B.W_ab` to an open `W_U ⊆ C_aug`, matching `ψ_Y_to_C_aug` in `K(C_aug)` and
   `ℂ`-point evaluation on `{H_bir ≠ 0} ∩ {LandsIn V₀}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField NumberField.InfinitePlace Opposite Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn New.LineBundle
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section DescentHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Transfers `QSeriesEvalP3` along a lattice inclusion `M₁ ≤ M₂`. -/
lemma qSeriesEvalP3_formalQSeriesOfLe {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) (Q : FormalQSeries F M₁ ℂ)
    {τ : HilbertHalfSpace F} {v : ℂ} (hQ : QSeriesEvalP3 Q τ v) :
    QSeriesEvalP3 (formalQSeriesOfLe hM ℂ Q) τ v := by
  classical
  let emb : PosSupport M₁ → PosSupport M₂ := fun ν ↦ ⟨ν.1, hM ν.2.1, ν.2.2⟩
  have hemb : Function.Injective emb := fun a b hab ↦
    Subtype.ext (congrArg (Subtype.val : PosSupport M₂ → F) hab)
  have hout (μ : PosSupport M₂) (hμ : μ ∉ Set.range emb) :
      (formalQSeriesOfLe hM ℂ Q).coeff μ * eF μ.1 τ = 0 := by
    have hnot : μ.1 ∉ (M₁ : FractionalIdeal (𝓞 F)⁰ F) := fun h1 ↦ hμ ⟨⟨μ.1, h1, μ.2.2⟩, rfl⟩
    change (if h : μ.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then Q.coeff ⟨μ.1, h, μ.2.2⟩ else 0) *
      eF μ.1 τ = 0
    rw [dite_eq_right hnot, zero_mul]
  have hin (ν : PosSupport M₁) :
      (formalQSeriesOfLe hM ℂ Q).coeff (emb ν) * eF (emb ν).1 τ = Q.coeff ν * eF ν.1 τ := by
    change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then Q.coeff ⟨ν.1, h, ν.2.2⟩ else 0) *
      eF ν.1 τ = Q.coeff ν * eF ν.1 τ
    rw [dite_eq_left ν.2.1]
  refine ⟨(hemb.summable_iff fun μ hμ ↦ by rw [hout μ hμ, norm_zero]).mp
      (hQ.1.congr fun ν ↦ by dsimp only [Function.comp_apply]; rw [hin ν]),
    (hemb.hasSum_iff hout).mp
      (hQ.2.congr_fun fun ν ↦ by dsimp only [Function.comp_apply]; rw [hin ν])⟩

lemma orbAugPt_comp_pab {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux]
    {hpm : ¬ p ∣ m_aux} (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (k : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (g : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
    let c₀ := orbitBaseClass 𝔫 o
    let c_k := orbitClass 𝔫 c₀ k.2
    (yOrbAbelianComplexPt M 𝔫 c₀ (g • τ) ≫ orbToAug M 𝔫 o k) ≫
        finiteToAbelianOfRmMinCompactAug (M.X c_k) (M.C_aug c_k) (M.hA3 c_k) =
      (M.X c_k).ηU ((orbitElem M 𝔫 c₀ k.1 k.2 * g) • τ) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  intro c₀ c_k
  rw [Category.assoc, show orbToAug M 𝔫 o k ≫ finiteToAbelianOfRmMinCompactAug _ _ _ =
      orbToAbelian M 𝔫 o k from rfl,
    yOrbAbelianComplexPt_comp_orbToAbelian M 𝔫 o k (g • τ), gl2_mul_smul]

lemma rmAugNullMapToC0_comp_ηU_eq {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    (M.X c).ηU τ ≫ rmAugNullMapToC0 (M.X c) (M.C0_aug c) = ((M.C0_aug c).point τ).left := by
  rw [← rmAugGraphSection_comp_projNull (M.X c) (M.C_aug c), ← Category.assoc,
    rmAugGraphSection_comp_ηU]
  exact congrArg Over.Hom.left (rmAugProjNull_comp_point (M.C_aug c) τ)

private lemma ofSection_fromSpecStalk_gen {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]
    (V : Z.Opens) [Nonempty V] (r : Γ(Z, V)) :
    ofSection r Z.functionField (Z.fromSpecStalk (genericPoint Z)) =
      (Z.germToFunctionField V).hom r := by
  have hη : genericPoint Z ∈ V := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V
  have hpre : Z.fromSpecStalk (genericPoint Z) ⁻¹ᵁ V = ⊤ :=
    Scheme.fromSpecStalk_preimage_eq_top hη
  have hL : LandsIn (Z.fromSpecStalk (genericPoint Z)) V :=
    (landsIn_iff_preimage_eq_top_gen _ _).mpr hpre
  rw [ofSection_eq hL]
  have h1 : (Z.fromSpecStalk (genericPoint Z)).appLE V ⊤ hpre.ge =
      Z.germToFunctionField V ≫ (Scheme.ΓSpecIso Z.functionField).inv := by
    change _ ≫ (Spec _).presheaf.map _ = _
    rw [Scheme.fromSpecStalk_app hη, Category.assoc, Category.assoc, ← Functor.map_comp, ← op_comp]
    rfl
  change ((Z.fromSpecStalk (genericPoint Z)).appLE V ⊤ hpre.ge ≫
    (Scheme.ΓSpecIso Z.functionField).hom) r = _
  rw [h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma ofSection_specMap_comp {Z : Scheme.{0}} {V : Z.Opens} {A B : CommRingCat.{0}}
    (φ : A ⟶ B) (t : Spec A ⟶ Z) (ht : LandsIn t V) (r : Γ(Z, V)) :
    ofSection r B (Spec.map φ ≫ t) = φ.hom (ofSection r A t) := by
  have hpre : t ⁻¹ᵁ V = ⊤ := (landsIn_iff_preimage_eq_top_gen _ _).mp ht
  have ht' : LandsIn (Spec.map φ) (⊤ : (Spec A).Opens) := New.landsIn_top
  rw [← ofSection_appLE (x := Spec.map φ) t hpre.ge r ht',
    ofSection_eq ht', ofSection_eq ht]
  have hnat : (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso B).hom =
      (Scheme.ΓSpecIso A).hom ≫ φ := by
    rw [← cancel_epi (Scheme.ΓSpecIso A).inv, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality φ, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact ConcreteCategory.congr_hom hnat ((t.appLE V ⊤ hpre.ge).hom r)

/-- Descends a section on `W_Y = ν ⁻¹ᵁ V₀` across the birational open `B.W_ab` to an open
`W_U ⊆ C_aug` matching both `ψ_Y_to_C_aug` in `K(C_aug)` and `ℂ`-point evaluation on
`{H_bir ≠ 0} ∩ {LandsIn V₀}`. -/
lemma descend_minCompact_section_to_C_aug {P : PolarizationData F} {p m_aux : ℕ}
    [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (B : BirationalFiniteToAbelianData U c)
    (hV₀_wit : ∃ τ : HilbertHalfSpace F,
      B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0 ∧
      LandsIn ((U.G.C0_aug c).point τ).left ((rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0))) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
    letI : AlgebraicGeometry.IsIntegral (U.G.C_aug c).scheme.left := isIntegral_C_aug_glob U.G c
    let V₀ := (rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0)
    let W_Y := rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) ⁻¹ᵁ V₀
    let U_Y := augMinCompactOpen (U.G.X c) (U.G.C_aug c)
    let p_ab := finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)
    ∀ (_hWY : Nonempty W_Y) (f : Γ(U.G.Y c, W_Y)),
      ∃ (W_U : (U.G.C_aug c).scheme.left.Opens) (_ : Nonempty W_U)
        (x : Γ((U.G.C_aug c).scheme.left, W_U)),
        ((U.G.C_aug c).scheme.left.germToFunctionField W_U).hom x =
          (ψ_Y_to_C_aug U.G c).hom (((U.G.Y c).germToFunctionField W_Y).hom f) ∧
        ∀ (τ : HilbertHalfSpace F) (q : Spec (.of ℂ) ⟶ U_Y.toScheme),
          q ≫ p_ab = (U.G.X c).ηU τ →
          B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0 →
          LandsIn ((U.G.C0_aug c).point τ).left V₀ →
          LandsIn ((U.G.C_aug c).point τ).left W_U ∧
            ofSection x (.of ℂ) ((U.G.C_aug c).point τ).left =
              ofSection f (.of ℂ) (q ≫ U_Y.ι) := by
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : AlgebraicGeometry.IsIntegral (U.G.C_aug c).scheme.left := isIntegral_C_aug_glob U.G c
  intro V₀ W_Y U_Y p_ab hWY f
  let X := U.G.X c; let C_aug := U.G.C_aug c; let C0 := U.G.C0_aug c
  let ν := rmMinCompactAugToNull X C_aug
  let gs := rmAugGraphSection X C_aug
  have hgs_fac : (rmAugOpenAbelianIso X C_aug).inv ≫ (rmAugOpenAbelianLocus X C_aug).ι = gs :=
    IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion gs := hgs_fac ▸ inferInstance
  let W_ab' : X.U_ab.toScheme.Opens := B.W_ab ⊓ rmThetaOpen X 0
  let p_W := p_ab.resLE B.W_ab (p_ab ⁻¹ᵁ B.W_ab) le_rfl
  let : IsIso p_W := B.hW_ab_iso
  let s_U_Y : W_ab'.toScheme ⟶ U_Y.toScheme :=
    X.U_ab.toScheme.homOfLE inf_le_left ≫ inv p_W ≫ (p_ab ⁻¹ᵁ B.W_ab).ι
  have hs_pab : s_U_Y ≫ p_ab = W_ab'.ι := by
    dsimp only [s_U_Y]
    rw [Category.assoc, Category.assoc, ← Scheme.Hom.resLE_comp_ι p_ab le_rfl,
      ← Category.assoc (inv p_W), IsIso.inv_hom_id, Category.id_comp]
    exact X.U_ab.toScheme.homOfLE_ι inf_le_left
  have hs_WY : (⊤ : W_ab'.toScheme.Opens) ≤ (s_U_Y ≫ U_Y.ι) ⁻¹ᵁ W_Y := by
    intro y _
    change (s_U_Y ≫ U_Y.ι ≫ ν) y ∈ V₀
    rw [← finiteToAbelianOfRmMinCompactAug_comp X C_aug (U.G.hA3 c), ← Category.assoc, hs_pab]
    have hy : W_ab'.ι y ∈ rmThetaOpen X 0 := y.2.2
    rwa [← preimage_rmAugC0Bundle_inl_eq_rmThetaOpen X C0 0] at hy
  let j_U : W_ab'.toScheme ⟶ C_aug.scheme.left := W_ab'.ι ≫ gs
  let W_U : C_aug.scheme.left.Opens := j_U.opensRange
  let e_U : W_ab'.toScheme ≅ W_U.toScheme := j_U.isoOpensRange
  let s_U : W_U.toScheme ⟶ U.G.Y c := e_U.inv ≫ s_U_Y ≫ U_Y.ι
  have hsU_WY : (⊤ : W_U.toScheme.Opens) ≤ s_U ⁻¹ᵁ W_Y := fun y _ ↦ hs_WY (Set.mem_univ (e_U.inv y))
  let x : Γ(C_aug.scheme.left, W_U) := W_U.topIso.hom ((s_U.appLE W_Y ⊤ hsU_WY).hom f)
  have hlift_uniq {S : Scheme.{0}} (t : S ⟶ W_ab'.toScheme) (q : S ⟶ U_Y.toScheme)
      (hq : q ≫ p_ab = t ≫ W_ab'.ι) : t ≫ s_U_Y = q := by
    have hmem (r : S ⟶ U_Y.toScheme) (hr : r ≫ p_ab = t ≫ W_ab'.ι) :
        Set.range r ⊆ Set.range (p_ab ⁻¹ᵁ B.W_ab).ι := by
      rintro _ ⟨z, rfl⟩
      exact ⟨⟨r z, show (r ≫ p_ab) z ∈ B.W_ab by rw [hr]; exact (t z).2.1⟩, rfl⟩
    let l1 := IsOpenImmersion.lift (p_ab ⁻¹ᵁ B.W_ab).ι (t ≫ s_U_Y)
      (hmem _ (by rw [Category.assoc, hs_pab]))
    let l2 := IsOpenImmersion.lift (p_ab ⁻¹ᵁ B.W_ab).ι q (hmem q hq)
    have hl : l1 = l2 := by
      rw [← cancel_mono p_W, ← cancel_mono B.W_ab.ι]
      calc l1 ≫ p_W ≫ B.W_ab.ι = (l1 ≫ (p_ab ⁻¹ᵁ B.W_ab).ι) ≫ p_ab := by
              rw [Scheme.Hom.resLE_comp_ι, Category.assoc]
        _ = (t ≫ s_U_Y) ≫ p_ab := by rw [IsOpenImmersion.lift_fac]
        _ = t ≫ W_ab'.ι := by rw [Category.assoc, hs_pab]
        _ = q ≫ p_ab := hq.symm
        _ = (l2 ≫ (p_ab ⁻¹ᵁ B.W_ab).ι) ≫ p_ab := by rw [IsOpenImmersion.lift_fac]
        _ = l2 ≫ p_W ≫ B.W_ab.ι := by rw [Scheme.Hom.resLE_comp_ι, Category.assoc]
    exact (IsOpenImmersion.lift_fac (p_ab ⁻¹ᵁ B.W_ab).ι (t ≫ s_U_Y) _).symm.trans
      ((congrArg (· ≫ (p_ab ⁻¹ᵁ B.W_ab).ι) hl).trans
        (IsOpenImmersion.lift_fac (p_ab ⁻¹ᵁ B.W_ab).ι q _))
  have hlands_ab (τ : HilbertHalfSpace F) (hb : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0)
      (hV : LandsIn (C0.point τ).left V₀) : LandsIn (X.ηU τ) W_ab' := fun z _ ↦ by
    refine ⟨B.hH_lands τ hb trivial, ?_⟩
    rw [← preimage_rmAugC0Bundle_inl_eq_rmThetaOpen X C0 0]
    change (X.ηU τ ≫ rmAugNullMapToC0 X C0) z ∈ V₀
    rw [rmAugNullMapToC0_comp_ηU_eq]; exact hV trivial
  obtain ⟨τw, hbw, hVw⟩ := hV₀_wit
  let tw := hlands_ab τw hbw hVw (Set.mem_univ (closedPoint ℂ))
  have hWU_ne : Nonempty W_U := ⟨⟨j_U ⟨X.ηU τw (closedPoint ℂ), tw⟩, ⟨_, rfl⟩⟩⟩
  refine ⟨W_U, hWU_ne, x, ?_, ?_⟩
  · have hη_L : LandsIn (C_aug.scheme.left.fromSpecStalk (genericPoint C_aug.scheme.left)) W_U :=
      (landsIn_iff_preimage_eq_top_gen _ _).mpr
        (Scheme.fromSpecStalk_preimage_eq_top (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W_U))
    obtain ⟨tU, htU⟩ := hη_L.exists_lift
    let t_ab : Spec C_aug.scheme.left.functionField ⟶ W_ab'.toScheme := tU ≫ e_U.inv
    have ht_ab_gs : t_ab ≫ W_ab'.ι ≫ gs =
        C_aug.scheme.left.fromSpecStalk (genericPoint C_aug.scheme.left) := by
      dsimp only [t_ab]
      rw [Category.assoc, show W_ab'.ι ≫ gs = j_U from rfl,
        Scheme.Hom.isoOpensRange_inv_comp j_U, htU]
    have hUY_ne : (U_Y : Set (U.G.Y c)).Nonempty :=
      ⟨(s_U_Y ⟨X.ηU τw (closedPoint ℂ), tw⟩).1, (s_U_Y ⟨X.ηU τw (closedPoint ℂ), tw⟩).2⟩
    have hηY_UY : genericPoint (U.G.Y c) ∈ U_Y :=
      ((genericPoint_spec (U.G.Y c)).mem_open_set_iff U_Y.isOpen).mpr
        (by rw [Set.univ_inter]; exact hUY_ne)
    let toN : Spec C_aug.scheme.left.functionField ⟶ U.G.Y c :=
      (rmAugMinCompactData X C_aug).genMap.toNormalization
    have hgen_mem : Set.range toN ⊆ Set.range U_Y.ι := by
      rintro _ ⟨z, rfl⟩
      refine ⟨⟨toN z, ?_⟩, rfl⟩
      change toN z ∈ U_Y
      rw [show toN = Spec.map (ψ_Y_to_C_aug U.G c) ≫
        (U.G.Y c).fromSpecStalk (genericPoint (U.G.Y c)) from (ψ_Y_to_C_aug_spec U.G c).symm]
      change Spec.map (ψ_Y_to_C_aug U.G c) z ∈
        (U.G.Y c).fromSpecStalk (genericPoint (U.G.Y c)) ⁻¹ᵁ U_Y
      rw [Scheme.fromSpecStalk_preimage_eq_top hηY_UY]; trivial
    let g_U : Spec C_aug.scheme.left.functionField ⟶ U_Y.toScheme :=
      IsOpenImmersion.lift U_Y.ι toN hgen_mem
    have hg_U_ι : g_U ≫ U_Y.ι = toN := IsOpenImmersion.lift_fac _ _ _
    have hg_pab : g_U ≫ p_ab = t_ab ≫ W_ab'.ι := by
      apply (cancel_mono gs).mp
      rw [Category.assoc, Category.assoc, ht_ab_gs]
      exact finiteToAbelianOfRmMinCompactAug_comp_graphSection X C_aug (U.G.hA3 c) g_U hg_U_ι
    have htU_sU : tU ≫ s_U = Spec.map (ψ_Y_to_C_aug U.G c) ≫
        (U.G.Y c).fromSpecStalk (genericPoint (U.G.Y c)) :=
      (by change (tU ≫ e_U.inv) ≫ s_U_Y ≫ U_Y.ι = _
          rw [← Category.assoc, hlift_uniq t_ab g_U hg_pab, hg_U_ι]
          exact (ψ_Y_to_C_aug_spec U.G c).symm)
    have hL_ηY : LandsIn ((U.G.Y c).fromSpecStalk (genericPoint (U.G.Y c))) W_Y :=
      (landsIn_iff_preimage_eq_top_gen _ _).mpr
        (Scheme.fromSpecStalk_preimage_eq_top (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W_Y))
    rw [← ofSection_fromSpecStalk_gen W_U x, ← htU,
      show x = W_U.topIso.hom ((s_U.appLE W_Y ⊤ hsU_WY).hom f) from rfl,
      ofSection_topIso_hom, ofSection_appLE (x := tU) s_U hsU_WY f New.landsIn_top, htU_sU]
    exact (ofSection_specMap_comp (ψ_Y_to_C_aug U.G c) _ hL_ηY f).trans
      (congrArg (ψ_Y_to_C_aug U.G c).hom (ofSection_fromSpecStalk_gen W_Y f))
  · intro τ q hq hb hV
    obtain ⟨tW, htW⟩ := (hlands_ab τ hb hV).exists_lift
    have hpt : (C_aug.point τ).left = (tW ≫ e_U.hom) ≫ W_U.ι := by
      rw [← rmAugGraphSection_comp_ηU X C_aug τ, ← htW, Category.assoc,
        show W_ab'.ι ≫ gs = j_U from rfl, Category.assoc,
        ← Scheme.Hom.isoOpensRange_inv_comp j_U, ← Category.assoc e_U.hom, Iso.hom_inv_id,
        Category.id_comp]
    refine ⟨by rw [hpt]; exact fun z _ ↦ ((tW ≫ e_U.hom) z).2, ?_⟩
    rw [hpt, show x = W_U.topIso.hom ((s_U.appLE W_Y ⊤ hsU_WY).hom f) from rfl,
      ofSection_topIso_hom, ofSection_appLE (x := tW ≫ e_U.hom) s_U hsU_WY f (fun _ _ ↦ trivial)]
    dsimp only [s_U]
    rw [Category.assoc, ← Category.assoc e_U.hom, Iso.hom_inv_id, Category.id_comp,
      ← Category.assoc, hlift_uniq tW q (hq.trans htW.symm)]

end DescentHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
