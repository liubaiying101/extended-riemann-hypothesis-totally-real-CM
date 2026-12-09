module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeomIrreducibleOfAlgClosed
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinNorm
import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.UnramifiedOrbitCover
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# Integrality of the Normalized General-Cusp Join over `O_unr` (`Z0JoinNormIntegral`)

1. `specMap_comp_eq_fromSpecStalk_of_toStalkO`: the `Spec`-square needed by
   `geometricallyConnected_genericFiber_of_functionField_qExp` from a `toStalkO` identity.
2. `isIntegral_normUnr_of_qExp`: for an integral `X` dominant and of finite type over
   `Spec U.G.OGlob` with a `q`-expansion `K(X) →+* Frac(FormalQSeries F M K)` mapping constants to
   constants, the base change `normUnr U sX` of its self-normalization is integral.
3. `z0Join_qExpO_const` and `isIntegral_Z0JNormUnr`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

/-- `Spec`-square `Spec φK ≫ Spec (O → K) = fromSpecStalk η ≫ toBase` from `φK ∘ algebraMap =
toStalkO toBase η`. -/
theorem specMap_comp_eq_fromSpecStalk_of_toStalkO {O : Type} [CommRing O] [IsDomain O]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] (toBase : Y ⟶ Spec (.of O))
    (φK : FractionRing O →+* Y.functionField)
    (hφK : ∀ a : O, φK (algebraMap O (FractionRing O) a) = toStalkO toBase (genericPoint Y) a) :
    Spec.map (CommRingCat.ofHom φK) ≫ Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))) =
      Y.fromSpecStalk (genericPoint Y) ≫ toBase := by
  apply ext_to_Spec
  change (Scheme.ΓSpecIso _).inv ≫ (Spec.map _ ≫ Spec.map _).appTop =
    (Scheme.ΓSpecIso _).inv ≫ (Y.fromSpecStalk _ ≫ toBase).appTop
  rw [← Spec.map_comp, ← Scheme.ΓSpecIso_inv_naturality, Scheme.Hom.comp_appTop, ← Category.assoc,
    Scheme.fromSpecStalk_appTop]
  change _ = (((Scheme.ΓSpecIso _).inv ≫ toBase.appTop) ≫ Y.presheaf.germ ⊤ (genericPoint Y) trivial) ≫
    (Scheme.ΓSpecIso _).inv ≫ (Spec _).presheaf.map (𝟙 _)
  congr 1
  ext a
  exact hφK a

section NormUnrIntegral

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Integrality of `normUnr U sX` from a constant-preserving function-field `q`-expansion. -/
theorem isIntegral_normUnr_of_qExp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (sX : X ⟶ Spec (.of U.G.OGlob))
    [LocallyOfFiniteType sX] [IsDominant sX] (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (φK : U.G.KGlob →+* X.functionField)
    (hφK : ∀ a : U.G.OGlob, φK (algebraMap U.G.OGlob U.G.KGlob a) = toStalkO sX (genericPoint X) a)
    (qExp :
      letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : IsDomain (FormalQSeries F M U.G.KGlob) := isDomain_formalQSeries
      X.functionField →+* FractionRing (FormalQSeries F M U.G.KGlob))
    (hqExp :
      letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : IsDomain (FormalQSeries F M U.G.KGlob) := isDomain_formalQSeries
      ∀ c : U.G.KGlob, qExp (φK c) =
        algebraMap (FormalQSeries F M U.G.KGlob) _ (FormalQSeries.constHom c)) :
    AlgebraicGeometry.IsIntegral (normUnr U sX) := by
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have _ : CharZero U.G.OGlob := U.G.charZero_OGlob
  let _ : IsDedekindDomain U.G.OGlob := U.G.isDedekindDomain_OGlob
  let _ : IsDomain (FormalQSeries F M U.G.KGlob) := isDomain_formalQSeries
  let Y := selfNorm X
  let toBase : Y ⟶ Spec (.of U.G.OGlob) := selfNormTo X ≫ sX
  let e : X.functionField →+* Y.functionField := (dominantFunctionFieldMap (selfNormTo X)).hom
  let eInv : Y.functionField →+* X.functionField :=
    (NormScheme.normFunctionFieldHom X X.functionField).hom
  have heInv (z : X.functionField) : eInv (e z) = z :=
    (NormScheme.normFunctionFieldHom_commutes X X.functionField z).trans
      (by rw [Algebra.algebraMap_self, RingHom.id_apply])
  have hφK' (a : U.G.OGlob) :
      (e.comp φK) (algebraMap U.G.OGlob U.G.KGlob a) = toStalkO toBase (genericPoint Y) a := by
    rw [RingHom.comp_apply, hφK]
    have h := ConcreteCategory.congr_hom
      (germToFunctionField_comp_dominantFunctionFieldMap (selfNormTo X) ⊤) (toGlobalO sX a)
    change e (X.germToFunctionField ⊤ (toGlobalO sX a)) = _
    refine h.trans ?_
    change (Y.presheaf.germ _ (genericPoint Y) _).hom ((selfNormTo X).app ⊤ (toGlobalO sX a)) =
      (Y.presheaf.germ ⊤ (genericPoint Y) _).hom
        (((Scheme.ΓSpecIso (.of U.G.OGlob)).inv ≫ (selfNormTo X ≫ sX).appTop).hom a)
    rw [Scheme.Hom.comp_appTop]
    rfl
  have hcomm := specMap_comp_eq_fromSpecStalk_of_toStalkO toBase (e.comp φK) hφK'
  have hgc := geometricallyConnected_genericFiber_of_functionField_qExp toBase M (e.comp φK) hcomm
    (qExp.comp eInv) (fun c ↦ by rw [RingHom.comp_apply, RingHom.comp_apply, heInv, hqExp])
  have : Flat toBase := flat_of_isDominant_over_dedekind toBase
  have : Flat (pullback.snd toBase (gUnr U)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback toBase (gUnr U)) inferInstance
  have : IsNormalScheme (normUnr U sX) := isNormalScheme_normUnr U sX
  have := locallyOfFiniteType_selfNorm_base U sX
  exact isIntegral_pullback_of_geometricallyConnected_genericFiber U.S.toUnr U.S.toUnr_injective
    toBase hgc

end NormUnrIntegral

section Z0JoinIntegral

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `z0Join_φ₀` maps `U.G.OGlob`-constants to constant series. -/
lemma z0Join_φ₀_toOpenO {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q}
    (stp : Z0QExpSetup U 𝔫 q ch) (a : U.G.OGlob) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
    z0Join_φ₀ stp (toOpenO (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom stp.W₀ a) =
      algebraMap (FormalQSeries F (z0AmbLat ch) U.G.OGlob) _ (FormalQSeries.constHom a) := by
  let M := U.G; let c₀ := ch.c₀; let c_q := ch.c_q
  let _ := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
  let _ := openAlgebraO (M.C0_aug c_q).scheme.hom stp.V₂
  let _ := openAlgebraO (Z0JoinGlob M 𝔫 c₀ c_q ch.g_q).scheme.hom stp.W₀
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
  have h1 : toOpenO (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom stp.W₀ a =
      z0PiTens stp (algebraMap M.OGlob _ a) := ((z0PiTens stp).commutes a).symm
  rw [h1, z0Join_φ₀_z0PiTens, (z0PhiTens stp).commutes]
  rfl

/-- `z0Join_qExpO` maps `U.G.OGlob`-constants to constant series. -/
theorem z0Join_qExpO_const (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q) (a : U.G.OGlob) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left :=
      isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
    z0Join_qExpO U 𝔫 q ch (toStalkO (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom
        (genericPoint _) a) =
      algebraMap (FormalQSeries F (z0AmbLat ch) U.G.OGlob) _ (FormalQSeries.constHom a) := by
  let stp := mkZ0QExpSetup U 𝔫 q ch
  let _ : AlgebraicGeometry.IsIntegral (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left :=
    isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  let _ : Nonempty stp.W₀ := ⟨⟨genericPoint _, stp.hgenW₀⟩⟩
  rw [← germ_toOpenO_eq_toStalkO _ stp.W₀ stp.hgenW₀ a, z0Join_qExpO_germ, z0Join_φ₀_toOpenO]

/-- **Integrality of `Z0JNormUnr U 𝔫 ch`** via geometric connectedness of the generic fibre. -/
theorem isIntegral_Z0JNormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    AlgebraicGeometry.IsIntegral (Z0JNormUnr U 𝔫 ch) := by
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let R := Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  let _ : AlgebraicGeometry.IsIntegral R.scheme.left :=
    isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.KGlob) := isDomain_formalQSeries
  have : IsProper R.scheme.hom := isProper_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have : IsDominant (orbitBaseBase U.G 𝔫 ch.c₀) := by
    have : IsDominant (yOrbToBaseμ U.G 𝔫 ch.c₀ ≫ orbitBaseBase U.G 𝔫 ch.c₀) :=
      isDominant_yOrbBaseμ U.G 𝔫 ch.c₀
    exact IsDominant.of_comp (yOrbToBaseμ U.G 𝔫 ch.c₀) _
  have : IsDominant (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left :=
    isDominant_joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have : IsDominant R.scheme.hom := by
    rw [← Over.w (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q)]; infer_instance
  let sR := R.scheme.hom
  let η := genericPoint R.scheme.left
  have hconst := z0Join_qExpO_const U 𝔫 q ch
  have hinj : Function.Injective (toStalkO sR η) := fun a b hab ↦ by
    have h := congrArg (z0Join_qExpO U 𝔫 q ch) hab
    rw [hconst, hconst] at h
    have h0 := congrArg (fun f : FormalQSeries F (z0AmbLat ch) U.G.OGlob ↦ f.coeff (PosSupport.zero _))
      (IsFractionRing.injective _ _ h)
    change (if PosSupport.zero (z0AmbLat ch) = PosSupport.zero _ then a else 0) =
      (if PosSupport.zero (z0AmbLat ch) = PosSupport.zero _ then b else 0) at h0
    simpa using h0
  let φK : U.G.KGlob →+* R.scheme.left.functionField := IsFractionRing.lift hinj
  have hφK (a : U.G.OGlob) : φK (algebraMap U.G.OGlob U.G.KGlob a) = toStalkO sR η a :=
    IsFractionRing.lift_algebraMap hinj a
  let mK := mapFracFormalQSeriesRing (z0AmbLat ch) (IsFractionRing.injective U.G.OGlob U.G.KGlob)
  let qExp := mK.comp (z0Join_qExpO U 𝔫 q ch)
  have hq : ∀ c : U.G.KGlob, qExp (φK c) =
      algebraMap (FormalQSeries F (z0AmbLat ch) U.G.KGlob) _ (FormalQSeries.constHom c) := by
    refine fun c ↦ RingHom.congr_fun (IsFractionRing.ringHom_ext (A := U.G.OGlob)
      (f1 := qExp.comp φK) (f2 := (algebraMap (FormalQSeries F (z0AmbLat ch) U.G.KGlob) _).comp
        FormalQSeries.constHom) fun a ↦ ?_) c
    rw [RingHom.comp_apply, RingHom.comp_apply, hφK, RingHom.comp_apply, hconst,
      mapFracFormalQSeriesRing_algebraMap]
    congr 1; apply FormalQSeries.ext; funext ν
    change algebraMap U.G.OGlob U.G.KGlob (if ν = PosSupport.zero _ then a else 0) =
      if ν = PosSupport.zero _ then algebraMap U.G.OGlob U.G.KGlob a else 0
    split_ifs <;> simp
  exact isIntegral_normUnr_of_qExp U sR (z0AmbLat ch) φK hφK qExp hq

end Z0JoinIntegral

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
