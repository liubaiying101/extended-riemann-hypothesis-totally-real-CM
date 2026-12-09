module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorFamily
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.QSeriesEval
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.KoecherConst
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.KoecherConstAux
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.PowDescent
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Chart ↔ Fourier Compatibility & Koecher Power Relation (`he_pow`)

1. `RMChartQExpCompat`: minimal chart ↔ Fourier compatibility datum on `ctx : RMChartMinorCtx X ι_f`
   for both standard `∞` (`τ_cusp = id`) and general `p`-unramified cusps (`τ_cusp = γ_𝔟 • ·`).
2. `formalHodgePowTriv`: global isomorphism `(ι_f^* (rmHodgeLine X))^{⊗ N} ≅ 𝟙_{U_formal}` built
   from `e_iso : ω^{⊗ N} ≅ L₀^{⊗ (2N)}` and `ctx.hι_m₀`.
3. `exists_koecherPowRel_of_compat`: proves `he_pow` (`d₀ · e(s_j^{⊗ N}) = n₀ · u_θ j · (h_T j)^N`
   with `d₀, n₀ ∈ O_unr \ {0}` and `u_θ j ∈ Γ(U_formal, ⊤)ˣ`) via `rmKoecherConst_on_Uab`,
   `formalQSeries_eq_zero_of_eventually_atImInfty`, and 1-coefficient rationality descent.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.LineBundle New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section CompatStruct

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
  {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
  {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

/-- Minimal chart ↔ Fourier compatibility data on `ι_f : U_formal ⟶ X.U_ab` over `ctx.V'`. -/
structure RMChartQExpCompat
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr]
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ X.U_ab.toScheme}
    (ctx : RMChartMinorCtx X ι_f) [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))] where
  φ_unr : O_unr →+* ℂ
  hφ_unr_inj : Function.Injective φ_unr
  τ_cusp : HilbertHalfSpace F → HilbertHalfSpace F
  qExp : Γ(X.U_ab.toScheme, ctx.V') →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr
  hq_pull : ∀ a : Γ(X.U_ab.toScheme, ctx.V'),
    ι_f.appLE ctx.V' ⊤ ctx.htop_V' a =
      puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr) (qExp a)
  hq_eval : ∀ a : Γ(X.U_ab.toScheme, ctx.V'),
    ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      ∃ _hτ : New.LandsIn (X.ηU (τ_cusp τ)) ctx.V',
        QSeriesEvalP3 (TateCuspData.mapFormalQSeries φ_unr (qExp a).1.1) τ
          (ofSection a (.of ℂ) (X.ηU (τ_cusp τ)))
  h_T : (Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) →
    FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr
  u_norm : (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)ˣ
  C_minor : ℂˣ
  h_minor_eval :
    ∀ (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)),
      ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        ∃ (hτ : New.LandsIn (X.ηU (τ_cusp τ)) ctx.V') (u_τ : ℂˣ),
          QSeriesEvalP3
              (TateCuspData.mapFormalQSeries φ_unr
                ((u_norm : FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr).1.1)) τ (u_τ : ℂ) ∧
          let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU (τ_cusp τ))).toOver :=
            liftAddObjRM X (X.ηU (τ_cusp τ))
          have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom :=
            X.relDim
          have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU (τ_cusp τ))
          let θ₀ : ℂ := rmLevelThetaCoord (P.t cl) e_pol n r (τ_cusp τ) ctx.m₀ 0
          let eval_m : ℂ :=
            hodgeLinePowComplexEval (X.u (τ_cusp τ)) (rmZeroSectionEq X (τ_cusp τ))
              (Module.finrank ℚ F) (rmCardInfinitePlace F) 1
              (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU (τ_cusp τ)))
                  (Module.finrank ℚ F))).inv.hom.app ⊤)
                ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
                  (Module.finrank ℚ F) ℂ (X.ηU (τ_cusp τ))).hom.app ⊤
                  ((X.ηU (τ_cusp τ)).pullbackSectionsLE (rmHodgeLine X).obj ctx.V' ⊤
                    ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge (ctx.localMinor m))))
          QSeriesEvalP3 (TateCuspData.mapFormalQSeries φ_unr (h_T m).1.1) τ
            ((C_minor : ℂ)⁻¹ * (u_τ : ℂ) * θ₀⁻¹ ^ 2 * eval_m)

end CompatStruct

section TrivializationHelpers

lemma tensorPowUnitIso_hom_sectionTensorPow_one_gen {Y : Scheme.{0}} (k : ℕ) :
    ((TauCeti.tensorPowUnitIso (C := AlgebraicGeometry.InvertibleSheaf Y) k).hom.hom.app ⊤)
        (sectionTensorPow (𝟙_ (AlgebraicGeometry.InvertibleSheaf Y)) k (1 : Γ(Y, ⊤))) =
      (1 : Γ(Y, ⊤)) := by
  induction k with
  | zero =>
    rw [TauCeti.tensorPowUnitIso_zero]
    erw [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply, sectionTensorPow_zero]
  | succ k ih =>
    rw [TauCeti.tensorPowUnitIso_succ_hom, ObjectProperty.FullSubcategory.comp_hom,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    change ((TauCeti.tensorPowUnitIso (C := AlgebraicGeometry.InvertibleSheaf Y) k).hom.hom.app ⊤)
        (((λ_ (TauCeti.tensorPow (𝟙_ (AlgebraicGeometry.InvertibleSheaf Y)) k).obj).hom.app ⊤)
          (Scheme.Modules.tmulRight (𝟙_ Y.Modules)
            (sectionTensorPow (𝟙_ (AlgebraicGeometry.InvertibleSheaf Y)) k (1 : Γ(Y, ⊤)))
            (1 : Γ(Y, ⊤)))) =
      (1 : Γ(Y, ⊤))
    erw [Scheme.Modules.leftUnitor_hom_app_tmulRight]
    rw [one_smul, ih]

private lemma hodgeCanPowSectionAt_eq_of_evalOne_p3 {F : Type} [Field F] [NumberField F]
    {B : AbelianScheme (Spec (.of ℂ))} [New.AddObj B.toOver]
    (u : Uniformisation B.toOver (RMComplexSpace F)) (h0 : B.zeroSection = (u.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g B.toOver.hom] (hg : Fintype.card (InfinitePlace F) = g)
    (N : ℕ) (σ_ℂ : Γ((hodgeLine ℂ B g).obj, ⊤)) (c : ℂ)
      (h_ev1 : hodgeLinePowComplexEval u h0 g hg 1 (((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤) σ_ℂ) = c) :
    letI : Module ℂ Γ((hodgeLinePow ℂ B g N).obj, ⊤) := Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    sectionTensorPow (hodgeLine ℂ B g) N σ_ℂ = c ^ N • sectionTensorPow (hodgeLine ℂ B g) N (dzWedge u h0 g hg) := by
  refine (hodgeLinePowComplexEval u h0 g hg N).injective ?_
  have hL : hodgeLinePowComplexEval u h0 g hg N (sectionTensorPow (hodgeLine ℂ B g) N σ_ℂ) = c ^ N := by
    rw [hodgeLinePowComplexEval_sectionTensorPow, h_ev1]
  have hR : hodgeLinePowComplexEval u h0 g hg N (c ^ N • sectionTensorPow (hodgeLine ℂ B g) N (dzWedge u h0 g hg)) = c ^ N := by
    rw [(hodgeLinePowComplexEval u h0 g hg N).map_smul, smul_eq_mul, hodgeLinePowComplexEval_dzWedge, mul_one]
  exact hL.trans hR.symm

private lemma pull_hodgePow_direct_p3 {F : Type} [Field F] [NumberField F]
    {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g) (N : ℕ)
    {V' : S.Opens} (σ_S : Γ((globalHodgeLine S A g).obj, V'))
    (q : Spec (.of ℂ) ⟶ S) (hVq : ⊤ ≤ q ⁻¹ᵁ V') [New.AddObj (A.baseChange q).toOver]
    (u_q : Uniformisation (A.baseChange q).toOver (RMComplexSpace F))
    (h0_q : (A.baseChange q).zeroSection = (u_q.expMap 0).left) :
    let L_H := globalHodgeLine S A g
    letI : Module ℂ Γ(((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow L_H N)).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    haveI := smooth_baseChange A g q
    let c : ℂ := hodgeLinePowComplexEval u_q h0_q g hg 1
      (((ρ_ (hodgeLine ℂ (A.baseChange q) g)).inv.hom.app ⊤)
        ((globalHodgeLinePullbackModIso S A g ℂ q).hom.app ⊤
          (q.pullbackSectionsLE L_H.obj V' ⊤ hVq σ_S)))
    q.pullbackSectionsLE (TauCeti.tensorPow L_H N).obj V' ⊤ hVq (sectionTensorPow L_H N σ_S) =
      c ^ N • (globalHodgeLinePowPullbackIso S A g N ℂ q).inv.hom.app ⊤
        (sectionTensorPow (hodgeLine ℂ (A.baseChange q) g) N (dzWedge u_q h0_q g hg)) := by
  intro L_H c
  have := smooth_baseChange A g q
  let isoPow := globalHodgeLinePowPullbackIso S A g N ℂ q
  let _ : Module ℂ Γ((hodgeLinePow ℂ (A.baseChange q) g N).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let σ_ℂ : Γ((hodgeLine ℂ (A.baseChange q) g).obj, ⊤) :=
    (globalHodgeLinePullbackModIso S A g ℂ q).hom.app ⊤ (q.pullbackSectionsLE L_H.obj V' ⊤ hVq σ_S)
  have h_secℂ := hodgeCanPowSectionAt_eq_of_evalOne_p3 u_q h0_q g hg N σ_ℂ c rfl
  have h_pow : isoPow.hom.hom.app ⊤
      (q.pullbackSectionsLE (TauCeti.tensorPow L_H N).obj V' ⊤ hVq (sectionTensorPow L_H N σ_S)) =
      sectionTensorPow (hodgeLine ℂ (A.baseChange q) g) N σ_ℂ := by
    dsimp only [isoPow, globalHodgeLinePowPullbackIso, globalHodgeLinePow]
    rw [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Scheme.Modules.Hom.comp_app]
    erw [ConcreteCategory.comp_apply, monoidalTensorPowIso_pullback_sectionTensorPow,
      tensorPowMapIso_hom_app_sectionTensorPow]
    rfl
  have h_inv := congrArg (isoPow.inv.hom.app ⊤) (h_pow.trans h_secℂ)
  erw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app] at h_inv
  have h_id : isoPow.hom.hom ≫ isoPow.inv.hom = 𝟙 _ :=
    congrArg (fun f : (InvertibleSheaf.pullback q).obj _ ⟶ _ ↦ f.hom) isoPow.hom_inv_id
  erw [h_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply, hom_app_smul_specC] at h_inv
  exact h_inv

end TrivializationHelpers

section KoecherPowRelMain

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
  {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
  {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

lemma formalThetaNull_nonvanishing {X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C}
    {U_f : Scheme.{0}} {ι_f : U_f ⟶ X.U_ab.toScheme} (ctx : RMChartMinorCtx X ι_f) :
    let L_θ := (InvertibleSheaf.pullback ι_f).obj (rmThetaNullLine X)
    let s_θ := RMChartMinorCtx.pullbackSectionTop ι_f (rmThetaNullLine X) ⊤ (by simp)
      (thetaNullCoordSection (rmThetaNullProj X) ctx.m₀)
    L_θ.obj.nonvanishingLocus s_θ = ⊤ := by
  intro L_θ s_θ
  let eq_θ := eqToIso (AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj ι_f (rmThetaNullLine X))
  have hnv : L_θ.obj.nonvanishingLocus s_θ =
      ((Scheme.Modules.pullback ι_f).obj (rmThetaNullLine X).obj).nonvanishingLocus
        (ι_f.pullbackSectionsLE (rmThetaNullLine X).obj ⊤ ⊤ (by simp)
          (thetaNullCoordSection (rmThetaNullProj X) ctx.m₀)) :=
    (Scheme.Modules.nonvanishingLocus_hom_app eq_θ.symm
      (ι_f.pullbackSectionsLE (rmThetaNullLine X).obj ⊤ ⊤ (by simp)
        (thetaNullCoordSection (rmThetaNullProj X) ctx.m₀))).symm
  rw [hnv, ι_f.nonvanishingLocus_pullbackSectionsLE (by simp) _,
    nonvanishingLocus_thetaNullCoordSection, top_inf_eq]
  exact (landsIn_iff_preimage_eq_top_gen ι_f _).mp ctx.hι_m₀

/-- Global tensor-power trivialisation `(ι_f^* (rmHodgeLine X))^{⊗ N} ≅ 𝟙_{U_f}` induced by
`e_iso : ω^{⊗ N} ≅ L₀^{⊗ (2N)}` and the nowhere-vanishing theta coordinate `ctx.m₀`. -/
def formalHodgePowTriv (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    {U_f : Scheme.{0}} {ι_f : U_f ⟶ X.U_ab.toScheme} (ctx : RMChartMinorCtx X ι_f)
    {N : ℕ}
    (e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N)) :
    TauCeti.tensorPow ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj N ≅
      (𝟙_ U_f.Modules : U_f.Modules) :=
  let L_H := (InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)
  let L_θ := (InvertibleSheaf.pullback ι_f).obj (rmThetaNullLine X)
  let s_θ := RMChartMinorCtx.pullbackSectionTop ι_f (rmThetaNullLine X) ⊤ (by simp)
    (thetaNullCoordSection (rmThetaNullProj X) ctx.m₀)
  let e_θ : L_θ ≅ 𝟙_ (AlgebraicGeometry.InvertibleSheaf U_f) :=
    ObjectProperty.isoMk _ (isoUnitOfGenerator L_θ.obj s_θ (formalThetaNull_nonvanishing ctx)).symm
  let iso_inv : TauCeti.tensorPow L_H N ≅ 𝟙_ (AlgebraicGeometry.InvertibleSheaf U_f) :=
    (monoidalTensorPowIso (InvertibleSheaf.pullback ι_f) (rmHodgeLine X) N).symm ≪≫
      (InvertibleSheaf.pullback ι_f).mapIso e_iso ≪≫
      monoidalTensorPowIso (InvertibleSheaf.pullback ι_f) (rmThetaNullLine X) (2 * N) ≪≫
      TauCeti.tensorPowMapIso e_θ (2 * N) ≪≫
      TauCeti.tensorPowUnitIso (2 * N)
  (eqToIso (AlgebraicGeometry.InvertibleSheaf.tensorPow_obj L_H N)).symm ≪≫
    (ObjectProperty.ι _).mapIso iso_inv

lemma pullbackSectionTop_eq {S T : Scheme.{0}} (ι : T ⟶ S) (ω : InvertibleSheaf S)
    (V : S.Opens) (hV : ⊤ ≤ ι ⁻¹ᵁ V) (s : Γ(ω.obj, V)) :
    RMChartMinorCtx.pullbackSectionTop ι ω V hV s = ι.pullbackSectionsLE ω.obj V ⊤ hV s := by
  dsimp only [RMChartMinorCtx.pullbackSectionTop]
  erw [eqToHom_refl, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]

/-- Local coordinate `g_m ∈ Γ(X.U_ab, ctx.V')` comparing `e_iso(localMinor m ^⊗ N)` against
`(thetaNullCoordSection ctx.m₀)^{⊗ (2N)}` on `ctx.V'`. -/
lemma exists_localPowCoord (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    {U_f : Scheme.{0}} {ι_f : U_f ⟶ X.U_ab.toScheme} (ctx : RMChartMinorCtx X ι_f)
    [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    {N : ℕ} (_hN : 0 < N)
    (e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N))
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
    ∃ g_m : Γ(X.U_ab.toScheme, ctx.V'),
      Scheme.Modules.Hom.app (formalHodgePowTriv X ctx e_iso).hom ⊤
          (Scheme.Modules.tensorPowSection (ctx.globalMinor m) N) =
        (ι_f.appLE ctx.V' ⊤ ctx.htop_V').hom g_m ∧
      ∀ (τ : HilbertHalfSpace F) (hτ : New.LandsIn (X.ηU τ) ctx.V'),
        let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver :=
          liftAddObjRM X (X.ηU τ)
        have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom :=
          X.relDim
        have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
        let eval_m : ℂ :=
          hodgeLinePowComplexEval (X.u τ) (rmZeroSectionEq X τ)
            (Module.finrank ℚ F) (rmCardInfinitePlace F) 1
            (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU τ))
                (Module.finrank ℚ F))).inv.hom.app ⊤)
              ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
                (Module.finrank ℚ F) ℂ (X.ηU τ)).hom.app ⊤
                ((X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj ctx.V' ⊤
                  ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge (ctx.localMinor m))))
        ofSection g_m (.of ℂ) (X.ηU τ) *
            rmLevelThetaCoord (P.t cl) e_pol n r τ ctx.m₀ 0 ^ (2 * N) =
          kConstRatio cl he hn hr hr1 i X e_iso τ * eval_m ^ N := by
  let L_H := rmHodgeLine X
  let L_θ := rmThetaNullLine X
  let t₀ := thetaNullCoordSection (rmThetaNullProj X) ctx.m₀
  have hV'_le : ctx.V' ≤ L_θ.obj.nonvanishingLocus t₀ := by
    rw [nonvanishingLocus_thetaNullCoordSection]
    intro y hy
    obtain ⟨w, hw, hwy⟩ := hy
    have h0_eq : (rmThetaNullProj X) (ctx.hV.fromSpec w) = (rmThetaNullProj X) y :=
      congrArg (rmThetaNullProj X) hwy
    have hw_in : ctx.hV.fromSpec w ∈ (rmAbelianScheme X).zeroSection ⁻¹ᵁ X.N_U.opens ctx.m₀ := by
      have hw0 : ctx.A_V.zeroSection ≫ ctx.j_V = ctx.hV.fromSpec ≫ (rmAbelianScheme X).zeroSection := by
        dsimp only [RMChartMinorCtx.A_V, RMChartMinorCtx.j_V]
        erw [AbelianScheme.zeroSection_baseChange (rmAbelianScheme X) ctx.hV.fromSpec]
        exact Limits.pullback.lift_fst _ _ _
      change (rmAbelianScheme X).zeroSection (ctx.hV.fromSpec w) ∈ X.N_U.opens ctx.m₀
      have h0 := congrArg (fun f : Spec (.of Γ(X.U_ab.toScheme, ctx.V)) ⟶ (rmAbelianScheme X).toScheme ↦ f w) hw0
      change ctx.j_V (ctx.A_V.zeroSection w) = (rmAbelianScheme X).zeroSection (ctx.hV.fromSpec w) at h0
      rw [← h0]; exact hw
    rw [rmZeroSection_preimage_opens_eq X ctx.m₀] at hw_in
    change (rmThetaNullProj X) y ∈ (ProjSpace.hyperplaneBundle _).opens ctx.m₀
    rw [← h0_eq]; exact hw_in
  let t₀_V' : Γ(L_θ.obj, ctx.V') := L_θ.obj.presheaf.map ctx.V'.leTop.op t₀
  obtain ⟨g_m, hg_m⟩ := exists_smul_sectionTensorPow L_θ t₀ hV'_le (2 * N)
    (e_iso.hom.hom.app ctx.V' (sectionTensorPow L_H N (ctx.localMinor m)))
  refine ⟨g_m, ?_, fun τ hτ ↦ ?_⟩
  · -- Scheme-theoretic pullback along `ι_f`
    let L_Hf := (InvertibleSheaf.pullback ι_f).obj L_H
    let L_θf := (InvertibleSheaf.pullback ι_f).obj L_θ
    let s_θ := RMChartMinorCtx.pullbackSectionTop ι_f L_θ ⊤ (by simp) t₀
    let e_θ : L_θf ≅ 𝟙_ (AlgebraicGeometry.InvertibleSheaf U_f) :=
      ObjectProperty.isoMk _ (isoUnitOfGenerator L_θf.obj s_θ (formalThetaNull_nonvanishing ctx)).symm
    have he_θ_app : e_θ.hom.hom.app ⊤ s_θ = (1 : Γ(U_f, ⊤)) := by
      have h1 := isoUnitOfGenerator_hom_app_one L_θf.obj s_θ (formalThetaNull_nonvanishing ctx)
      change (isoUnitOfGenerator L_θf.obj s_θ (formalThetaNull_nonvanishing ctx)).inv.app ⊤ s_θ =
        (1 : Γ(U_f, ⊤))
      conv_lhs => arg 2; rw [← h1]
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    have h_glob_eq : Scheme.Modules.Hom.app (formalHodgePowTriv X ctx e_iso).hom ⊤
          (Scheme.Modules.tensorPowSection (ctx.globalMinor m) N) =
        ((TauCeti.tensorPowUnitIso (C := AlgebraicGeometry.InvertibleSheaf U_f) (2 * N)).hom.hom.app ⊤)
          ((TauCeti.tensorPowMapIso e_θ (2 * N)).hom.hom.app ⊤
            ((monoidalTensorPowIso (InvertibleSheaf.pullback ι_f) L_θ (2 * N)).hom.hom.app ⊤
              (((InvertibleSheaf.pullback ι_f).map e_iso.hom).hom.app ⊤
                ((monoidalTensorPowIso (InvertibleSheaf.pullback ι_f) L_H N).inv.hom.app ⊤
                  (sectionTensorPow L_Hf N (ctx.globalMinor m)))))) := by
      rw [sectionTensorPow_eq_tensorPowSection L_Hf N (ctx.globalMinor m)]
      rfl
    have h_pull_m : (monoidalTensorPowIso (InvertibleSheaf.pullback ι_f) L_H N).inv.hom.app ⊤
          (sectionTensorPow L_Hf N (ctx.globalMinor m)) =
        ι_f.pullbackSectionsLE (TauCeti.tensorPow L_H N).obj ctx.V' ⊤ ctx.htop_V'
          (sectionTensorPow L_H N (ctx.localMinor m)) := by
      have hgm : ctx.globalMinor m = ι_f.pullbackSectionsLE L_H.obj ctx.V' ⊤ ctx.htop_V'
          (ctx.localMinor m) := pullbackSectionTop_eq ι_f L_H ctx.V' ctx.htop_V' (ctx.localMinor m)
      have h_pb := monoidalTensorPowIso_pullback_sectionTensorPow ι_f L_H N ctx.htop_V'
        (ctx.localMinor m)
      rw [hgm, ← h_pb]
      exact invertIso_app_cancel (monoidalTensorPowIso (InvertibleSheaf.pullback ι_f) L_H N) ⊤ _
    have h_eiso_nat : (((InvertibleSheaf.pullback ι_f).map e_iso.hom).hom.app ⊤)
          (ι_f.pullbackSectionsLE (TauCeti.tensorPow L_H N).obj ctx.V' ⊤ ctx.htop_V'
            (sectionTensorPow L_H N (ctx.localMinor m))) =
        (ι_f.appLE ctx.V' ⊤ ctx.htop_V').hom g_m •
          ι_f.pullbackSectionsLE (TauCeti.tensorPow L_θ (2 * N)).obj ⊤ ⊤ (by simp)
            (sectionTensorPow L_θ (2 * N) t₀) := by
      have hnat := (Scheme.Hom.pullbackSectionsLE_naturality ι_f (TauCeti.tensorPow L_H N).obj
        ctx.V' ⊤ ctx.htop_V' e_iso.hom.hom (sectionTensorPow L_H N (ctx.localMinor m))).symm
      change ι_f.pullbackSectionsLE (TauCeti.tensorPow L_θ (2 * N)).obj ctx.V' ⊤ ctx.htop_V'
          (e_iso.hom.hom.app ctx.V' (sectionTensorPow L_H N (ctx.localMinor m))) = _ at hnat
      erw [← hnat, hg_m]
      rw [(ι_f.pullbackSectionsLE (TauCeti.tensorPow L_θ (2 * N)).obj ctx.V' ⊤ ctx.htop_V').map_smulₛₗ]
      congr 1
      rw [← map_sectionTensorPow L_θ (2 * N) _ t₀]
      erw [← Scheme.Hom.pullbackSectionsLE_map ι_f (TauCeti.tensorPow L_θ (2 * N)).obj
        ⊤ ⊤ (by simp) _ ctx.htop_V' (sectionTensorPow L_θ (2 * N) t₀)]
    have h_mθ : (monoidalTensorPowIso (InvertibleSheaf.pullback ι_f) L_θ (2 * N)).hom.hom.app ⊤
          (ι_f.pullbackSectionsLE (TauCeti.tensorPow L_θ (2 * N)).obj ⊤ ⊤ (by simp)
            (sectionTensorPow L_θ (2 * N) t₀)) =
        sectionTensorPow L_θf (2 * N) s_θ := by
      dsimp only [s_θ]
      rw [pullbackSectionTop_eq ι_f L_θ ⊤ (by simp) t₀]
      erw [monoidalTensorPowIso_pullback_sectionTensorPow ι_f L_θ (2 * N) (by simp) t₀]
    rw [h_glob_eq, h_pull_m, h_eiso_nat]
    erw [Scheme.Modules.Hom.app_smul (monoidalTensorPowIso (InvertibleSheaf.pullback ι_f) L_θ (2 * N)).hom.hom]
    rw [h_mθ, Scheme.Modules.Hom.app_smul (TauCeti.tensorPowMapIso e_θ (2 * N)).hom.hom,
      tensorPowMapIso_hom_app_sectionTensorPow, he_θ_app,
      Scheme.Modules.Hom.app_smul (TauCeti.tensorPowUnitIso (C := AlgebraicGeometry.InvertibleSheaf U_f) (2 * N)).hom.hom,
      tensorPowUnitIso_hom_sectionTensorPow_one_gen (2 * N)]
    change (ι_f.appLE ctx.V' ⊤ ctx.htop_V').hom g_m * (1 : Γ(U_f, ⊤)) = _
    exact mul_one _
  · -- Complex evaluation at `X.ηU τ`
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
    let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
    let _ : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj (TauCeti.tensorPow L_θ (2 * N))).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    let _ : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj (TauCeti.tensorPow L_H N)).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    have hVq : (⊤ : (Spec (.of ℂ)).Opens) ≤ (X.ηU τ) ⁻¹ᵁ ctx.V' :=
      ((landsIn_iff_preimage_eq_top _ _).mp hτ).ge
    have h_pull_θ : (X.ηU τ).pullbackSectionsLE (TauCeti.tensorPow L_θ (2 * N)).obj ctx.V' ⊤ hVq
          (g_m • sectionTensorPow L_θ (2 * N) (L_θ.obj.presheaf.map
            (homOfLE (hV'_le.trans (L_θ.obj.nonvanishingLocus_le t₀))).op t₀)) =
        (ofSection g_m (.of ℂ) (X.ηU τ) * rmLevelThetaCoord (P.t cl) e_pol n r τ ctx.m₀ 0 ^ (2 * N)) •
          thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ) (rmThetaNull_isHomogeneousCoords X τ) (2 * N) := by
      rw [pullbackSectionsLE_smul_ofSection, ← map_sectionTensorPow L_θ (2 * N) _ t₀,
        Scheme.Hom.pullbackSectionsLE_map (X.ηU τ) (TauCeti.tensorPow L_θ (2 * N)).obj
          ⊤ ⊤ (by simp) _ hVq _]
      erw [pullback_sectionTensorPow_thetaNullCoord (rmThetaNullProj X) (X.ηU τ)
        (rmThetaNull_isHomogeneousCoords X τ) (2 * N) ctx.m₀, smul_smul]; rfl
    have h_pull_H := pull_hodgePow_direct_p3 (rmAbelianScheme X) (Module.finrank ℚ F)
      (rmCardInfinitePlace F) N (ctx.localMinor m) (X.ηU τ) hVq (X.u τ) (rmZeroSectionEq X τ)
    change (X.ηU τ).pullbackSectionsLE (TauCeti.tensorPow L_H N).obj ctx.V' ⊤ hVq
          (sectionTensorPow L_H N (ctx.localMinor m)) =
        _ ^ N • hodgeCanPowSection cl he hn hr hr1 i X τ N at h_pull_H
    have hnat : (((InvertibleSheaf.pullback (X.ηU τ)).map e_iso.hom).hom.app ⊤)
          ((X.ηU τ).pullbackSectionsLE (TauCeti.tensorPow L_H N).obj ctx.V' ⊤ hVq
            (sectionTensorPow L_H N (ctx.localMinor m))) =
        (X.ηU τ).pullbackSectionsLE (TauCeti.tensorPow L_θ (2 * N)).obj ctx.V' ⊤ hVq
          (e_iso.hom.hom.app ctx.V' (sectionTensorPow L_H N (ctx.localMinor m))) := by
      erw [(Scheme.Hom.pullbackSectionsLE_naturality (X.ηU τ) (TauCeti.tensorPow L_H N).obj ctx.V' ⊤ hVq
        e_iso.hom.hom (sectionTensorPow L_H N (ctx.localMinor m))).symm]; rfl
    have heq := congrArg (((InvertibleSheaf.pullback (X.ηU τ)).map e_iso.hom).hom.app ⊤) h_pull_H
    rw [hnat, hg_m, h_pull_θ] at heq
    erw [hom_app_smul_specC] at heq
    rw [kConstRatio_spec, smul_smul] at heq
    have hsub := sub_eq_zero.mpr heq
    rw [← sub_smul] at hsub
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
      (thetaNullCanPowSection_ne_zero _ _ _ _))).trans (mul_comm _ _)

end KoecherPowRelMain

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
