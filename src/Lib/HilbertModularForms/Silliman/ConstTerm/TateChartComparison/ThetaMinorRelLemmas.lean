module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.AffineCuspChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaMinorRelHelpers
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowRel
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Algebraic and Scheme-Side Denominator-Clearing Lemmas for `ThetaMinorRel`

Provides the three building blocks used by `exists_thetaMinor_cross_rel`:
1. `thetaMinor_cross_rel_algebra`: ring/module denominator-clearing cancellation.
2. `cuspChartPullbackIso`, `cuspChartPullbackIso_globalMinor`, `complexChartPullbackIso_app_sU`,
   `hodgeLinePowComplexEval_pullback_smul`: isomorphism and base-change scalar compatibility.
3. `thetaMinor_scheme_clear_denom`: scheme-side clearing of denominators in `Γ(Y, W_Y)` on
   `U₀_Y = U_Y.ι ⁻¹ᵁ Y.basicOpen f₀`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section Helpers

/-- Pure algebraic cross-relation cancellation from cleared denominators `f₀ ^ p m`. -/
lemma thetaMinor_cross_rel_algebra {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (hcancel : ∀ r : R, r ≠ 0 → ∀ x y : M, r • x = r • y → x = y)
    (f₀ h₂ : R) {ι : Type*} (p : ι → ℕ) (b hT : ι → R) (gm : ι → M) (i₂ : ι)
    (hprod_ne : ∀ j k, f₀ ^ (p j + p k) * h₂ ≠ 0)
    (hscheme : ∀ m, f₀ ^ p m • gm m = b m • gm i₂)
    (hT_rel : ∀ m, f₀ ^ p m * hT m = b m * h₂) :
    ∀ j k, hT k • gm j = hT j • gm k := by
  intro j k
  refine hcancel (f₀ ^ (p j + p k) * h₂) (hprod_ne j k) _ _ ?_
  calc (f₀ ^ (p j + p k) * h₂) • (hT k • gm j)
      = (f₀ ^ p k * hT k * h₂) • (f₀ ^ p j • gm j) := by
          rw [smul_smul, smul_smul]; refine congrArg (· • gm j) ?_; rw [pow_add]; ring
    _ = (b k * h₂ * h₂) • (b j • gm i₂) := by
          rw [hT_rel k, hscheme j]
    _ = (f₀ ^ p k * hT k) • ((b j * h₂) • gm i₂) := by
          rw [smul_smul, smul_smul]; refine congrArg (· • gm i₂) ?_; rw [hT_rel k]; ring
    _ = (f₀ ^ p k * hT k) • ((f₀ ^ p j * hT j) • gm i₂) := by
          rw [← hT_rel j]
    _ = (f₀ ^ p j * hT j * h₂) • (b k • gm i₂) := by
          rw [smul_smul, smul_smul]; refine congrArg (· • gm i₂) ?_
          calc f₀ ^ p k * hT k * (f₀ ^ p j * hT j) = f₀ ^ p j * hT j * (f₀ ^ p k * hT k) := by ring
            _ = f₀ ^ p j * hT j * (b k * h₂) := by rw [hT_rel k]
            _ = f₀ ^ p j * hT j * h₂ * b k := by ring
    _ = (f₀ ^ p j * hT j * h₂) • (f₀ ^ p k • gm k) := by
          rw [hscheme k]
    _ = (f₀ ^ (p j + p k) * h₂) • (hT j • gm k) := by
          rw [smul_smul, smul_smul]; refine congrArg (· • gm k) ?_; rw [pow_add]; ring

lemma hodgeLinePowComplexEval_pullback_smul {F : Type} [Field F] [NumberField F]
    {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] (hg : Fintype.card (InfinitePlace F) = g)
    {M : (Spec (.of ℂ)).Modules} (φ : M ⟶ (hodgeLinePow ℂ A g 1).obj)
    (c : ℂ) (s : Γ(M, ⊤)) :
    letI : Module ℂ Γ(M, ⊤) := Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) M
    hodgeLinePowComplexEval u h0 g hg 1 (φ.app ⊤ (c • s)) =
      c * hodgeLinePowComplexEval u h0 g hg 1 (φ.app ⊤ s) := by
  let _ : Module ℂ Γ(M, ⊤) := Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) M
  let _ : Module ℂ Γ((hodgeLinePow ℂ A g 1).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  rw [hom_app_smul_specC φ c s]
  exact (hodgeLinePowComplexEval u h0 g hg 1).map_smul c (φ.app ⊤ s)

private lemma invertibleSheaf_pullback_eqToIso_app {S₁ S₂ : Scheme.{0}} (f : S₁ ⟶ S₂)
    (L : InvertibleSheaf S₂) (U : S₁.Opens) (s : Γ(((InvertibleSheaf.pullback f).obj L).obj, U)) :
    ((eqToIso (InvertibleSheaf.pullback_obj_obj f L)).hom.app U s :
      Γ((Scheme.Modules.pullback f).obj L.obj, U)) = s := by
  have h : ((InvertibleSheaf.pullback f).obj L).obj = (Scheme.Modules.pullback f).obj L.obj := rfl
  rw [Subsingleton.elim (InvertibleSheaf.pullback_obj_obj f L) h]
  rfl

end Helpers

section ChartLemmas

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
  {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
  {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

/-- Pullback isomorphism `L_f ≅ ι_Y^* (p_ab^* L_X)` along `ι_Y ≫ p_ab = ι_f`. -/
def cuspChartPullbackIso {U_f U_Y : Scheme.{0}} {X_ab : Scheme.{0}}
    {p_ab : U_Y ⟶ X_ab} {ι_Y : U_f ⟶ U_Y} {ι_f : U_f ⟶ X_ab}
    (hι_Y : ι_Y ≫ p_ab = ι_f) (L : InvertibleSheaf X_ab) :
    ((InvertibleSheaf.pullback ι_f).obj L).obj ≅
      (Scheme.Modules.pullback ι_Y).obj ((Scheme.Modules.pullback p_ab).obj L.obj) :=
  eqToIso (InvertibleSheaf.pullback_obj_obj ι_f L) ≪≫
    eqToIso (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj L.obj) hι_Y.symm) ≪≫
    ((Scheme.Modules.pullbackComp ι_Y p_ab).app L.obj).symm

lemma cuspChartPullbackIso_globalMinor
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    {U_f U_Y : Scheme.{0}} {p_ab : U_Y ⟶ X.U_ab.toScheme}
    {ι_Y : U_f ⟶ U_Y} {ι_f : U_f ⟶ X.U_ab.toScheme}
    (hι_Y : ι_Y ≫ p_ab = ι_f) (ctx : RMThetaChartCtx X ι_f)
    (hι_VU : ⊤ ≤ ι_Y ⁻¹ᵁ (p_ab ⁻¹ᵁ rmThetaOpen X ctx.m₀))
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
    (cuspChartPullbackIso hι_Y (rmHodgeLine X)).hom.app ⊤ (ctx.globalMinor m) =
      ι_Y.pullbackSectionsLE ((Scheme.Modules.pullback p_ab).obj (rmHodgeLine X).obj)
        (p_ab ⁻¹ᵁ rmThetaOpen X ctx.m₀) ⊤ hι_VU
        (p_ab.pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X ctx.m₀)
          (p_ab ⁻¹ᵁ rmThetaOpen X ctx.m₀) le_rfl (gluedLocalMinor X ctx.m₀ m)) := by
  dsimp only [cuspChartPullbackIso]
  rw [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Iso.trans_hom, Iso.symm_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [invertibleSheaf_pullback_eqToIso_app]
  dsimp only [RMThetaChartCtx.globalMinor]
  rw [pullbackSectionTop_eq]
  subst hι_Y
  rw [eqToIso.hom, eqToHom_refl, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  exact Scheme.Hom.pullbackSectionsLE_comp p_ab (rmHodgeLine X).obj (rmThetaOpen X ctx.m₀)
    (p_ab ⁻¹ᵁ rmThetaOpen X ctx.m₀) le_rfl (f := ι_Y) hι_VU (gluedLocalMinor X ctx.m₀ m)

lemma complexChartPullbackIso_app_sU
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    {U_Y : Scheme.{0}} {p_ab : U_Y ⟶ X.U_ab.toScheme}
    (q_τ : Spec (.of ℂ) ⟶ U_Y) (q : Spec (.of ℂ) ⟶ X.U_ab.toScheme)
    (hq_ab : q_τ ≫ p_ab = q)
    (m₀ : RMLevelIndex (P.t cl) e_pol (r * r * n))
    {U₀_Y : U_Y.Opens} (hU₀_VU : U₀_Y ≤ p_ab ⁻¹ᵁ rmThetaOpen X m₀)
    (hqU₀_top : (⊤ : (Spec (.of ℂ)).Opens) ≤ q_τ ⁻¹ᵁ U₀_Y)
    (hqθ_top : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ rmThetaOpen X m₀)
    (m' : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
    let L_X := (rmHodgeLine X).obj
    let L_U := (Scheme.Modules.pullback p_ab).obj L_X
    let s_U := p_ab.pullbackSectionsLE L_X (rmThetaOpen X m₀) (p_ab ⁻¹ᵁ rmThetaOpen X m₀)
      le_rfl (gluedLocalMinor X m₀ m')
    let e_ℂ : (Scheme.Modules.pullback q_τ).obj L_U ≅ (Scheme.Modules.pullback q).obj L_X :=
      (Scheme.Modules.pullbackComp q_τ p_ab).app L_X ≪≫
        eqToIso (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj L_X) hq_ab)
    e_ℂ.hom.app ⊤ (q_τ.pullbackSectionsLE L_U U₀_Y ⊤ hqU₀_top
        (L_U.presheaf.map (homOfLE hU₀_VU).op s_U)) =
      q.pullbackSectionsLE L_X (rmThetaOpen X m₀) ⊤ hqθ_top (gluedLocalMinor X m₀ m') := by
  intro L_X L_U s_U e_ℂ
  have hqVU_top : (⊤ : (Spec (.of ℂ)).Opens) ≤ q_τ ⁻¹ᵁ (p_ab ⁻¹ᵁ rmThetaOpen X m₀) :=
    hqU₀_top.trans (q_τ.preimage_mono hU₀_VU)
  rw [Scheme.Hom.pullbackSectionsLE_map q_τ L_U (p_ab ⁻¹ᵁ rmThetaOpen X m₀) ⊤ hqVU_top
    (homOfLE hU₀_VU) hqU₀_top s_U]
  subst hq_ab
  dsimp only [e_ℂ, s_U]
  rw [Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.comp_id]
  have hcomp := Scheme.Hom.pullbackSectionsLE_comp p_ab L_X (rmThetaOpen X m₀)
    (p_ab ⁻¹ᵁ rmThetaOpen X m₀) le_rfl (f := q_τ) hqVU_top (gluedLocalMinor X m₀ m')
  have h_id_comp : (Scheme.Modules.pullbackComp q_τ p_ab).inv.app L_X ≫
      ((Scheme.Modules.pullbackComp q_τ p_ab).app L_X).hom = 𝟙 _ :=
    Iso.inv_hom_id_app (Scheme.Modules.pullbackComp q_τ p_ab) L_X
  rw [← hcomp, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    h_id_comp, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]

/-- Scheme-side denominator clearing on `U₀_Y = U_Y.ι ⁻¹ᵁ Y.basicOpen f₀`. -/
lemma thetaMinor_scheme_clear_denom
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr]
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ X.U_ab.toScheme}
    (ctx : RMThetaChartCtx X ι_f) (compat : RMThetaQExpCompat X ctx)
    (Ych : AffineCuspChart X ctx compat)
    (hι_VU : ⊤ ≤ Ych.ι_Y ⁻¹ᵁ (Ych.p_ab ⁻¹ᵁ rmThetaOpen X ctx.m₀))
    {f₀ : Γ(Ych.Y, Ych.W_Y)}
    (hf₀_range : Ych.Y.basicOpen f₀ ≤ Ych.U_Y.ι.opensRange)
    {η : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme}
    (hη_U₀ : η ∈ Ych.ι_Y ⁻¹ᵁ (Ych.U_Y.ι ⁻¹ᵁ Ych.Y.basicOpen f₀))
    {i₂ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)}
    (hU₀_nv : (Ych.U_Y.ι ⁻¹ᵁ Ych.Y.basicOpen f₀) ≤
      ((Scheme.Modules.pullback Ych.p_ab).obj (rmHodgeLine X).obj).nonvanishingLocus
        (Ych.p_ab.pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X ctx.m₀)
          (Ych.p_ab ⁻¹ᵁ rmThetaOpen X ctx.m₀) le_rfl (gluedLocalMinor X ctx.m₀ i₂)))
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
    let T := FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr
    let I : Ideal T := FormalRingQ0Lat.augIdeal O_unr
    let U_f := (formalPunctured T I).toScheme
    let pf : T →+* Γ(U_f, ⊤) :=
      ((formalPunctured T I).ι.appTop).hom.comp (Scheme.ΓSpecIso (.of T)).inv.hom
    let L_U := (Scheme.Modules.pullback Ych.p_ab).obj (rmHodgeLine X).obj
    let V_U := Ych.p_ab ⁻¹ᵁ rmThetaOpen X ctx.m₀
    let U₀_Y := Ych.U_Y.ι ⁻¹ᵁ Ych.Y.basicOpen f₀
    let hU₀_VU : U₀_Y ≤ V_U := hU₀_nv.trans (L_U.nonvanishingLocus_le _)
    let hU₀_WY : U₀_Y ≤ Ych.U_Y.ι ⁻¹ᵁ Ych.W_Y := Ych.U_Y.ι.preimage_mono (Ych.Y.basicOpen_le f₀)
    let s_U (m' : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :=
      Ych.p_ab.pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X ctx.m₀) V_U le_rfl
        (gluedLocalMinor X ctx.m₀ m')
    ∃ (b_m : Γ(Ych.Y, Ych.W_Y)) (p_m : ℕ),
      (Ych.U_Y.ι.appLE Ych.W_Y U₀_Y hU₀_WY).hom (f₀ ^ p_m) •
          L_U.presheaf.map (homOfLE hU₀_VU).op (s_U m) =
        (Ych.U_Y.ι.appLE Ych.W_Y U₀_Y hU₀_WY).hom b_m •
          L_U.presheaf.map (homOfLE hU₀_VU).op (s_U i₂) ∧
      pf (Ych.qExp_Y f₀) ^ p_m • ctx.globalMinor m =
        pf (Ych.qExp_Y b_m) • ctx.globalMinor i₂ := by
  intro T I U_f pf L_U V_U U₀_Y hU₀_VU hU₀_WY s_U
  have : IsDomain T := isDomain_formalRingQ0Lat
  have : IsIntegral U_f := isIntegral_formalPunctured T I η.1 η.2
  let s₂_U₀ := L_U.presheaf.map (homOfLE hU₀_VU).op (s_U i₂)
  let s_U₀ := L_U.presheaf.map (homOfLE hU₀_VU).op (s_U m)
  have hU₀_nv' : U₀_Y ≤ L_U.nonvanishingLocus s₂_U₀ := by
    rw [Scheme.Modules.nonvanishingLocus_map (homOfLE hU₀_VU)]
    exact le_inf le_rfl hU₀_nv
  obtain ⟨c_m, hc_m⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hU₀_nv' s_U₀
  have : IsIso (Ych.U_Y.ι.app (Ych.Y.basicOpen f₀)) :=
    Ych.U_Y.ι.isIso_app (Ych.Y.basicOpen f₀) hf₀_range
  let c'_m : Γ(Ych.Y, Ych.Y.basicOpen f₀) := (inv (Ych.U_Y.ι.app (Ych.Y.basicOpen f₀))).hom c_m
  obtain ⟨b_m, p_m, hbp⟩ :=
    isLocalization_clear_denom_theta f₀ (Ych.hW_Y.isLocalization_basicOpen f₀) c'_m
  have hbp_U₀ : (Ych.U_Y.ι.appLE Ych.W_Y U₀_Y hU₀_WY).hom (f₀ ^ p_m) * c_m =
      (Ych.U_Y.ι.appLE Ych.W_Y U₀_Y hU₀_WY).hom b_m := by
    have h_app := congrArg (Ych.U_Y.ι.app (Ych.Y.basicOpen f₀)).hom hbp
    have hc_id : (Ych.U_Y.ι.app (Ych.Y.basicOpen f₀)).hom c'_m = c_m := by
      dsimp only [c'_m]
      rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply]
    have h_nat (x : Γ(Ych.Y, Ych.W_Y)) :
        (Ych.U_Y.ι.app (Ych.Y.basicOpen f₀)).hom
            (algebraMap Γ(Ych.Y, Ych.W_Y) Γ(Ych.Y, Ych.Y.basicOpen f₀) x) =
          (Ych.U_Y.ι.appLE Ych.W_Y U₀_Y hU₀_WY).hom x :=
      ConcreteCategory.congr_hom
        (Ych.U_Y.ι.toShHom.hom.c.naturality (homOfLE (Ych.Y.basicOpen_le f₀)).op) x
    rw [map_mul, hc_id, h_nat (f₀ ^ p_m), h_nat b_m] at h_app
    exact h_app
  have hres_eq : (Ych.U_Y.ι.appLE Ych.W_Y U₀_Y hU₀_WY).hom (f₀ ^ p_m) • s_U₀ =
      (Ych.U_Y.ι.appLE Ych.W_Y U₀_Y hU₀_WY).hom b_m • s₂_U₀ := by
    rw [← hc_m, smul_smul, hbp_U₀]
  refine ⟨b_m, p_m, hres_eq, sub_eq_zero.mp ?_⟩
  let L_f := ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj
  refine eq_zero_of_res_eq_zero_theta L_f (W₀ := Ych.ι_Y ⁻¹ᵁ U₀_Y) ⟨η, hη_U₀⟩ ?_
  let W_f : U_f.Opens := Ych.ι_Y ⁻¹ᵁ U₀_Y
  refine res_eq_zero_of_pullbackSectionsLE_ι_eq_zero L_f W_f _ ?_
  let e_Y := cuspChartPullbackIso Ych.hι_Y (rmHodgeLine X)
  let e_Wf := (Scheme.Modules.pullback W_f.ι).mapIso e_Y
  apply (ConcreteCategory.bijective_of_isIso (e_Wf.hom.app ⊤)).1
  rw [map_zero]
  have hpre_U₀ : ⊤ ≤ (W_f.ι ≫ Ych.ι_Y) ⁻¹ᵁ U₀_Y := fun pt _ ↦ pt.2
  have hpre_VU : ⊤ ≤ (W_f.ι ≫ Ych.ι_Y) ⁻¹ᵁ V_U :=
    hpre_U₀.trans ((W_f.ι ≫ Ych.ι_Y).preimage_mono hU₀_VU)
  let c_comp := ((Scheme.Modules.pullbackComp W_f.ι Ych.ι_Y).app L_U).inv
  have hpb_m' (m' : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
      e_Wf.hom.app ⊤ (W_f.ι.pullbackSectionsLE L_f ⊤ ⊤ (by simp) (ctx.globalMinor m')) =
        c_comp.app ⊤ ((W_f.ι ≫ Ych.ι_Y).pullbackSectionsLE L_U U₀_Y ⊤ hpre_U₀
          (L_U.presheaf.map (homOfLE hU₀_VU).op (s_U m'))) := by
    have hnat := Scheme.Hom.pullbackSectionsLE_naturality W_f.ι L_f ⊤ ⊤ (by simp)
      e_Y.hom (ctx.globalMinor m')
    have hcomp := Scheme.Hom.pullbackSectionsLE_comp Ych.ι_Y L_U V_U ⊤ hι_VU
      (f := W_f.ι) (W := ⊤) (by simp) (s_U m')
    have hmap := Scheme.Hom.pullbackSectionsLE_map (W_f.ι ≫ Ych.ι_Y) L_U V_U ⊤ hpre_VU
      (homOfLE hU₀_VU) hpre_U₀ (s_U m')
    dsimp only [e_Wf]
    rw [Functor.mapIso_hom, hnat, cuspChartPullbackIso_globalMinor X Ych.hι_Y ctx hι_VU m',
      ← hcomp, ← hmap]
    rfl
  have hpb_x (x : Γ(Ych.Y, Ych.W_Y)) :
      (W_f.ι.appLE ⊤ ⊤ (by simp)).hom (pf (Ych.qExp_Y x)) =
        ((W_f.ι ≫ Ych.ι_Y).appLE U₀_Y ⊤ hpre_U₀).hom
          ((Ych.U_Y.ι.appLE Ych.W_Y U₀_Y hU₀_WY).hom x) := by
    change (W_f.ι.appLE ⊤ ⊤ (by simp)).hom (puncturedFun T I (Ych.qExp_Y x)) = _
    rw [← Ych.hq_pull_Y x]
    exact (appLE_comp_theta W_f.ι (Ych.ι_Y ≫ Ych.U_Y.ι)
      ((landsIn_iff_preimage_eq_top_gen _ _).mp Ych.hι_WY).ge (by simp) x).trans
      (appLE_comp_theta (W_f.ι ≫ Ych.ι_Y) Ych.U_Y.ι hU₀_WY hpre_U₀ x).symm
  have hpf_pow : pf (Ych.qExp_Y f₀) ^ p_m = pf (Ych.qExp_Y (f₀ ^ p_m)) := by
    rw [map_pow, map_pow]
  rw [map_sub, map_sub,
    (W_f.ι.pullbackSectionsLE L_f ⊤ ⊤ (by simp)).map_smulₛₗ,
    (W_f.ι.pullbackSectionsLE L_f ⊤ ⊤ (by simp)).map_smulₛₗ,
    e_Wf.hom.app_smul, e_Wf.hom.app_smul,
    hpf_pow, hpb_x (f₀ ^ p_m), hpb_x b_m, hpb_m' m, hpb_m' i₂,
    ← c_comp.app_smul, ← c_comp.app_smul,
    ← ((W_f.ι ≫ Ych.ι_Y).pullbackSectionsLE L_U U₀_Y ⊤ hpre_U₀).map_smulₛₗ,
    ← ((W_f.ι ≫ Ych.ι_Y).pullbackSectionsLE L_U U₀_Y ⊤ hpre_U₀).map_smulₛₗ]
  change c_comp.app ⊤ ((W_f.ι ≫ Ych.ι_Y).pullbackSectionsLE L_U U₀_Y ⊤ hpre_U₀
      ((Ych.U_Y.ι.appLE Ych.W_Y U₀_Y hU₀_WY).hom (f₀ ^ p_m) • s_U₀)) -
    c_comp.app ⊤ ((W_f.ι ≫ Ych.ι_Y).pullbackSectionsLE L_U U₀_Y ⊤ hpre_U₀
      ((Ych.U_Y.ι.appLE Ych.W_Y U₀_Y hU₀_WY).hom b_m • s₂_U₀)) = 0
  rw [hres_eq, sub_self]

end ChartLemmas

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
