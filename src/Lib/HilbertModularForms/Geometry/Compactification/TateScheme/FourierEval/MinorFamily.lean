module

public import Lib.HilbertModularForms.Analytic.PolarizationData
public import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQ
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.HodgeLocalDet
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.ThetaNullTriv
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.MinorSeries.CotangentChartPullback
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.MinorSeries.StalkMinor
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.PowRootDescent
public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective-Chart Minor Family, Stalk Generation, and `ℂ`-Evaluation

1. `formalQSeries_eq_zero_of_eventually_atImInfty`: upgrades `RMFormalQSeriesUniq`'s global
   uniqueness theorem to series vanishing on `atImInfty`.
2. `rmAbelianScheme_zeroSection_eq`: identifies `(rmAbelianScheme X).zeroSection` with
   `(X.σ 0).left`, identifying `(rmAbelianScheme X).zeroSection ⁻¹ᵁ X.N_U.opens m₀` with
   `(rmThetaNullProj X) ⁻¹ᵁ (ProjSpace.hyperplaneBundle _).opens m₀`.
3. `RMChartMinorCtx`: packages an affine open `V ⊆ X.U_ab` and base theta index `m₀` through
   which `ι_f : U_formal ⟶ X.U_ab` lands inside `W_V = A_V.zeroSection ⁻¹ᵁ N_V.opens m₀`,
   defining the transported local sections `localMinor m` on `V' ⊆ X.U_ab`, global sections
   `globalMinor m` of `ι_f^* (rmHodgeLine X)` on `U_formal`, proving
   `exists_globalMinor_nonvanishing_at_η`, and computing their complex `dz`-evaluation
   (`hodgeLinePowComplexEval_localMinor`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section FormalQSeriesAtImInfty

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Uniqueness of formal `q`-series vanishing at `atImInfty`. -/
theorem formalQSeries_eq_zero_of_eventually_atImInfty
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f : FormalQSeries F M ℂ}
    (hf : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      Summable (fun ν : PosSupport M ↦ ‖f.coeff ν * eF ν.1 τ‖) ∧
      HasSum (fun ν : PosSupport M ↦ f.coeff ν * eF ν.1 τ) 0) :
    f = 0 := by
  have hpi : ∀ᶠ y : InfinitePlace F → ℝ in Filter.pi (fun _ ↦ Filter.atTop),
      ∀ τ : HilbertHalfSpace F, (fun w ↦ (τ w).im) = y →
        Summable (fun ν : PosSupport M ↦ ‖f.coeff ν * eF ν.1 τ‖) ∧
        HasSum (fun ν : PosSupport M ↦ f.coeff ν * eF ν.1 τ) 0 := by
    rw [atImInfty, Filter.eventually_comap] at hf
    exact hf
  obtain ⟨I_set, hI_fin, S, hS_top, hS_sub⟩ := Filter.mem_pi.mp hpi
  choose B hB using fun w : InfinitePlace F ↦ Filter.eventually_atTop.mp (hS_top w)
  have hne_w : Nonempty (InfinitePlace F) :=
    Fintype.card_pos_iff.mp (by rw [card_infinitePlace_eq_finrank]; exact Module.finrank_pos)
  let Y : ℝ := max 2 (1 + Finset.univ.sup' Finset.univ_nonempty B)
  have hY1 : 1 < Y := by
    have h2 : (2 : ℝ) ≤ Y := le_max_left _ _
    linarith
  have hYB (w : InfinitePlace F) : B w ≤ Y := by
    have hbw : B w ≤ Finset.univ.sup' Finset.univ_nonempty B := Finset.le_sup' B (Finset.mem_univ w)
    have hmax : 1 + Finset.univ.sup' Finset.univ_nonempty B ≤ Y := le_max_right _ _
    linarith
  let I := dualFractionalIdeal M
  let y : InfinitePlace F → ℝ := fun _ ↦ Y
  have hy : ∀ w, 0 < y w := fun _ ↦ by linarith
  let scale (ν : PosSupport M) : ℂ :=
    (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w ν.1 * (Y - 1)) : ℂ)
  have hscale_ne (ν : PosSupport M) : scale ν ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  let fY : FormalQSeries F M ℂ := ⟨fun ν ↦ f.coeff ν * scale ν⟩
  have hfY_zero : fY = 0 := by
    refine formalQSeries_eq_zero_of_hasSum_zero_on_realLinComb fun t ↦ ?_
    let τ := realLinCombAt I y hy t
    have hτ_im : (fun w ↦ (τ w).im) = y := funext fun w ↦ by
      change (realLinCombAt I y hy t w).im = y w
      simp [realLinCombAt]
    have hyS : y ∈ Set.pi I_set S := fun w _ ↦ hB w (y w) (hYB w)
    have hτ_van := hS_sub hyS τ hτ_im
    have hterm (ν : PosSupport M) :
        fY.coeff ν * eF ν.1 (realLinComb I t) = f.coeff ν * eF ν.1 τ := by
      let b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} :=
        ⟨ν.1, (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero I)).mpr fun z hz ↦ by
          simpa [Algebra.traceForm_apply, mul_comm] using
            (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero M)).mp hz ν.1 ν.2.1⟩
      have h1 := eF_realLinCombAt_eq I (fun _ ↦ 1) (fun _ ↦ zero_lt_one) t b
      have h2 := eF_realLinCombAt_eq I y hy t b
      rw [realLinCombAt_one] at h1
      change (f.coeff ν * scale ν) * eF b.1 (realLinComb I t) = f.coeff ν * eF b.1 (realLinCombAt I y hy t)
      rw [h1, h2]
      have hexp : scale ν *
          (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b.1 * 1) : ℂ) =
          (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b.1 * y w) : ℂ) := by
        dsimp only [scale, y]
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        congr 1; congr 1
        have hsum : (∑ w : InfinitePlace F, realEmb w ν.1 * (Y - 1)) +
            (∑ w : InfinitePlace F, realEmb w b.1 * 1) =
            ∑ w : InfinitePlace F, realEmb w b.1 * Y := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          change realEmb w ν.1 * (Y - 1) + realEmb w ν.1 * 1 = realEmb w ν.1 * Y
          ring
        rw [← mul_add, hsum]
      calc (f.coeff ν * scale ν) *
            ((Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b.1 * 1) : ℂ) * ∏ j, _)
          = f.coeff ν * ((scale ν *
              (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b.1 * 1) : ℂ)) * ∏ j, _) := by ring
        _ = f.coeff ν * ((Real.exp _ : ℂ) * ∏ j, _) := by rw [hexp]
    simp_rw [← hterm] at hτ_van
    exact hτ_van
  ext ν
  have hν := congrArg (fun g : FormalQSeries F M ℂ ↦ g.coeff ν) hfY_zero
  change f.coeff ν * scale ν = 0 at hν
  exact (mul_eq_zero.mp hν).resolve_right (hscale_ne ν)

end FormalQSeriesAtImInfty

section ZeroSectionAndChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
  {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
  {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

/-- `(rmAbelianScheme X).zeroSection = (X.σ 0).left` via `X.σ_add 0 0`. -/
theorem rmAbelianScheme_zeroSection_eq (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) :
    (rmAbelianScheme X).zeroSection = (X.σ 0).left := by
  have hadd : X.σ (0 + 0) = X.σ 0 + X.σ 0 := X.σ_add 0 0
  rw [zero_add] at hadd
  have h0 : X.σ 0 = (0 : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U) := by
    have hsub := congrArg (fun f ↦ f - X.σ 0) hadd
    simpa only [sub_self, add_sub_cancel_right] using hsub.symm
  exact congrArg CommaMorphism.left h0.symm

/-- Preimage of `X.N_U.opens m₀` under `(rmAbelianScheme X).zeroSection` equals the preimage of
`hyperplaneBundle.opens m₀` under `rmThetaNullProj X`. -/
theorem rmZeroSection_preimage_opens_eq (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (m₀ : RMLevelIndex (P.t cl) e_pol (r * r * n)) :
    (rmAbelianScheme X).zeroSection ⁻¹ᵁ X.N_U.opens m₀ =
      (rmThetaNullProj X) ⁻¹ᵁ (ProjSpace.hyperplaneBundle _).opens m₀ := by
  rw [rmAbelianScheme_zeroSection_eq X]
  have hpull : (X.N_U.pull (X.σ 0).left).opens m₀ =
      ((ProjSpace.hyperplaneBundle _).pull (rmThetaNullProj X)).opens m₀ := by
    change (X.N_U.pull (X.σ 0).left).opens m₀ =
      (((levelCoordBundle C 0).pull X.U_ab.ι).opens m₀)
    rw [X.σ_pull 0]
  exact hpull

/-- Chart minor context on `ι_f : U_formal ⟶ X.U_ab` factoring through an affine open `V` and a
fixed theta-null chart `D_+(θ_{m₀})`. -/
structure RMChartMinorCtx (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    {U_f : Scheme.{0}} (ι_f : U_f ⟶ X.U_ab.toScheme) where
  V : X.U_ab.toScheme.Opens
  hV : IsAffineOpen V
  m₀ : RMLevelIndex (P.t cl) e_pol (r * r * n)
  hι_V : New.LandsIn ι_f V
  hι_m₀ : New.LandsIn ι_f ((rmThetaNullProj X) ⁻¹ᵁ (ProjSpace.hyperplaneBundle _).opens m₀)

namespace RMChartMinorCtx

variable {X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C}
  {U_f : Scheme.{0}} {ι_f : U_f ⟶ X.U_ab.toScheme} (ctx : RMChartMinorCtx X ι_f)

abbrev A_V : AbelianScheme (Spec (.of Γ(X.U_ab.toScheme, ctx.V))) :=
  (rmAbelianScheme X).baseChange ctx.hV.fromSpec

abbrev instSmooth_A_V : SmoothOfRelativeDimension (Module.finrank ℚ F) ctx.A_V.toOver.hom :=
  haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) ctx.hV.fromSpec

def j_V : ctx.A_V.toScheme ⟶ (rmAbelianScheme X).toScheme :=
  Limits.pullback.fst (rmAbelianScheme X).toOver.hom ctx.hV.fromSpec

def N_V : New.LineBundle ctx.A_V.toScheme (RMLevelIndex (P.t cl) e_pol (r * r * n)) :=
  X.N_U.pull ctx.j_V

lemma hEmb_V : ctx.N_V.IsProjEmbedding ctx.A_V.toOver.hom :=
  X.embeds.of_isPullback (IsPullback.of_hasPullback (rmAbelianScheme X).toOver.hom ctx.hV.fromSpec)

def W_V : (Spec (.of Γ(X.U_ab.toScheme, ctx.V))).Opens :=
  ctx.A_V.zeroSection ⁻¹ᵁ ctx.N_V.opens ctx.m₀

abbrev V' : X.U_ab.toScheme.Opens := ctx.hV.fromSpec ''ᵁ ctx.W_V

lemma hι_V' : New.LandsIn ι_f ctx.V' := fun x hx ↦ by
  obtain ⟨tV, htV⟩ := ctx.hι_V.exists_lift
  let φ : U_f ⟶ Spec (.of Γ(X.U_ab.toScheme, ctx.V)) := tV ≫ ctx.hV.isoSpec.hom
  have hφ : φ ≫ ctx.hV.fromSpec = ι_f := by
    dsimp only [φ]; rw [Category.assoc, ctx.hV.isoSpec_hom_fromSpec]; exact htV
  have hw : ctx.A_V.zeroSection ≫ ctx.j_V = ctx.hV.fromSpec ≫ (rmAbelianScheme X).zeroSection := by
    dsimp only [A_V, j_V]
    erw [AbelianScheme.zeroSection_baseChange (rmAbelianScheme X) ctx.hV.fromSpec]
    exact Limits.pullback.lift_fst _ _ _
  have h0 : φ x ∈ ctx.W_V := by
    change ctx.j_V (ctx.A_V.zeroSection (φ x)) ∈ X.N_U.opens ctx.m₀
    have hpt := congrArg (fun f : U_f ⟶ (rmAbelianScheme X).toScheme ↦ f x)
      (show φ ≫ ctx.A_V.zeroSection ≫ ctx.j_V = ι_f ≫ (rmAbelianScheme X).zeroSection by
        rw [hw, ← Category.assoc, hφ])
    change ctx.j_V (ctx.A_V.zeroSection (φ x)) = (rmAbelianScheme X).zeroSection (ι_f x) at hpt
    rw [hpt]
    change ι_f x ∈ (rmAbelianScheme X).zeroSection ⁻¹ᵁ X.N_U.opens ctx.m₀
    rw [rmZeroSection_preimage_opens_eq X ctx.m₀]
    exact ctx.hι_m₀ hx
  exact ⟨φ x, h0, congrArg (fun f : U_f ⟶ X.U_ab.toScheme ↦ f x) hφ⟩

lemma htop_V' : ⊤ ≤ ι_f ⁻¹ᵁ ctx.V' :=
  ((landsIn_iff_preimage_eq_top_gen ι_f ctx.V').mp ctx.hι_V').ge

noncomputable def affineChartSpec [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))] :
    { hU : IsAffineOpen (ctx.N_V.opens ctx.m₀) //
      ∃ π : MvPolynomial (RMLevelIndex (P.t cl) e_pol (r * r * n)) Γ(X.U_ab.toScheme, ctx.V) →+*
          Γ(ctx.A_V.toScheme, ctx.N_V.opens ctx.m₀),
        Function.Surjective π ∧
        Spec.map (CommRingCat.ofHom (π.comp MvPolynomial.C)) = hU.fromSpec ≫ ctx.A_V.toOver.hom ∧
        ∀ {A : CommRingCat} {t : Spec A ⟶ ctx.A_V.toScheme},
          New.LandsIn t (ctx.N_V.opens ctx.m₀) → ∀ Q,
            New.PointFn.ofSection (π Q) A t =
              MvPolynomial.eval₂Hom (Scheme.Spec.preimage (t ≫ ctx.A_V.toOver.hom)).unop.hom
                (fun j ↦ ctx.N_V.transition ctx.m₀ j A t) Q } :=
  let h := ctx.hEmb_V.exists_affine_chart ctx.m₀
  ⟨h.choose, h.choose_spec⟩

lemma hU_aff [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))] :
    IsAffineOpen (ctx.N_V.opens ctx.m₀) := ctx.affineChartSpec.1
def π_V [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))] := ctx.affineChartSpec.2.choose
lemma hπ_surj [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))] :
    Function.Surjective ctx.π_V := ctx.affineChartSpec.2.choose_spec.1
lemma hπ_base [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))] :
    Spec.map (CommRingCat.ofHom (ctx.π_V.comp MvPolynomial.C)) =
      ctx.hU_aff.fromSpec ≫ ctx.A_V.toOver.hom :=
  ctx.affineChartSpec.2.choose_spec.2.1
lemma hπ_ev [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    {A : CommRingCat} {t : Spec A ⟶ ctx.A_V.toScheme}
    (ht : New.LandsIn t (ctx.N_V.opens ctx.m₀)) (Q) :
    New.PointFn.ofSection (ctx.π_V Q) A t =
      MvPolynomial.eval₂Hom (Scheme.Spec.preimage (t ≫ ctx.A_V.toOver.hom)).unop.hom
        (fun j ↦ ctx.N_V.transition ctx.m₀ j A t) Q :=
  ctx.affineChartSpec.2.choose_spec.2.2 ht Q

/-- Algebraic chart minor on `W_V ⊆ Spec Γ(X.U_ab, V)`. -/
def chartMinorV [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
    haveI := ctx.instSmooth_A_V
    Γ((hodgeLine Γ(X.U_ab.toScheme, ctx.V) ctx.A_V (Module.finrank ℚ F)).obj, ctx.W_V) :=
  haveI := ctx.instSmooth_A_V
  chartHodgeSection Γ(X.U_ab.toScheme, ctx.V) ctx.A_V (Module.finrank ℚ F) (ctx.N_V.opens ctx.m₀)
    fun k ↦ ctx.π_V (MvPolynomial.X (m k))

def transportSection {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (V : S.Opens) (hV : IsAffineOpen V)
    (W : (Spec (.of Γ(S, V))).Opens)
    (s : haveI := smooth_baseChange A g hV.fromSpec
      Γ((hodgeLine Γ(S, V) (A.baseChange hV.fromSpec) g).obj, W)) :
    Γ((globalHodgeLine S A g).obj, hV.fromSpec ''ᵁ W) :=
  have := smooth_baseChange A g hV.fromSpec
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  let M := (globalHodgeLine S A g).obj
  let e_V := globalHodgeLinePullbackModIso S A g Γ(S, V) hV.fromSpec
  let s_M : Γ(M.restrict hV.fromSpec, W) :=
    ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).inv.app M).app W (e_V.inv.app W s)
  (M.restrictAppIso hV.fromSpec W).hom s_M

private lemma transportSection_spec {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (V : S.Opens) (hV : IsAffineOpen V)
    (W : (Spec (.of Γ(S, V))).Opens)
    (s : haveI := smooth_baseChange A g hV.fromSpec
      Γ((hodgeLine Γ(S, V) (A.baseChange hV.fromSpec) g).obj, W))
    {R' : Type} [CommRing R'] (f : Spec (.of R') ⟶ S)
    (φ : Spec (.of R') ⟶ Spec (.of Γ(S, V)))
    (hφ : φ ≫ hV.fromSpec = f) (hW : New.LandsIn φ W) :
    haveI := smooth_baseChange A g hV.fromSpec
    haveI := smooth_baseChange A g f
    (globalHodgeLinePullbackModIso S A g R' f).hom.app ⊤
      (f.pullbackSectionsLE (globalHodgeLine S A g).obj (hV.fromSpec ''ᵁ W) ⊤
        ((landsIn_iff_preimage_eq_top_gen f (hV.fromSpec ''ᵁ W)).mp (by
          rw [← hφ]; exact fun x _ ↦ ⟨φ x, hW (Set.mem_univ x), rfl⟩)).ge
        (transportSection A g V hV W s)) =
    (hodgeLinePullbackModIso A g hV.fromSpec f φ hφ).hom.app ⊤
      (φ.pullbackSectionsLE (hodgeLine Γ(S, V) (A.baseChange hV.fromSpec) g).obj W ⊤
        ((landsIn_iff_preimage_eq_top_gen φ W).mp hW).ge s) := by
  subst hφ
  have := smooth_baseChange A g hV.fromSpec
  have := smooth_baseChange A g (φ ≫ hV.fromSpec)
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  let M := (globalHodgeLine S A g).obj
  let e_V := globalHodgeLinePullbackModIso S A g Γ(S, V) hV.fromSpec
  let s_S : Γ(M, hV.fromSpec ''ᵁ W) := transportSection A g V hV W s
  have h1 : hV.fromSpec.pullbackSectionsLE M (hV.fromSpec ''ᵁ W) W
      (hV.fromSpec.preimage_image_eq W).ge s_S = e_V.inv.app W s := by
    have hr := M.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv hV.fromSpec W s_S
    rw [← hr]
    have hinv : (M.restrictAppIso hV.fromSpec W).inv s_S =
        ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).inv.app M).app W
          (e_V.inv.app W s) := by
      dsimp only [s_S, transportSection]
      rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
    rw [hinv]
    exact congrArg (fun a : (Scheme.Modules.pullback hV.fromSpec).obj M ⟶
        (Scheme.Modules.pullback hV.fromSpec).obj M ↦ a.app W (e_V.inv.app W s))
      ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).app M).inv_hom_id
  rw [globalHodgeLinePullbackModIso_comp S A g hV.fromSpec φ]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSectionsLE_comp hV.fromSpec M (hV.fromSpec ''ᵁ W) φ W
    (hV.fromSpec.preimage_image_eq W).ge ((landsIn_iff_preimage_eq_top_gen φ W).mp hW).ge s_S,
    h1, Scheme.Hom.pullbackSectionsLE_naturality]
  congr 1
  dsimp only [e_V]
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]

/-- Local minor section on `V' = ctx.hV.fromSpec ''ᵁ ctx.W_V ⊆ X.U_ab`. -/
def localMinor [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
    Γ((rmHodgeLine X).obj, ctx.V') :=
  haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  transportSection (rmAbelianScheme X) (Module.finrank ℚ F) ctx.V ctx.hV ctx.W_V
    (ctx.chartMinorV m)

lemma localMinor_spec [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
    {R' : Type} [CommRing R'] (f : Spec (.of R') ⟶ X.U_ab.toScheme)
    (φ : Spec (.of R') ⟶ Spec (.of Γ(X.U_ab.toScheme, ctx.V)))
    (hφ : φ ≫ ctx.hV.fromSpec = f) (hW : New.LandsIn φ ctx.W_V) :
    haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    haveI := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) f
    haveI := ctx.instSmooth_A_V
    (globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
      (Module.finrank ℚ F) R' f).hom.app ⊤
      (f.pullbackSectionsLE (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X)
        (Module.finrank ℚ F)).obj ctx.V' ⊤
        ((landsIn_iff_preimage_eq_top_gen f ctx.V').mp (by
          rw [← hφ]; exact fun x _ ↦ ⟨φ x, hW (Set.mem_univ x), rfl⟩)).ge (ctx.localMinor m)) =
    (hodgeLinePullbackModIso (rmAbelianScheme X) (Module.finrank ℚ F) ctx.hV.fromSpec f φ hφ).hom.app ⊤
      (φ.pullbackSectionsLE (hodgeLine Γ(X.U_ab.toScheme, ctx.V) ctx.A_V
        (Module.finrank ℚ F)).obj ctx.W_V ⊤
        ((landsIn_iff_preimage_eq_top_gen φ ctx.W_V).mp hW).ge (ctx.chartMinorV m)) := by
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  have hlm : transportSection (rmAbelianScheme X) (Module.finrank ℚ F) ctx.V ctx.hV ctx.W_V
      (ctx.chartMinorV m) = ctx.localMinor m := rfl
  have hts := transportSection_spec (rmAbelianScheme X) (Module.finrank ℚ F) ctx.V ctx.hV ctx.W_V
    (ctx.chartMinorV m) f φ hφ hW
  rw [hlm] at hts
  exact hts.trans (by dsimp only [A_V, instSmooth_A_V]; rfl)

/-- Pullback of a local section on `V` to a global section of `ι^* ω` on `T`. -/
def pullbackSectionTop {S T : Scheme.{0}} (ι : T ⟶ S) (ω : InvertibleSheaf S)
    (V : S.Opens) (hV : ⊤ ≤ ι ⁻¹ᵁ V) (s : Γ(ω.obj, V)) :
    Γ(((AlgebraicGeometry.InvertibleSheaf.pullback ι).obj ω).obj, ⊤) :=
  Scheme.Modules.Hom.app
    (eqToHom (AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj ι ω).symm) ⊤
    (ι.pullbackSectionsLE ω.obj V ⊤ hV s)

/-- Global minor section of `ι_f^* (rmHodgeLine X)` on `U_f`. -/
def globalMinor [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
    Γ(((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj, ⊤) :=
  pullbackSectionTop ι_f (rmHodgeLine X) ctx.V' ctx.htop_V' (ctx.localMinor m)

end RMChartMinorCtx

end ZeroSectionAndChart

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme

