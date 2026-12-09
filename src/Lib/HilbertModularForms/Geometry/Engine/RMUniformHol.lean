module

public import Lib.HilbertModularForms.Geometry.Engine.RMHalfSpaceImmersion
public import Lib.HilbertModularForms.Geometry.Engine.RMShiftedOpenFamily
import Lib.HilbertModularForms.Geometry.Engine.RMReducedLFT
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open DualNumber Matrix Module New.ProjSpace New.Variety New.Variety.ThetaNull TauCeti.AlgebraicGeometry
open scoped Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma rmShiftedUniformisation_holomorphicAt
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) (z₀ : RMComplexSpace F) :
    HolomorphicAt
      (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
        atGeneric (Xsh.u (hτ, 0)).expMap q.2 ≫
          ((Over.mapPullbackAdj (Xsh.ηU (hτ, 0))).counit.app Xsh.A_U).left)
      (τ₀, z₀) := by
  classical
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let hτ_fn (q : (InfinitePlace F → ℂ) × RMComplexSpace F) : HilbertHalfSpace F :=
    fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
  let φ (q : (InfinitePlace F → ℂ) × RMComplexSpace F) : Spec (CommRingCat.of ℂ) ⟶ Xsh.A_U.left :=
    atGeneric (Xsh.u (hτ_fn q, 0)).expMap q.2 ≫
      ((Over.mapPullbackAdj (Xsh.ηU (hτ_fn q, 0))).counit.app Xsh.A_U).left
  let p (q : (InfinitePlace F → ℂ) × RMComplexSpace F) (s : RMLevelIndex P e (r * r * n)) : ℂ :=
    (rmGaussFactor e (r * r * n) (hτ_fn q) q.2)⁻¹ * rmLevelThetaCoord P e n r (hτ_fn q) s q.2
  have hp_an (s : RMLevelIndex P e (r * r * n)) : AnalyticAt ℂ (fun q ↦ p q s) (τ₀, z₀) :=
    rmLevelThetaCoord_scaled_joint_analyticAt P he hn hr s hτ₀ z₀
  have hp_coords (q : (InfinitePlace F → ℂ) × RMComplexSpace F) :
      Xsh.N_U.IsHomogeneousCoords (φ q) (p q) := by
    have h1 := ((Xsh.u_theta (hτ_fn q, 0)).hasFieldCoords q.2).smul
      (u := (rmGaussFactor e (r * r * n) (hτ_fn q) q.2)⁻¹)
      (inv_ne_zero (Complex.exp_ne_zero _)).isUnit
    rw [LineBundle.IsHomogeneousCoords.pull_iff] at h1
    have h1' : Xsh.N_U.IsHomogeneousCoords (φ q) (p q) := by
      convert h1 using 2
      ext s
      simp [p, flip, rmShiftedThetaCoord_zero_shift]
    exact h1'
  obtain ⟨s₀, hs₀⟩ := (hp_coords (τ₀, z₀)).exists_ne_zero
  have h_near_s₀ : ∀ᶠ q in 𝓝 (τ₀, z₀), LandsIn (φ q) (Xsh.N_U.opens s₀) := by
    filter_upwards [(hp_an s₀).continuousAt.eventually_ne hs₀] with q hq
    exact (hp_coords q s₀).1.mpr hq.isUnit
  have hC_hol : HolomorphicAt (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
      (Csh.point (hτ_fn q, 0)).left) (τ₀, z₀) := fun U f hf hU ↦ by
    obtain ⟨h_near, h_an⟩ := holomorphicAt_rmShiftedLevelClosure_point Csh 0 hτ₀ hf hU
    exact ⟨Filter.Tendsto.eventually
        (p := fun τ : InfinitePlace F → ℂ ↦ LandsIn (Csh.point (fun w ↦ UpperHalfPlane.ofComplex (τ w), 0)).left U)
        _root_.continuous_fst.continuousAt h_near,
      AnalyticAt.comp (g := fun τ : InfinitePlace F → ℂ ↦
        f (CommRingCat.of ℂ) (Csh.point (fun w ↦ UpperHalfPlane.ofComplex (τ w), 0)).left) h_an
        ((ContinuousLinearMap.fst ℂ (InfinitePlace F → ℂ) (RMComplexSpace F)).analyticAt (τ₀, z₀))⟩
  obtain ⟨V, hV, h_landsV⟩ := exists_isAffineOpen_landsIn (Xsh.ηU (hτ_fn (τ₀, z₀), 0))
  let V_C : Csh.scheme.left.Opens := (V.ι ≫ Xsh.U_sh.ι).opensRange
  have h_landsV_C : LandsIn (Csh.point (hτ_fn (τ₀, z₀), 0)).left V_C := by
    rw [← Xsh.ηU_eq]
    exact fun x _ ↦ ⟨⟨Xsh.ηU (hτ_fn (τ₀, z₀), 0) x, h_landsV (Set.mem_univ x)⟩, rfl⟩
  have h_near_V : ∀ᶠ q in 𝓝 (τ₀, z₀), LandsIn (Xsh.ηU (hτ_fn q, 0)) V := by
    filter_upwards [(hC_hol (New.PointFn.isRegularOn_ofSection (0 : Γ(Csh.scheme.left, V_C)))
      h_landsV_C).1] with q hq x _
    obtain ⟨y, hy⟩ := hq (Set.mem_univ x)
    have hy' : Xsh.U_sh.ι (V.ι y) = Xsh.U_sh.ι (Xsh.ηU (hτ_fn q, 0) x) := by
      rw [← Scheme.Hom.comp_apply V.ι Xsh.U_sh.ι y,
        ← Scheme.Hom.comp_apply (Xsh.ηU (hτ_fn q, 0)) Xsh.U_sh.ι x, Xsh.ηU_eq]
      exact hy
    change Xsh.ηU (hτ_fn q, 0) x ∈ V
    rw [← Xsh.U_sh.ι.isOpenEmbedding.injective hy']
    exact y.2
  have h_sec_V (c : Γ(Xsh.U_sh.toScheme, V)) : AnalyticAt ℂ (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
      New.PointFn.ofSection c (CommRingCat.of ℂ) (Xsh.ηU (hτ_fn q, 0))) (τ₀, z₀) := by
    let e_iso := (V.ι ≫ Xsh.U_sh.ι).isoOpensRange
    let c_C : Γ(Csh.scheme.left, V_C) := V_C.topIso.hom (e_iso.inv.appTop (V.topIso.inv c))
    refine (hC_hol (New.PointFn.isRegularOn_ofSection c_C) h_landsV_C).2.congr ?_
    filter_upwards [h_near_V] with q hqV
    obtain ⟨tV, htV⟩ := hqV.exists_lift
    have hpt : (Csh.point (hτ_fn q, 0)).left = (tV ≫ e_iso.hom) ≫ V_C.ι := by
      rw [← Xsh.ηU_eq, ← htV, Category.assoc, Category.assoc, ← Scheme.Hom.isoOpensRange_inv_comp,
        ← Category.assoc]
      change tV ≫ (V.ι ≫ Xsh.U_sh.ι) = tV ≫ (e_iso.hom ≫ e_iso.inv) ≫ (V.ι ≫ Xsh.U_sh.ι)
      rw [Iso.hom_inv_id, Category.id_comp]
    rw [hpt, New.PointFn.ofSection_topIso_hom, New.PointFn.ofSection_appTop, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, ← New.PointFn.ofSection_topIso_hom,
      show V.topIso.hom (V.topIso.inv c) = c from ConcreteCategory.congr_hom V.topIso.inv_hom_id c, htV]
  let P_V := pullback Xsh.A_U.hom hV.fromSpec
  let N_V := Xsh.N_U.pull (pullback.fst Xsh.A_U.hom hV.fromSpec)
  have hN_V : N_V.IsProjEmbedding (pullback.snd Xsh.A_U.hom hV.fromSpec) :=
    Xsh.embeds.of_isPullback (.of_hasPullback _ _)
  obtain ⟨h_aff, π, hπ_surj, -, hπ_ev⟩ := hN_V.exists_affine_chart s₀
  have hφ_over (q : (InfinitePlace F → ℂ) × RMComplexSpace F) : φ q ≫ Xsh.A_U.hom = Xsh.ηU (hτ_fn q, 0) := by
    change (atGeneric (Xsh.u (hτ_fn q, 0)).expMap q.2 ≫ pullback.fst _ _) ≫ Xsh.A_U.hom = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    simpa using (Over.w ((Xsh.u (hτ_fn q, 0)).expMap q.2)) =≫ Xsh.ηU (hτ_fn q, 0)
  let η_V (q : (InfinitePlace F → ℂ) × RMComplexSpace F) :
      Spec (CommRingCat.of ℂ) ⟶ Spec Γ(Xsh.U_sh.toScheme, V) :=
    if h : LandsIn (Xsh.ηU (hτ_fn q, 0)) V then Spec.map (New.PointFn.evalSection (Xsh.ηU (hτ_fn q, 0)) h)
    else Spec.map (New.PointFn.evalSection (Xsh.ηU (hτ_fn (τ₀, z₀), 0)) h_landsV)
  have hη_V_eq {q : (InfinitePlace F → ℂ) × RMComplexSpace F} (hq : LandsIn (Xsh.ηU (hτ_fn q, 0)) V) :
      η_V q ≫ hV.fromSpec = Xsh.ηU (hτ_fn q, 0) := by
    simp only [η_V, hq, ↓reduceDIte]
    exact New.PointFn.map_evalSection_fromSpec hV hq
  let φ_V (q : (InfinitePlace F → ℂ) × RMComplexSpace F) : Spec (CommRingCat.of ℂ) ⟶ P_V :=
    if h : LandsIn (Xsh.ηU (hτ_fn q, 0)) V then pullback.lift (φ q) (η_V q) (by rw [hφ_over, hη_V_eq h])
    else pullback.lift (φ (τ₀, z₀)) (η_V (τ₀, z₀)) (by rw [hφ_over, hη_V_eq h_landsV])
  have hφ_V_near : ∀ᶠ q in 𝓝 (τ₀, z₀),
      LandsIn (φ_V q) (N_V.opens s₀) ∧ φ_V q ≫ pullback.fst Xsh.A_U.hom hV.fromSpec = φ q := by
    filter_upwards [h_near_V, h_near_s₀] with q hqV hqs₀
    have hfst : φ_V q ≫ pullback.fst Xsh.A_U.hom hV.fromSpec = φ q := by simp [φ_V, hqV]
    refine ⟨?_, hfst⟩
    change LandsIn (φ_V q) (pullback.fst Xsh.A_U.hom hV.fromSpec ⁻¹ᵁ Xsh.N_U.opens s₀)
    rwa [New.landsIn_preimage, hfst]
  have hφ_V_hol : HolomorphicAt φ_V (τ₀, z₀) := by
    let : Fintype (RMLevelIndex P e (r * r * n)) := Fintype.ofFinite _
    refine New.HasGermAt.of_affine h_aff (hφ_V_near.mono fun _ h ↦ h.1)
      (hπ_surj.forall.mpr fun P_poly ↦ ?_)
    have hF_an : AnalyticAt ℂ (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        ∑ m ∈ P_poly.support,
          New.PointFn.ofSection (P_poly.coeff m) (CommRingCat.of ℂ) (Xsh.ηU (hτ_fn q, 0)) *
            ∏ j : RMLevelIndex P e (r * r * n), (p q j / p q s₀) ^ m j) (τ₀, z₀) :=
      Finset.analyticAt_fun_sum _ fun m _ ↦ (h_sec_V (P_poly.coeff m)).mul
        (Finset.analyticAt_fun_prod _ fun j _ ↦ ((hp_an j).div (hp_an s₀) hs₀).pow _)
    refine hF_an.congr ?_
    filter_upwards [h_near_V, h_near_s₀, (hp_an s₀).continuousAt.eventually_ne hs₀] with q hqV hqs₀ hp_ne
    have h_in : LandsIn (φ_V q) (N_V.opens s₀) := by
      change LandsIn (φ_V q) (pullback.fst Xsh.A_U.hom hV.fromSpec ⁻¹ᵁ Xsh.N_U.opens s₀)
      rw [New.landsIn_preimage]; simpa [φ_V, hqV] using hqs₀
    rw [hπ_ev h_in P_poly, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h_ring : (Spec.preimage (φ_V q ≫ pullback.snd Xsh.A_U.hom hV.fromSpec)).hom (P_poly.coeff m) =
        New.PointFn.ofSection (P_poly.coeff m) (CommRingCat.of ℂ) (Xsh.ηU (hτ_fn q, 0)) := by
      rw [show φ_V q ≫ pullback.snd Xsh.A_U.hom hV.fromSpec =
        Spec.map (New.PointFn.evalSection (Xsh.ηU (hτ_fn q, 0)) hqV) by simp [φ_V, η_V, hqV]]
      change (Scheme.Spec.preimage (Scheme.Spec.map _)).unop.hom _ = _
      rw [Scheme.Spec.preimage_map]
      exact (New.PointFn.ofSection_eq hqV _).symm
    rw [h_ring]; congr 1
    refine Finset.prod_congr rfl fun j _ ↦ congrArg (· ^ m j) ?_
    change p q j / p q s₀ = Xsh.N_U.transition s₀ j (CommRingCat.of ℂ) (φ_V q ≫ pullback.fst _ _)
    rw [show φ_V q ≫ pullback.fst Xsh.A_U.hom hV.fromSpec = φ q by simp [φ_V, hqV],
      (hp_coords q s₀).2 j hp_ne.isUnit, Ring.inverse_eq_inv', div_eq_mul_inv]
  intro U f hf hU
  obtain ⟨h_near, h_an⟩ := (hφ_V_hol.comp_hom (pullback.fst Xsh.A_U.hom hV.fromSpec)) hf
    (by rwa [hφ_V_near.self_of_nhds.2] : LandsIn (φ_V (τ₀, z₀) ≫ pullback.fst Xsh.A_U.hom hV.fromSpec) U)
  exact ⟨by filter_upwards [h_near, hφ_V_near] with q hq hq_eq; change LandsIn (φ q) U; rwa [← hq_eq.2],
    h_an.congr (by
      filter_upwards [hφ_V_near] with q hq_eq
      change f (CommRingCat.of ℂ) (φ_V q ≫ pullback.fst Xsh.A_U.hom hV.fromSpec) =
        f (CommRingCat.of ℂ) (φ q)
      rw [hq_eq.2])⟩

omit [NumberField.IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
def rmPeriodTransportCLM (τ₀ : HilbertHalfSpace F) (y : RMComplexSpace F) :
    (InfinitePlace F → ℂ) →L[ℂ] RMComplexSpace F :=
  ContinuousLinearMap.pi fun w ↦
    (rmCoordX τ₀ w y : ℂ) • ContinuousLinearMap.proj (R := ℂ) w

omit [NumberField.IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma hasFDerivAt_rmPeriodTransport (τ₀ : HilbertHalfSpace F) (y : RMComplexSpace F)
    (τ : InfinitePlace F → ℂ) :
    HasFDerivAt (fun τ' ↦ rmPeriodTransport τ₀ τ' y) (rmPeriodTransportCLM τ₀ y) τ := by
  have h_eq : (fun τ' ↦ rmPeriodTransport τ₀ τ' y) =
      fun τ' ↦ rmPeriodTransportCLM τ₀ y τ' + fun w ↦ (rmCoordY τ₀ w y : ℂ) := by
    ext τ' w
    simp [rmPeriodTransport, rmPeriodTransportCLM]
  rw [h_eq]
  exact (rmPeriodTransportCLM τ₀ y).hasFDerivAt.add_const _

omit [NumberField.IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma fderiv_apply_eq_neg_of_eventually_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : E → ℂ} {D₂ : E →L[ℂ] E →L[ℂ] ℂ} {w₀ a u c : E}
    (hD₂ : HasFDerivAt (fderiv ℂ g) D₂ w₀)
    (h_zero : ∀ᶠ k : ℕ in Filter.atTop, fderiv ℂ g (w₀ + (k : ℂ)⁻¹ • a) (u + (k : ℂ)⁻¹ • c) = 0) :
    fderiv ℂ g w₀ c = -D₂ a u := by
  let δ (t : ℂ) : ℂ := fderiv ℂ g (w₀ + t • a) (u + t • c)
  have hδ : HasDerivAt δ (D₂ a u + fderiv ℂ g w₀ c) 0 :=
    ((hD₂.hasLineDerivAt a).clm_apply ((hasFDerivAt_id u).hasLineDerivAt c)).congr_deriv (by simp)
  by_contra h_ne
  have h_ne_seq : ∀ᶠ k : ℕ in Filter.atTop, δ (↑k)⁻¹ ≠ 0 :=
    tendsto_natCast_atTop_cobounded
      (Filter.tendsto_inv₀_cobounded' (hδ.eventually_ne (by rwa [Ne, add_eq_zero_iff_eq_neg'])))
  exact h_zero.frequently h_ne_seq


end Lib.HilbertModularForms.Geometry.Engine
