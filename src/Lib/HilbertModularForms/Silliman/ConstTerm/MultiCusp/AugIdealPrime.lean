module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelModelSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.NormDivRadical
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.UnramCuspTate
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelJoinChart
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Augmentation Ideal Prime Containment via `HigherLevelHint` and `NormDivRadical`

1. `genericCuspPoint_mem_rmAugCuspLocus`: the generic infinity cusp point `⟨ker ev⟩` on
   `G.C0_aug` lies in `rmAugCuspLocus G.C0_aug`.
2. `toGlobC0_mem_rmAugCuspLocus_iff`: `rmAugCuspLocus` matches across `MD.toGlobC0`.
3. `augIdeal_le_prime_of_pkgStandardCusp`: for `D₀ := FormalCuspChartData.ofPkgStandardCuspData`,
   any prime `Q` of `D₀.T` whose pullback to `Γ(G.C0_aug.scheme.left, V₀_glob)` lies in
   `rmAugCuspLocus G.C0_aug` contains `FormalRingQ0Lat.augIdeal S.OUnr`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over Scheme
open New New.LineBundle New.ProjSpace New.Variety.ThetaNull TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped nonZeroDivisors NumberField Classical Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

section CuspLocusTransport

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}

private lemma rmLevelThetaNullQSeries_constCoeff_cases'
    (s : RMLevelIndex P e (r * r * n)) {R : Type*} [CommRing R] (ζ : Rˣ) :
    let M_th := rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
    (r • s.1 ≠ 0 → (rmLevelThetaNullQSeries P he hn hr s ζ).coeff (PosSupport.zero M_th) = 0) ∧
    (r • s.1 = 0 → ∃ k : ℤ, (rmLevelThetaNullQSeries P he hn hr s ζ).coeff (PosSupport.zero M_th) = (ζ ^ k : Rˣ)) := by
  classical
  have hcoeff : ((n : F) / 2) * e ≠ 0 :=
    mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn.pos.ne') two_ne_zero) (ne_zero_of_isTotallyPositive he.2.1)
  have hu0_mem : rmLevelU0 P e (r * r * n) s ∈ rmDualIdeal0 P e (r * r * n) := by
    by_cases h : s.1 = 0 <;> simp [rmLevelU0, h, rmThetaLift_mem]
  have h_iff : r • s.1 = 0 ↔ (r : F) * rmLevelU0 P e (r * r * n) s ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hq : Submodule.Quotient.mk (⟨rmLevelU0 P e (r * r * n) s, hu0_mem⟩ :
        rmDualIdeal0 P e (r * r * n)) = s.1 := by
      by_cases h : s.1 = 0
      · have hz : (⟨rmLevelU0 P e (r * r * n) s, hu0_mem⟩ : rmDualIdeal0 P e (r * r * n)) = 0 :=
          Subtype.ext (by simp [rmLevelU0, h])
        rw [hz, Submodule.Quotient.mk_zero, h]
      · have hout : (⟨rmLevelU0 P e (r * r * n) s, hu0_mem⟩ : rmDualIdeal0 P e (r * r * n)) = Quotient.out s.1 :=
          Subtype.ext (by simp [rmLevelU0, h, rmThetaLift])
        rw [hout]; exact Quotient.out_eq s.1
    have hsmul : (r • (Submodule.Quotient.mk ⟨rmLevelU0 P e (r * r * n) s, hu0_mem⟩ : RMThetaIndex P e (r * r * n))) =
        Submodule.Quotient.mk (r • (⟨rmLevelU0 P e (r * r * n) s, hu0_mem⟩ : rmDualIdeal0 P e (r * r * n))) :=
      (map_nsmul ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e (r * r * n))).mkQ r _).symm
    rw [← hq, hsmul, Submodule.Quotient.mk_eq_zero]
    change (r • (⟨rmLevelU0 P e (r * r * n) s, hu0_mem⟩ : rmDualIdeal0 P e (r * r * n))).1 ∈
      (1 : FractionalIdeal (𝓞 F)⁰ F) ↔ _
    simp [nsmul_eq_mul]
  refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
  · have hfin : (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) s 0).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, rmLevelQuadExp] at hx
      rw [mul_eq_zero, or_iff_right hcoeff, sq_eq_zero_iff] at hx
      exact hne (h_iff.mpr ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨-x, by simp [eq_neg_of_add_eq_zero_right hx]⟩))
    dsimp only [rmLevelThetaNullQSeries, PosSupport.zero]
    rw [hfin, Finset.sum_empty]
  · obtain ⟨x₀, hx₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (h_iff.mp heq)
    have hfin : (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) s 0).toFinset = {-x₀} := by
      ext x; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton, rmLevelQuadExp]
      rw [mul_eq_zero, or_iff_right hcoeff, sq_eq_zero_iff]
      refine ⟨fun h ↦ Subtype.ext (by change (x : F) = -(algebraMap (𝓞 F) F x₀); rw [hx₀]; exact eq_neg_of_add_eq_zero_left h),
        fun h ↦ by subst h; simp [hx₀]⟩
    refine ⟨rmLevelPhaseInt P e n r s (-x₀), ?_⟩
    dsimp only [rmLevelThetaNullQSeries, PosSupport.zero]
    rw [hfin, Finset.sum_singleton]

/-- Generic infinity cusp point `⟨ker ev⟩` on `C0 : RMAugNullClosure` lies in `rmAugCuspLocus C0`. -/
theorem genericCuspPoint_mem_rmAugCuspLocus
    [Fintype (RMLevelIndex P e (r * r * n))]
    {O : Type} [CommRing O] [IsDomain O] {ιO : O →+* ℂ}
    (hιO : Function.Injective ιO) (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    (C0 : RMAugNullClosure P he hn hr (by omega) ιO) :
    let hU := Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
    let ev := FormalQSeries.constCoeffHom.comp ((FormalRingQ0 _ _ _ O).subtype.comp
      (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0))
    let c : PrimeSpectrum Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) :=
      ⟨RingHom.ker ev, Ideal.comap_isPrime ev ⊥⟩
    hU.fromSpec c ∈ rmAugCuspLocus C0 := by
  intro hU ev c
  let K := FractionRing O
  let qK : O →+* K := algebraMap O K
  have hζ_pow : ζ ^ Fintype.card (RMLevelIndex P e (r * r * n)) = 1 := Units.ext <| hιO <| by
    rw [Units.val_pow_eq_pow_val, map_pow, hζ, Units.val_one, map_one, ← Nat.card_eq_fintype_card]
    dsimp [zetaLevelComplex]
    have hc : (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.card_pos (α := RMLevelIndex P e (r * r * n))).ne'
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hc, Complex.exp_two_pi_mul_I]
  let t : Spec (.of K) ⟶ C0.scheme.left := Spec.map (CommRingCat.ofHom (qK.comp ev)) ≫ hU.fromSpec
  have ht_pt : t (IsLocalRing.closedPoint K) = hU.fromSpec c := by
    change hU.fromSpec (Spec.map (CommRingCat.ofHom (qK.comp ev)) (IsLocalRing.closedPoint K)) = hU.fromSpec c
    congr 1; apply PrimeSpectrum.ext; ext x
    change qK (ev x) ∈ maximalIdeal K ↔ ev x = 0
    rw [maximalIdeal_eq_bot, Ideal.mem_bot]
    exact ⟨fun h ↦ IsFractionRing.injective O K (h.trans (map_zero qK).symm), fun h ↦ by rw [h, map_zero]⟩
  have hlands : LandsIn t ((rmAugC0Bundle C0).opens (Sum.inl 0)) := landsIn_fromSpec hU _
  let hch := Classical.choose_spec ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let π₀ := Classical.choose hch
  have hπ := Classical.choose_spec hch
  let v : RMLevelIndex P e (r * r * n) ⊕ Unit → K :=
    fun j ↦ qK ((rmAugNullRatioQSeries P he hn hr j ζ).coeff (PosSupport.zero _))
  have hv_tr (j) : (rmAugC0Bundle C0).transition (Sum.inl 0) j (.of K) t = v j := by
    have h1 := hπ.2.2 hlands (MvPolynomial.X j)
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X] at h1
    rw [← h1]; dsimp only [t]; rw [PointFn.ofSection_map_fromSpec]
    change qK (FormalQSeries.constCoeffHom (affineChartQSeriesHom π₀ hπ.1
      (fun j ↦ rmAugNullRatioQSeries P he hn hr j ζ)
      (fun _ hQ ↦ eval₂_rmAugNullRatio_eq_zero_of_vanish_C0 hιO ζ hζ C0 hπ.2.2 hQ) (π₀ (MvPolynomial.X j)))) = v j
    rw [affineChartQSeriesHom_apply, MvPolynomial.eval₂_X]; rfl
  have hcoords : ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n) ⊕ Unit)).pull prod.fst).IsHomogeneousCoords
      (t ≫ (C0.proj ()).left) v := by
    rw [← IsHomogeneousCoords.pull_iff]
    have htr_c := (isProjEmbedding_rmAugC0Bundle C0).isLinearSystem.isHomogeneousCoords_transition hlands
    rwa [show (fun j ↦ (rmAugC0Bundle C0).transition (Sum.inl 0) j (.of K) t) = v from funext hv_tr] at htr_c
  let H : AddSubgroup (RMLevelIndex P e (r * r * n)) :=
    { carrier := {s | r • s.1 = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by change r • (a.1 + b.1) = 0; rw [smul_add, ha, hb, add_zero]
      neg_mem' := fun {a} ha ↦ by change r • (-a.1) = 0; rw [smul_neg, ha, neg_zero] }
  have hH_ne : H ≠ ⊤ := by
    intro htop
    have he0 := ne_zero_of_isTotallyPositive he.2.1
    have hr0 : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr.pos.ne'
    have hmem_d : (r * r : F)⁻¹ ∈ rmDualIdeal0 P e (r * r * n) := by
      rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
        FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
      refine ⟨(n : 𝓞 F) • e, Submodule.smul_mem _ _ he.1, ?_⟩
      rw [Algebra.smul_def, map_natCast]; push_cast; field_simp [hr0, he0, Nat.cast_ne_zero.mpr hn.pos.ne']
    let s₀ : RMLevelIndex P e (r * r * n) := (Submodule.Quotient.mk ⟨(r * r : F)⁻¹, hmem_d⟩, 0)
    have hs₀ : r • s₀.1 = 0 := by have : s₀ ∈ H := htop ▸ trivial; exact this
    have hs₀' : (Submodule.Quotient.mk (r • (⟨(r * r : F)⁻¹, hmem_d⟩ : rmDualIdeal0 P e (r * r * n))) :
        RMThetaIndex P e (r * r * n)) = 0 := by
      simpa [s₀] using (map_nsmul ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e (r * r * n))).mkQ r
        (⟨(r * r : F)⁻¹, hmem_d⟩ : rmDualIdeal0 P e (r * r * n))).trans hs₀
    rw [Submodule.Quotient.mk_eq_zero] at hs₀'
    have hs₀'' : (r : F) * (r * r : F)⁻¹ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hsub : (r • (⟨(r * r : F)⁻¹, hmem_d⟩ : rmDualIdeal0 P e (r * r * n))).1 ∈ rmLatIdeal0 (F := F) := hs₀'
      simpa [nsmul_eq_mul, rmLatIdeal0] using hsub
    obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hs₀''
    have h1 : (r : 𝓞 F) * y = 1 := Subtype.ext (by
      change (r : F) * algebraMap (𝓞 F) F y = 1; rw [hy]; field_simp [hr0])
    have hnm := congrArg (Algebra.norm ℤ) h1
    rw [map_mul, map_one, show (r : 𝓞 F) = algebraMap ℤ (𝓞 F) r by simp,
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank] at hnm
    have hdiv : (r : ℤ) ^ Module.finrank ℚ F ∣ 1 := ⟨Algebra.norm ℤ y, hnm.symm⟩
    have hge : (3 : ℤ) ≤ (r : ℤ) ^ Module.finrank ℚ F :=
      le_trans (by omega) (le_self_pow₀ (by omega) Module.finrank_pos.ne')
    have hle1 : (r : ℤ) ^ Module.finrank ℚ F ≤ 1 := Int.le_of_dvd one_pos hdiv
    omega
  have hv_den : (rmAugNullDenomQSeries P he hn hr ζ).coeff (PosSupport.zero _) = 1 := by
    change FormalQSeries.constCoeffHom (rmThetaQLatticeToAug P he hn hr O (rmLevelThetaNullQSeries P he hn hr 0 ζ) ^ _) = 1
    rw [map_pow]; change (rmThetaQLatticeToAug P he hn hr O _).coeff (PosSupport.zero _) ^ _ = 1
    rw [rmThetaQLatticeToAug_constCoeff, rmLevelThetaNullQSeries_constCoeff_zero, one_pow]
  have hv_inv : FormalQSeries.constCoeffHom (↑((isUnit_rmAugNullDenomQSeries P he hn hr ζ).unit⁻¹) :
      FormalQSeries F (rmAugQLattice P he hn hr) O) = 1 := by
    have h := congrArg (FormalQSeries.constCoeffHom (F := F) (M := rmAugQLattice P he hn hr) (R := O))
      (isUnit_rmAugNullDenomQSeries P he hn hr ζ).mul_val_inv
    rw [map_mul, map_one] at h
    change (rmAugNullDenomQSeries P he hn hr ζ).coeff (PosSupport.zero _) * _ = 1 at h
    rw [hv_den, one_mul] at h; exact h
  have hv_inl (s : RMLevelIndex P e (r * r * n)) :
      v (Sum.inl s) = qK ((rmLevelThetaNullQSeries P he hn hr s ζ).coeff (PosSupport.zero _) ^
        (4 * 2 ^ Module.finrank ℚ F)) := by
    dsimp only [v, rmAugNullRatioQSeries, rmAugNullNumQSeries]
    change qK (FormalQSeries.constCoeffHom (_ * _)) = _
    rw [map_mul, hv_inv, mul_one, map_pow]; congr 1
    exact congrArg (· ^ _) (rmThetaQLatticeToAug_constCoeff P he hn hr (rmLevelThetaNullQSeries P he hn hr s ζ))
  have hmem : (t ≫ (C0.proj ()).left) (IsLocalRing.closedPoint K) ∈
      augCuspCharClosed O H 0 (2 * Fintype.card (RMLevelIndex P e (r * r * n)))
        (8 * Fintype.card (RMLevelIndex P e (r * r * n))) := by
    refine coords_landsIn_augCuspCharClosed (t ≫ (C0.proj ()).left) hcoords ?_ ?_ ?_ ?_
    · dsimp only [v]; rw [rmAugNullRatioQSeries_inl_zero]
      change qK (FormalQSeries.constCoeffHom 1) = 1; rw [map_one, map_one]
    · intro s hs
      have hne : r • s.1 ≠ 0 := fun h0 ↦ hs ⟨s, h0, by simp⟩
      rw [hv_inl s, (rmLevelThetaNullQSeries_constCoeff_cases' (he := he) (hn := hn) (hr := hr) s ζ).1 hne,
        zero_pow (by positivity), map_zero]
    · intro h₁ h₂
      have hpow1 (s : RMLevelIndex P e (r * r * n)) (hs : r • s.1 = 0) :
          v (Sum.inl s) ^ (2 * Fintype.card (RMLevelIndex P e (r * r * n))) = 1 := by
        obtain ⟨k, hk⟩ := (rmLevelThetaNullQSeries_constCoeff_cases' (he := he) (hn := hn) (hr := hr) s ζ).2 hs
        rw [hv_inl s, hk, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
          ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
          show k * (((4 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) * ((2 * Fintype.card (RMLevelIndex P e (r * r * n)) : ℕ) : ℤ)) =
            (Fintype.card (RMLevelIndex P e (r * r * n)) : ℤ) * (k * ((4 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) * 2) by
            push_cast; ring,
          zpow_mul, zpow_natCast, hζ_pow, one_zpow, Units.val_one, map_one]
      rw [mul_pow, mul_pow, hpow1 _ (by rw [zero_add]; exact h₁.2), hpow1 _ (by rw [zero_add]; exact h₂.2),
        hpow1 _ (by simp), hpow1 _ (by rw [zero_add]; exact H.add_mem h₁.2 h₂.2)]
    · dsimp only [v]; rw [rmAugNullRatioQSeries_inr_constCoeff, rmAugNullRatioQSeries_inl_zero]
      change qK 1 ^ _ = qK (FormalQSeries.constCoeffHom 1) ^ _; rw [map_one, map_one, map_one]
  change (C0.proj ()).left (hU.fromSpec c) ∈ rmAugCuspCharLocus O (RMLevelIndex P e (r * r * n))
  rw [← ht_pt]
  exact Or.inr (Set.mem_iUnion.mpr ⟨H, Set.mem_iUnion.mpr ⟨hH_ne, Set.mem_iUnion.mpr ⟨0, hmem⟩⟩⟩)

/-- `rmAugCuspLocus` matches identically across `MD.toGlobC0`. -/
theorem toGlobC0_mem_rmAugCuspLocus_iff
    {hpad : RMHasPadding F r 1} {i : ℕ}
    {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
    [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
    {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
    {hpD : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) * M * m}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}
    {par : ThetaHigherLevelParams P he hn hr hr3 i p}
    {ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ}
    {hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r}
    (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T)
    (z_r : MD.C0_r.scheme.left) :
    MD.toGlobC0.base z_r ∈ rmAugCuspLocus G.C0_aug ↔ z_r ∈ rmAugCuspLocus MD.C0_r := by
  let _ := MD.instNeZero_Mbig
  have hproj_fst : MD.toGlobC0 ≫ (G.C0_aug.proj ()).left ≫ Limits.prod.fst =
      (MD.C0_r.proj ()).left ≫ Limits.prod.fst := by
    rw [← Category.assoc, MD.toGlobC0_proj, Category.assoc, Limits.prod.map_fst, Category.comp_id]
  have hfst : (Limits.prod.fst : ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ⨯
        Spec (.of (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)) ⟶
        ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit)) ((G.C0_aug.proj ()).left (MD.toGlobC0 z_r)) =
      (Limits.prod.fst : ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ⨯ Spec (.of (JoinOBig MD)) ⟶
        ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit)) ((MD.C0_r.proj ()).left z_r) :=
    congrArg (fun f : MD.C0_r.scheme.left ⟶ ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ↦ f z_r)
      hproj_fst
  have hmem (S : Set ↥(ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit))) :
      (G.C0_aug.proj ()).left (MD.toGlobC0 z_r) ∈
          (Limits.prod.fst : ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ⨯
            Spec (.of (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)) ⟶
            ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit)).base ⁻¹' S ↔
        (MD.C0_r.proj ()).left z_r ∈
          (Limits.prod.fst : ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ⨯
            Spec (.of (JoinOBig MD)) ⟶
            ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit)).base ⁻¹' S := by
    simp only [Set.mem_preimage]
    exact (congrArg (· ∈ S) hfst).to_iff
  unfold rmAugCuspLocus rmAugCuspCharLocus rmAugStarClosed augCuspCharClosed
  refine or_congr (hmem _) ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rcases Set.mem_iUnion.1 hz with ⟨H, hz⟩
    rcases Set.mem_iUnion.1 hz with ⟨hH, hz⟩
    rcases Set.mem_iUnion.1 hz with ⟨a, hz⟩
    exact Set.mem_iUnion.2 ⟨H, Set.mem_iUnion.2 ⟨hH, Set.mem_iUnion.2 ⟨a, (hmem _).1 hz⟩⟩⟩
  · rcases Set.mem_iUnion.1 hz with ⟨H, hz⟩
    rcases Set.mem_iUnion.1 hz with ⟨hH, hz⟩
    rcases Set.mem_iUnion.1 hz with ⟨a, hz⟩
    exact Set.mem_iUnion.2 ⟨H, Set.mem_iUnion.2 ⟨hH, Set.mem_iUnion.2 ⟨a, (hmem _).2 hz⟩⟩⟩

end CuspLocusTransport

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
