module

public import Lib.HilbertGalois.Carayol.CarayolThetaTori
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.AffinePullbackChart
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.BaseChangeCuspPoint
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelBaseExt
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaHigherLevelParams
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Unconditional
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

/-!
# Higher-Level Augmented Models and `toGlobC0` Comparison (`M2b`)

Given `(G, S, par, ζ_T)`, constructs over `O_big := CycAway (M_big * (M * m)) (M_big * (M_T * M * m))`:
- both the higher-level (`r_big, i_big`) and base-level (`r, i`) augmented setups `(C_big, C0_big, C_aug_big, X_big, hX_big, hA3_big)` and `(C_r, C0_r, C_aug_r, X_r, hX_r, hA3_r)`;
- the canonical base-change morphism `toGlobC0 : C0_r.scheme.left ⟶ G.C0_aug.scheme.left` over
  `Spec B.i_O`, preserving `V₀ = opens (Sum.inl 0)` and intertwining `rmAugNullChartToFormalRingQ0`;
- finiteness of the localized fiber quotient `𝒪_{C0_r, c_r} ⧸ 𝔪_{c_glob} · 𝒪_{C0_r, c_r}` (Arrow A).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over
open TauCeti.AlgebraicGeometry TauCeti.Ring
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open New New.LineBundle New.ProjSpace New.Variety New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section HigherLevelModels

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma section_eq_of_pointFn_eq {Z : Type} {X : Scheme.{0}}
    {ξ : Z → (Spec (CommRingCat.of ℂ) ⟶ X)} (hξ : IsSeparatingFamily ξ)
    {U : X.Opens} (hU : IsAffineOpen U) {s₁ s₂ : Γ(X, U)}
    (h : ∀ z : Z, LandsIn (ξ z) U → PointFn.ofSection s₁ (.of ℂ) (ξ z) = PointFn.ofSection s₂ (.of ℂ) (ξ z)) :
    s₁ = s₂ := by
  have h1 := hξ.pointFn_ext (PointFn.isRegularOn_ofSection (s := s₁))
    (PointFn.isRegularOn_ofSection (s := s₂)) h Γ(X, U) (Spec.map (𝟙 Γ(X, U)) ≫ hU.fromSpec)
    (landsIn_fromSpec hU _)
  simpa only [PointFn.ofSection_map_fromSpec, CommRingCat.hom_id, RingHom.id_apply] using h1

/-- Bundled higher-level + base-level augmented setups over `O_big` with `toGlobC0` comparison. -/
structure HigherLevelModelData
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) (i : ℕ)
    (h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r))
    [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
    (G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m)
    {hpD : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) * M * m}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    (S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD)
    (par : ThetaHigherLevelParams P he hn hr hr3 i p)
    (ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r) : Type 2 where
  [instFin_big : Fintype (RMLevelIndex P e (par.r_big * par.r_big * n))]
  [instNeZero_Mbig : NeZero (Nat.card (RMLevelIndex P e (par.r_big * par.r_big * n)))]
  B : HigherLevelBaseData (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)
    (Nat.card (RMLevelIndex P e (par.r_big * par.r_big * n))) p G.ιO S
  ζ_big : (CycAway (Nat.card (RMLevelIndex P e (par.r_big * par.r_big * n)) * (M * m))
    (Nat.card (RMLevelIndex P e (par.r_big * par.r_big * n)) *
      (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)))ˣ
  hζ_big : B.ιO_big ζ_big = zetaLevelComplex P e n par.r_big
  ζ_T_big : (CycAway (Nat.card (RMLevelIndex P e (par.r_big * par.r_big * n)) * (M * m))
    (Nat.card (RMLevelIndex P e (par.r_big * par.r_big * n)) *
      (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)))ˣ
  hζ_T_big : B.ιO_big ζ_T_big = zetaLevelComplex P e n r
  i_big : ℕ
  [instFin_big_i : Fintype (RMLevelIndex P e (par.r_big ^ i_big * (par.r_big * par.r_big * n)))]
  h_deg_big : IsCutDegree (RMLevelIndex P e (par.r_big * par.r_big * n)) i_big par.r_big
    (rmThetaRank P e n par.r_big)
  C_big : RMLevelClosure P he hn par.hr_big_odd (by have := par.hr_big3; omega) i_big B.ιO_big
  C0_big : RMAugNullClosure P he hn par.hr_big_odd (by have := par.hr_big3; omega) B.ιO_big
  C_aug_big : RMAugLevelClosure C_big C0_big
  X_big : RMConcreteFamily P he hn par.hr_big_odd (by have := par.hr_big3; omega) i_big B.ιO_big C_big
  hX_big : RMGoodReductionArcProp X_big
  hA3_big : RMBadReductionCuspAug X_big C_aug_big
  C_r : RMLevelClosure P he hn hr (by omega) i B.ιO_big
  C0_r : RMAugNullClosure P he hn hr (by omega) B.ιO_big
  C_aug_r : RMAugLevelClosure C_r C0_r
  X_r : RMConcreteFamily P he hn hr (by omega) i B.ιO_big C_r
  hX_r : RMGoodReductionArcProp X_r
  hA3_r : RMBadReductionCuspAug X_r C_aug_r
  toGlobC0 : C0_r.scheme.left ⟶ G.C0_aug.scheme.left
  toGlobC0_proj : toGlobC0 ≫ (G.C0_aug.proj ()).left =
    (C0_r.proj ()).left ≫ prod.map (𝟙 _) (Spec.map (CommRingCat.ofHom B.i_O))
  toGlobC0_hom : toGlobC0 ≫ G.C0_aug.scheme.hom =
    C0_r.scheme.hom ≫ Spec.map (CommRingCat.ofHom B.i_O)
  toGlobC0_pre_V0 : toGlobC0 ⁻¹ᵁ (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0) =
    (rmAugC0Bundle C0_r).opens (Sum.inl 0)
  toGlobC0_q0 : ∀ b : Γ(G.C0_aug.scheme.left, (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)),
    rmAugNullChartToFormalRingQ0 B.hιO_big_inj ζ_T_big hζ_T_big C0_r
        (toGlobC0.appLE ((rmAugC0Bundle G.C0_aug).opens (Sum.inl 0))
          ((rmAugC0Bundle C0_r).opens (Sum.inl 0)) (le_of_eq toGlobC0_pre_V0.symm) b) =
      formalRingQ0Map (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
        (rmAugCuspUnitSubgroup_le_totPos P e n r) B.i_O
        (rmAugNullChartToFormalRingQ0 G.hιO ζ_T hζ_T G.C0_aug b)
  toGlobC0_span :
    let V₀_glob := (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)
    let V₀_r := (rmAugC0Bundle C0_r).opens (Sum.inl 0)
    let O_big := CycAway (Nat.card (RMLevelIndex P e (par.r_big * par.r_big * n)) * (M * m))
      (Nat.card (RMLevelIndex P e (par.r_big * par.r_big * n)) *
        (Nat.card (RMLevelIndex P e (r * r * n)) * M * m))
    let _ : Algebra O_big Γ(C0_r.scheme.left, V₀_r) :=
      (openBaseRingHom C0_r.scheme.hom V₀_r).toAlgebra
    ∀ x : Γ(C0_r.scheme.left, V₀_r),
      x ∈ Submodule.span O_big (Set.range (toGlobC0.appLE V₀_glob V₀_r (le_of_eq toGlobC0_pre_V0.symm)).hom)

/-- Unconditional existence of `HigherLevelModelData`. -/
theorem exists_higherLevelModelData
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) (i : ℕ)
    (h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r))
    [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
    (G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m)
    {hpD : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) * M * m}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    (S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD)
    (par : ThetaHigherLevelParams P he hn hr hr3 i p)
    (ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r) :
    Nonempty (HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) := by
  have hp_prime : p.Prime := Fact.out
  have hNbig0 : par.r_big * par.r_big * n ≠ 0 :=
    mul_ne_zero (mul_ne_zero par.hr_big_odd.pos.ne' par.hr_big_odd.pos.ne') hn.pos.ne'
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  let _ : Finite (RMLevelIndex P e (par.r_big * par.r_big * n)) := finite_rmLevelIndex P he hNbig0
  let _ : Fintype (RMLevelIndex P e (par.r_big * par.r_big * n)) := Fintype.ofFinite _
  let M_T := Nat.card (RMLevelIndex P e (r * r * n))
  let M_big := Nat.card (RMLevelIndex P e (par.r_big * par.r_big * n))
  have _ : NeZero M_big := ⟨Nat.card_pos.ne'⟩
  have _ : NeZero (M * m) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne m)⟩
  have hp_MT : ¬ p ∣ M_T := fun h ↦ hpD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h M) m)
  have hMT_card := card_rmLevelIndex P he hN0
  have hMbig_card := card_rmLevelIndex P he hNbig0
  have hp_n : ¬ p ∣ n := fun hpn ↦ hp_MT (by
    dsimp only [M_T]; rw [hMT_card]
    exact dvd_trans (dvd_trans (dvd_trans hpn ⟨r * r, by ring⟩)
      (dvd_pow_self _ Module.finrank_pos.ne')) (dvd_trans (dvd_mul_right _ _) (dvd_pow_self _ two_ne_zero)))
  have hp_pol : ¬ p ∣ polDegree P e := fun hpd ↦ hp_MT (by
    dsimp only [M_T]; rw [hMT_card]
    exact dvd_trans (dvd_trans hpd (dvd_mul_left _ _)) (dvd_pow_self _ two_ne_zero))
  have hp_Mbig : ¬ p ∣ M_big := by
    dsimp only [M_big]; rw [hMbig_card]; intro h
    rcases hp_prime.dvd_mul.mp (hp_prime.dvd_of_dvd_pow h) with h1 | h2
    · rcases hp_prime.dvd_mul.mp (hp_prime.dvd_of_dvd_pow h1) with hrr | hpn
      · rcases hp_prime.dvd_mul.mp hrr with hpr | hpr <;> exact par.hp_rbig hpr
      · exact hp_n hpn
    · exact hp_pol h2
  obtain ⟨B⟩ := exists_higherLevelBaseData (M * m) (M_T * M * m) M_big p G.ιO G.hιO S hp_Mbig
  let N_big := M_big * (M * m); let D_big := M_big * (M_T * M * m); let O_big := CycAway N_big D_big
  have hD_big : D_big ≠ 0 := mul_ne_zero (NeZero.ne M_big) (NeZero.ne (M_T * M * m))
  let _ : NeZero D_big := ⟨hD_big⟩
  let _ : IsDomain O_big := isDomain_cycAway N_big D_big
  let _ : IsNoetherianRing O_big := isNoetherianRing_cycAway N_big D_big
  let _ : Countable O_big := countable_cycAway N_big D_big
  have hpow_big : (zetaLevelComplex P e n par.r_big : ℂ) ^ M_big = 1 := by
    dsimp only [zetaLevelComplex, M_big]
    rw [Units.val_mk0, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
      Complex.exp_two_pi_mul_I]
  obtain ⟨ζ_big, hζ_big⟩ := B.exists_zeta_in_big (dvd_mul_right M_big (M * m)) _ hpow_big
  let ζ_T_big : O_bigˣ := Units.map B.i_O.toMonoidHom ζ_T
  have hζ_T_big : B.ιO_big ζ_T_big = zetaLevelComplex P e n r := by
    change (B.ιO_big.comp B.i_O) ζ_T = _; rw [B.hιO_comp, hζ_T]
  obtain ⟨i_big, h_deg_big⟩ := (New.Variety.ThetaNull.eventually_isCutDegree
    (RMLevelIndex P e (par.r_big * par.r_big * n)) par.r_big (rmThetaRank P e n par.r_big)).exists
  have hNbig_i : par.r_big ^ i_big * (par.r_big * par.r_big * n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ par.hr_big_odd.pos.ne') hNbig0
  let _ : Finite (RMLevelIndex P e (par.r_big ^ i_big * (par.r_big * par.r_big * n))) :=
    finite_rmLevelIndex P he hNbig_i
  let _ : Fintype (RMLevelIndex P e (par.r_big ^ i_big * (par.r_big * par.r_big * n))) :=
    Fintype.ofFinite _
  have hT_big : IsUnit (M_big : O_big) := isUnit_natCast_cycAway_of_dvd N_big D_big M_big (dvd_mul_right M_big _)
  have hT_r : IsUnit (M_T : O_big) :=
    isUnit_natCast_cycAway_of_dvd N_big D_big M_T ⟨M_big * (M * m), by dsimp [D_big]; ring⟩
  let C_big : RMLevelClosure P he hn par.hr_big_odd (by have := par.hr_big3; omega) i_big B.ιO_big :=
    Classical.arbitrary _
  let C0_big_null : RMNullClosure P he hn par.hr_big_odd (by have := par.hr_big3; omega) i_big B.ιO_big :=
    Classical.arbitrary _
  let C0_big : RMAugNullClosure P he hn par.hr_big_odd (by have := par.hr_big3; omega) B.ιO_big :=
    Classical.arbitrary _
  let C_aug_big : RMAugLevelClosure C_big C0_big := Classical.arbitrary _
  let ex_big := exists_rmConcreteFamily_goodArc P he hn par.hr_big_odd par.hr_big3 par.hpad_big
    i_big h_deg_big B.ιO_big hT_big C_big C0_big_null
  let X_big := Classical.choose ex_big
  let hX_big : RMGoodReductionArcProp X_big := (Classical.choose_spec (Classical.choose_spec ex_big)).2.2
  have hA3_big : RMBadReductionCuspAug X_big C_aug_big :=
    @rmBadReductionCusp_aug_unconditional F _ _ _ P p0 e he n par.r_big hn par.hr_big_odd
      (by have := par.hr_big3; omega) i_big _ _ O_big _ _ _ _ (finiteType_int_cycAway_ringInt N_big D_big)
      B.ιO_big hT_big C_big C0_big X_big hX_big C_aug_big
  let C_r : RMLevelClosure P he hn hr (by omega) i B.ιO_big := Classical.arbitrary _
  let C0_r_null : RMNullClosure P he hn hr (by omega) i B.ιO_big := Classical.arbitrary _
  let C0_r : RMAugNullClosure P he hn hr (by omega) B.ιO_big := Classical.arbitrary _
  let C_aug_r : RMAugLevelClosure C_r C0_r := Classical.arbitrary _
  let ex_r := exists_rmConcreteFamily_goodArc P he hn hr hr3 hpad i h_deg B.ιO_big hT_r C_r C0_r_null
  let X_r := Classical.choose ex_r
  let hX_r : RMGoodReductionArcProp X_r := (Classical.choose_spec (Classical.choose_spec ex_r)).2.2
  have hA3_r : RMBadReductionCuspAug X_r C_aug_r :=
    @rmBadReductionCusp_aug_unconditional F _ _ _ P p0 e he n r hn hr (by omega) i _ _ O_big _ _ _ _
      (finiteType_int_cycAway_ringInt N_big D_big) B.ιO_big hT_r C_r C0_r X_r hX_r C_aug_r
  -- Construct `toGlobC0 : C0_r.scheme.left ⟶ G.C0_aug.scheme.left` over `Spec B.i_O`.
  let f_amb : ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ⨯ Spec (.of O_big) ⟶
      ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ⨯ Spec (.of (OGlob M_T M m)) :=
    prod.map (𝟙 _) (Spec.map (CommRingCat.ofHom B.i_O))
  have hcl_glob : IsClosedImmersion (G.C0_aug.proj ()).left := isClosedImmersion_rmAugNullClosure_proj G.C0_aug
  have hpt_amb (τ : HilbertHalfSpace F) :
      (C0_r.point τ).left ≫ (C0_r.proj ()).left ≫ f_amb = (G.C0_aug.point τ).left ≫ (G.C0_aug.proj ()).left := by
    have h1 : (C0_r.point τ).left ≫ (C0_r.proj ()).left = (rmAugNullCoordPoint P he hn hr (by omega) B.ιO_big τ).left :=
      congrArg CommaMorphism.left (C0_r.point_comp_proj τ ())
    have h2 : (G.C0_aug.point τ).left ≫ (G.C0_aug.proj ()).left = (rmAugNullCoordPoint P he hn hr (by omega) G.ιO τ).left :=
      congrArg CommaMorphism.left (G.C0_aug.point_comp_proj τ ())
    rw [← Category.assoc, h1, h2]
    have hbase : ((rmAugNullCoordPoint P he hn hr (by omega) B.ιO_big τ).left ≫ f_amb) ≫ prod.snd =
        (rmAugNullCoordPoint P he hn hr (by omega) G.ιO τ).left ≫ prod.snd := by
      dsimp only [f_amb]
      have hw1 : (rmAugNullCoordPoint P he hn hr (by omega) B.ιO_big τ).left ≫ prod.snd =
          Spec.map (CommRingCat.ofHom B.ιO_big) := Over.w _
      have hw2 : (rmAugNullCoordPoint P he hn hr (by omega) G.ιO τ).left ≫ prod.snd =
          Spec.map (CommRingCat.ofHom G.ιO) := Over.w _
      rw [Category.assoc, prod.map_snd, ← Category.assoc, hw1, hw2, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext B.hιO_comp)
    have hcoords1 := rmAugNullCoordPoint_isHomogeneousCoords P he hn hr (by omega) B.ιO_big τ
    have hcoords2 := rmAugNullCoordPoint_isHomogeneousCoords P he hn hr (by omega) G.ιO τ
    have hcoords1' : ((ProjSpace.hyperplaneBundle _).pull prod.fst).IsHomogeneousCoords
        ((rmAugNullCoordPoint P he hn hr (by omega) B.ιO_big τ).left ≫ f_amb) (rmAugNullCoords P e n r τ) := by
      dsimp only [f_amb]
      rw [IsHomogeneousCoords.pull_iff, Category.assoc, prod.map_fst, Category.comp_id]
      exact IsHomogeneousCoords.pull_iff.mp hcoords1
    exact isProjEmbedding_projSpace.eq_of_isHomogeneousCoords hbase hcoords1' hcoords2
      (LineBundle.exists_landsIn _ _)
  have hdense : Dense (((C0_r.proj ()).left ≫ f_amb) ⁻¹' Set.range (G.C0_aug.proj ()).left) :=
    C0_r.isSeparatingFamily.2.mono (Set.range_subset_iff.mpr fun τ ↦
      ⟨(G.C0_aug.point τ).left (closedPoint ℂ),
        (congrArg (fun φ ↦ φ (closedPoint ℂ)) (hpt_amb τ)).symm⟩)
  obtain ⟨toGlobC0, htoGlobC0_proj⟩ :=
    exists_lift_of_dense_preimage (G.C0_aug.proj ()).left ((C0_r.proj ()).left ≫ f_amb) hdense
  have htoGlobC0_hom : toGlobC0 ≫ G.C0_aug.scheme.hom =
      C0_r.scheme.hom ≫ Spec.map (CommRingCat.ofHom B.i_O) := by
    have h1 := congrArg (· ≫ prod.snd) htoGlobC0_proj
    dsimp only [f_amb] at h1
    have hw_g : (G.C0_aug.proj ()).left ≫ prod.snd = G.C0_aug.scheme.hom := Over.w (G.C0_aug.proj ())
    have hw_r : (C0_r.proj ()).left ≫ prod.snd = C0_r.scheme.hom := Over.w (C0_r.proj ())
    rw [Category.assoc, hw_g, Category.assoc, prod.map_snd, ← Category.assoc, hw_r] at h1
    exact h1
  have hfst_eq : toGlobC0 ≫ (G.C0_aug.proj ()).left ≫ prod.fst = (C0_r.proj ()).left ≫ prod.fst := by
    rw [← Category.assoc, htoGlobC0_proj, Category.assoc]; dsimp only [f_amb]; rw [prod.map_fst, Category.comp_id]
  have hpre_V0 : toGlobC0 ⁻¹ᵁ (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0) =
      (rmAugC0Bundle C0_r).opens (Sum.inl 0) := by
    refine TopologicalSpace.Opens.ext (Set.ext fun x ↦ ?_)
    change (toGlobC0 ≫ (G.C0_aug.proj ()).left ≫ prod.fst) x ∈
        ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n) ⊕ Unit)).opens (Sum.inl 0) : Set _) ↔
      ((C0_r.proj ()).left ≫ prod.fst) x ∈
        ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n) ⊕ Unit)).opens (Sum.inl 0) : Set _)
    rw [hfst_eq]
  -- Intertwining on `V₀`: `toGlobC0.appLE` pulls back `π₀_glob Q` to `π₀_r (MvPolynomial.map B.i_O Q)`.
  let V₀_glob := (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)
  let V₀_r := (rmAugC0Bundle C0_r).opens (Sum.inl 0)
  have hV₀_r_aff : IsAffineOpen V₀_r :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle C0_r).exists_affine_chart (Sum.inl 0))
  let hch_g := Classical.choose_spec ((isProjEmbedding_rmAugC0Bundle G.C0_aug).exists_affine_chart (Sum.inl 0))
  let π₀_g := Classical.choose hch_g; let hπ₀_g := Classical.choose_spec hch_g
  let hch_r := Classical.choose_spec ((isProjEmbedding_rmAugC0Bundle C0_r).exists_affine_chart (Sum.inl 0))
  let π₀_r := Classical.choose hch_r; let hπ₀_r := Classical.choose_spec hch_r
  have h_app_π (Q : MvPolynomial (RMLevelIndex P e (r * r * n) ⊕ Unit) (CommRingCat.of (OGlob M_T M m))) :
      toGlobC0.appLE V₀_glob V₀_r (le_of_eq hpre_V0.symm) (π₀_g Q) =
        π₀_r (MvPolynomial.map B.i_O Q) := by
    refine section_eq_of_pointFn_eq C0_r.isSeparatingFamily hV₀_r_aff fun τ hτ ↦ ?_
    have hpt_toGlob : (C0_r.point τ).left ≫ toGlobC0 = (G.C0_aug.point τ).left :=
      (cancel_mono (G.C0_aug.proj ()).left).mp (by rw [Category.assoc, htoGlobC0_proj]; exact hpt_amb τ)
    have hτ_g : LandsIn (G.C0_aug.point τ).left V₀_glob := by
      rw [← hpt_toGlob]; exact landsIn_preimage.mp (hpre_V0.symm ▸ hτ)
    rw [PointFn.ofSection_appLE toGlobC0 (le_of_eq hpre_V0.symm) (π₀_g Q) hτ, hpt_toGlob,
      hπ₀_g.2.2 hτ_g Q, hπ₀_r.2.2 hτ (MvPolynomial.map B.i_O Q)]
    have htr (j) : (rmAugC0Bundle G.C0_aug).transition (Sum.inl 0) j (.of ℂ) (G.C0_aug.point τ).left =
        (rmAugC0Bundle C0_r).transition (Sum.inl 0) j (.of ℂ) (C0_r.point τ).left := by
      rw [← hpt_toGlob]
      change (ProjSpace.hyperplaneBundle _).transition (Sum.inl 0) j (.of ℂ)
        (((C0_r.point τ).left ≫ toGlobC0) ≫ (G.C0_aug.proj ()).left ≫ prod.fst) = _
      rw [Category.assoc, hfst_eq]; rfl
    have hb_g : (Spec.preimage ((G.C0_aug.point τ).left ≫ G.C0_aug.scheme.hom)).hom = G.ιO := by
      have hw : (G.C0_aug.point τ).left ≫ G.C0_aug.scheme.hom = Spec.map (CommRingCat.ofHom G.ιO) :=
        Over.w (G.C0_aug.point τ)
      rw [hw]; exact congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom G.ιO))
    have hb_r : (Spec.preimage ((C0_r.point τ).left ≫ C0_r.scheme.hom)).hom = B.ιO_big := by
      have hw : (C0_r.point τ).left ≫ C0_r.scheme.hom = Spec.map (CommRingCat.ofHom B.ιO_big) :=
        Over.w (C0_r.point τ)
      rw [hw]; exact congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom B.ιO_big))
    simp only [MvPolynomial.coe_eval₂Hom, hb_g, hb_r, htr, MvPolynomial.eval₂_map, B.hιO_comp]
  have htoGlobC0_q0 : ∀ b : Γ(G.C0_aug.scheme.left, V₀_glob),
      rmAugNullChartToFormalRingQ0 B.hιO_big_inj ζ_T_big hζ_T_big C0_r
          (toGlobC0.appLE V₀_glob V₀_r (le_of_eq hpre_V0.symm) b) =
        formalRingQ0Map (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
          (rmAugCuspUnitSubgroup_le_totPos P e n r) B.i_O
          (rmAugNullChartToFormalRingQ0 G.hιO ζ_T hζ_T G.C0_aug b) := by
    intro b; obtain ⟨Q, rfl⟩ := hπ₀_g.1 b; rw [h_app_π Q]
    apply Subtype.ext; dsimp only [rmAugNullChartToFormalRingQ0, formalRingQ0Map]
    change affineChartQSeriesHom π₀_r hπ₀_r.1 _ _ (π₀_r (MvPolynomial.map B.i_O Q)) =
      TateCuspData.mapFormalQSeries B.i_O (affineChartQSeriesHom π₀_g hπ₀_g.1 _ _ (π₀_g Q))
    rw [affineChartQSeriesHom_apply, affineChartQSeriesHom_apply, MvPolynomial.eval₂_map]
    induction Q using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
      classical ext ν; change (if ν = PosSupport.zero _ then B.i_O a else 0) = B.i_O (if ν = PosSupport.zero _ then a else 0)
      split_ifs <;> simp
    | add p q hp hq =>
      rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, map_add (TateCuspData.mapFormalQSeries B.i_O), hp, hq]
    | mul_X p j hp =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X,
        map_mul (TateCuspData.mapFormalQSeries B.i_O), hp]
      congr 1; exact (rmAugNullRatioQSeries_map P he hn hr j B.i_O ζ_T).symm
  have htoGlobC0_span :
      let _ : Algebra O_big Γ(C0_r.scheme.left, V₀_r) := (openBaseRingHom C0_r.scheme.hom V₀_r).toAlgebra
      ∀ x : Γ(C0_r.scheme.left, V₀_r),
        x ∈ Submodule.span O_big (Set.range (toGlobC0.appLE V₀_glob V₀_r (le_of_eq hpre_V0.symm)).hom) := by
    intro _ x; obtain ⟨Q, rfl⟩ := hπ₀_r.1 x
    have hπC (o : O_big) : π₀_r (MvPolynomial.C o) = openBaseRingHom C0_r.scheme.hom V₀_r o := by
      refine section_eq_of_pointFn_eq C0_r.isSeparatingFamily hV₀_r_aff fun τ hτ ↦ ?_
      rw [hπ₀_r.2.2 hτ (MvPolynomial.C o), MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      have hw : (C0_r.point τ).left ≫ C0_r.scheme.hom = Spec.map (CommRingCat.ofHom B.ιO_big) := Over.w _
      have hb : (Spec.preimage ((C0_r.point τ).left ≫ C0_r.scheme.hom)).hom = B.ιO_big := by
        rw [hw]; exact congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom B.ιO_big))
      rw [hb]
      have hsec : PointFn.ofSection (openBaseRingHom C0_r.scheme.hom V₀_r o) (.of ℂ) (C0_r.point τ).left =
          B.ιO_big o := by
        change PointFn.ofSection (C0_r.scheme.hom.appLE ⊤ V₀_r le_top ((Scheme.ΓSpecIso (.of O_big)).inv o))
          (.of ℂ) (C0_r.point τ).left = B.ιO_big o
        rw [PointFn.ofSection_appLE C0_r.scheme.hom le_top _ hτ, hw, PointFn.ofSection_ΓSpecIso_inv]; rfl
      exact hsec.symm
    induction Q using MvPolynomial.induction_on with
    | C o =>
      rw [hπC o, show openBaseRingHom C0_r.scheme.hom V₀_r o = o • (1 : Γ(C0_r.scheme.left, V₀_r)) from
        by rw [Algebra.smul_def, mul_one]; rfl]
      exact Submodule.smul_mem _ o (Submodule.subset_span ⟨1, map_one _⟩)
    | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
    | mul_X p j hp =>
      rw [map_mul]
      have hXj : π₀_r (MvPolynomial.X j) ∈ Set.range (toGlobC0.appLE V₀_glob V₀_r (le_of_eq hpre_V0.symm)).hom :=
        ⟨π₀_g (MvPolynomial.X j), by rw [h_app_π, MvPolynomial.map_X]⟩
      refine Submodule.span_induction (fun y hy ↦ ?_) (by rw [zero_mul]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
        (fun a _ _ hy ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hy) hp
      obtain ⟨b₁, rfl⟩ := hy; obtain ⟨b₂, hb₂⟩ := hXj
      exact Submodule.subset_span ⟨b₁ * b₂, by rw [map_mul, hb₂]⟩
  exact ⟨{
    B := B, ζ_big := ζ_big, hζ_big := hζ_big, ζ_T_big := ζ_T_big, hζ_T_big := hζ_T_big,
    i_big := i_big, h_deg_big := h_deg_big, C_big := C_big, C0_big := C0_big,
    C_aug_big := C_aug_big, X_big := X_big, hX_big := hX_big, hA3_big := hA3_big,
    C_r := C_r, C0_r := C0_r, C_aug_r := C_aug_r, X_r := X_r, hX_r := hX_r, hA3_r := hA3_r,
    toGlobC0 := toGlobC0, toGlobC0_proj := htoGlobC0_proj, toGlobC0_hom := htoGlobC0_hom,
    toGlobC0_pre_V0 := hpre_V0, toGlobC0_q0 := htoGlobC0_q0, toGlobC0_span := htoGlobC0_span }⟩

end HigherLevelModels

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
