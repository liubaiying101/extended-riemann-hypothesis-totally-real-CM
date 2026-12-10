module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.JoinTargetLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.UnramCuspTate
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelJoinProps
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaUnitInvar
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaNullRatioMinNorm
import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.AugIdealPrime
import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.NormDivRadical
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Augmentation Ideal Prime Containment on `PkgStandardCuspData`

* `augIdeal_le_prime_of_pkgStandardCusp`: for `D₀ := FormalCuspChartData.ofPkgStandardCuspData`,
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

private lemma formalRingQ0_coe_sum {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ}
    {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)} {R : Type} [CommRing R]
    {ι : Type*} [Fintype ι] (f : ι → FormalRingQ0 M_hi U hU R) :
    (∑ q : ι, f q).1 = ∑ q : ι, (f q).1 := by
  let U_fin : Finset ι := Finset.univ
  change (∑ q ∈ U_fin, f q).1 = ∑ q ∈ U_fin, (f q).1
  induction U_fin using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact congrArg ((f a).1 + ·) ih

section PkgAugIdeal

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {hpad : RMHasPadding F r 1} {i : ℕ}
  {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
  [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
  {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
  {hpD : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) * M * m}
  [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
  {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}

private lemma rmAugC0_chart_notMem_inl_iff
    {r' : ℕ} {hr' : Odd r'} {hr1' : 1 < r'} {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C0 : RMAugNullClosure P he hn hr' hr1' ιO)
    (P_w : PrimeSpectrum Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)))
    (s : RMLevelIndex P e (r' * r' * n)) :
    let _ : Finite (RMLevelIndex P e (r' * r' * n)) :=
      finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr'.pos.ne' hr'.pos.ne') hn.pos.ne')
    let hU := Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
    rmAugC0ChartPres C0 (MvPolynomial.X (Sum.inl s)) ∈ P_w.asIdeal ↔
      (Limits.prod.fst : ProjSpace (RMLevelIndex P e (r' * r' * n) ⊕ Unit) ⨯ Spec (.of O) ⟶
        ProjSpace (RMLevelIndex P e (r' * r' * n) ⊕ Unit)) ((C0.proj ()).left (hU.fromSpec P_w)) ∉
          (ProjSpace.hyperplaneBundle (RMLevelIndex P e (r' * r' * n) ⊕ Unit)).opens (Sum.inl s) := by
  intro _ hU
  let A_ring := Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) ⧸ P_w.asIdeal
  let _ : IsDomain A_ring := Ideal.Quotient.isDomain P_w.asIdeal
  let K := FractionRing A_ring
  let _ : Field K := FractionRing.field A_ring
  let _ : IsLocalRing K :=
    { isUnit_or_isUnit_of_add_one := fun {a b} hab ↦ by
        by_cases ha : a = 0
        · right; subst ha; rw [zero_add] at hab; exact hab ▸ isUnit_one
        · left; exact IsUnit.mk0 a ha }
  let qK : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) →+* K :=
    (algebraMap A_ring K).comp (Ideal.Quotient.mk P_w.asIdeal)
  let t : Spec (.of K) ⟶ C0.scheme.left := Spec.map (CommRingCat.ofHom qK) ≫ hU.fromSpec
  have ht_pt : t (IsLocalRing.closedPoint K) = hU.fromSpec P_w := by
    change hU.fromSpec (Spec.map (CommRingCat.ofHom qK) (IsLocalRing.closedPoint K)) = hU.fromSpec P_w
    congr 1; apply PrimeSpectrum.ext; ext x
    change qK x ∈ maximalIdeal K ↔ x ∈ P_w.asIdeal
    rw [maximalIdeal_eq_bot, Ideal.mem_bot]
    exact ⟨fun h ↦ by
        have hq := IsFractionRing.injective A_ring K (h.trans (map_zero _).symm)
        change Ideal.Quotient.mk P_w.asIdeal x = 0 at hq
        exact Ideal.Quotient.eq_zero_iff_mem.mp hq,
      fun h ↦ by
        have hq : Ideal.Quotient.mk P_w.asIdeal x = 0 := by
          rw [← map_zero (Ideal.Quotient.mk P_w.asIdeal), Ideal.Quotient.eq, sub_zero]; exact h
        simp [qK, hq]⟩
  have hlands : LandsIn t ((rmAugC0Bundle C0).opens (Sum.inl 0)) := landsIn_fromSpec hU _
  have h_eval := rmAugC0ChartPres_eval C0 hlands (MvPolynomial.X (Sum.inl s))
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X] at h_eval
  have h_pt : PointFn.ofSection (rmAugC0ChartPres C0 (MvPolynomial.X (Sum.inl s))) (.of K) t =
      qK (rmAugC0ChartPres C0 (MvPolynomial.X (Sum.inl s))) := by
    dsimp only [t]; rw [PointFn.ofSection_map_fromSpec]; rfl
  rw [h_pt] at h_eval
  have hmem_iff : rmAugC0ChartPres C0 (MvPolynomial.X (Sum.inl s)) ∈ P_w.asIdeal ↔
      (rmAugC0Bundle C0).transition (Sum.inl 0) (Sum.inl s) (.of K) t = 0 := by
    rw [← h_eval]
    constructor
    · intro hx
      have hq : Ideal.Quotient.mk P_w.asIdeal (rmAugC0ChartPres C0 (MvPolynomial.X (Sum.inl s))) = 0 := by
        rw [← map_zero (Ideal.Quotient.mk P_w.asIdeal), Ideal.Quotient.eq, sub_zero]; exact hx
      simp [qK, hq]
    · intro hx
      have hq := IsFractionRing.injective A_ring K (hx.trans (map_zero _).symm)
      change Ideal.Quotient.mk P_w.asIdeal (rmAugC0ChartPres C0 (MvPolynomial.X (Sum.inl s))) = 0 at hq
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  rw [hmem_iff]
  have h_tr_eq : (rmAugC0Bundle C0).transition (Sum.inl 0) (Sum.inl s) (.of K) t =
      (ProjSpace.hyperplaneBundle _).transition (Sum.inl 0) (Sum.inl s) (.of K)
        ((t ≫ (C0.proj ()).left) ≫ Limits.prod.fst) := rfl
  rw [h_tr_eq]
  have hmemP : hU.fromSpec P_w ∈ (rmAugC0Bundle C0).opens (Sum.inl 0) :=
    hU.range_fromSpec.le ⟨P_w, rfl⟩
  have h_lands_fst : LandsIn ((t ≫ (C0.proj ()).left) ≫ Limits.prod.fst)
      ((ProjSpace.hyperplaneBundle _).opens (Sum.inl 0)) := by
    rw [landsIn_iff_mem]
    change ((C0.proj ()).left ≫ Limits.prod.fst) (t (IsLocalRing.closedPoint K)) ∈
      (ProjSpace.hyperplaneBundle _).opens (Sum.inl 0)
    rw [ht_pt]
    exact hmemP
  have hX : (ProjSpace.hyperplaneBundle (RMLevelIndex P e (r' * r' * n) ⊕ Unit)).transition (Sum.inl 0) (Sum.inl s) (.of K)
      ((t ≫ (C0.proj ()).left) ≫ Limits.prod.fst) = 0 ↔
      MvPolynomial.X (Sum.inl s) ∈ (((t ≫ (C0.proj ()).left) ≫ Limits.prod.fst) (IsLocalRing.closedPoint K)).asHomogeneousIdeal :=
    (X_mem_asHomogeneousIdeal_iff h_lands_fst (Sum.inl s)).symm
  rw [hX]
  change MvPolynomial.X (Sum.inl s) ∈
    (((C0.proj ()).left ≫ Limits.prod.fst) (t (IsLocalRing.closedPoint K))).asHomogeneousIdeal ↔ _
  rw [ht_pt]
  have hmem_s := ((not_congr (ProjectiveSpectrum.mem_basicOpen
    (MvPolynomial.homogeneousSubmodule (RMLevelIndex P e (r' * r' * n) ⊕ Unit) ℤ)
    (MvPolynomial.X (Sum.inl s))
    ((Limits.prod.fst : ProjSpace (RMLevelIndex P e (r' * r' * n) ⊕ Unit) ⨯ Spec (.of O) ⟶
      ProjSpace (RMLevelIndex P e (r' * r' * n) ⊕ Unit)) ((C0.proj ()).left (hU.fromSpec P_w))))).trans
    not_not).symm
  exact hmem_s

/-- **Main `PkgStandardCuspData` Prime Containment Theorem:**
Let `D₀ := FormalCuspChartData.ofPkgStandardCuspData pkg hpb d ζ_T hζ_T` and
`Φ₀ := formalRingQ0LatAdicLiftHom D₀.ψ`. For any prime `Q` of `D₀.T` whose pullback to
`Γ(G.C0_aug.scheme.left, V₀_glob)` gives a point in `rmAugCuspLocus G.C0_aug`, we have
`FormalRingQ0Lat.augIdeal S.OUnr ≤ Q`. -/
theorem augIdeal_le_prime_of_pkgStandardCusp
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (hpb :
      letI : IsDomain (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) :=
        isDomain_cycAway (M * m) _
      letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) :=
        isNoetherianRing_cycAway (M * m) _
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase G.X G.C_aug)
        (Spec.map (CommRingCat.ofHom S.toUnr)))
    (d : PkgStandardCuspData pkg)
    (ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r)
    {Q : Ideal (FormalCuspChartData.ofPkgStandardCuspData pkg hpb d ζ_T hζ_T).T} [Q.IsPrime]
    (hz_cusp :
      let V₀_glob := (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)
      let hU_glob := Classical.choose ((isProjEmbedding_rmAugC0Bundle G.C0_aug).exists_affine_chart (Sum.inl 0))
      let g_glob0 : Γ(G.C0_aug.scheme.left, V₀_glob) →+* pkg.Y_unr.presheaf.stalk d.c :=
        (pkg.Y_unr.presheaf.germ _ d.c d.hc_mem).hom.comp
          ((pkg.p_unr.app ((rmMinCompactAugToNull G.X G.C_aug) ⁻¹ᵁ V₀_glob)).hom.comp
            ((rmMinCompactAugToNull G.X G.C_aug).app V₀_glob).hom)
      let Φ₀ := formalRingQ0LatAdicLiftHom (FormalCuspChartData.ofPkgStandardCuspData pkg hpb d ζ_T hζ_T).ψ
      let R_cusp := pkg.Y_unr.presheaf.stalk d.c
      let P_glob := Q.comap (Φ₀.comp
        ((algebraMap R_cusp (AdicCompletion (maximalIdeal R_cusp) R_cusp)).comp g_glob0))
      hU_glob.fromSpec ⟨P_glob, Ideal.comap_isPrime _ Q⟩ ∈ rmAugCuspLocus G.C0_aug) :
    FormalRingQ0Lat.augIdeal (L := rmLevelTorsionQSubmodule P he hn hr i)
      (M_hi := rmLevelTorsionQLattice P he hn hr i) (hL_hi := le_rfl)
      (U := rmLevelTorsionUnitSubgroup P e n r i)
      (hU := rmLevelTorsionUnitSubgroup_le_totPos P e n r i)
      (hUL := rmLevelTorsionQSubmodule_smul P he hn hr i) S.OUnr ≤ Q := by
  have _ : IsProper pkg.toBase_unr := pkg.h_proper
  let _ : IsLocallyNoetherian pkg.Y_unr := LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
  let _ : IsNoetherianRing (pkg.Y_unr.presheaf.stalk d.c) := inferInstance
  have hp_MT : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) :=
    fun h ↦ hpD (dvd_trans h (dvd_trans (dvd_mul_right _ M) (dvd_mul_right _ m)))
  let par := mkThetaHigherLevelParams P he hn hr hr3 i p hp_MT
  let MD := (exists_higherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T).some
  let _ := MD.instNeZero_Mbig; let _ := MD.instFin_big
  let C0_j : RMJoinNullClosure MD := Classical.arbitrary _
  let p_j := joinC0CuspIdeal C0_j; have _ : p_j.IsPrime := isPrime_joinC0CuspIdeal C0_j
  let R_j := Localization.AtPrime p_j
  let R_cusp : Type _ := pkg.Y_unr.presheaf.stalk d.c
  let V₀_glob := (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)
  let V₀_r := (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)
  let V₀_big := (rmAugC0Bundle MD.C0_big).opens (Sum.inl 0)
  let hU_glob := Classical.choose ((isProjEmbedding_rmAugC0Bundle G.C0_aug).exists_affine_chart (Sum.inl 0))
  let hU_r := Classical.choose ((isProjEmbedding_rmAugC0Bundle MD.C0_r).exists_affine_chart (Sum.inl 0))
  let hU_big := Classical.choose ((isProjEmbedding_rmAugC0Bundle MD.C0_big).exists_affine_chart (Sum.inl 0))
  let hU_j := isAffineOpen_joinNullV0 C0_j
  let g_glob0 : Γ(G.C0_aug.scheme.left, V₀_glob) →+* R_cusp :=
    (pkg.Y_unr.presheaf.germ _ d.c d.hc_mem).hom.comp
      ((pkg.p_unr.app ((rmMinCompactAugToNull G.X G.C_aug) ⁻¹ᵁ V₀_glob)).hom.comp
        ((rmMinCompactAugToNull G.X G.C_aug).app V₀_glob).hom)
  let φ_A := (MD.toGlobC0.appLE V₀_glob V₀_r (le_of_eq MD.toGlobC0_pre_V0.symm)).hom
  let φ_B := ((joinNullProjR C0_j).left.appLE V₀_r (joinNullV0 C0_j) (joinNullV0_le_r C0_j)).hom
  let φ_big := ((joinNullProjBig C0_j).left.appLE V₀_big (joinNullV0 C0_j) (joinNullV0_le_big C0_j)).hom
  let Φ₀ := formalRingQ0LatAdicLiftHom (FormalCuspChartData.ofPkgStandardCuspData pkg hpb d ζ_T hζ_T).ψ
  let _ := isLocalHom_joinC0StalkToQ0Lat C0_j
  let F_C := formalRingQ0LatAdicLiftHom (joinC0StalkToQ0Lat C0_j)
  obtain ⟨hι_int, hcompat⟩ := joinTarget_isIntegral_and_compat pkg d MD C0_j
  let _ : Algebra (FormalCuspChartData.ofPkgStandardCuspData pkg hpb d ζ_T hζ_T).T (JoinQ0LatRing MD) :=
    (joinTargetHom' MD).toAlgebra
  have _ : Algebra.IsIntegral (FormalCuspChartData.ofPkgStandardCuspData pkg hpb d ζ_T hζ_T).T
      (JoinQ0LatRing MD) := ⟨hι_int⟩
  obtain ⟨Q_j, _, hQ_j_prime, hQ_j_comap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q (⊥ : Ideal (JoinQ0LatRing MD)) (by
    change Ideal.comap (joinTargetHom' MD) ⊥ ≤ Q
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot (joinTargetHom' MD)).mp (joinTargetHom'_injective MD)]
    exact bot_le)
  let lift_j : Γ(C0_j.scheme.left, joinNullV0 C0_j) →+* JoinQ0LatRing MD :=
    F_C.comp ((algebraMap R_j (AdicCompletion (maximalIdeal R_j) R_j)).comp (algebraMap _ R_j))
  let P_j : Ideal Γ(C0_j.scheme.left, joinNullV0 C0_j) := Q_j.comap lift_j
  have hP_j_prime : P_j.IsPrime := Ideal.comap_isPrime lift_j Q_j
  let z_j : C0_j.scheme.left := hU_j.fromSpec ⟨P_j, hP_j_prime⟩
  let c_j : C0_j.scheme.left := hU_j.fromSpec ⟨p_j, ‹p_j.IsPrime›⟩
  have hP_j_le : P_j ≤ p_j := fun x hx ↦ by
    by_contra hnot
    have hunit : IsUnit (lift_j x) := by
      change IsUnit (F_C (AdicCompletion.of (maximalIdeal R_j) R_j (algebraMap _ R_j x)))
      rw [formalRingQ0LatAdicLiftHom_of, joinC0StalkToQ0Lat_algebraMap]
      exact isUnit_joinNullChartToQ0Lat_of_notMem C0_j x hnot
    exact hQ_j_prime.ne_top ((Ideal.eq_top_iff_one _).mpr (by
      simpa using Q_j.mul_mem_right ↑hunit.unit⁻¹ hx))
  have hzj_spec : z_j ⤳ c_j := by
    let px : PrimeSpectrum Γ(C0_j.scheme.left, joinNullV0 C0_j) := ⟨P_j, hP_j_prime⟩
    let py : PrimeSpectrum Γ(C0_j.scheme.left, joinNullV0 C0_j) := ⟨p_j, ‹p_j.IsPrime›⟩
    refine Specializes.map (f := hU_j.fromSpec.base) ?_ hU_j.fromSpec.continuous
    change px ⤳ py
    rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus]
    exact hP_j_le
  have hzr_cusp : (joinNullProjR C0_j).left z_j ∈ rmAugCuspLocus MD.C0_r := by
    rw [← toGlobC0_mem_rmAugCuspLocus_iff MD]
    have h1 : Spec.map (CommRingCat.ofHom φ_B) ≫ hU_r.fromSpec = hU_j.fromSpec ≫ (joinNullProjR C0_j).left :=
      hU_r.SpecMap_appLE_fromSpec (joinNullProjR C0_j).left hU_j (joinNullV0_le_r C0_j)
    have h2 : Spec.map (CommRingCat.ofHom φ_A) ≫ hU_glob.fromSpec = hU_r.fromSpec ≫ MD.toGlobC0 :=
      hU_glob.SpecMap_appLE_fromSpec MD.toGlobC0 hU_r (le_of_eq MD.toGlobC0_pre_V0.symm)
    have hpt : MD.toGlobC0 ((joinNullProjR C0_j).left z_j) =
        hU_glob.fromSpec ⟨Q.comap (Φ₀.comp
            ((algebraMap R_cusp (AdicCompletion (maximalIdeal R_cusp) R_cusp)).comp g_glob0)),
          Ideal.comap_isPrime _ Q⟩ := by
      change (hU_j.fromSpec ≫ (joinNullProjR C0_j).left ≫ MD.toGlobC0) ⟨P_j, hP_j_prime⟩ = _
      rw [← Category.assoc, ← h1, Category.assoc, ← h2, ← Category.assoc, ← Spec.map_comp]
      change hU_glob.fromSpec (Spec.map (CommRingCat.ofHom (φ_B.comp φ_A)) ⟨P_j, hP_j_prime⟩) = _
      congr 1; apply PrimeSpectrum.ext; ext b
      change lift_j (φ_B (φ_A b)) ∈ Q_j ↔ _
      have hcb : lift_j (φ_B (φ_A b)) = (joinTargetHom' MD) (Φ₀ (AdicCompletion.of (maximalIdeal R_cusp) R_cusp (g_glob0 b))) :=
        (hcompat b).symm
      rw [hcb]
      exact (congrArg (fun I : Ideal _ ↦
        Φ₀ (AdicCompletion.of (maximalIdeal R_cusp) R_cusp (g_glob0 b)) ∈ I) hQ_j_comap).to_iff
    rw [hpt]; exact hz_cusp
  have hzbig_cusp : (joinNullProjBig C0_j).left z_j ∈ rmAugCuspLocus MD.C0_big :=
    mem_rmAugCuspLocus_of_join C0_j hzr_cusp
  let P_big : Ideal Γ(MD.C0_big.scheme.left, V₀_big) := P_j.comap φ_big
  let P_cbig : Ideal Γ(MD.C0_big.scheme.left, V₀_big) := p_j.comap φ_big
  have hP_big_prime : P_big.IsPrime := Ideal.comap_isPrime φ_big P_j
  have hP_cbig_prime : P_cbig.IsPrime := Ideal.comap_isPrime φ_big p_j
  have hbig_eq : (joinNullProjBig C0_j).left z_j = hU_big.fromSpec ⟨P_big, hP_big_prime⟩ := by
    have h1 := hU_big.SpecMap_appLE_fromSpec (joinNullProjBig C0_j).left hU_j (joinNullV0_le_big C0_j)
    exact (congrArg (fun f : Spec (.of Γ(C0_j.scheme.left, joinNullV0 C0_j)) ⟶ MD.C0_big.scheme.left ↦
      f ⟨P_j, hP_j_prime⟩) h1).symm
  have hcbig_eq : (joinNullProjBig C0_j).left c_j = hU_big.fromSpec ⟨P_cbig, hP_cbig_prime⟩ := by
    have h1 := hU_big.SpecMap_appLE_fromSpec (joinNullProjBig C0_j).left hU_j (joinNullV0_le_big C0_j)
    exact (congrArg (fun f : Spec (.of Γ(C0_j.scheme.left, joinNullV0 C0_j)) ⟶ MD.C0_big.scheme.left ↦
      f ⟨p_j, ‹p_j.IsPrime›⟩) h1).symm
  have hspec_big : hU_big.fromSpec ⟨P_big, hP_big_prime⟩ ⤳ hU_big.fromSpec ⟨P_cbig, hP_cbig_prime⟩ := by
    rw [← hbig_eq, ← hcbig_eq]; exact hzj_spec.map (joinNullProjBig C0_j).left.continuous
  let ζ_unr : (JoinOUnrBig MD)ˣ := Units.map MD.B.S_big.toUnr.toMonoidHom MD.ζ_big
  let S_nd := thetaNormDivisionSystem par (JoinOUnrBig MD) ζ_unr
  have hQ_j_S : formalRingQ0LatOfUnitLe (joinUnitSubgroup_le_sqCong par) (JoinOUnrBig MD) '' Set.range S_nd.y ⊆
      Q_j := by
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    let _ : Fintype (congUnitSubgroup (F := F) par.C_odd ⧸ shiftUnitStab par.C_odd par.M₁ (par.a j)) :=
      shiftQuotFintype par j
    let y_sum : Γ(MD.C0_big.scheme.left, V₀_big) :=
      ∑ q : congUnitSubgroup (F := F) par.C_odd ⧸ shiftUnitStab par.C_odd par.M₁ (par.a j),
        rmAugC0ChartPres MD.C0_big (MvPolynomial.X (Sum.inl (shiftLevelIndex P he hn par.hr_big_odd (par.a j)
          (par.ha_tot j) (par.hdiv j) (Quotient.out q).1)))
    have hy_sum_mem : y_sum ∈ P_big := by
      refine P_big.sum_mem fun q _ ↦ ?_
      let s := shiftLevelIndex P he hn par.hr_big_odd (par.a j) (par.ha_tot j) (par.hdiv j) (Quotient.out q).1
      let x_s := rmAugC0ChartPres MD.C0_big (MvPolynomial.X (Sum.inl s))
      have hxs_cbig : x_s ∈ P_cbig := by
        change FormalQSeries.constCoeffHom (joinNullChartToFormalQSeries C0_j (φ_big x_s)) ∈ MD.B.S_big.𝔭
        have hcomp := joinNullChartToFormalQSeries_comp_big C0_j x_s
        dsimp only [φ_big] at hcomp; rw [hcomp]
        have hX := rmAugNullChartToFormalRingQ0_apply_X MD.B.hιO_big_inj MD.ζ_big MD.hζ_big MD.C0_big (Sum.inl s)
        have hcoeff0 : (rmAugNullRatioQSeries P he hn par.hr_big_odd (Sum.inl s) MD.ζ_big).coeff (PosSupport.zero _) = 0 := by
          let hm := rmAugNullRatioQSeries_shiftLevelIndex_minNorm P he hn par.hr_big_odd par.hC_odd
            par.hC3 par.hM₁_odd par.hCM par.hM₁_big par.hcU_pos par.hcU (par.a j) (par.ha_tot j)
            (par.hdiv j) (Quotient.out q) MD.ζ_big
          by_contra hnz
          rcases hm.choose_spec.2.2.2 (PosSupport.zero _) hnz with ⟨u, -, hu_eq⟩ | hgap
          · exact hm.choose_spec.2.1 (Subtype.ext (by
              have := congrArg Subtype.val hu_eq
              simpa [PosSupport.smulUnit, PosSupport.zero] using this))
          · have hpos := posNormReal_pos hm.choose_spec.2.1
            have hgt1 := one_lt_thetaPowerGap (F := F) par.hcU_pos
            have h0 : posNormReal (PosSupport.zero (rmAugQLattice P he hn par.hr_big_odd)) = 0 := by
              simp [posNormReal, PosSupport.zero]
            nlinarith only [hpos, hgt1, h0, hgap]
        dsimp only [FormalQSeries.constCoeffHom, formalQSeriesOfLe,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        have h0_aug : (PosSupport.zero par.M_hi_big : F) ∈
            (rmAugQLattice P he hn par.hr_big_odd : FractionalIdeal (𝓞 F)⁰ F) :=
          FractionalIdeal.zero_mem _
        rw [dite_eq_left h0_aug, show (rmAugNullChartToFormalRingQ0
            MD.B.hιO_big_inj MD.ζ_big MD.hζ_big MD.C0_big x_s).1 =
          rmAugNullRatioQSeries P he hn par.hr_big_odd (Sum.inl s) MD.ζ_big from hX,
          show (⟨(PosSupport.zero par.M_hi_big : F), h0_aug, (PosSupport.zero par.M_hi_big).2.2⟩ :
              PosSupport (rmAugQLattice P he hn par.hr_big_odd)) =
            PosSupport.zero (rmAugQLattice P he hn par.hr_big_odd) from Subtype.ext rfl,
          hcoeff0]
        exact Ideal.zero_mem _
      have hcs : (Limits.prod.fst : ProjSpace _ ⨯ Spec (.of (JoinOBig MD)) ⟶ ProjSpace _)
          ((MD.C0_big.proj ()).left (hU_big.fromSpec ⟨P_cbig, hP_cbig_prime⟩)) ∉
          (ProjSpace.hyperplaneBundle _).opens (Sum.inl s) :=
        (rmAugC0_chart_notMem_inl_iff MD.C0_big ⟨P_cbig, hP_cbig_prime⟩ s).mp hxs_cbig
      have hz0 : (Limits.prod.fst : ProjSpace _ ⨯ Spec (.of (JoinOBig MD)) ⟶ ProjSpace _)
          ((MD.C0_big.proj ()).left (hU_big.fromSpec ⟨P_big, hP_big_prime⟩)) ∈
          (ProjSpace.hyperplaneBundle _).opens (Sum.inl 0) :=
        hU_big.range_fromSpec.le ⟨⟨P_big, hP_big_prime⟩, rfl⟩
      have hzs := augCuspCharClosed_vanish_of_specializes
        (hbig_eq ▸ hzbig_cusp) hz0 (hspec_big.map (MD.C0_big.proj ()).left.continuous) hcs
      exact (rmAugC0_chart_notMem_inl_iff MD.C0_big ⟨P_big, hP_big_prime⟩ s).mpr hzs
    have hlift_eq : lift_j (φ_big y_sum) =
        formalRingQ0LatOfUnitLe (joinUnitSubgroup_le_sqCong par) (JoinOUnrBig MD) (S_nd.y j) := by
      change F_C (AdicCompletion.of (maximalIdeal R_j) R_j (algebraMap _ R_j (φ_big y_sum))) = _
      rw [formalRingQ0LatAdicLiftHom_of, joinC0StalkToQ0Lat_algebraMap]
      apply Subtype.ext; apply Subtype.ext
      change TateCuspData.mapFormalQSeries MD.B.S_big.toUnr (joinNullChartToFormalQSeries C0_j (φ_big y_sum)) =
        (thetaHigherLevelSum par (JoinOUnrBig MD) ζ_unr j).1.1
      have hcomp := joinNullChartToFormalQSeries_comp_big C0_j y_sum
      dsimp only [φ_big] at hcomp; rw [hcomp]
      dsimp only [y_sum, thetaHigherLevelSum, TateCuspData.mapFormalQSeries, formalQSeriesOfLe,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [map_sum]
      apply FormalQSeries.ext; funext ν; dsimp only
      split_ifs with hν
      · rw [formalRingQ0_coe_sum, coeff_finset_sum_qseries, coeff_finset_sum_qseries, map_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        change (TateCuspData.mapFormalQSeries MD.B.S_big.toUnr _).coeff ⟨ν.1, hν, ν.2.2⟩ = _
        have hX := rmAugNullChartToFormalRingQ0_apply_X MD.B.hιO_big_inj MD.ζ_big MD.hζ_big MD.C0_big
          (Sum.inl (shiftLevelIndex P he hn par.hr_big_odd (par.a j) (par.ha_tot j) (par.hdiv j) (Quotient.out q).1))
        rw [show (rmAugNullChartToFormalRingQ0 MD.B.hιO_big_inj MD.ζ_big MD.hζ_big MD.C0_big
            (rmAugC0ChartPres MD.C0_big (MvPolynomial.X (Sum.inl (shiftLevelIndex P he hn par.hr_big_odd
              (par.a j) (par.ha_tot j) (par.hdiv j) (Quotient.out q).1))))).1 =
          rmAugNullRatioQSeries P he hn par.hr_big_odd (Sum.inl (shiftLevelIndex P he hn par.hr_big_odd
            (par.a j) (par.ha_tot j) (par.hdiv j) (Quotient.out q).1)) MD.ζ_big from hX,
          rmAugNullRatioQSeries_map]
      · exact map_zero _
    rw [← hlift_eq]; exact hy_sum_mem
  have _ : (sqCongUnitSubgroup (F := F) par.C_odd).FiniteIndex :=
    CuspCharts.sqCongUnitSubgroup_finiteIndex (F := F) (C := par.C_odd) par.hC_odd.pos.ne'
  have _ : ((joinUnitSubgroup par).subgroupOf (sqCongUnitSubgroup (F := F) par.C_odd)).FiniteIndex :=
    joinUnitSubgroup_finiteIndex_in_sqCong par
  have haug_j := augIdeal_le_prime_of_unitLe_normDivisionSystem (joinUnitSubgroup_le_sqCong par) S_nd hQ_j_S
  intro f hf
  rw [← hQ_j_comap]
  refine haug_j ?_
  change ((joinTargetHom' MD f).1.1).coeff (PosSupport.zero par.M_hi_big) = 0
  change (formalQSeriesOfLe _ (JoinOUnrBig MD) (CuspCharts.formalRingQ0LatMap MD.B.i_unr f).1.1).coeff
    (PosSupport.zero par.M_hi_big) = 0
  dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have h0 : (PosSupport.zero par.M_hi_big : F) ∈
      (rmLevelTorsionQLattice P he hn hr i : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.zero_mem _
  rw [dite_eq_left h0]
  change MD.B.i_unr (f.1.1.coeff (PosSupport.zero _)) = 0
  rw [show f.1.1.coeff (PosSupport.zero _) = 0 from hf, map_zero]

end PkgAugIdeal

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
