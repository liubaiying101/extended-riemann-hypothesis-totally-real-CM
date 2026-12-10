module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.BaseChangeCuspPoint
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelArrowC
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.AdicCompletionUnique
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelFiniteFiber
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelJoinProps
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

/-!
# Integrality of `formalRingQ0LatAdicLiftHom d.ψ` (`M2b` Assembly)

Chains Arrows A (`HigherLevelArrowA`), B (`HigherLevelFiniteFiber`), and C (`HigherLevelArrowC`),
identifies `joinTargetHom ∘ (formalRingQ0LatAdicLiftHom d.ψ) ∘ ĝ_glob = F_chain` via
`adicCompletion_hom_eq_of_of_eq`, and deduces `(formalRingQ0LatAdicLiftHom d.ψ).IsIntegral`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over Scheme
open New.Variety.ThetaNull
open TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section HintAssembly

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

private def joinTargetHom {par : ThetaHigherLevelParams P he hn hr hr3 i p}
    {ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ}
    {hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r}
    (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) :
    RMLevelTorsionQ0LatRing P he hn hr i S.OUnr →+* JoinQ0LatRing MD :=
  let _ := MD.instNeZero_Mbig
  let M₁ := rmLevelTorsionQLattice P he hn hr i
  let hle : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ par.M_hi_big := le_sup_right
  { toFun := fun f ↦
      ⟨⟨formalQSeriesOfLe hle (JoinOUnrBig MD) (formalRingQ0LatMap MD.B.i_unr f).1.1,
        fun ⟨u, hu⟩ ↦ by
          change FormalQSeries.smulUnit u (joinUnitSubgroup_le_totPos par hu)
            (formalQSeriesOfLe hle (JoinOUnrBig MD) _) = _
          rw [formalQSeriesOfLe_smulUnit]
          exact congrArg (formalQSeriesOfLe hle _) ((formalRingQ0LatMap MD.B.i_unr f).1.2 ⟨u, hu.1⟩)⟩,
        fun ν hν ↦ by
          change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then
            MD.B.i_unr (f.1.1.coeff ⟨ν.1, h, ν.2.2⟩) else 0) = 0
          split_ifs with hM₁
          · rw [f.2 ⟨ν.1, hM₁, ν.2.2⟩ fun hL₁ ↦ hν ((le_sup_right :
                (rmLevelTorsionQLattice P he hn hr i : FractionalIdeal (𝓞 F)⁰ F) ≤ par.M_hi_big) hL₁), map_zero]
          · rfl⟩
    map_one' := by apply Subtype.ext; apply Subtype.ext; change (formalQSeriesOfLe hle (JoinOUnrBig MD)) (formalRingQ0LatMap MD.B.i_unr 1).1.1 = 1; rw [map_one (formalRingQ0LatMap MD.B.i_unr)]; exact (formalQSeriesOfLe hle (JoinOUnrBig MD)).map_one
    map_zero' := by apply Subtype.ext; apply Subtype.ext; change (formalQSeriesOfLe hle (JoinOUnrBig MD)) (formalRingQ0LatMap MD.B.i_unr 0).1.1 = 0; rw [map_zero (formalRingQ0LatMap MD.B.i_unr)]; exact (formalQSeriesOfLe hle (JoinOUnrBig MD)).map_zero
    map_add' := fun x y ↦ by apply Subtype.ext; apply Subtype.ext; change (formalQSeriesOfLe hle (JoinOUnrBig MD)) (formalRingQ0LatMap MD.B.i_unr (x + y)).1.1 = (formalQSeriesOfLe hle (JoinOUnrBig MD)) (formalRingQ0LatMap MD.B.i_unr x).1.1 + (formalQSeriesOfLe hle (JoinOUnrBig MD)) (formalRingQ0LatMap MD.B.i_unr y).1.1; rw [(formalRingQ0LatMap MD.B.i_unr).map_add]; exact (formalQSeriesOfLe hle (JoinOUnrBig MD)).map_add _ _
    map_mul' := fun x y ↦ by apply Subtype.ext; apply Subtype.ext; change (formalQSeriesOfLe hle (JoinOUnrBig MD)) (formalRingQ0LatMap MD.B.i_unr (x * y)).1.1 = (formalQSeriesOfLe hle (JoinOUnrBig MD)) (formalRingQ0LatMap MD.B.i_unr x).1.1 * (formalQSeriesOfLe hle (JoinOUnrBig MD)) (formalRingQ0LatMap MD.B.i_unr y).1.1; rw [(formalRingQ0LatMap MD.B.i_unr).map_mul]; exact (formalQSeriesOfLe hle (JoinOUnrBig MD)).map_mul _ _ }

private lemma joinTargetHom_injective {par : ThetaHigherLevelParams P he hn hr hr3 i p}
    {ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ}
    {hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r}
    (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) :
    Function.Injective (joinTargetHom MD) := by
  intro f g hfg
  let _ := MD.instNeZero_Mbig
  apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
  have hc := congrArg (fun x : JoinQ0LatRing MD ↦
    x.1.1.coeff ⟨ν.1, (le_sup_right :
      (rmLevelTorsionQLattice P he hn hr i : FractionalIdeal (𝓞 F)⁰ F) ≤ par.M_hi_big) ν.2.1, ν.2.2⟩) hfg
  change (if h : ν.1 ∈ (rmLevelTorsionQLattice P he hn hr i : FractionalIdeal (𝓞 F)⁰ F) then
    MD.B.i_unr (f.1.1.coeff ⟨ν.1, h, ν.2.2⟩) else 0) =
    (if h : ν.1 ∈ (rmLevelTorsionQLattice P he hn hr i : FractionalIdeal (𝓞 F)⁰ F) then
    MD.B.i_unr (g.1.1.coeff ⟨ν.1, h, ν.2.2⟩) else 0) at hc
  rw [dite_eq_left ν.2.1, dite_eq_left ν.2.1] at hc
  exact MD.B.hi_unr_inj hc

omit [NumberField.IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))] [NeZero M] [NeZero m] in
private lemma toUnr_mem_maximalIdeal_iff (a : OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) :
    S.toUnr a ∈ maximalIdeal S.OUnr ↔ a ∈ S.𝔭 := by
  have hloc : IsLocalHom (algebraMap S.RLoc S.OUnr) :=
    AdicCompletion.algebraMap_isLocalHom_of_fg (IsNoetherian.noetherian (maximalIdeal S.RLoc))
  change algebraMap S.RLoc S.OUnr (algebraMap _ S.RLoc a) ∈ maximalIdeal S.OUnr ↔ _
  rw [mem_maximalIdeal, mem_nonunits_iff]
  refine ⟨fun hnot ↦ ?_, fun ha ⟨u, hu⟩ ↦ ?_⟩
  · by_contra ha
    exact hnot ((IsLocalization.map_units S.RLoc (⟨a, ha⟩ : S.𝔭.primeCompl)).map (algebraMap S.RLoc S.OUnr))
  · obtain ⟨v, hv⟩ := (isUnit_of_map_unit (algebraMap S.RLoc S.OUnr) _ ⟨u, hu⟩).exists_right_inv
    obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.mk'_surjective S.𝔭.primeCompl v
    have hmul : algebraMap (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) S.RLoc (a * b) =
        algebraMap (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) S.RLoc s.1 := by
      have hsp := IsLocalization.mk'_spec (S := S.RLoc) b s
      dsimp only at hbs; rw [hbs] at hsp; rw [map_mul, ← hsp, ← mul_assoc, hv, one_mul]
    have _ : IsDomain (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isDomain_cycAway _ _
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists S.𝔭.primeCompl S.RLoc).mp hmul
    have hmem : c.1 * s.1 ∈ S.𝔭 := hc ▸ (by rw [← mul_assoc]; exact S.𝔭.mul_mem_right b (S.𝔭.mul_mem_left c.1 ha))
    exact (S.h𝔭_prime.mem_or_mem hmem).elim c.2 s.2

/-- **Main M2b integrality theorem:** `formalRingQ0LatAdicLiftHom d.ψ` is integral for every
`d : PkgStandardCuspData pkg`. -/
theorem isIntegral_pkgStandardCuspAdicLift
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (d : PkgStandardCuspData pkg)
    (ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r) :
    (formalRingQ0LatAdicLiftHom d.ψ).IsIntegral := by
  have _ : IsProper pkg.toBase_unr := pkg.h_proper
  let _ : IsLocallyNoetherian pkg.Y_unr := LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
  let _ : IsNoetherianRing (pkg.Y_unr.presheaf.stalk d.c) := inferInstance
  have hp_MT : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) :=
    fun h ↦ hpD (dvd_trans h (dvd_trans (dvd_mul_right _ M) (dvd_mul_right _ m)))
  let par := mkThetaHigherLevelParams P he hn hr hr3 i p hp_MT
  let MD := (exists_higherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T).some
  let _ := MD.instNeZero_Mbig; let _ := MD.instFin_big
  let C0_j : RMJoinNullClosure MD := Classical.arbitrary _
  let c_glob := globC0CuspIdeal G S ζ_T hζ_T; have _ : c_glob.IsMaximal := isMaximal_globC0CuspIdeal
  let p_r := rC0CuspIdeal MD; have _ : p_r.IsMaximal := isMaximal_rC0CuspIdeal MD
  let p_j := joinC0CuspIdeal C0_j; have _ : p_j.IsPrime := isPrime_joinC0CuspIdeal C0_j
  let R_glob := Localization.AtPrime c_glob; let R_r := Localization.AtPrime p_r; let R_j := Localization.AtPrime p_j
  let R_cusp : Type _ := pkg.Y_unr.presheaf.stalk d.c
  let V₀_glob := (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0); let V₀_r := (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)
  have hnoeth_glob : IsNoetherianRing Γ(G.C0_aug.scheme.left, V₀_glob) := isNoetherianRing_rmAugC0 G.C0_aug
  have hnoeth_r : IsNoetherianRing Γ(MD.C0_r.scheme.left, V₀_r) := isNoetherianRing_rmAugC0 MD.C0_r
  have hnoeth_j : IsNoetherianRing Γ(C0_j.scheme.left, joinNullV0 C0_j) := isNoetherianRing_joinNull C0_j
  let g_glob0 : Γ(G.C0_aug.scheme.left, V₀_glob) →+* R_cusp :=
    (pkg.Y_unr.presheaf.germ _ d.c d.hc_mem).hom.comp
      ((pkg.p_unr.app ((rmMinCompactAugToNull G.X G.C_aug) ⁻¹ᵁ V₀_glob)).hom.comp
        ((rmMinCompactAugToNull G.X G.C_aug).app V₀_glob).hom)
  have hg_glob0_apply (b : Γ(G.C0_aug.scheme.left, V₀_glob)) :
      d.ψ (g_glob0 b) = rmAugToTorsionQ0Lat P he hn hr i S.OUnr
        (formalRingQ0Map (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
          (rmAugCuspUnitSubgroup_le_totPos P e n r) S.toUnr (rmAugNullChartToFormalRingQ0 G.hιO ζ_T hζ_T G.C0_aug b)) := by
    change d.ψ (pkg.Y_unr.presheaf.germ _ d.c d.hc_mem _) = _; rw [d.hψ_germ]; exact d.hφ_C0 ζ_T hζ_T b
  have hcomap_glob : (maximalIdeal R_cusp).comap g_glob0 = c_glob := by
    ext b
    have hiff : ¬ IsUnit (g_glob0 b) ↔ ¬ IsUnit (d.ψ (g_glob0 b)) :=
      ⟨fun h hu ↦ h (isUnit_of_map_unit d.ψ _ hu), fun h hu ↦ h (hu.map d.ψ)⟩
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, hiff]
    have _ := isLocalRing_formalRingQ0Lat (L := rmLevelTorsionQSubmodule P he hn hr i)
      (M_hi := rmLevelTorsionQLattice P he hn hr i) (hL_hi := le_rfl)
      (U := rmLevelTorsionUnitSubgroup P e n r i) (hU := rmLevelTorsionUnitSubgroup_le_totPos P e n r i)
      (hUL := rmLevelTorsionQSubmodule_smul P he hn hr i) (R := S.OUnr)
    change ¬ IsUnit (d.ψ (g_glob0 b)) ↔ _
    rw [isUnit_iff_constCoeff_formalRingQ0Lat (d.ψ (g_glob0 b)), hg_glob0_apply]
    have hcoeff_eq :
        ((rmAugToTorsionQ0Lat P he hn hr i S.OUnr (formalRingQ0Map (rmAugQLattice P he hn hr)
          (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) S.toUnr
          (rmAugNullChartToFormalRingQ0 G.hιO ζ_T hζ_T G.C0_aug b))).1.1.coeff
          (PosSupport.zero (rmLevelTorsionQLattice P he hn hr i))) =
          S.toUnr (FormalQSeries.constCoeffHom (rmAugNullChartToFormalRingQ0 G.hιO ζ_T hζ_T G.C0_aug b).1) := by
      change (formalQSeriesOfLe (rmAugQLattice_le_rmLevelTorsionQLattice P he hn hr i) S.OUnr _).coeff
        (PosSupport.zero _) = _
      dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      have h0 : (PosSupport.zero (rmLevelTorsionQLattice P he hn hr i) : F) ∈
          (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.zero_mem _
      rw [dite_eq_left h0]; rfl
    rw [hcoeff_eq, ← mem_nonunits_iff, ← mem_maximalIdeal, toUnr_mem_maximalIdeal_iff]; rfl
  let g_glob : R_glob →+* R_cusp := IsLocalization.lift fun y : c_glob.primeCompl ↦ by
    by_contra hnot
    exact y.2 (Eq.mp (congrArg (fun I : Ideal _ ↦ y.1 ∈ I) hcomap_glob)
      (Ideal.mem_comap.mpr ((mem_maximalIdeal _).mpr hnot)))
  have _ : IsLocalHom g_glob := ⟨fun r hr ↦ by
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective c_glob.primeCompl r
    have hsp := IsLocalization.mk'_spec (S := R_glob) a s
    have hga : IsUnit (g_glob0 a) := by
      have hmul : g_glob (IsLocalization.mk' R_glob a s) * g_glob0 s.1 = g_glob0 a := by
        have hs_eq : g_glob (algebraMap _ R_glob s.1) = g_glob0 s.1 := IsLocalization.lift_eq _ s.1
        have ha_eq : g_glob (algebraMap _ R_glob a) = g_glob0 a := IsLocalization.lift_eq _ a
        rw [← hs_eq, ← ha_eq, ← map_mul g_glob, hsp]
      exact hmul ▸ hr.mul (by
        by_contra hnot
        exact s.2 (Eq.mp (congrArg (fun I : Ideal _ ↦ s.1 ∈ I) hcomap_glob)
          (Ideal.mem_comap.mpr ((mem_maximalIdeal _).mpr hnot))))
    have ha : a ∉ c_glob := fun hm ↦
      (mem_maximalIdeal _).mp (Ideal.mem_comap.mp
        (Eq.mp (congrArg (fun I : Ideal _ ↦ a ∈ I) hcomap_glob.symm) hm)) hga
    have hu : IsUnit (IsLocalization.mk' R_glob a s * algebraMap _ R_glob s.1) := by
      rw [hsp]; exact IsLocalization.map_units R_glob (⟨a, ha⟩ : c_glob.primeCompl)
    exact isUnit_of_mul_isUnit_left hu⟩
  have hle_glob : (maximalIdeal R_glob).map g_glob ≤ maximalIdeal R_cusp :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (isUnit_of_map_unit g_glob x hu)
  let g_hat := adicCompletionLiftQuotHom (maximalIdeal R_glob) (maximalIdeal R_cusp) g_glob hle_glob
  let φ_A := (MD.toGlobC0.appLE V₀_glob V₀_r (le_of_eq MD.toGlobC0_pre_V0.symm)).hom
  let f_A := Localization.localRingHom c_glob p_r φ_A (rC0CuspIdeal_comap_toGlob MD).symm
  have hle_A : (maximalIdeal R_glob).map f_A ≤ maximalIdeal R_r :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (isUnit_of_map_unit f_A x hu)
  let F_A := adicCompletionLiftQuotHom (maximalIdeal R_glob) (maximalIdeal R_r) f_A hle_A
  let φ_B := ((joinNullProjR C0_j).left.appLE V₀_r (joinNullV0 C0_j) (joinNullV0_le_r C0_j)).hom
  let f_B := Localization.localRingHom p_r p_j φ_B (joinC0CuspIdeal_comap_r C0_j).symm
  have hle_B : (maximalIdeal R_r).map f_B ≤ maximalIdeal R_j :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (isUnit_of_map_unit f_B x hu)
  let F_B := adicCompletionLiftQuotHom (maximalIdeal R_r) (maximalIdeal R_j) f_B hle_B
  let _ := isLocalHom_joinC0StalkToQ0Lat C0_j
  let F_C := formalRingQ0LatAdicLiftHom (joinC0StalkToQ0Lat C0_j)
  let F_chain : AdicCompletion (maximalIdeal R_glob) R_glob →+* JoinQ0LatRing MD := F_C.comp (F_B.comp F_A)
  have hF_int : F_chain.IsIntegral := RingHom.IsIntegral.trans _ _
    (RingHom.IsIntegral.trans _ _ (isIntegral_adicCompletion_glob_to_r MD) (isIntegral_adicCompletion_r_to_join C0_j))
    (isIntegral_adicCompletion_join_to_q0 C0_j)
  let LHS : AdicCompletion (maximalIdeal R_glob) R_glob →+* JoinQ0LatRing MD :=
    (joinTargetHom MD).comp ((formalRingQ0LatAdicLiftHom d.ψ).comp g_hat)
  have _ := isLocalRing_formalRingQ0Lat (L := par.L_big) (M_hi := par.M_hi_big)
    (hL_hi := L_big_le_M_hi_big par) (U := joinUnitSubgroup par)
    (hU := joinUnitSubgroup_le_totPos par) (hUL := joinUnitSubgroup_stab par) (R := JoinOUnrBig MD)
  have hι_loc : IsLocalHom (joinTargetHom MD) := ⟨fun f hf ↦ by
    have _ := isLocalRing_formalRingQ0Lat (L := rmLevelTorsionQSubmodule P he hn hr i)
      (M_hi := rmLevelTorsionQLattice P he hn hr i) (hL_hi := le_rfl)
      (U := rmLevelTorsionUnitSubgroup P e n r i) (hU := rmLevelTorsionUnitSubgroup_le_totPos P e n r i)
      (hUL := rmLevelTorsionQSubmodule_smul P he hn hr i) (R := S.OUnr)
    rw [isUnit_iff_constCoeff_formalRingQ0Lat] at hf ⊢
    change IsUnit ((formalQSeriesOfLe _ (JoinOUnrBig MD) (formalRingQ0LatMap MD.B.i_unr f).1.1).coeff
      (PosSupport.zero par.M_hi_big)) at hf
    dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hf
    have h0 : (PosSupport.zero par.M_hi_big : F) ∈ (rmLevelTorsionQLattice P he hn hr i : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.zero_mem _
    rw [dite_eq_left h0] at hf; exact (MD.B.hi_unr_int.isLocalHom MD.B.hi_unr_inj).map_nonunit _ hf⟩
  have hEq : LHS = F_chain := by
    have hg_val (r : R_glob) : g_hat (AdicCompletion.of _ _ r) = AdicCompletion.of _ R_cusp (g_glob r) := AdicCompletion.ext fun k ↦ adicCompletionLiftQuotHom_val _ _ g_glob hle_glob _ k r rfl
    have hA_val (r : R_glob) : F_A (AdicCompletion.of _ _ r) = AdicCompletion.of _ R_r (f_A r) := AdicCompletion.ext fun k ↦ adicCompletionLiftQuotHom_val _ _ f_A hle_A _ k r rfl
    have hB_val (r : R_r) : F_B (AdicCompletion.of _ _ r) = AdicCompletion.of _ R_j (f_B r) := AdicCompletion.ext fun k ↦ adicCompletionLiftQuotHom_val _ _ f_B hle_B _ k r rfl
    refine adicCompletion_hom_eq_of_of_eq LHS F_chain (fun m hm ↦ ?_) (fun m hm ↦ ?_) fun r₀ ↦ ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, hg_val, formalRingQ0LatAdicLiftHom_of]
      exact (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp (hle_glob (Ideal.mem_map_of_mem _ hm))
        (isUnit_of_map_unit ((joinTargetHom MD).comp d.ψ) _ hu)
    · rw [RingHom.comp_apply, RingHom.comp_apply, hA_val, hB_val, formalRingQ0LatAdicLiftHom_of]
      exact (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp
        (hle_B (Ideal.mem_map_of_mem _ (hle_A (Ideal.mem_map_of_mem _ hm))))
        (isUnit_of_map_unit (joinC0StalkToQ0Lat C0_j) _ hu)
    · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        hg_val, hA_val, hB_val, formalRingQ0LatAdicLiftHom_of, formalRingQ0LatAdicLiftHom_of]
      obtain ⟨⟨a, s⟩, hmk⟩ := IsLocalization.mk'_surjective c_glob.primeCompl r₀
      dsimp only at hmk; have hsp := IsLocalization.mk'_spec (S := R_glob) a s; rw [hmk] at hsp
      have hs_r : φ_A s.1 ∉ p_r := fun h ↦ s.2 (by change φ_A s.1 ∈ rC0CuspIdeal MD at h; change s.1 ∈ globC0CuspIdeal G S ζ_T hζ_T; rw [← rC0CuspIdeal_comap_toGlob MD]; exact Ideal.mem_comap.mpr h)
      have hs_j : φ_B (φ_A s.1) ∉ p_j := fun h ↦ hs_r (by change φ_B (φ_A s.1) ∈ joinC0CuspIdeal C0_j at h; change φ_A s.1 ∈ rC0CuspIdeal MD; rw [← joinC0CuspIdeal_comap_r C0_j]; exact Ideal.mem_comap.mpr h)
      have hu_s := isUnit_joinNullChartToQ0Lat_of_notMem C0_j (φ_B (φ_A s.1)) hs_j
      have hbase (b : Γ(G.C0_aug.scheme.left, V₀_glob)) :
          joinTargetHom MD (d.ψ (g_glob (algebraMap _ R_glob b))) =
            joinC0StalkToQ0Lat C0_j (f_B (f_A (algebraMap _ R_glob b))) := by
        rw [IsLocalization.lift_eq, Localization.localRingHom_to_map, Localization.localRingHom_to_map,
          joinC0StalkToQ0Lat_algebraMap, hg_glob0_apply]
        apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
        have hq := joinNullChartToFormalQSeries_comp_r C0_j (φ_A b)
        change (formalQSeriesOfLe _ (JoinOUnrBig MD) (TateCuspData.mapFormalQSeries MD.B.i_unr _)).coeff ν =
          (TateCuspData.mapFormalQSeries MD.B.S_big.toUnr (joinNullChartToFormalQSeries C0_j (φ_B (φ_A b)))).coeff ν
        rw [show φ_B (φ_A b) = (joinNullProjR C0_j).left.appLE _ _ (joinNullV0_le_r C0_j) (φ_A b) from rfl, hq]
        change (formalQSeriesOfLe _ _ _).coeff ν = MD.B.S_big.toUnr ((formalQSeriesOfLe _ _
          (rmAugNullChartToFormalRingQ0 MD.B.hιO_big_inj MD.ζ_T_big MD.hζ_T_big MD.C0_r (φ_A b)).1).coeff ν)
        rw [show φ_A b = MD.toGlobC0.appLE V₀_glob V₀_r (le_of_eq MD.toGlobC0_pre_V0.symm) b from rfl, MD.toGlobC0_q0 b]
        dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        by_cases hA : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F)
        · rw [dite_eq_left (rmAugQLattice_le_rmLevelTorsionQLattice P he hn hr i hA), dite_eq_left hA]
          change MD.B.i_unr (if h : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F) then
            S.toUnr ((rmAugNullChartToFormalRingQ0 G.hιO ζ_T hζ_T G.C0_aug b).1.coeff ⟨ν.1, h, ν.2.2⟩) else 0) =
            MD.B.S_big.toUnr (MD.B.i_O ((rmAugNullChartToFormalRingQ0 G.hιO ζ_T hζ_T G.C0_aug b).1.coeff ⟨ν.1, hA, ν.2.2⟩))
          rw [dite_eq_left hA]; exact RingHom.congr_fun MD.B.hi_unr_comp _
        · by_cases hT : ν.1 ∈ (rmLevelTorsionQLattice P he hn hr i : FractionalIdeal (𝓞 F)⁰ F)
          · rw [dite_eq_left hT, dite_eq_right hA]
            change MD.B.i_unr (if h : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F) then
              S.toUnr ((rmAugNullChartToFormalRingQ0 G.hιO ζ_T hζ_T G.C0_aug b).1.coeff ⟨ν.1, h, ν.2.2⟩) else 0) = MD.B.S_big.toUnr 0
            rw [dite_eq_right hA, map_zero, map_zero]
          · rw [dite_eq_right hT, dite_eq_right hA, map_zero]
      have hmul_s := hbase s.1
      rw [IsLocalization.lift_eq, Localization.localRingHom_to_map, Localization.localRingHom_to_map,
        joinC0StalkToQ0Lat_algebraMap] at hmul_s
      refine hu_s.mul_right_cancel ?_
      have h1 : joinTargetHom MD (d.ψ (g_glob r₀)) * joinNullChartToQ0Lat C0_j (φ_B (φ_A s.1)) =
          joinC0StalkToQ0Lat C0_j (f_B (f_A (algebraMap _ R_glob a))) := by
        have hg_s : g_glob (algebraMap _ R_glob s.1) = g_glob0 s.1 := IsLocalization.lift_eq _ s.1
        rw [← hmul_s, ← hg_s, ← (joinTargetHom MD).map_mul, ← d.ψ.map_mul, ← g_glob.map_mul, hsp, hbase a]
      have h2 : joinC0StalkToQ0Lat C0_j (f_B (f_A r₀)) * joinNullChartToQ0Lat C0_j (φ_B (φ_A s.1)) =
          joinC0StalkToQ0Lat C0_j (f_B (f_A (algebraMap _ R_glob a))) := by
        have h_alg_s : joinC0StalkToQ0Lat C0_j (algebraMap _ R_j (φ_B (φ_A s.1))) =
            joinNullChartToQ0Lat C0_j (φ_B (φ_A s.1)) := joinC0StalkToQ0Lat_algebraMap C0_j (φ_B (φ_A s.1))
        have hfB_s : f_B (algebraMap _ R_r (φ_A s.1)) = algebraMap _ R_j (φ_B (φ_A s.1)) := Localization.localRingHom_to_map _ _ _ _ _
        have hfA_s : f_A (algebraMap _ R_glob s.1) = algebraMap _ R_r (φ_A s.1) := Localization.localRingHom_to_map _ _ _ _ _
        rw [← h_alg_s, ← hfB_s, ← hfA_s, ← (joinC0StalkToQ0Lat C0_j).map_mul, ← f_B.map_mul, ← f_A.map_mul, hsp]
      exact h1.trans h2.symm
  have hcomp_int : ((formalRingQ0LatAdicLiftHom d.ψ).comp g_hat).IsIntegral := fun y ↦ by
    obtain ⟨q, hq_mon, hq_eval⟩ := hF_int (joinTargetHom MD y)
    refine ⟨q, hq_mon, joinTargetHom_injective MD ?_⟩
    rw [map_zero, ← hq_eval, Polynomial.hom_eval₂]; exact congrArg (fun φ ↦ Polynomial.eval₂ φ _ q) hEq
  intro y
  obtain ⟨q, hq_mon, hq_eval⟩ := hcomp_int y
  refine ⟨q.map g_hat, hq_mon.map g_hat, ?_⟩
  rw [Polynomial.eval₂_map]; exact hq_eval

end HintAssembly
end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
