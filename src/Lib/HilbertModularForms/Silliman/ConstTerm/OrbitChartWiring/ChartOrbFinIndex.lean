module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartOrb
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.AuxSetup
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.CongUnitBasics
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaUnitInvar
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp

/-!
# Lattice Nondegeneracy and Unit-Subgroup Finite Index for `chartOrbOfChoice` (`ChartOrbFinIndex`)

Proves:
1. `primeToPNorm_dvd_orbitDGlob_trueSetup`: `primeToPNorm p 𝔫 ∣ orbitDGlob (mkTrueSetup P p 𝔫).G`;
2. `chartOrbOfChoice_hL_ne`: `(chartOrbOfChoice U hg 𝔫 ch).L ≠ ⊥` from `chartOrbOfChoice_spec.hL`;
3. `chartOrbOfChoice_hU_fin`: `(chartOrbOfChoice U hg 𝔫 ch).U.FiniteIndex` from `D.hint` and
   `sqCongUnitSubgroup ch.normalize.cp_q.C_unit`-invariance of `D.φ`, `D.ψ`, and its adic lift.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartWiring

section Helpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Automatic divisibility `primeToPNorm p 𝔫 ∣ orbitDGlob (mkTrueSetup P p 𝔫).G`. -/
theorem primeToPNorm_dvd_orbitDGlob_trueSetup (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) :
    primeToPNorm p 𝔫 ∣ orbitDGlob (mkTrueSetup P p 𝔫).G :=
  (primeToPNorm_dvd_mAuxTrue p 𝔫).trans (dvd_mul_left _ _)

omit [NumberField F] [NumberField.IsTotallyReal F] in
private theorem fullLat_ne_bot (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : fullLat M ≠ ⊥ := by
  intro hbot
  apply M.ne_zero
  apply FractionalIdeal.ext
  intro x
  have hx : x ∈ (M : FractionalIdeal (𝓞 F)⁰ F) ↔ x = 0 := by
    change x ∈ fullLat M ↔ x = 0
    rw [hbot]
    exact Submodule.mem_bot ℤ
  simpa [FractionalIdeal.mem_zero_iff] using hx

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma coeff_mem_pow_maximalIdeal_mvPowerSeries' {σ O : Type*} [CommRing O] [IsLocalRing O]
    {f : MvPowerSeries σ O} {n : ℕ} (hf : f ∈ maximalIdeal (MvPowerSeries σ O) ^ n) :
    ∀ α : σ →₀ ℕ, α.degree < n → MvPowerSeries.coeff α f ∈ maximalIdeal O ^ (n - α.degree) := by
  induction n generalizing f with
  | zero => intro α hα; exact absurd hα (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb α hα ↦ ?_)
      (fun x y hx hy α hα ↦ by simpa using add_mem (hx α hα) (hy α hα))
    rw [MvPowerSeries.coeff_mul]
    refine Ideal.sum_mem _ fun ⟨p1, p2⟩ hp ↦ ?_
    have hdeg : p1.degree + p2.degree = α.degree := by
      rw [← map_add, (by simpa using hp : p1 + p2 = α)]
    by_cases hp1 : p1 = 0
    · subst hp1; simp only [map_zero, zero_add] at hdeg
      have ha0 : MvPowerSeries.coeff 0 a ∈ maximalIdeal O := by
        simpa [IsLocalRing.mem_maximalIdeal, MvPowerSeries.isUnit_iff_constantCoeff] using ha
      by_cases hαn : α.degree = n
      · rw [show n + 1 - α.degree = 1 by omega, pow_one]; exact Ideal.mul_mem_right _ _ ha0
      · rw [show n + 1 - α.degree = (n - α.degree) + 1 by omega, pow_succ']
        exact Ideal.mul_mem_mul ha0 (hdeg ▸ ih hb p2 (by omega))
    · have : 0 < p1.degree := Nat.pos_of_ne_zero fun h0 ↦ hp1 <| Finsupp.ext fun i ↦
        Nat.eq_zero_of_le_zero <| if hi : i ∈ p1.support then h0 ▸ Finset.single_le_sum
          (fun _ _ ↦ Nat.zero_le _) hi else (Finsupp.notMem_support_iff.mp hi).le
      exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (ih hb p2 (by omega)))

private theorem formalRingQ0LatAdicLiftHom_smulUnit
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {R O : Type*} [CommRing R] [IsLocalRing R] [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O]
    (ψ : R →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O) [IsLocalHom ψ]
    (v : (𝓞 F)ˣ) (hv : v ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (hψ : ∀ r : R, FormalQSeries.smulUnit v hv (ψ r).1.1 = (ψ r).1.1)
    (x : AdicCompletion (maximalIdeal R) R) :
    FormalQSeries.smulUnit v hv (formalRingQ0LatAdicLiftHom ψ x).1.1 =
      (formalRingQ0LatAdicLiftHom ψ x).1.1 := by
  let _ := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
    (U := U) (hU := hU) (hUL := hUL) (R := O)
  let σ := Fin (Fintype.card (InfinitePlace F))
  let _ := isAdicComplete_maximalIdeal_mvPowerSeries (σ := σ) (O := O)
  let B : DualPosBasis M_hi := (exists_dualPosBasis M_hi).some
  let emb : FormalRingQ0Lat L M_hi hL_hi U hU hUL O →+* MvPowerSeries σ O :=
    B.embedSeriesHom.comp ((FormalRingQ0 M_hi U hU O).subtype.comp
      (FormalRingQ0Lat L M_hi hL_hi U hU hUL O).subtype)
  have h0 : B.natCoord (PosSupport.zero M_hi).1 = 0 := by
    ext i; change (B.coord 0 i).num.toNat = 0; simp [DualPosBasis.coord]
  have hmax : (maximalIdeal R).map (emb.comp ψ) ≤ maximalIdeal (MvPowerSeries _ O) :=
    Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by
      have hr' : ¬ IsUnit (ψ r) := fun hu ↦
        (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hr)) (IsLocalHom.map_nonunit r hu)
      change B.embedSeriesHom (ψ r).1.1 ∈ maximalIdeal _
      rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
      change ¬ IsUnit (B.embedSeries (ψ r).1.1 0)
      rw [← h0, B.embedSeries_natCoord]
      exact (isUnit_iff_constCoeff_formalRingQ0Lat (ψ r)).not.mp hr'
  let ΦP := adicCompletionLiftHom (maximalIdeal R) _ (emb.comp ψ) hmax
  have happrox (n : ℕ) : ∃ r : R, ΦP x - emb (ψ r) ∈ maximalIdeal (MvPowerSeries _ O) ^ n := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n x)
    refine ⟨r, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    change Ideal.Quotient.mk _ (ΦP x) = Ideal.Quotient.mk _ ((emb.comp ψ) r)
    rw [← adicCompletionLiftHom_of (maximalIdeal R) (maximalIdeal _) (emb.comp ψ) hmax r]
    simp only [ΦP, adicCompletionLiftHom, IsAdicComplete.mk_liftRingHom, RingHom.comp_apply,
      RingHom.coe_coe, AdicCompletion.evalₐ_of, hr]
  apply FormalQSeries.ext
  ext ν
  refine IsHausdorff.eq_iff_smodEq (I := maximalIdeal O).mpr fun k ↦ SModEq.sub_mem.mpr ?_
  rw [smul_eq_mul, Ideal.mul_top]
  change (formalRingQ0LatAdicLiftHom ψ x).1.1.coeff (PosSupport.smulUnit v⁻¹ (inv_mem hv) ν) -
      (formalRingQ0LatAdicLiftHom ψ x).1.1.coeff ν ∈ maximalIdeal O ^ k
  let α₁ := B.natCoord (PosSupport.smulUnit v⁻¹ (inv_mem hv) ν).1
  let α₂ := B.natCoord ν.1
  obtain ⟨r, hr⟩ := happrox (max α₁.degree α₂.degree + 1 + k)
  have h1 := coeff_mem_pow_maximalIdeal_mvPowerSeries' hr α₁ (by omega)
  have h2 := coeff_mem_pow_maximalIdeal_mvPowerSeries' hr α₂ (by omega)
  have heq : MvPowerSeries.coeff α₁ (emb (ψ r)) = MvPowerSeries.coeff α₂ (emb (ψ r)) := by
    change B.embedSeries (ψ r).1.1 _ = B.embedSeries (ψ r).1.1 _
    rw [B.embedSeries_natCoord, B.embedSeries_natCoord]
    exact congrArg (fun s : FormalQSeries F M_hi O ↦ s.coeff ν) (hψ r)
  simpa [formalRingQ0LatAdicLiftHom, ΦP, heq] using sub_mem
    (Ideal.pow_le_pow_right (by omega : k ≤ max α₁.degree α₂.degree + 1 + k - α₁.degree) h1)
    (Ideal.pow_le_pow_right (by omega : k ≤ max α₁.degree α₂.degree + 1 + k - α₂.degree) h2)

omit [NumberField.IsTotallyReal F] in
private theorem exists_nonzero_posSupport (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ ν₀ : PosSupport M, ν₀.1 ≠ 0 := by
  obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (fullLat_ne_bot M)
  obtain ⟨a, b, hb0, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have ha0 : a ≠ 0 := fun h ↦ hx0 (by rw [← hab, h, map_zero, zero_div])
  let ν_val : F := ((a * b : 𝓞 F) : F) * x
  have hν_mem : ν_val ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [ν_val, Algebra.smul_def] using
      Submodule.smul_mem ((M : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) (a * b : 𝓞 F) hxM
  have hν_sq : ν_val = (a : F) ^ 2 := by
    dsimp only [ν_val]
    have hbF : (algebraMap (𝓞 F) F) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb0
    rw [← hab]
    change (algebraMap (𝓞 F) F (a * b)) * ((algebraMap (𝓞 F) F a) / (algebraMap (𝓞 F) F b)) =
      (algebraMap (𝓞 F) F a) ^ 2
    rw [map_mul]
    field_simp [hbF]
  have hν_pos : NumberField.IsTotallyPositive ν_val :=
    NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
      rw [hν_sq, map_pow]
      refine sq_pos_of_ne_zero fun h0 ↦ ha0 ?_
      have h1 : (a : F) = 0 := (InfinitePlace.embedding_of_isReal hw).injective (by simpa using h0)
      exact Subtype.ext h1
  refine ⟨⟨ν_val, hν_mem, Or.inr hν_pos⟩, ?_⟩
  change ν_val ≠ 0
  rw [hν_sq]
  exact pow_ne_zero 2 (by exact_mod_cast ha0)

end Helpers

section ChartOrbBounds

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `L ≠ ⊥` for any `chartOrbOfChoice U hg 𝔫 ch`. -/
theorem chartOrbOfChoice_hL_ne (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    (chartOrbOfChoice U hg 𝔫 ch).L ≠ ⊥ := by
  rw [(chartOrbOfChoice_spec U hg 𝔫 ch).hL]
  exact fullLat_ne_bot _

/-- Finite index of `D.U` for any `D = chartOrbOfChoice U hg 𝔫 ch`, proved from `D.hint` and
`U₀ := sqCongUnitSubgroup ch.normalize.cp_q.C_unit`-invariance of `D.φ`, `D.ψ`, and its adic lift. -/
theorem chartOrbOfChoice_hU_fin (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    (chartOrbOfChoice U hg 𝔫 ch).U.FiniteIndex := by
  let ch' := ch.normalize
  let D := chartOrbOfChoice U hg 𝔫 ch
  let Y := yOrbUnr U 𝔫 (orbIdx ch.pkg q)
  let U₀ := sqCongUnitSubgroup (F := F) ch'.cp_q.C_unit
  have hU₀_fi : U₀.FiniteIndex :=
    sqCongUnitSubgroup_finiteIndex (F := F) (C := ch'.cp_q.C_unit) ch'.cp_q.hC_unit.ne'
  have hspec := chartOrbOfChoice_spec U hg 𝔫 ch
  have hφ_inv : ∀ (v : (𝓞 F)ˣ) (hv : v ∈ U₀) (a : Γ(Y, D.W)),
      FormalQSeries.smulUnit v (sqCongUnitSubgroup_le_totPos _ hv) (D.φ a).1.1 = (D.φ a).1.1 := by
    intro v hv a
    have hv' : v ∈ sqCongUnitSubgroup (F := F) ch'.cp_q.C_unit := hv
    rw [sqCongUnitSubgroup_eq_map] at hv'
    obtain ⟨u, hu, hu_eq⟩ := Subgroup.mem_map.mp hv'
    have hu' : (u : 𝓞 F) - 1 ∈ Ideal.span {(ch'.cp_q.C_unit : 𝓞 F)} := hu
    have hu2 : u ^ 2 = v := hu_eq
    subst hu2
    have : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
    apply IsFractionRing.injective (FormalQSeries F D.M_hi U.S.OUnr)
      (FractionRing (FormalQSeries F D.M_hi U.S.OUnr))
    rw [← smulUnitFrac_algebraMap D.M_hi (u ^ 2) (unitSq_mem_totallyPositive u) (D.φ a).1.1,
      hspec.hφ a, formalQSeriesFracOfLe_comm_smulUnitFrac,
      show smulUnitFrac ch'.cp_q.M_big (u ^ 2) (unitSq_mem_totallyPositive u)
          (yOrbUnrQExpO U 𝔫 (orbIdx ch.pkg q) ch'.td_q ((Y.germToFunctionField D.W).hom a)) =
        yOrbUnrQExpO U 𝔫 (orbIdx ch.pkg q) ch'.td_q ((Y.germToFunctionField D.W).hom a) from
        yOrbUnrQExpO_unit U 𝔫 (orbIdx ch.pkg q) ch'.td_q u hu' _]
  have hψ_inv : ∀ (v : (𝓞 F)ˣ) (hv : v ∈ U₀) (r : Y.presheaf.stalk D.c),
      FormalQSeries.smulUnit v (sqCongUnitSubgroup_le_totPos _ hv) (D.ψ r).1.1 = (D.ψ r).1.1 := by
    intro v hv r
    let _ := Y.presheaf.algebra_section_stalk ⟨D.c, D.hc_mem⟩
    have _ := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
    let P_c := (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal
    obtain ⟨⟨a, s⟩, hrs⟩ := IsLocalization.surj P_c.primeCompl r
    have hmul : D.ψ r * D.φ s.1 = D.φ a := by
      have h1 := congrArg D.ψ hrs
      have h2 : D.ψ r * D.ψ (Y.presheaf.germ D.W D.c D.hc_mem s.1) =
          D.ψ (Y.presheaf.germ D.W D.c D.hc_mem a) := by
        simpa only [map_mul, Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h1
      rwa [D.hψ_germ s.1, D.hψ_germ a] at h2
    have hmul' : (D.ψ r).1.1 * (D.φ s.1).1.1 = (D.φ a).1.1 :=
      congrArg (fun z : D.T ↦ z.1.1) hmul
    have hs0 : (D.φ s.1).1.1 ≠ 0 := fun h0 ↦
      s.2 (by
        have : s.1 = 0 := D.hφ_inj (Subtype.ext (Subtype.ext (by simpa using h0)))
        rw [this]
        exact P_c.zero_mem)
    apply mul_right_cancel₀ hs0
    calc FormalQSeries.smulUnit v (sqCongUnitSubgroup_le_totPos _ hv) (D.ψ r).1.1 * (D.φ s.1).1.1
        = FormalQSeries.smulUnit v (sqCongUnitSubgroup_le_totPos _ hv)
            ((D.ψ r).1.1 * (D.φ s.1).1.1) := by rw [map_mul, hφ_inv v hv s.1]
      _ = (D.φ a).1.1 := by rw [hmul', hφ_inv v hv a]
      _ = (D.ψ r).1.1 * (D.φ s.1).1.1 := hmul'.symm
  have hlift_inv : ∀ (v : (𝓞 F)ˣ) (hv : v ∈ U₀) (x : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c))
      (Y.presheaf.stalk D.c)),
      FormalQSeries.smulUnit v (sqCongUnitSubgroup_le_totPos _ hv)
        (formalRingQ0LatAdicLiftHom D.ψ x).1.1 = (formalRingQ0LatAdicLiftHom D.ψ x).1.1 :=
    fun v hv x ↦ formalRingQ0LatAdicLiftHom_smulUnit D.ψ v _ (hψ_inv v hv) x
  obtain ⟨ν₀, hν₀⟩ := exists_nonzero_posSupport D.M_hi
  let s_fq : FormalQSeries F D.M_hi U.S.OUnr :=
    ⟨fun ν ↦ if ∃ u ∈ D.U, ((u : (𝓞 F)ˣ) : F) * ν₀.1 = ν.1 then 1 else 0⟩
  have hs_inv : s_fq ∈ FormalRingQ0 D.M_hi D.U D.hU U.S.OUnr := fun u ↦ by
    refine FormalQSeries.ext (funext fun ν ↦ ?_)
    change s_fq.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (D.hU u.2)) ν) = s_fq.coeff ν
    dsimp only [s_fq]
    have hiff : (∃ w ∈ D.U, ((w : (𝓞 F)ˣ) : F) * ν₀.1 =
        (PosSupport.smulUnit u.1⁻¹ (inv_mem (D.hU u.2)) ν).1) ↔
        ∃ w ∈ D.U, ((w : (𝓞 F)ˣ) : F) * ν₀.1 = ν.1 := by
      constructor
      · rintro ⟨w, hw, heq⟩
        refine ⟨u.1 * w, D.U.mul_mem u.2 hw, ?_⟩
        change ((u.1 : 𝓞 F) : F) * ((w : (𝓞 F)ˣ) : F) * ν₀.1 = ν.1
        rw [mul_assoc, heq]
        change ((u.1 : 𝓞 F) : F) * ((((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1) = ν.1
        rw [← mul_assoc]
        have hu1 : ((u.1 : 𝓞 F) : F) * (((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = 1 := by
          rw [← map_mul (algebraMap (𝓞 F) F), ← Units.val_mul, mul_inv_cancel, Units.val_one,
            map_one]
        rw [hu1, one_mul]
      · rintro ⟨w, hw, heq⟩
        refine ⟨u.1⁻¹ * w, D.U.mul_mem (D.U.inv_mem u.2) hw, ?_⟩
        change (((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ((w : (𝓞 F)ˣ) : F) * ν₀.1 = _
        rw [mul_assoc, heq]; rfl
    simp only [hiff]
  let s : D.T := ⟨⟨s_fq, hs_inv⟩, fun ν hν ↦ absurd (hspec.hL ▸ ν.2.1) hν⟩
  obtain ⟨P_poly, hP_monic, hP_eval⟩ := D.hint s
  let sub : D.T →+* FormalQSeries F D.M_hi U.S.OUnr :=
    (FormalRingQ0 D.M_hi D.U D.hU U.S.OUnr).subtype.comp
      (FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL U.S.OUnr).subtype
  let incl : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) →+*
      FormalQSeries F D.M_hi U.S.OUnr :=
    sub.comp (formalRingQ0LatAdicLiftHom D.ψ)
  let P₀ := P_poly.map incl
  have hP₀_monic : P₀.Monic := hP_monic.map incl
  have hP₀_ne : P₀ ≠ 0 := hP₀_monic.ne_zero
  have hP₀_eval : P₀.eval s_fq = 0 := by
    have h1 : P₀.eval (sub s) = sub (Polynomial.eval₂ (formalRingQ0LatAdicLiftHom D.ψ) s P_poly) := by
      simp only [P₀, Polynomial.eval_map, Polynomial.hom_eval₂, incl]
    change P₀.eval (sub s) = 0
    rw [h1, hP_eval, map_zero]
  have hroot : ∀ (v : (𝓞 F)ˣ) (hv : v ∈ U₀),
      FormalQSeries.smulUnit v (sqCongUnitSubgroup_le_totPos _ hv) s_fq ∈ P₀.roots := by
    intro v hv
    rw [Polynomial.mem_roots hP₀_ne, Polynomial.IsRoot.def]
    let σ := FormalQSeries.smulUnit (M := D.M_hi) (R := U.S.OUnr) v (sqCongUnitSubgroup_le_totPos _ hv)
    have hP₀_fix : P₀.map σ = P₀ := by
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext fun x ↦ hlift_inv v hv x
    calc P₀.eval (σ s_fq) = (P₀.map σ).eval (σ s_fq) := by rw [hP₀_fix]
      _ = σ (P₀.eval s_fq) := Polynomial.eval_map_apply σ s_fq
      _ = 0 := by rw [hP₀_eval, map_zero]
  let f : U₀ ⧸ (D.U.subgroupOf U₀) → {r : FormalQSeries F D.M_hi U.S.OUnr // r ∈ P₀.roots} :=
    Quotient.lift (fun v : U₀ ↦ ⟨FormalQSeries.smulUnit v.1 (sqCongUnitSubgroup_le_totPos _ v.2) s_fq,
      hroot v.1 v.2⟩) fun v₁ v₂ hrel ↦ Subtype.ext <| by
        have hu_mem : v₁.1⁻¹ * v₂.1 ∈ D.U :=
          (QuotientGroup.leftRel_apply (s := D.U.subgroupOf U₀)).mp hrel
        have hs_eq : FormalQSeries.smulUnit (v₁.1⁻¹ * v₂.1) (D.hU hu_mem) s_fq = s_fq :=
          hs_inv ⟨_, hu_mem⟩
        have hcomp : ∀ (a b : (𝓞 F)ˣ) (ha : a ∈ _) (hb : b ∈ _),
            FormalQSeries.smulUnit (M := D.M_hi) (R := U.S.OUnr) a ha
              (FormalQSeries.smulUnit b hb s_fq) =
            FormalQSeries.smulUnit (a * b) (mul_mem ha hb) s_fq := fun a b ha hb ↦ by
          refine FormalQSeries.ext (funext fun ν ↦ ?_)
          change s_fq.coeff (PosSupport.smulUnit b⁻¹ _ (PosSupport.smulUnit a⁻¹ _ ν)) =
            s_fq.coeff (PosSupport.smulUnit (a * b)⁻¹ _ ν)
          congr 1; apply Subtype.ext
          change (algebraMap (𝓞 F) F (b⁻¹ : (𝓞 F)ˣ)) *
              (algebraMap (𝓞 F) F (a⁻¹ : (𝓞 F)ˣ) * ν.1) =
            (algebraMap (𝓞 F) F ((a * b)⁻¹ : (𝓞 F)ˣ)) * ν.1
          rw [← mul_assoc, ← map_mul (algebraMap (𝓞 F) F), ← Units.val_mul, ← mul_inv_rev]
        have hsm : ∀ (a b : (𝓞 F)ˣ) (ha : a ∈ _) (hb : b ∈ _), a = b →
            FormalQSeries.smulUnit (M := D.M_hi) (R := U.S.OUnr) a ha s_fq =
              FormalQSeries.smulUnit b hb s_fq := fun a b ha hb hab ↦ by subst hab; rfl
        have h1 := congrArg (FormalQSeries.smulUnit v₁.1 (sqCongUnitSubgroup_le_totPos _ v₁.2)) hs_eq
        exact h1.symm.trans ((hcomp _ _ _ _).trans (hsm _ _ _ _ (mul_inv_cancel_left v₁.1 v₂.1)))
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hq
    obtain ⟨v₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨v₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    apply QuotientGroup.eq.mpr
    have heq := congrArg Subtype.val hq
    change FormalQSeries.smulUnit v₁.1 (sqCongUnitSubgroup_le_totPos _ v₁.2) s_fq =
      FormalQSeries.smulUnit v₂.1 (sqCongUnitSubgroup_le_totPos _ v₂.2) s_fq at heq
    let ν₁ := PosSupport.smulUnit v₁.1 (sqCongUnitSubgroup_le_totPos _ v₁.2) ν₀
    have hcoeff := congrArg (fun g : FormalQSeries F D.M_hi U.S.OUnr ↦ g.coeff ν₁) heq
    have hlhs : (FormalQSeries.smulUnit v₁.1 (sqCongUnitSubgroup_le_totPos _ v₁.2) s_fq).coeff ν₁ = 1 := by
      change s_fq.coeff (PosSupport.smulUnit v₁.1⁻¹ _ ν₁) = 1
      have hν_eq : PosSupport.smulUnit v₁.1⁻¹ (inv_mem (sqCongUnitSubgroup_le_totPos _ v₁.2)) ν₁ = ν₀ :=
        Subtype.ext <| by
          change (algebraMap (𝓞 F) F (v₁.1⁻¹ : (𝓞 F)ˣ)) *
            (algebraMap (𝓞 F) F (v₁.1 : (𝓞 F)ˣ) * ν₀.1) = ν₀.1
          rw [← mul_assoc, ← map_mul (algebraMap (𝓞 F) F), ← Units.val_mul, inv_mul_cancel,
            Units.val_one, map_one, one_mul]
      rw [hν_eq]
      dsimp only [s_fq]
      by_cases h1 : ∃ u ∈ D.U, ((u : (𝓞 F)ˣ) : F) * ν₀.1 = ν₀.1
      · simp [h1]
      · exact absurd ⟨1, D.U.one_mem, by simp⟩ h1
    have hrhs : (FormalQSeries.smulUnit v₂.1 (sqCongUnitSubgroup_le_totPos _ v₂.2) s_fq).coeff ν₁ =
        s_fq.coeff (PosSupport.smulUnit v₂.1⁻¹ (inv_mem (sqCongUnitSubgroup_le_totPos _ v₂.2)) ν₁) := rfl
    rw [hlhs, hrhs] at hcoeff
    by_cases hmem : ∃ u ∈ D.U, ((u : (𝓞 F)ˣ) : F) * ν₀.1 =
        (PosSupport.smulUnit v₂.1⁻¹ (inv_mem (sqCongUnitSubgroup_le_totPos _ v₂.2)) ν₁).1
    · obtain ⟨u, hu, hu_eq⟩ := hmem
      have heq_f : ((u : (𝓞 F)ˣ) : F) * ν₀.1 = ((v₂.1⁻¹ * v₁.1 : (𝓞 F)ˣ) : F) * ν₀.1 :=
        hu_eq.trans (by
          change (((v₂.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ((((v₁.1 : (𝓞 F)ˣ) : 𝓞 F) : F) * ν₀.1) = _
          rw [← mul_assoc]; rfl)
      have hu_eq' : u = v₂.1⁻¹ * v₁.1 := Units.ext <| by
        exact_mod_cast mul_right_cancel₀ hν₀ heq_f
      have hmem' : v₁.1⁻¹ * v₂.1 ∈ D.U := by
        have := D.U.inv_mem (hu_eq' ▸ hu)
        simpa [mul_inv_rev] using this
      exact hmem'
    · have hz : s_fq.coeff (PosSupport.smulUnit v₂.1⁻¹ (inv_mem (sqCongUnitSubgroup_le_totPos _ v₂.2)) ν₁) = 0 := by
        dsimp only [s_fq]
        by_cases h1 : ∃ u ∈ D.U, ((u : (𝓞 F)ˣ) : F) * ν₀.1 =
            (PosSupport.smulUnit v₂.1⁻¹ (inv_mem (sqCongUnitSubgroup_le_totPos _ v₂.2)) ν₁).1
        · exact absurd h1 hmem
        · simp [h1]
      exact False.elim (one_ne_zero (hcoeff.trans hz))
  have : Finite (U₀ ⧸ (D.U.subgroupOf U₀)) := Finite.of_injective f hf_inj
  have hfi_sub : (D.U.subgroupOf U₀).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hfi_inf : (D.U ⊓ U₀).FiniteIndex := by
    refine ⟨?_⟩
    rw [← Subgroup.relIndex_mul_index (inf_le_right : D.U ⊓ U₀ ≤ U₀)]
    refine mul_ne_zero ?_ hU₀_fi.index_ne_zero
    change ((D.U ⊓ U₀).subgroupOf U₀).index ≠ 0
    rw [show (D.U ⊓ U₀).subgroupOf U₀ = D.U.subgroupOf U₀ from by
      ext v; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, v.2⟩⟩]
    exact hfi_sub.index_ne_zero
  exact @Subgroup.finiteIndex_of_le _ _ (D.U ⊓ U₀) D.U hfi_inf inf_le_left

end ChartOrbBounds

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartWiring
