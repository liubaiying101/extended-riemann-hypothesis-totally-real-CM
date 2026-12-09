module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenChartCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.BorelQExpEquiv
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.StabRingBridge
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberAutRing
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Completed-Stalk Borel Equivariance

Upgrades function-field Borel equivariance (`yOrbUnrQExpO_comp_yOrbUnrAct_borel`) to completed-stalk
`q`-series equivariance (`orbitActMatchesBorel`) on both closed-point (`D.T`) and generic-point
(`D.TK`) completions for any `FormalCuspChartData` equipped with `GenOrbitChartCompat`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateCuspData
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section AdicBorel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
private lemma coeff_mem_pow_max_mvps {σ O : Type*} [CommRing O] [IsLocalRing O]
    {f : MvPowerSeries σ O} {n : ℕ} (hf : f ∈ maximalIdeal (MvPowerSeries σ O) ^ n) :
    ∀ α : σ →₀ ℕ, α.degree < n → MvPowerSeries.coeff α f ∈ maximalIdeal O ^ (n - α.degree) := by
  classical
  induction n generalizing f with
  | zero => intro _ hα; exact absurd hα (Nat.not_lt_zero _)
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

private lemma exp_trace_isRootOfUnity (x : F) :
    ∃ N : ℕ, 0 < N ∧
      (Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ))) ^ N = 1 := by
  let q : ℚ := Algebra.trace ℚ F x
  refine ⟨q.den, q.den_pos, ?_⟩
  rw [StabilizerCocycle.sum_realEmb_eq_trace, ← Complex.exp_natCast_mul]
  have hnq : (q.den : ℂ) * (q : ℂ) = (q.num : ℂ) := by exact_mod_cast q.den_mul_eq_num
  rw [show (q.den : ℂ) * (2 * ↑Real.pi * Complex.I * (q : ℂ)) =
      (q.num : ℂ) * (2 * ↑Real.pi * Complex.I) by linear_combination (2 * ↑Real.pi * Complex.I) * hnq]
  exact Complex.exp_int_mul_two_pi_mul_I q.num

private lemma adicLiftHom_coeff_sub_mem {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {R O : Type} [CommRing R] [IsLocalRing R] [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O]
    (ψ : R →+* FormalRingQ0Lat L M_hi hL U hU hUL O) [IsLocalHom ψ]
    (x : AdicCompletion (maximalIdeal R) R)
    (n : ℕ) (r : R) (hr : x.val n = Ideal.Quotient.mk _ r)
    (ν : PosSupport M_hi) (hν : ((exists_dualPosBasis M_hi).some.natCoord ν.1).degree < n) :
    (formalRingQ0LatAdicLiftHom ψ x).1.1.coeff ν - (ψ r).1.1.coeff ν ∈
      maximalIdeal O ^ (n - ((exists_dualPosBasis M_hi).some.natCoord ν.1).degree) := by
  let B : DualPosBasis M_hi := (exists_dualPosBasis M_hi).some
  let _ := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL)
    (U := U) (hU := hU) (hUL := hUL) (R := O)
  let σ := Fin (Fintype.card (InfinitePlace F))
  let _ := isAdicComplete_maximalIdeal_mvPowerSeries (σ := σ) (O := O)
  let emb : FormalRingQ0Lat L M_hi hL U hU hUL O →+* MvPowerSeries σ O :=
    B.embedSeriesHom.comp ((FormalRingQ0 M_hi U hU O).subtype.comp
      (FormalRingQ0Lat L M_hi hL U hU hUL O).subtype)
  have h0 : B.natCoord (PosSupport.zero M_hi).1 = 0 := by
    ext i; change (B.coord 0 i).num.toNat = 0; simp [DualPosBasis.coord]
  have hmax : (maximalIdeal R).map (emb.comp ψ) ≤ maximalIdeal (MvPowerSeries σ O) :=
    Ideal.map_le_iff_le_comap.mpr fun s hs ↦ by
      have hs' : ¬ IsUnit (ψ s) := fun hu ↦
        (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hs)) (IsLocalHom.map_nonunit s hu)
      change B.embedSeriesHom (ψ s).1.1 ∈ maximalIdeal _
      rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
      change ¬ IsUnit (B.embedSeries (ψ s).1.1 0)
      rw [← h0, B.embedSeries_natCoord]
      exact (isUnit_iff_constCoeff_formalRingQ0Lat (ψ s)).not.mp hs'
  let ΦP := adicCompletionLiftHom (maximalIdeal R) (maximalIdeal _) (emb.comp ψ) hmax
  have hdiff : ΦP x - emb (ψ r) ∈ maximalIdeal (MvPowerSeries σ O) ^ n := by
    have hev : AdicCompletion.evalₐ (maximalIdeal R) n x = Ideal.Quotient.mk (maximalIdeal R ^ n) r := by
      have h1 : (x - AdicCompletion.of (maximalIdeal R) R r).val n = 0 := by
        change x.val n - Ideal.Quotient.mk _ r = 0; exact sub_eq_zero.mpr hr
      have h2 : AdicCompletion.evalₐ (maximalIdeal R) n (x - AdicCompletion.of (maximalIdeal R) R r) = 0 :=
        (congrArg (Ideal.quotEquivOfEq (by rw [smul_eq_mul, Ideal.mul_top])) h1).trans (map_zero _)
      rw [map_sub, AdicCompletion.evalₐ_of, sub_eq_zero] at h2; exact h2
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    change Ideal.Quotient.mk _ (ΦP x) = Ideal.Quotient.mk _ ((emb.comp ψ) r)
    rw [← adicCompletionLiftHom_of (maximalIdeal R) (maximalIdeal _) (emb.comp ψ) hmax r]
    simp only [ΦP, adicCompletionLiftHom, IsAdicComplete.mk_liftRingHom, RingHom.comp_apply,
      RingHom.coe_coe, AdicCompletion.evalₐ_of, hev]
  have hc := coeff_mem_pow_max_mvps hdiff (B.natCoord ν.1) hν
  have hB : MvPowerSeries.coeff (B.natCoord ν.1) (emb (ψ r)) = (ψ r).1.1.coeff ν :=
    B.embedSeries_natCoord (ψ r).1.1 ν
  rw [map_sub, hB] at hc
  simpa [formalRingQ0LatAdicLiftHom, ΦP, B, emb] using hc

/-- Unified adic-continuity step (valid for any complete local domain `O`, in particular both `OUnr`
and `FractionRing OUnr`): if a stalk automorphism matches `borelQSeriesHom u t` on the stalk `R`,
then `formalCuspRingEquivOfAut` matches `borelQSeriesHom u t` on the completed stalk `T`. -/
theorem formalCuspRingEquivOfAut_borel_of_stalk
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y : Scheme.{0}} {z : Y}
    (ψ : Y.presheaf.stalk z →+* FormalRingQ0Lat L M_hi hL U hU hUL O) [IsLocalHom ψ]
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+*
      FormalRingQ0Lat L M_hi hL U hU hUL O)
    (he : e.toRingHom = formalRingQ0LatAdicLiftHom ψ)
    (φ : O →+* ℂ) (hφ : Function.Injective φ)
    (a : Y ⟶ Y) [IsIso a] (hz : a z = z)
    (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (t : F)
    (hstalk : ∀ r : Y.presheaf.stalk z,
      mapFormalQSeries φ (ψ ((eqToHom (congrArg Y.presheaf.stalk hz.symm) ≫ a.stalkMap z).hom r)).1.1 =
        borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu) t
          (unit_mul_mem_fracIdeal u M_hi) (mapFormalQSeries φ (ψ r).1.1))
    (f : FormalRingQ0Lat L M_hi hL U hU hUL O) :
    mapFormalQSeries φ (formalCuspRingEquivOfAut a hz e e f).1.1 =
      borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu) t
        (unit_mul_mem_fracIdeal u M_hi) (mapFormalQSeries φ f.1.1) := by
  obtain ⟨x, rfl⟩ := e.surjective f
  rw [formalCuspRingEquivOfAut_eq, e.symm_apply_apply]
  change mapFormalQSeries φ (e.toRingHom (stalkAutAdic a hz x)).1.1 =
    borelQSeriesHom _ t _ (mapFormalQSeries φ (e.toRingHom x).1.1)
  rw [he]
  let σR : Y.presheaf.stalk z →+* Y.presheaf.stalk z :=
    (eqToHom (congrArg Y.presheaf.stalk hz.symm) ≫ a.stalkMap z).hom
  apply FormalQSeries.ext; ext ν
  rw [borelQSeriesHom_unit_coeff hu t]
  let ν' := PosSupport.smulUnit u⁻¹ (inv_mem hu) ν
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I *
    ∑ w : InfinitePlace F, (realEmb w ((((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1 * t) : ℂ))
  let fν : O := (formalRingQ0LatAdicLiftHom ψ (stalkAutAdic a hz x)).1.1.coeff ν
  let gν : O := (formalRingQ0LatAdicLiftHom ψ x).1.1.coeff ν'
  change φ fν = φ gν * ζ
  have happrox (k : ℕ) : ∃ ak bk : O,
      fν - ak ∈ maximalIdeal O ^ k ∧ gν - bk ∈ maximalIdeal O ^ k ∧ φ ak = φ bk * ζ := by
    let d₁ := ((exists_dualPosBasis M_hi).some.natCoord ν.1).degree
    let d₂ := ((exists_dualPosBasis M_hi).some.natCoord ν'.1).degree
    let n := max d₁ d₂ + 1 + k
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val n)
    have hσr : (stalkAutAdic a hz x).val n = Ideal.Quotient.mk _ (σR r) :=
      adicCompletionLiftQuotHom_val _ _ _
        (map_maximalIdeal_le_of_ringEquiv
          (eqToIso (congrArg Y.presheaf.stalk hz.symm) ≪≫ asIso (a.stalkMap z)).commRingCatIsoToRingEquiv)
        x n r hr.symm
    refine ⟨(ψ (σR r)).1.1.coeff ν, (ψ r).1.1.coeff ν', ?_, ?_, ?_⟩
    · exact Ideal.pow_le_pow_right (by omega : k ≤ n - d₁)
        (adicLiftHom_coeff_sub_mem ψ (stalkAutAdic a hz x) n (σR r) hσr ν (by omega))
    · exact Ideal.pow_le_pow_right (by omega : k ≤ n - d₂)
        (adicLiftHom_coeff_sub_mem ψ x n r hr.symm ν' (by omega))
    · have h := congrArg (fun s : FormalQSeries F M_hi ℂ ↦ s.coeff ν) (hstalk r)
      rwa [borelQSeriesHom_unit_coeff hu t] at h
  by_cases hg0 : gν = 0
  · obtain ⟨N, hN_pos, hζN⟩ := exp_trace_isRootOfUnity ((((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1 * t)
    have hfN0 : fν ^ N = 0 := by
      refine IsHausdorff.eq_iff_smodEq (I := maximalIdeal O).mpr fun k ↦ SModEq.sub_mem.mpr ?_
      rw [sub_zero, smul_eq_mul, Ideal.mul_top]
      obtain ⟨ak, bk, hfa, hgb, hφab⟩ := happrox k
      have habN : ak ^ N = bk ^ N := hφ (by rw [map_pow, map_pow, hφab, mul_pow, hζN, mul_one])
      have hbk_mem : bk ∈ maximalIdeal O ^ k := by
        rw [hg0, zero_sub] at hgb; exact neg_neg bk ▸ (maximalIdeal O ^ k).neg_mem hgb
      have hakN : ak ^ N ∈ maximalIdeal O ^ k := by
        rw [habN]; exact Ideal.pow_mem_of_mem _ hbk_mem N hN_pos
      have hsubN : fν ^ N - ak ^ N ∈ maximalIdeal O ^ k := by
        obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow fν ak N
        rw [hq]; exact Ideal.mul_mem_right q _ hfa
      simpa using (maximalIdeal O ^ k).add_mem hsubN hakN
    rw [eq_zero_of_pow_eq_zero hfN0, hg0, map_zero, zero_mul]
  · have hex_k0 : ∃ k₀ : ℕ, gν ∉ maximalIdeal O ^ k₀ := by
      by_contra hall; push Not at hall
      exact hg0 (IsHausdorff.eq_iff_smodEq (I := maximalIdeal O).mpr fun k ↦
        SModEq.sub_mem.mpr (by rw [sub_zero, smul_eq_mul, Ideal.mul_top]; exact hall k))
    obtain ⟨k₀, hk₀⟩ := hex_k0
    obtain ⟨a₀, b₀, -, hgb₀, hφ₀⟩ := happrox k₀
    have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ hk₀ (by simpa [h0] using hgb₀)
    have hmul_eq : fν * b₀ = gν * a₀ := by
      refine IsHausdorff.eq_iff_smodEq (I := maximalIdeal O).mpr fun k ↦ SModEq.sub_mem.mpr ?_
      rw [smul_eq_mul, Ideal.mul_top]
      obtain ⟨ak, bk, hfa, hgb, hφk⟩ := happrox k
      have hcross : ak * b₀ = bk * a₀ := hφ (by
        rw [map_mul, map_mul, hφk, hφ₀]; ring)
      rw [show fν * b₀ - gν * a₀ = (fν - ak) * b₀ - (gν - bk) * a₀ by linear_combination hcross]
      exact Ideal.sub_mem _ (Ideal.mul_mem_right b₀ _ hfa) (Ideal.mul_mem_right a₀ _ hgb)
    have hφb₀ : φ b₀ ≠ 0 := (map_ne_zero_iff φ hφ).mpr hb₀_ne
    refine mul_right_cancel₀ hφb₀ ?_
    have h1 := congrArg φ hmul_eq
    rw [map_mul, map_mul, hφ₀] at h1
    linear_combination h1

end AdicBorel

section OrbitBorel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma stalkSpecializes_comp_stalkMap {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (a : Y ⟶ Y) [IsIso a] {z : Y} (hz : a z = z) (r : Y.presheaf.stalk z) :
    (Y.presheaf.stalkSpecializes (genericPoint_specializes z)).hom
        ((eqToHom (congrArg Y.presheaf.stalk hz.symm) ≫ a.stalkMap z).hom r) =
      (dominantFunctionFieldMap a).hom
        ((Y.presheaf.stalkSpecializes (genericPoint_specializes z)).hom r) := by
  obtain ⟨V, hVz, s, rfl⟩ := Y.presheaf.exists_germ_eq r
  have hVz' : z ∈ a ⁻¹ᵁ V := by change a z ∈ V; rwa [hz]
  let _ : Nonempty V := ⟨⟨z, hVz⟩⟩
  let _ : Nonempty (a ⁻¹ᵁ V : Y.Opens) := ⟨⟨z, hVz'⟩⟩
  have hlhs : (eqToHom (congrArg Y.presheaf.stalk hz.symm) ≫ a.stalkMap z).hom
        (Y.presheaf.germ V z hVz s) = Y.presheaf.germ (a ⁻¹ᵁ V) z hVz' (a.app V s) := by
    have hg : ∀ {w : Y} (hw : z = w) (hVw : w ∈ V),
        (eqToHom (congrArg Y.presheaf.stalk hw)).hom (Y.presheaf.germ V z hVz s) =
          Y.presheaf.germ V w hVw s := by rintro _ rfl _; rfl
    change a.stalkMap z ((eqToHom (congrArg Y.presheaf.stalk hz.symm)).hom
      (Y.presheaf.germ V z hVz s)) = _
    rw [hg hz.symm (hz.symm ▸ hVz)]
    exact ConcreteCategory.congr_hom (Scheme.Hom.germ_stalkMap a V z (hz.symm ▸ hVz)) s
  rw [hlhs]
  have h1 : (Y.presheaf.stalkSpecializes (genericPoint_specializes z)).hom
      (Y.presheaf.germ (a ⁻¹ᵁ V) z hVz' (a.app V s)) =
      (Y.germToFunctionField (a ⁻¹ᵁ V)).hom (a.app V s) :=
    TopCat.Presheaf.germ_stalkSpecializes_apply Y.presheaf hVz' (genericPoint_specializes z) (a.app V s)
  have h2 : (Y.presheaf.stalkSpecializes (genericPoint_specializes z)).hom
      (Y.presheaf.germ V z hVz s) = (Y.germToFunctionField V).hom s :=
    TopCat.Presheaf.germ_stalkSpecializes_apply Y.presheaf hVz (genericPoint_specializes z) s
  rw [h1, h2]
  exact (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap a V) s).symm

/-- For any `γ : diamondOrbitSubgroup P 𝔫 c₀` with `γ * C.g_q = C.g_q * b` (`b ∈ BorelPlus F`,
unit ratio `u = b 0 0 / b 1 1`, translation `t = b 0 1 / b 1 1`) fixing `D.section_`,
`yOrbUnrAct (mk γ)` matches `borelQSeriesHom u t` on both `D.T` and `D.TK`. -/
theorem orbitActMatchesBorel_of_compat (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (C : GenOrbitChartCompat U 𝔫 o D)
    (B : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      CompletedStalkHFracBundle D)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    {γ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o)} {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    (hγg : (γ : GL (Fin 2) F) * C.g_q = C.g_q * b)
    (hfix : D.section_ ≫ (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ)).asIso.hom = D.section_)
    (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (hu_eq : ((u : 𝓞 F) : F) =
      (b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    orbitActMatchesBorel D B φO (oUnr_hom_injective U φO)
      (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ)).asIso.hom hfix u hu
      ((b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let _ : IsDomain (FormalQSeries F C.cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F D.M_hi U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F C.cp.M_big ℂ) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
  let _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
  let hφ_inj : Function.Injective φO := oUnr_hom_injective U φO
  let φK : FractionRing U.S.OUnr →+* ℂ := IsFractionRing.lift hφ_inj
  let Y := yOrbUnr U 𝔫 o
  let _ : AlgebraicGeometry.IsIntegral Y := isIntegral_yOrbUnr U 𝔫 o
  let _ : IrreducibleSpace Y := @AlgebraicGeometry.irreducibleSpace_of_isIntegral Y (isIntegral_yOrbUnr U 𝔫 o)
  let σ : Y ⟶ Y := (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ)).asIso.hom
  let t : F := (b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1
  have hs_pos : NumberField.IsTotallyPositive
      ((b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1) :=
    hu_eq ▸ NumberField.mem_totallyPositiveIntegerUnits.mp hu
  have hMs_big : ∀ ν ∈ (C.cp.M_big : FractionalIdeal (𝓞 F)⁰ F),
      ((b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1) * ν ∈
        (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) :=
    fun ν hν ↦ hu_eq ▸ unit_mul_mem_fracIdeal u D.M_hi ν (C.hM_le hν)
  let FF_qExp : Y.functionField →+* FractionRing (FormalQSeries F D.M_hi ℂ) :=
    (formalQSeriesFracOfLe C.hM_le ℂ).comp
      ((mapFracFormalQSeriesRing C.cp.M_big hφ_inj).comp (yOrbUnrQExpO U 𝔫 o C.td))
  have hFF_borel (w : Y.functionField) :
      FF_qExp ((dominantFunctionFieldMap σ).hom w) =
        borelQSeriesFracHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu) t
          (unit_mul_mem_fracIdeal u D.M_hi) (FF_qExp w) := by
    have h1 := yOrbUnrQExpO_comp_yOrbUnrAct_borel U 𝔫 o C.hg_pos C.td hb hγg hφ_inj hφO
      C.hM_le hs_pos hMs_big w
    have hcomm : ∀ z : FractionRing (FormalQSeries F C.cp.M_big ℂ),
        borelQSeriesFracHom hs_pos t hMs_big z =
          borelQSeriesFracHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu) t
            (unit_mul_mem_fracIdeal u D.M_hi) (formalQSeriesFracOfLe C.hM_le ℂ z) := by
      classical
      refine RingHom.congr_fun (IsFractionRing.ringHom_ext
        (A := FormalQSeries F C.cp.M_big ℂ)
        (f1 := borelQSeriesFracHom hs_pos t hMs_big)
        (f2 := (borelQSeriesFracHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu) t
          (unit_mul_mem_fracIdeal u D.M_hi)).comp (formalQSeriesFracOfLe C.hM_le ℂ)) fun q ↦ ?_)
      rw [RingHom.comp_apply, formalQSeriesFracOfLe_algebraMap, borelQSeriesFracHom_algebraMap,
        borelQSeriesFracHom_algebraMap]
      congr 1; ext ν
      rw [borelQSeriesHom_unit_coeff hu t]
      have hinv : (((u : 𝓞 F) : F))⁻¹ = (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) :=
        inv_eq_of_mul_eq_one_right (by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])
      change (if h : ((b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1)⁻¹ * ν.1 ∈
          (C.cp.M_big : FractionalIdeal (𝓞 F)⁰ F) then
          q.coeff (posSupportInv hs_pos ν h) * _ else 0) =
        (if h : (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1 ∈ (C.cp.M_big : FractionalIdeal (𝓞 F)⁰ F) then
          q.coeff ⟨_, h, by rw [← hinv, hu_eq]; exact (posSupportInv hs_pos ν (by rwa [← hu_eq, hinv])).2.2⟩ else 0) * _
      simp only [← hu_eq, hinv]
      by_cases hm : (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1 ∈ (C.cp.M_big : FractionalIdeal (𝓞 F)⁰ F)
      · rw [dite_eq_left hm, dite_eq_left hm]; congr 1; exact congrArg q.coeff (Subtype.ext (by simp only [posSupportInv, hinv]))
      · rw [dite_eq_right hm, dite_eq_right hm, zero_mul]
    exact h1.trans (hcomm _)
  have hφ_to_FF (a : Γ(Y, D.W)) :
      algebraMap (FormalQSeries F D.M_hi ℂ) _ (mapFormalQSeries φO (D.φ a).1.1) =
        FF_qExp ((Y.germToFunctionField D.W).hom a) := by
    rw [← mapFracFormalQSeriesRing_algebraMap D.M_hi hφ_inj, C.hφ_spec a]
    exact formalQSeriesFracOfLe_comm_mapFrac C.hM_le hφ_inj _
  have hstalk_of_germ {O : Type} [CommRing O] [IsLocalRing O] (φ : O →+* ℂ)
      {z : Y} (hz : z ∈ D.W)
      (ψ : Y.presheaf.stalk z →+* FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL O)
      (hgerm : ∀ a : Γ(Y, D.W), mapFormalQSeries φ (ψ (Y.presheaf.germ D.W z hz a)).1.1 =
        mapFormalQSeries φO (D.φ a).1.1)
      (r : Y.presheaf.stalk z) :
      algebraMap (FormalQSeries F D.M_hi ℂ) _ (mapFormalQSeries φ (ψ r).1.1) =
        FF_qExp ((Y.presheaf.stalkSpecializes (genericPoint_specializes z)).hom r) := by
    let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨z, hz⟩
    let _ := D.hW.isLocalization_stalk ⟨z, hz⟩
    let L1 : Y.presheaf.stalk z →+* FractionRing (FormalQSeries F D.M_hi ℂ) :=
      (algebraMap _ _).comp ((mapFormalQSeries φ).comp
        (((FormalRingQ0 D.M_hi D.U D.hU O).subtype.comp
          (FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL O).subtype).comp ψ))
    let L2 : Y.presheaf.stalk z →+* FractionRing (FormalQSeries F D.M_hi ℂ) :=
      FF_qExp.comp (Y.presheaf.stalkSpecializes (genericPoint_specializes z)).hom
    have heq : L1 = L2 := IsLocalization.ringHom_ext (D.hW.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl
      (RingHom.ext fun a ↦ by
        have hga : algebraMap Γ(Y, D.W) (Y.presheaf.stalk z) a = Y.presheaf.germ D.W z hz a :=
          RingHom.congr_fun (TopCat.Presheaf.stalk_open_algebraMap Y.presheaf ⟨z, hz⟩) a
        change L1 (algebraMap _ _ a) = L2 (algebraMap _ _ a); rw [hga]
        change algebraMap _ _ (mapFormalQSeries φ (ψ (Y.presheaf.germ D.W z hz a)).1.1) =
          FF_qExp ((Y.presheaf.stalkSpecializes (genericPoint_specializes z)).hom
            (Y.presheaf.germ D.W z hz a))
        rw [hgerm a, TopCat.Presheaf.germ_stalkSpecializes_apply]; exact hφ_to_FF a)
    exact RingHom.congr_fun heq r
  have hstalk_cl := hstalk_of_germ φO D.hc_mem D.ψ fun a ↦ by rw [D.hψ_germ a]
  have hstalk_gen := hstalk_of_germ φK D.genericPoint_mem D.genericStalkHom fun a ↦ by
    rw [D.genericStalkHom_germ a]
    exact FormalQSeries.ext (funext fun ν ↦ IsFractionRing.lift_algebraMap hφ_inj ((D.φ a).1.1.coeff ν))
  have _ : IsLocalRing (FractionRing U.S.OUnr) := Field.instIsLocalRing _
  let _ : IsAdicComplete (maximalIdeal (FractionRing U.S.OUnr)) (FractionRing U.S.OUnr) :=
    (IsLocalRing.maximalIdeal_eq_bot (R := FractionRing U.S.OUnr)).symm ▸ IsAdicComplete.bot _
  refine ⟨?_, ?_⟩
  · exact formalCuspRingEquivOfAut_borel_of_stalk D.ψ B.e_cl B.he_cl_lift φO hφ_inj σ
      (orbClosedPt_act_eq D hfix) u hu t fun r ↦
        IsFractionRing.injective (FormalQSeries F D.M_hi ℂ) _ (by
          rw [hstalk_cl, stalkSpecializes_comp_stalkMap σ (orbClosedPt_act_eq D hfix) r,
            hFF_borel, ← hstalk_cl, borelQSeriesFracHom_algebraMap])
  · exact formalCuspRingEquivOfAut_borel_of_stalk D.genericStalkHom B.e_gen B.he_gen_lift
      φK φK.injective σ (orbGenericPt_act_eq D hfix) u hu t fun r ↦
        IsFractionRing.injective (FormalQSeries F D.M_hi ℂ) _ (by
          rw [hstalk_gen, stalkSpecializes_comp_stalkMap σ (orbGenericPt_act_eq D hfix) r,
            hFF_borel, ← hstalk_gen, borelQSeriesFracHom_algebraMap])

end OrbitBorel

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
