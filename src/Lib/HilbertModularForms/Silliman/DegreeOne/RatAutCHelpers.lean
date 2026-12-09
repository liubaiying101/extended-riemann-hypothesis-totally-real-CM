module

public import Lib.HilbertModularForms.Geometry.Engine.RatHMFClauses12
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.ShiftFormChar
public import Lib.HilbertModularForms.Silliman.DegreeOne.RatAutCCrt
public import Lib.HilbertModularForms.Silliman.DegreeOne.RatConstTermBridge
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondConjBase
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.CoprimeOddShiftChar
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.ShiftFormEvenChar
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.ModularForm

/-!
# Weight-`12r` Shift and Laurent `q`-Expansion Helpers for `Aut(ℂ)` (`g = 1`)

Analytic helpers feeding `RatAutCBridgeGOne`:
1. `rat_qExpansion_one_eq_map_of_qExp_eq`: transfers adelic `qExp` conjugation to classical
   `qExpansion 1`.
2. `laurentQExpansion_slash_autC_of_shift`: cancels a `τ`-fixed coprime-level shift form `H`
   with constant term `1` to deduce
   `laurentQExpansion M (F₂ ∣[k] γ) = τ (laurentQExpansion M (F₁ ∣[k] γ'))`.
3. `tendsto_slash_laurent_coeff_zero`: `F ∣[k] γ → (laurentQExpansion M (F ∣[k] γ)).coeff 0`
   at `atImInfty`.
4. `rat_exists_shiftForm_twelve`: produces a `τ`-fixed Eisenstein shift form of weight `12r - k`,
   constant term `1`, and level `C₀` coprime to `absNorm 𝔫.1`.
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup Filter Matrix.SpecialLinearGroup NumberField TauCeti UpperHalfPlane
open Lib.HilbertGalois.Rational Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
open scoped Matrix MatrixGroups ModularForm nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section AutCHelpers

lemma qexp_map_smul_rat {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (c : A)
    (q : QExpansion ℚ A) : QExpansion.map φ (c • q) = φ c • QExpansion.map φ q := by
  ext 𝔪 <;> simp [QExpansion.map, map_mul]

lemma qexp_map_comp_rat {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (ψ : B →+* C) (φ : A →+* B) (q : QExpansion ℚ A) :
    QExpansion.map ψ (QExpansion.map φ q) = QExpansion.map (ψ.comp φ) q := by
  ext 𝔪 <;> simp [QExpansion.map]

lemma rat_qExpansion_one_eq_map_of_qExp_eq {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {f₁ f₂ : AdelicFn ℚ} (hf₁ : f₁ ∈ ModularForms k (K1 𝔫)) (hf₂ : f₂ ∈ ModularForms k (K1 𝔫))
    (τ : ℂ ≃+* ℂ)
    (hq : qExp ratDefaultPolData k f₂ = QExpansion.map τ.toRingHom (qExp ratDefaultPolData k f₁)) :
    qExpansion 1 (ratAdelicToClassicalMF hf₂) =
      PowerSeries.map τ.toRingHom (qExpansion 1 (ratAdelicToClassicalMF hf₁)) := by
  have h1 := rat_qExp_of_classical (ratAdelicToClassicalMF hf₁)
  have h2 := rat_qExp_of_classical (ratAdelicToClassicalMF hf₂)
  rw [ratFunToAdelic_ratAdelicToClassicalMF hf₁] at h1
  rw [ratFunToAdelic_ratAdelicToClassicalMF hf₂] at h2
  ext n; rw [PowerSeries.coeff_map]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [← h2.1, ← h1.1, hq]; rfl
  · let 𝔪 : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {(n : 𝓞 ℚ)}, rat_span_nat_mem_nonZeroDivisors hn⟩
    have hm : Ideal.absNorm 𝔪.1 = n := rat_absNorm_span_nat n
    have h1m := h1.2 𝔪; have h2m := h2.2 𝔪
    rw [hm] at h1m h2m
    rw [← h2m, ← h1m, hq]; rfl

lemma gamma1_le_of_dvd {D M : ℕ} (hD : D ∣ M) : Gamma1 M ≤ Gamma1 D := fun γ hγ ↦ by
  obtain ⟨h00, h11, h10⟩ := (Gamma1_mem M γ).mp hγ
  exact (Gamma1_mem D γ).mpr
    ⟨by simpa only [map_intCast, map_one] using congrArg (ZMod.castHom hD (ZMod D)) h00,
     by simpa only [map_intCast, map_one] using congrArg (ZMod.castHom hD (ZMod D)) h11,
     by simpa only [map_intCast, map_zero] using congrArg (ZMod.castHom hD (ZMod D)) h10⟩

private lemma analyticAt_slash_Gamma_of_Gamma1_dvd {D M : ℕ} [NeZero M] (hD : D ∣ M) {k : ℤ}
    (F : _root_.ModularForm ((Gamma1 D).map (mapGL ℝ)) k) (γ : SL(2, ℤ)) :
    AnalyticAt ℂ (cuspFunction M ((F : ℍ → ℂ) ∣[k] γ)) 0 := by
  have hle : (CongruenceSubgroup.Gamma M).map (mapGL ℝ) ≤ (Gamma1 D).map (mapGL ℝ) :=
    Subgroup.map_mono ((Gamma_le_Gamma1 M).trans (gamma1_le_of_dvd hD))
  have htr : ((F : ℍ → ℂ) ∣[k] γ) = ⇑(_root_.ModularForm.translate F (mapGL ℝ γ)) := by
    rw [_root_.ModularForm.coe_translate, _root_.ModularForm.SL_slash]; rfl
  rw [htr]
  exact ModularFormClass.analyticAt_cuspFunction_zero (_root_.ModularForm.translate F (mapGL ℝ γ))
    (Nat.cast_pos.mpr (NeZero.pos M))
    (TauCeti.natCast_mem_strictPeriods_conjAct_of_Gamma_le hle γ)

lemma tendsto_slash_laurent_coeff_zero {M D : ℕ} [NeZero M] (hD : D ∣ M) {k : ℤ}
    (F : _root_.ModularForm ((Gamma1 D).map (mapGL ℝ)) k) (γ : SL(2, ℤ)) :
    Tendsto ((F : ℍ → ℂ) ∣[k] γ) UpperHalfPlane.atImInfty
      (𝓝 ((UpperHalfPlane.laurentQExpansion M ((F : ℍ → ℂ) ∣[k] γ)).coeff 0)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hle : (CongruenceSubgroup.Gamma M).map (mapGL ℝ) ≤ (Gamma1 D).map (mapGL ℝ) :=
    Subgroup.map_mono ((Gamma_le_Gamma1 M).trans (gamma1_le_of_dvd hD))
  have htr : ((F : ℍ → ℂ) ∣[k] γ) = ⇑(_root_.ModularForm.translate F (mapGL ℝ γ)) := by
    rw [_root_.ModularForm.coe_translate, _root_.ModularForm.SL_slash]; rfl
  have hper := TauCeti.natCast_mem_strictPeriods_conjAct_of_Gamma_le hle γ
  have hana : AnalyticAt ℂ (cuspFunction M ((F : ℍ → ℂ) ∣[k] γ)) 0 := by
    rw [htr]; exact ModularFormClass.analyticAt_cuspFunction_zero _ hM_pos hper
  have hper_fun : Function.Periodic (((F : ℍ → ℂ) ∣[k] γ) ∘ ofComplex) (M : ℝ) := by
    rw [htr]; exact SlashInvariantFormClass.periodic_comp_ofComplex _ hper
  rw [UpperHalfPlane.laurentQExpansion_coeff_zero_of_analyticAt hana]
  exact (hana.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hM_pos)).congr fun τ ↦
    eq_cuspFunction τ hM_pos.ne' hper_fun

lemma laurentQExpansion_slash_autC_of_shift {N C₀ : ℕ} [NeZero N] [NeZero C₀]
    {k w r : ℤ} (hkwr : k + w = 12 * r)
    (F₁ F₂ : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k)
    (H : _root_.ModularForm ((Gamma1 C₀).map (mapGL ℝ)) w)
    (hH0 : (qExpansion 1 H).coeff 0 = 1)
    (τ : ℂ ≃+* ℂ)
    (hFq : qExpansion 1 F₂ = PowerSeries.map τ.toRingHom (qExpansion 1 F₁))
    (hHq : qExpansion 1 H = PowerSeries.map τ.toRingHom (qExpansion 1 H))
    {d : (ZMod (N * C₀))ˣ}
    (hτ : τ (ZMod.stdAddChar (1 : ZMod (N * C₀))) = ZMod.stdAddChar (d : ZMod (N * C₀)))
    (γ γ' : SL(2, ℤ)) (hγC : γ ∈ Gamma1 C₀) (hγ'C : γ' ∈ Gamma1 C₀)
    (htw : ((γ' : SL(2, ZMod (N * C₀))) : Matrix (Fin 2) (Fin 2) (ZMod (N * C₀))) *
        Matrix.diagonal ![1, (d : ZMod (N * C₀))] =
      Matrix.diagonal ![1, (d : ZMod (N * C₀))] * (γ : SL(2, ZMod (N * C₀)))) :
    UpperHalfPlane.laurentQExpansion ((N * C₀ : ℕ) : ℝ) ((F₂ : ℍ → ℂ) ∣[k] γ) =
      HahnSeries.mapRingHom τ.toRingHom
        (UpperHalfPlane.laurentQExpansion ((N * C₀ : ℕ) : ℝ) ((F₁ : ℍ → ℂ) ∣[k] γ')) := by
  set M := N * C₀
  have : NeZero M := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne C₀)⟩
  have hM_pos : 0 < M := NeZero.pos M
  have hleN : CongruenceSubgroup.Gamma M ≤ Gamma1 N :=
    (Gamma_le_Gamma1 M).trans (gamma1_le_of_dvd (dvd_mul_right N C₀))
  have hleC : CongruenceSubgroup.Gamma M ≤ Gamma1 C₀ :=
    (Gamma_le_Gamma1 M).trans (gamma1_le_of_dvd (dvd_mul_left C₀ N))
  have hP₁_weak : IsWeakForm (CongruenceSubgroup.Gamma M) (12 * r) ((F₁ : ℍ → ℂ) * H) :=
    hkwr ▸ ((ModularFormClass.isWeakForm (Γ := Gamma1 N) F₁).mono hleN).mul
      ((ModularFormClass.isWeakForm (Γ := Gamma1 C₀) H).mono hleC)
  have hP₂_weak : IsWeakForm (CongruenceSubgroup.Gamma M) (12 * r) ((F₂ : ℍ → ℂ) * H) :=
    hkwr ▸ ((ModularFormClass.isWeakForm (Γ := Gamma1 N) F₂).mono hleN).mul
      ((ModularFormClass.isWeakForm (Γ := Gamma1 C₀) H).mono hleC)
  obtain ⟨g, hg_weak, hg_slash⟩ := hP₁_weak.exists_laurentQExpansion_slash_eq_mapRingHom τ hτ
  have hqM_expand {D : ℕ} [NeZero D] (hD : D ∣ M) {l : ℤ}
      (u : _root_.ModularForm ((Gamma1 D).map (mapGL ℝ)) l) :
      UpperHalfPlane.laurentQExpansion M (u : ℍ → ℂ) =
        HahnSeries.ofPowerSeries ℤ ℂ
          (PowerSeries.expand M (NeZero.ne M) (qExpansion 1 (u : ℍ → ℂ))) := by
    have hana : AnalyticAt ℂ (cuspFunction M (u : ℍ → ℂ)) 0 := by
      simpa using analyticAt_slash_Gamma_of_Gamma1_dvd hD u 1
    rw [UpperHalfPlane.laurentQExpansion_of_analyticAt hana]
    congr 1
    simpa using TauCeti.qExpansion_nat_mul one_ne_zero hM_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex u
        (TauCeti.one_mem_strictPeriods_Gamma1_map D))
      (ModularFormClass.analyticAt_cuspFunction_zero u one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map D))
  have hmap_expand (P : PowerSeries ℂ) :
      PowerSeries.map τ.toRingHom (PowerSeries.expand M (NeZero.ne M) P) =
        PowerSeries.expand M (NeZero.ne M) (PowerSeries.map τ.toRingHom P) := by
    ext n; simp [PowerSeries.coeff_map, PowerSeries.coeff_expand]
  have hLM_F : UpperHalfPlane.laurentQExpansion M (F₂ : ℍ → ℂ) =
      HahnSeries.mapRingHom τ.toRingHom (UpperHalfPlane.laurentQExpansion M (F₁ : ℍ → ℂ)) := by
    rw [hqM_expand (dvd_mul_right N C₀) F₂, hqM_expand (dvd_mul_right N C₀) F₁,
      HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries, hmap_expand, hFq]
  have hLM_H : UpperHalfPlane.laurentQExpansion M (H : ℍ → ℂ) =
      HahnSeries.mapRingHom τ.toRingHom (UpperHalfPlane.laurentQExpansion M (H : ℍ → ℂ)) := by
    rw [hqM_expand (dvd_mul_left C₀ N) H, HahnSeries.mapRingHom_apply,
      HahnSeries.map_ofPowerSeries, hmap_expand, ← hHq]
  have hanF₁ (σ : SL(2, ℤ)) := analyticAt_slash_Gamma_of_Gamma1_dvd (M := M) (dvd_mul_right N C₀) F₁ σ
  have hanF₂ (σ : SL(2, ℤ)) := analyticAt_slash_Gamma_of_Gamma1_dvd (M := M) (dvd_mul_right N C₀) F₂ σ
  have hanH (σ : SL(2, ℤ)) := analyticAt_slash_Gamma_of_Gamma1_dvd (M := M) (dvd_mul_left C₀ N) H σ
  have hL_eq : UpperHalfPlane.laurentQExpansion M g =
      UpperHalfPlane.laurentQExpansion M ((F₂ : ℍ → ℂ) * H) := by
    have h1 := hg_slash 1 1 (by simp)
    rw [SlashAction.slash_one, SlashAction.slash_one] at h1
    rw [h1,
      UpperHalfPlane.laurentQExpansion_mul
        (by simpa only [SlashAction.slash_one] using (hanF₁ 1).meromorphicAt)
        (by simpa only [SlashAction.slash_one] using (hanH 1).meromorphicAt),
      UpperHalfPlane.laurentQExpansion_mul
        (by simpa only [SlashAction.slash_one] using (hanF₂ 1).meromorphicAt)
        (by simpa only [SlashAction.slash_one] using (hanH 1).meromorphicAt),
      map_mul, ← RingEquiv.toRingHom_eq_coe, ← hLM_F, ← hLM_H]
  have hg_eq : g = (F₂ : ℍ → ℂ) * H :=
    eq_of_mdiff_of_eventuallyEq_atImInfty hg_weak.mdifferentiable hP₂_weak.mdifferentiable <| by
      simpa using (UpperHalfPlane.laurentQExpansion_eq_laurentQExpansion_iff
        (Nat.cast_pos.mpr hM_pos)
        (by simpa [strictLevel_Gamma] using periodic_slash_comp_ofComplex hg_weak.slash_eq 1)
        (by simpa [strictLevel_Gamma] using periodic_slash_comp_ofComplex hP₂_weak.slash_eq 1)
        (by simpa [strictLevel_Gamma] using hg_weak.meromorphicAt_cuspFunction_slash 1)
        (by simpa [strictLevel_Gamma] using hP₂_weak.meromorphicAt_cuspFunction_slash 1)).mp hL_eq
  have hHγ : ((H : ℍ → ℂ) ∣[w] γ) = H :=
    (_root_.ModularForm.SL_slash _ _).trans
      (H.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hγC))
  have hHγ' : ((H : ℍ → ℂ) ∣[w] γ') = H :=
    (_root_.ModularForm.SL_slash _ _).trans
      (H.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hγ'C))
  have hsl := hg_slash γ γ' htw
  rw [hg_eq, ← hkwr, _root_.ModularForm.mul_slash_SL2, _root_.ModularForm.mul_slash_SL2,
    hHγ, hHγ',
    UpperHalfPlane.laurentQExpansion_mul (hanF₂ γ).meromorphicAt
      (by simpa only [SlashAction.slash_one] using (hanH 1).meromorphicAt),
    UpperHalfPlane.laurentQExpansion_mul (hanF₁ γ').meromorphicAt
      (by simpa only [SlashAction.slash_one] using (hanH 1).meromorphicAt),
    map_mul, ← RingEquiv.toRingHom_eq_coe, ← hLM_H] at hsl
  have hLH_ne : UpperHalfPlane.laurentQExpansion M (H : ℍ → ℂ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun S : LaurentSeries ℂ ↦ S.coeff ((M * 0 : ℕ) : ℤ))
      ((hqM_expand (dvd_mul_left C₀ N) H).symm.trans h0)
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_expand_mul, hH0] at hc
    exact one_ne_zero hc
  exact mul_right_cancel₀ hLH_ne hsl

lemma rat_exists_shiftForm_twelve {k : ℤ} (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 ℚ))⁰) :
    ∃ (C₀ : ℕ) (_ : NeZero C₀) (r : ℤ)
      (H : _root_.ModularForm ((Gamma1 C₀).map (mapGL ℝ)) (12 * r - k)),
      Nat.Coprime (Ideal.absNorm 𝔫.1) C₀ ∧
      (qExpansion 1 H).coeff 0 = 1 ∧
      ∀ τ : ℂ ≃+* ℂ, qExpansion 1 H = PowerSeries.map τ.toRingHom (qExpansion 1 H) := by
  let r : ℤ := k + 1
  let w : ℤ := 12 * r - k
  have hw4 : 4 ≤ w := by dsimp only [w, r]; omega
  rcases Int.even_or_odd k with hke | hko
  · have hwe : Even w := (show Even (12 * r) from ⟨6 * r, by ring⟩).sub hke
    obtain ⟨H_sh, hHc, hHconst, hHmap, -⟩ :=
      exists_eisensteinShiftOne_char ratDefaultPolData hw4 hwe
    let C₀ := Ideal.absNorm (1 : (Ideal (𝓞 ℚ))⁰).1
    have hC1 : C₀ = 1 := by simp [C₀, Ideal.one_eq_top]
    have hne : NeZero C₀ := ⟨by omega⟩
    let H := ratAdelicToClassicalMF hHc.1
    refine ⟨C₀, hne, r, H, by rw [hC1]; exact Nat.coprime_one_right _, ?_, fun τ ↦ ?_⟩
    · have hp := (rat_qExp_of_classical H).1
      rw [ratFunToAdelic_ratAdelicToClassicalMF hHc.1] at hp
      exact hp.symm.trans (congrFun hHconst 1)
    · exact rat_qExpansion_one_eq_map_of_qExp_eq hHc.1 hHc.1 τ (hHmap τ).symm
  · have hwo : Odd w := (show Even (12 * r) from ⟨6 * r, by ring⟩).sub_odd hko
    obtain ⟨c, hcop_c⟩ := exists_oddQuadShiftChar_coprime 𝔫
    obtain ⟨H_sh, hHc, hHconst, hHmap, -⟩ :=
      exists_eisensteinShiftOdd_char ratDefaultPolData (by omega) hwo c
    let C₀ := Ideal.absNorm c.𝔠.1
    have hne : NeZero C₀ := ⟨absNorm_ne_zero_of_mem c.𝔠⟩
    let H := ratAdelicToClassicalMF hHc.1
    refine ⟨C₀, hne, r, H, rat_coprime_absNorm_of_isCoprime hcop_c, ?_, fun τ ↦ ?_⟩
    · have hp := (rat_qExp_of_classical H).1
      rw [ratFunToAdelic_ratAdelicToClassicalMF hHc.1] at hp
      exact hp.symm.trans (congrFun hHconst 1)
    · exact rat_qExpansion_one_eq_map_of_qExp_eq hHc.1 hHc.1 τ (hHmap τ).symm

end AutCHelpers

end Lib.HilbertModularForms.Silliman.DegreeOne
