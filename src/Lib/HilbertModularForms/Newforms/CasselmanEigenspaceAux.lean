module

public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.HilbertModularForms.Hecke.Commutative
import Lib.HilbertModularForms.Newforms.Decomposition
import Lib.HilbertModularForms.Newforms.LocalCentralChar
import Lib.HilbertModularForms.Newforms.StrongMultiplicityOne
import Lib.HilbertModularForms.Newforms.UOperator
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Auxiliary lemmas for away-from-`𝔭` newform decomposition on `localSubrep 𝔭 f`

Defines `awayIdele` and `levelRaiseAway` (explicitly `= 1` at `𝔭`, hence literally commuting with
`singlePlaceGL 𝔭`), and establishes linear independence of `levelRaise`, divisor splitting at `𝔭`,
good-Hecke membership in `oldSpanOfNewform`, preservation of good-Hecke eigenvalues on
`localSubrep 𝔭 f`, and `U_𝔭`-stability / 1-dim eigenspace on the `𝔭`-power oldspan `M_𝔭`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Finite idele matching `idealIdele (FractionalIdeal.mk0 F 𝔡)` at every place `v ≠ 𝔭` and equal
to `1` at `𝔭`. -/
def awayIdele (𝔭 : HeightOneSpectrum (𝓞 F)) (𝔡 : (Ideal (𝓞 F))⁰) : 𝔸ᶠ[𝓞 F, F]ˣ := by
  classical
  let x := idealIdele (FractionalIdeal.mk0 F 𝔡)
  let f : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F :=
    fun v ↦ if v = 𝔭 then 1 else (x : 𝔸ᶠ[𝓞 F, F]) v
  have hfin_ne : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, v ≠ 𝔭 :=
    Filter.eventually_cofinite.mpr (by simp)
  let b : 𝔸ᶠ[𝓞 F, F] := ⟨f, by
    filter_upwards [(x : 𝔸ᶠ[𝓞 F, F]).2, hfin_ne] with v hv hne
    change (if v = 𝔭 then 1 else (x : 𝔸ᶠ[𝓞 F, F]) v) ∈ v.adicCompletionIntegers F
    rw [ite_eq_right hne]; exact hv⟩
  have hb : IsUnit b := isUnit_iff.mpr
    ⟨fun v ↦ by
      change f v ≠ 0
      by_cases hv : v = 𝔭 <;> simp [f, hv, coe_units_apply_ne_zero x v],
     by
      filter_upwards [(isUnit_iff.mp x.isUnit).2, hfin_ne] with v hv hne
      change Valued.v (f v) = 1
      simpa [f, hne] using hv⟩
  exact hb.unit

/-- Away-from-`𝔭` level-raising operator equal to `levelRaise k 𝔡` on cusp forms (when `𝔭 ∤ 𝔡`)
and literally commuting with `rightTranslate (singlePlaceGL 𝔭 x)` for all `x ∈ GL₂(F_𝔭)`. -/
def levelRaiseAway (k : ℤ) (𝔭 : HeightOneSpectrum (𝓞 F)) (𝔡 : (Ideal (𝓞 F))⁰) :
    AdelicFn F →ₗ[ℂ] AdelicFn F :=
  (((Ideal.absNorm 𝔡.1 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) •
    rightTranslate (diagGL (awayIdele 𝔭 𝔡)⁻¹ 1)

omit [NumberField.IsTotallyReal F] in
private lemma awayIdele_apply_self (𝔭 : HeightOneSpectrum (𝓞 F)) (𝔡 : (Ideal (𝓞 F))⁰) :
    ((awayIdele 𝔭 𝔡 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) 𝔭 = 1 := by
  classical change (if 𝔭 = 𝔭 then (1 : 𝔭.adicCompletion F) else _) = 1; simp

omit [NumberField.IsTotallyReal F] in
private lemma awayIdele_apply_ne (𝔭 : HeightOneSpectrum (𝓞 F)) (𝔡 : (Ideal (𝓞 F))⁰)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ≠ 𝔭) :
    ((awayIdele 𝔭 𝔡 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = ((idealIdele (FractionalIdeal.mk0 F 𝔡) : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v := by
  classical change (if v = 𝔭 then (1 : v.adicCompletion F) else _) = _; rw [ite_eq_right hv]

theorem levelRaiseAway_comm_singlePlace (k : ℤ) (𝔭 : HeightOneSpectrum (𝓞 F))
    (𝔡 : (Ideal (𝓞 F))⁰) (x : GL (Fin 2) (New.LocField 𝔭)) (w : AdelicFn F) :
    levelRaiseAway k 𝔭 𝔡 (rightTranslate (singlePlaceGL 𝔭 x) w) =
      rightTranslate (singlePlaceGL 𝔭 x) (levelRaiseAway k 𝔭 𝔡 w) := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hinv_self : (((awayIdele 𝔭 𝔡)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) 𝔭 = 1 := by
    have h := congrArg (fun a : 𝔸ᶠ[𝓞 F, F] ↦ a 𝔭) (Units.inv_mul (awayIdele 𝔭 𝔡)); rwa [FiniteAdeleRing.mul_apply, awayIdele_apply_self, mul_one] at h
  have hcomm : diagGL (awayIdele 𝔭 𝔡)⁻¹ 1 * singlePlaceGL 𝔭 x = singlePlaceGL 𝔭 x * diagGL (awayIdele 𝔭 𝔡)⁻¹ 1 := by
    apply Units.ext; apply Matrix.ext; intro i j; apply FiniteAdeleRing.ext F; intro v
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply]
    by_cases hv : v = 𝔭
    · subst hv; fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, hinv_self]
    · fin_cases i <;> fin_cases j <;> simp [singlePlaceGL_apply_ne 𝔭 x _ _ hv]
  rw [levelRaiseAway, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]; congr 1; ext z y; simp [rightTranslate, mul_assoc, hcomm]

theorem levelRaiseAway_eq_levelRaise {k : ℤ} {𝔪 𝔡 : (Ideal (𝓞 F))⁰}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hcop : ¬ 𝔭.asIdeal ∣ 𝔡.1)
    {h : AdelicFn F} (hh : h ∈ invariantSubmodule (K1 𝔪)) :
    levelRaiseAway k 𝔭 𝔡 h = levelRaise k 𝔡 h := by
  let x := idealIdele (FractionalIdeal.mk0 F 𝔡); let y := awayIdele 𝔭 𝔡; let u := x * y⁻¹
  have hy_inv_self : ((y⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) 𝔭 = 1 := by
    have h1 := congrArg (fun a : 𝔸ᶠ[𝓞 F, F] ↦ a 𝔭) (Units.inv_mul y); rwa [FiniteAdeleRing.mul_apply, awayIdele_apply_self, mul_one] at h1
  have hy_inv_ne : ∀ {v : HeightOneSpectrum (𝓞 F)}, v ≠ 𝔭 → ((y⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * ((x : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := fun hv ↦ by
    rw [← awayIdele_apply_ne 𝔭 𝔡 hv, ← FiniteAdeleRing.mul_apply, ← Units.val_mul, inv_mul_cancel]; rfl
  have hx_val : Valued.v (((x : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) 𝔭) = 1 := by
    have hord : adicOrd x 𝔭 = 0 := by
      rw [← count_coe_toFractionalIdeal, toFractionalIdeal_idealIdele, FractionalIdeal.coe_mk0]
      exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔡.2)).mpr hcop
    rw [adicOrd_def, neg_eq_zero] at hord
    rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero x 𝔭)), hord, WithZero.exp_zero]
  have hu : u ∈ integralUnits (𝓞 F) F := by
    rw [mem_integralUnits_iff_val_mem_and_inv_mem, mem_integralAdeles, mem_integralAdeles]
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩ <;> rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    · by_cases hv : v = 𝔭
      · subst hv; simp [u, hy_inv_self, hx_val]
      · dsimp only [u]; rw [Units.val_mul, FiniteAdeleRing.mul_apply, mul_comm, hy_inv_ne hv, map_one]
    · by_cases hv : v = 𝔭
      · subst hv; rw [valued_coe_units_inv_apply]; simp [u, hy_inv_self, hx_val]
      · rw [show u⁻¹ = y * x⁻¹ from (mul_inv_rev x y⁻¹).trans (by rw [inv_inv]), Units.val_mul,
          FiniteAdeleRing.mul_apply, awayIdele_apply_ne 𝔭 𝔡 hv, ← FiniteAdeleRing.mul_apply, ← Units.val_mul, mul_inv_cancel]; simp
  have hdiag : diagGL u 1 ∈ K1 𝔪 := diagGL_mem_K1_of_mem_integralUnits 𝔪 hu
  have hmul : diagGL y⁻¹ 1 = diagGL x⁻¹ 1 * diagGL u 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, Matrix.mul_apply, Fin.sum_univ_two, u]
  have hfix : rightTranslate (diagGL u 1) h = h := by ext a b; exact mem_invariantSubmodule_iff.mp hh _ hdiag a b
  rw [levelRaiseAway, levelRaise, LinearMap.smul_apply, LinearMap.smul_apply]; congr 1; ext z w
  change rightTranslate (diagGL y⁻¹ 1) h z w = rightTranslate (diagGL x⁻¹ 1) h z w
  rw [hmul, show rightTranslate (diagGL x⁻¹ 1 * diagGL u 1) h = rightTranslate (diagGL x⁻¹ 1) (rightTranslate (diagGL u 1) h) by ext a b; simp [rightTranslate, mul_assoc], hfix]

theorem linearIndependent_levelRaise (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k)
    {𝔫 𝔪 : (Ideal (𝓞 F))⁰} (hdiv : 𝔪.1 ∣ 𝔫.1) {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ}
    {g : AdelicFn F} (hg : IsNormalizedNewform P k 𝔪 χ₀ g) :
    LinearIndependent ℂ (fun d : {𝔡 : (Ideal (𝓞 F))⁰ // (𝔪 * 𝔡).1 ∣ 𝔫.1} ↦ levelRaise k d.1 g) := by
  classical
  let _ := hk; let _ := hdiv
  have hgM : g ∈ ModularForms k (K1 𝔪) := (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg.1).1
  have hhol : ∀ d : {𝔡 : (Ideal (𝓞 F))⁰ // (𝔪 * 𝔡).1 ∣ 𝔫.1}, levelRaise k d.1 g ∈ holomorphicSubmodule :=
    fun d ↦ ModularForms_le_holomorphic k (K1 (𝔪 * d.1)) (levelRaise_mem hgM)
  rw [linearIndependent_iff']; intro s c hc i hi; by_contra hci
  obtain ⟨d₀, hd₀t, hd₀min⟩ := Finset.exists_min_image (s.filter fun d ↦ c d ≠ 0) (fun d ↦ Ideal.absNorm d.1.1) ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  have hsum_mem : ∑ d ∈ s, c d • levelRaise k d.1 g ∈ holomorphicSubmodule := holomorphicSubmodule.sum_mem fun d _ ↦ holomorphicSubmodule.smul_mem _ (hhol d)
  have hq_sum : ∑ d ∈ s, c d • qExp P k (levelRaise k d.1 g) = 0 := by
    have h1 := congrArg (qExpLinear P k) (show (⟨∑ d ∈ s, c d • levelRaise k d.1 g, hsum_mem⟩ : holomorphicSubmodule) = ∑ d ∈ s, c d • ⟨levelRaise k d.1 g, hhol d⟩ by ext; simp)
    rw [map_sum] at h1; simp only [map_smul] at h1
    exact h1.symm.trans (by change qExp P k (∑ d ∈ s, c d • levelRaise k d.1 g) = 0; rw [hc]; exact (qExpLinear P k).map_zero)
  have hcoeff := congrArg (fun q : QExpansion F ℂ ↦ q.coeff d₀.1) hq_sum
  simp only [QExpansion.coeff, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.fst_zero, Pi.zero_apply] at hcoeff
  change ∑ d ∈ s, c d * (qExp P k (levelRaise k d.1 g)).coeff d₀.1 = 0 at hcoeff
  have hterm0 : ∀ d ∈ s, d ≠ d₀ → c d * (qExp P k (levelRaise k d.1 g)).coeff d₀.1 = 0 := fun d hd hne ↦ by
    by_cases hcd : c d = 0
    · simp [hcd]
    · have hndvd : ¬ d.1.1 ∣ d₀.1.1 := fun hdvd ↦ by
        let r := idealDiv d₀.1 d.1; have hsp : d₀.1 = d.1 * r := idealDiv_spec hdvd
        have hr1 : 1 < Ideal.absNorm r.1 := by
          have := Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := r.1)).not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero r.2))
          have := (Ideal.absNorm_eq_one_iff (I := r.1)).not.mpr fun ht ↦ hne (Subtype.ext (Subtype.ext (by rw [congrArg Subtype.val hsp, Submonoid.coe_mul, ht, Ideal.mul_top])))
          omega
        have hd_pos : 0 < Ideal.absNorm d.1.1 := Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := d.1.1)).not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero d.1.2))
        have hlt : Ideal.absNorm d.1.1 < Ideal.absNorm d₀.1.1 := by rw [hsp, Submonoid.coe_mul, map_mul]; exact lt_mul_of_one_lt_right hd_pos hr1
        have := hd₀min d (Finset.mem_filter.mpr ⟨hd, hcd⟩); omega
      rw [qExp_levelRaise P hgM]; simp [levelRaiseQ, QExpansion.coeff, hndvd]
  have hd0_coeff : (qExp P k (levelRaise k d₀.1 g)).coeff d₀.1 = 1 := by
    rw [qExp_levelRaise P hgM]
    have hid : idealDiv d₀.1 d₀.1 = 1 := Subtype.ext <| mul_left_cancel₀ (nonZeroDivisors.ne_zero d₀.1.2) (by rw [← Submonoid.coe_mul, ← idealDiv_spec (dvd_refl d₀.1.1), Submonoid.coe_one, mul_one])
    simp only [levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff, dvd_refl, ↓reduceIte, hid]; exact hg.2.1
  rw [Finset.sum_eq_single d₀ hterm0 (fun h ↦ absurd (Finset.mem_filter.mp hd₀t).1 h), hd0_coeff, mul_one] at hcoeff
  exact (Finset.mem_filter.mp hd₀t).2 hcoeff

theorem split_divisor_at_prime (𝔭 : HeightOneSpectrum (𝓞 F)) (𝔡 : (Ideal (𝓞 F))⁰) :
    ∃ (𝔡' : (Ideal (𝓞 F))⁰) (j : ℕ), ¬ 𝔭.asIdeal ∣ 𝔡'.1 ∧ 𝔡 = 𝔡' * primeIdeal0 𝔭 ^ j := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hmain : ∀ N : ℕ, ∀ d : (Ideal (𝓞 F))⁰, Ideal.absNorm d.1 = N → ∃ (d' : (Ideal (𝓞 F))⁰) (j : ℕ), ¬ 𝔭.asIdeal ∣ d'.1 ∧ d = d' * primeIdeal0 𝔭 ^ j := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro d rfl; by_cases hdiv : 𝔭.asIdeal ∣ d.1
      · let d₁ := idealDiv d (primeIdeal0 𝔭); have hsp : d = primeIdeal0 𝔭 * d₁ := idealDiv_spec hdiv
        have hp_gt1 : 1 < Ideal.absNorm 𝔭.asIdeal := by have := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot); have := Ideal.absNorm_eq_one_iff.not.mpr 𝔭.isPrime.ne_top; omega
        have hd1_pos : 0 < Ideal.absNorm d₁.1 := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero d₁.2))
        have hlt : Ideal.absNorm d₁.1 < Ideal.absNorm d.1 := by rw [hsp, Submonoid.coe_mul, map_mul, primeIdeal0_val]; exact lt_mul_of_one_lt_left hd1_pos hp_gt1
        obtain ⟨d', j, hnd, heq⟩ := ih (Ideal.absNorm d₁.1) hlt d₁ rfl; exact ⟨d', j + 1, hnd, by rw [hsp, heq, pow_succ]; ac_rfl⟩
      · exact ⟨d, 0, hdiv, by simp⟩
  exact hmain (Ideal.absNorm 𝔡.1) 𝔡 rfl

omit [NumberField.IsTotallyReal F] in
private lemma exists_sum_of_mem_iSup {ι : Type*} [Fintype ι] (V : ι → Submodule ℂ (AdelicFn F))
    {x : AdelicFn F} (hx : x ∈ ⨆ i, V i) : ∃ c : ι → AdelicFn F, (∀ i, c i ∈ V i) ∧ ∑ i, c i = x := by
  classical
  have hx' : x ∈ Submodule.span ℂ (⋃ i, (V i : Set (AdelicFn F))) :=
    (iSup_le (fun i ↦ show V i ≤ Submodule.span ℂ (⋃ i, (V i : Set (AdelicFn F))) from fun y hy ↦ Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, hy⟩))) hx
  refine Submodule.span_induction (p := fun y _ ↦ ∃ c : ι → AdelicFn F, (∀ i, c i ∈ V i) ∧ ∑ i, c i = y)
    (fun y hy ↦ ?_) ⟨0, fun i ↦ (V i).zero_mem, by simp⟩
    (fun _ _ _ _ ⟨cx, hcx, hxs⟩ ⟨cy, hcy, hys⟩ ↦ ⟨cx + cy, fun i ↦ (V i).add_mem (hcx i) (hcy i), by simp [Finset.sum_add_distrib, hxs, hys]⟩)
    (fun a _ _ ⟨cx, hcx, hxs⟩ ↦ ⟨fun i ↦ a • cx i, fun i ↦ (V i).smul_mem a (hcx i), by rw [← Finset.smul_sum, hxs]⟩) hx'
  rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
  exact ⟨Function.update 0 i y, fun j ↦ if hij : j = i then by subst hij; simpa using hi else by simp [hij, (V j).zero_mem],
    by rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp⟩

omit [NumberField.IsTotallyReal F] in
private lemma char_comp_eq_of_common_pullback' {𝔫 𝔪₁ 𝔪₂ : (Ideal (𝓞 F))⁰}
    (h₁ : 𝔪₁.1 ∣ 𝔫.1) (h₂ : 𝔪₂.1 ∣ 𝔫.1) {χ₁ : NarrowRayClassGroup 𝔪₁ →* ℂˣ} {χ₂ : NarrowRayClassGroup 𝔪₂ →* ℂˣ}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} (hχ₁ : χ₁.comp (narrowClassMap h₁) = χ) (hχ₂ : χ₂.comp (narrowClassMap h₂) = χ) :
    χ₁.comp (narrowClassMap (𝔫 := 𝔪₁ * 𝔪₂) (dvd_mul_right 𝔪₁.1 𝔪₂.1)) = χ₂.comp (narrowClassMap (𝔫 := 𝔪₁ * 𝔪₂) (dvd_mul_left 𝔪₂.1 𝔪₁.1)) := by
  let 𝔏 := (𝔪₁ * 𝔪₂) * 𝔫; refine MonoidHom.ext fun c ↦ ?_
  obtain ⟨y, rfl⟩ := classMap_surjective (Modulus.dvd_iff.mpr ⟨dvd_mul_right (𝔪₁ * 𝔪₂).1 𝔫.1, Finset.Subset.refl _⟩ : narrowRayModulus (𝔪₁ * 𝔪₂) ∣ narrowRayModulus 𝔏) c
  have hstep : ∀ {𝔪 : (Ideal (𝓞 F))⁰} (hm : 𝔪.1 ∣ 𝔫.1) (hm' : 𝔪.1 ∣ (𝔪₁ * 𝔪₂).1) {ψ : NarrowRayClassGroup 𝔪 →* ℂˣ},
      ψ.comp (narrowClassMap hm) = χ → (ψ.comp (narrowClassMap hm')) (narrowClassMap (𝔫 := 𝔏) (dvd_mul_right _ _) y) = χ (narrowClassMap (𝔫 := 𝔏) (dvd_mul_left 𝔫.1 (𝔪₁ * 𝔪₂).1) y) := fun hm hm' ψ hψ ↦ by
    rw [← hψ]; simp only [MonoidHom.comp_apply, narrowClassMap]; congr 1; exact (DFunLike.congr_fun (classMap_comp_classMap _ _) y).trans (DFunLike.congr_fun (classMap_comp_classMap _ _) y).symm
  exact (hstep h₁ _ hχ₁).trans (hstep h₂ _ hχ₂).symm

theorem mem_oldSpanOfNewform_of_goodHecke (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ) (hf0 : f ≠ 0)
    (heig : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → ∃ a : ℂ, heckeT k 𝔫 (primeIdeal0 v) f = a • f) :
    ∃ (𝔪 : (Ideal (𝓞 F))⁰) (hdiv : 𝔪.1 ∣ 𝔫.1) (χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ) (g : AdelicFn F),
      IsNormalizedNewform P k 𝔪 χ₀ g ∧ ψ = χ₀.comp (narrowClassMap hdiv) ∧ f ∈ oldSpanOfNewform k 𝔫 𝔪 g ∧
      (∀ {𝔫' : (Ideal (𝓞 F))⁰} (hdiv' : 𝔪.1 ∣ 𝔫'.1) {h : AdelicFn F}, h ∈ CuspFormsChar k 𝔫' (χ₀.comp (narrowClassMap hdiv')) →
        (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫'.1 → heckeT k 𝔫' (primeIdeal0 v) h = (qExp P k g).coeff (primeIdeal0 v) • h) → h ∈ oldSpanOfNewform k 𝔫' 𝔪 g) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hcomp_eig : ∀ {𝔫' : (Ideal (𝓞 F))⁰} {χ' : NarrowRayClassGroup 𝔫' →* ℂˣ} {ι : Type} [Fintype ι] {𝔪 : ι → (Ideal (𝓞 F))⁰} {hdiv : ∀ i, (𝔪 i).1 ∣ 𝔫'.1}
      {χ₀ : ∀ i, NarrowRayClassGroup (𝔪 i) →* ℂˣ} {g : ι → AdelicFn F}, (∀ i, (χ₀ i).comp (narrowClassMap (hdiv i)) = χ') →
      (∀ i, IsNormalizedNewform P k (𝔪 i) (χ₀ i) (g i)) → (iSupIndep fun i ↦ oldSpanOfNewform k 𝔫' (𝔪 i) (g i)) →
      ∀ {c : ι → AdelicFn F}, (∀ i, c i ∈ oldSpanOfNewform k 𝔫' (𝔪 i) (g i)) → ∀ {v : HeightOneSpectrum (𝓞 F)}, ¬ v.asIdeal ∣ 𝔫'.1 → ∀ {a : ℂ},
      heckeT k 𝔫' (primeIdeal0 v) (∑ i, c i) = a • (∑ i, c i) → ∀ i, c i ≠ 0 → (qExp P k (g i)).coeff (primeIdeal0 v) = a := by
    intro 𝔫' χ' ι _ 𝔪 hdiv χ₀ g hχ hnew hind c hc v hv a he i hci
    have hsmul : ∀ j, heckeT k 𝔫' (primeIdeal0 v) (c j) = (qExp P k (g j)).coeff (primeIdeal0 v) • c j := fun j ↦ by
      suffices ∀ w ∈ oldSpanOfNewform k 𝔫' (𝔪 j) (g j), heckeT k 𝔫' (primeIdeal0 v) w = (qExp P k (g j)).coeff (primeIdeal0 v) • w from this (c j) (hc j)
      intro w hw; induction hw using Submodule.span_induction with
      | mem _ hx => rcases hx with ⟨𝔡, h𝔡, rfl⟩; rw [heckeT_levelRaise_eq hk1 (hdiv j) h𝔡 (hχ j) hv (hnew j).1
          (oldSpanOfNewform_le_CuspFormsChar (hdiv j) (hχ j) (hnew j).1 (Submodule.subset_span ⟨𝔡, h𝔡, rfl⟩)), (hnew j).2.2.1 v, map_smul]
      | zero => simp | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, smul_add] | smul r _ _ h1 => rw [map_smul, h1, smul_comm]
    let d : ι → AdelicFn F := fun j ↦ ((qExp P k (g j)).coeff (primeIdeal0 v) - a) • c j
    have hzero : ∑ j, d j = 0 := by
      have h1 : heckeT k 𝔫' (primeIdeal0 v) (∑ j, c j) - a • (∑ j, c j) = 0 := sub_eq_zero.mpr he
      rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1; exact (Finset.sum_congr rfl fun j _ ↦ by simp [d, hsmul j, sub_smul]).symm.trans h1
    have hmem : d i ∈ (oldSpanOfNewform k 𝔫' (𝔪 i) (g i)) ⊓ ⨆ (j) (_ : j ≠ i), oldSpanOfNewform k 𝔫' (𝔪 j) (g j) := by
      refine ⟨(oldSpanOfNewform k 𝔫' (𝔪 i) (g i)).smul_mem _ (hc i), ?_⟩
      have hneg : d i = -(∑ j ∈ Finset.univ.erase i, d j) := eq_neg_of_add_eq_zero_left <| by rwa [Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)]
      rw [hneg]; exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ Submodule.mem_iSup_of_mem j
        (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hj).1 ((oldSpanOfNewform k 𝔫' (𝔪 j) (g j)).smul_mem _ (hc j))))
    exact sub_eq_zero.mp ((smul_eq_zero.mp (Submodule.disjoint_def.mp (iSupIndep_def.mp hind i) _ hmem.1 hmem.2)).resolve_right hci)
  obtain ⟨ι, _, 𝔪, hdiv, χ₀, g, hχ, hnew, hinj, hind, hsup⟩ := directSumDecomp F P k hk 𝔫 ψ
  obtain ⟨c, hc, hcsum⟩ := exists_sum_of_mem_iSup (fun i ↦ oldSpanOfNewform k 𝔫 (𝔪 i) (g i)) (hsup.symm ▸ hf)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, c i₀ ≠ 0 := by by_contra h0; push Not at h0; exact hf0 (by rw [← hcsum]; exact Finset.sum_eq_zero fun i _ ↦ h0 i)
  have huniq : ∀ i : ι, i ≠ i₀ → c i = 0 := fun i hne ↦ by
    by_contra hci
    have hagree : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (qExp P k (g i)).coeff (primeIdeal0 v) = (qExp P k (g i₀)).coeff (primeIdeal0 v) := fun v hv ↦ by
      obtain ⟨a, ha⟩ := heig v hv; rw [← hcsum] at ha; exact (hcomp_eig hχ hnew hind hc hv ha i hci).trans (hcomp_eig hχ hnew hind hc hv ha i₀ hi₀).symm
    exact hinj i i₀ hne (strongMultiplicityOne_of_char_eq P hk (hnew i) (hnew i₀) (char_comp_eq_of_common_pullback' (hdiv i) (hdiv i₀) (hχ i) (hχ i₀))
      (narrowRayModulus 𝔫).support fun v hv ↦ hagree v fun hd ↦ hv ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hd)).2
  have hf_eq : f = c i₀ := by rw [← hcsum]; exact Finset.sum_eq_single i₀ (fun i _ hne ↦ huniq i hne) (fun h ↦ absurd (Finset.mem_univ _) h)
  refine ⟨𝔪 i₀, hdiv i₀, χ₀ i₀, g i₀, hnew i₀, (hχ i₀).symm, hf_eq ▸ hc i₀, ?_⟩
  intro 𝔫' hdiv' h hh_cusp hh_eig
  obtain ⟨ι', _, 𝔪', hdiv'', χ₀', g', hχ', hnew', _, hind', hsup'⟩ := directSumDecomp F P k hk 𝔫' ((χ₀ i₀).comp (narrowClassMap hdiv'))
  obtain ⟨c', hc', hcsum'⟩ := exists_sum_of_mem_iSup (fun j ↦ oldSpanOfNewform k 𝔫' (𝔪' j) (g' j)) (hsup'.symm ▸ hh_cusp)
  rw [← hcsum']; refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hcj : c' j = 0
  · simp [hcj, (oldSpanOfNewform k 𝔫' (𝔪 i₀) (g i₀)).zero_mem]
  · have hagree : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫'.1 → (qExp P k (g' j)).coeff (primeIdeal0 v) = (qExp P k (g i₀)).coeff (primeIdeal0 v) := fun v hv ↦ by
      have ha := hh_eig v hv; rw [← hcsum'] at ha; exact hcomp_eig hχ' hnew' hind' hc' hv ha j hcj
    have heq := strongMultiplicityOne_of_char_eq P hk (hnew' j) (hnew i₀) (char_comp_eq_of_common_pullback' (hdiv'' j) hdiv' (hχ' j) rfl)
      (narrowRayModulus 𝔫').support fun v hv ↦ hagree v fun hd ↦ hv ((Modulus.mem_support_iff (narrowRayModulus 𝔫') v).mpr hd)
    have hc'mem := hc' j; rwa [heq.1, heq.2] at hc'mem

theorem goodHecke_of_mem_localSubrep {k : ℤ} {𝔫 𝔫' : (Ideal (𝓞 F))⁰}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hdiv : 𝔫.1 ∣ 𝔫'.1) {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫))
    {a : HeightOneSpectrum (𝓞 F) → ℂ} (heig : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫'.1 → heckeT k 𝔫 (primeIdeal0 v) f = a v • f)
    {h : AdelicFn F} (hh_sub : h ∈ localSubrep 𝔭 f) (hh_cusp : h ∈ CuspForms k (K1 𝔫')) :
    ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫'.1 → v ≠ 𝔭 → heckeT k 𝔫' (primeIdeal0 v) h = a v • h := by
  classical
  intro v hv_ndvd hv_ne
  let 𝔮 := primeIdeal0 v; have h𝔮 : 𝔮.1.IsPrime := v.isPrime; have hp_eq : primePlace 𝔮 h𝔮 = v := HeightOneSpectrum.ext rfl
  have : Finite (𝓞 F ⧸ 𝔮.1) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot; let : Fintype (𝓞 F ⧸ 𝔮.1) := Fintype.ofFinite _
  let T : AdelicFn F →ₗ[ℂ] AdelicFn F := heckeNormFactor k 𝔮 • (∑ r : 𝓞 F ⧸ 𝔮.1, rightTranslate (heckeCosetRep 𝔮 h𝔮 r) + rightTranslate (heckeInfRep 𝔮 h𝔮))
  have hcomm_rep : ∀ (g : GL (Fin 2) (New.LocField 𝔭)) (x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      (∀ i j, (x : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 = if i = j then 1 else 0) →
      ∀ w : AdelicFn F, rightTranslate x (rightTranslate (singlePlaceGL 𝔭 g) w) = rightTranslate (singlePlaceGL 𝔭 g) (rightTranslate x w) := fun g x hx w ↦ by
    have hmul : x * singlePlaceGL 𝔭 g = singlePlaceGL 𝔭 g * x := by
      apply Units.ext; apply Matrix.ext; intro i j; apply FiniteAdeleRing.ext F; intro u
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply]
      by_cases hu : u = 𝔭
      · subst hu; fin_cases i <;> fin_cases j <;> simp [hx]
      · fin_cases i <;> fin_cases j <;> simp [singlePlaceGL_apply_ne 𝔭 g _ _ hu]
    ext z y; simp [rightTranslate, mul_assoc, hmul]
  have hT_comm : ∀ (g : GL (Fin 2) (New.LocField 𝔭)) (w : AdelicFn F), T (rightTranslate (singlePlaceGL 𝔭 g) w) = rightTranslate (singlePlaceGL 𝔭 g) (T w) := fun g w ↦ by
    have h1 : ∀ r, rightTranslate (heckeCosetRep 𝔮 h𝔮 r) (rightTranslate (singlePlaceGL 𝔭 g) w) = rightTranslate (singlePlaceGL 𝔭 g) (rightTranslate (heckeCosetRep 𝔮 h𝔮 r) w) := fun r ↦
      hcomm_rep g _ (fun i j ↦ by have h' := heckeCosetRep_apply_ne 𝔮 h𝔮 r (by rw [hp_eq]; exact hv_ne.symm) i j; fin_cases i <;> fin_cases j <;> simpa using h') w
    have h2 : rightTranslate (heckeInfRep 𝔮 h𝔮) (rightTranslate (singlePlaceGL 𝔭 g) w) = rightTranslate (singlePlaceGL 𝔭 g) (rightTranslate (heckeInfRep 𝔮 h𝔮) w) :=
      hcomm_rep g _ (fun i j ↦ by have h' := heckeInfRep_apply_ne 𝔮 h𝔮 (by rw [hp_eq]; exact hv_ne.symm) i j; fin_cases i <;> fin_cases j <;> simpa using h') w
    simp only [T, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply, map_smul, map_add, map_sum, h1, h2]
  have hTf : T f = a v • f := by have heq := heckeT_eq_sum_of_not_dvd k h𝔮 (fun hd ↦ hv_ndvd (dvd_trans hd hdiv)) hf.1.1.1.2; rw [heig v hv_ndvd] at heq; simpa [T] using heq.symm
  have hTh : ∀ w ∈ localSubrep 𝔭 f, T w = a v • w := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨g, rfl⟩; rw [hT_comm, hTf, map_smul]
    | zero => simp | add _ _ _ _ hx hy => rw [map_add, hx, hy, smul_add] | smul c _ _ hx => rw [map_smul, hx, smul_comm]
  rw [heckeT_eq_sum_of_not_dvd k h𝔮 hv_ndvd hh_cusp.1.1.1.2]; simpa [T] using hTh h hh_sub

theorem heckeU_M_props (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k)
    {𝔪 : (Ideal (𝓞 F))⁰} {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ} {g : AdelicFn F} (hg : IsNormalizedNewform P k 𝔪 χ₀ g)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (r : ℕ) (h𝔭₀ : 𝔭.asIdeal ∣ (𝔪 * primeIdeal0 𝔭 ^ r).1) :
    let 𝔫₀ := 𝔪 * primeIdeal0 𝔭 ^ r
    let M_𝔭 : Submodule ℂ (AdelicFn F) := Submodule.span ℂ (Set.range fun j : Fin (r + 1) ↦ levelRaise k (primeIdeal0 𝔭 ^ (j : ℕ)) g)
    (∀ w ∈ M_𝔭, heckeU k 𝔫₀ (primeIdeal0 𝔭) w ∈ M_𝔭) ∧
    (∀ lam : ℂ, lam ≠ 0 → ∀ v₁ v₂, v₁ ∈ M_𝔭 → v₂ ∈ M_𝔭 →
      heckeU k 𝔫₀ (primeIdeal0 𝔭) v₁ = lam • v₁ → heckeU k 𝔫₀ (primeIdeal0 𝔭) v₂ = lam • v₂ → v₁ ≠ 0 → ∃ c : ℂ, v₂ = c • v₁) := by
  classical
  have hk1 : 1 ≤ k := by omega
  let p₀ := primeIdeal0 𝔭; let 𝔫₀ := 𝔪 * p₀ ^ r; let U := heckeU k 𝔫₀ p₀
  let gen : Fin (r + 1) → AdelicFn F := fun j ↦ levelRaise k (p₀ ^ (j : ℕ)) g
  let M_𝔭 : Submodule ℂ (AdelicFn F) := Submodule.span ℂ (Set.range gen)
  have hgC := hg.1; have hgM : g ∈ ModularForms k (K1 𝔪) := (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hgC).1
  have hg_cusp : g ∈ CuspForms k (K1 𝔪) := CuspFormsChar_le_CuspForms k 𝔪 χ₀ hgC
  have hU_succ : ∀ j : Fin r, U (gen j.succ) = gen j.castSucc := fun j ↦ by
    have hmul_lr : levelRaise k (p₀ ^ (j.succ : ℕ)) g = levelRaise k p₀ (levelRaise k (p₀ ^ (j : ℕ)) g) := by
      have hb : levelRaise k (p₀ ^ (j : ℕ)) g ∈ ModularForms k (K1 (𝔪 * p₀ ^ (j : ℕ))) := levelRaise_mem hgM
      have hab : levelRaise k p₀ (levelRaise k (p₀ ^ (j : ℕ)) g) ∈ ModularForms k (K1 (𝔪 * (p₀ * p₀ ^ (j : ℕ)))) := by
        simpa [mul_assoc, mul_comm p₀ (p₀ ^ (j : ℕ))] using levelRaise_mem (𝔮 := p₀) hb
      rw [Fin.val_succ, pow_succ']; exact qExp_injOn P k _ (levelRaise_mem hgM) hab
        (by rw [qExp_levelRaise P hgM, qExp_levelRaise P hb, qExp_levelRaise P hgM, levelRaiseQ_comp])
    have hdiv_j : (𝔪 * p₀ ^ (j : ℕ)).1 ∣ (idealDiv 𝔫₀ p₀).1 := by
      have hmul : (p₀ * (𝔪 * p₀ ^ (j : ℕ))).1 ∣ 𝔫₀.1 := by rw [show p₀ * (𝔪 * p₀ ^ (j : ℕ)) = 𝔪 * p₀ ^ ((j : ℕ) + 1) by rw [pow_succ']; ac_rfl]; exact mul_dvd_mul_left 𝔪.1 (pow_dvd_pow p₀.1 (Nat.succ_le_of_lt j.isLt))
      exact (mul_dvd_mul_iff_left (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero p₀.2)).mp (by rwa [← Submonoid.coe_mul, ← Submonoid.coe_mul, ← idealDiv_spec h𝔭₀])
    have hj_cusp : gen j.castSucc ∈ CuspForms k (K1 (idealDiv 𝔫₀ p₀)) := ⟨ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd hdiv_j)) (levelRaise_mem_CuspForms hg_cusp).1, (levelRaise_mem_CuspForms hg_cusp).2⟩
    change heckeU k 𝔫₀ p₀ (levelRaise k (p₀ ^ (j.succ : ℕ)) g) = levelRaise k (p₀ ^ (j : ℕ)) g; rw [hmul_lr]; exact heckeU_levelRaise_self hk1 h𝔭₀ hj_cusp
  have hndvd_1 : ¬ 𝔭.asIdeal ∣ (1 : (Ideal (𝓞 F))⁰).1 := fun hd ↦ 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.le_of_dvd hd (by simp)) isUnit_one)
  let a𝔭 : ℂ := (qExp P k g).coeff p₀
  let β : ℂ := if 𝔭.asIdeal ∣ 𝔪.1 then 0 else charOnIdeal χ₀ 𝔭.asIdeal * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (k - 1).toNat
  let j₁ : Fin (r + 1) := ⟨min 1 r, Nat.lt_succ_of_le (min_le_right 1 r)⟩
  have hU0 : U (gen 0) = a𝔭 • gen 0 - β • gen j₁ := by
    by_cases h𝔭𝔪 : 𝔭.asIdeal ∣ 𝔪.1
    · simp only [β, h𝔭𝔪, ↓reduceIte, zero_smul, sub_zero]; change heckeU k 𝔫₀ p₀ (levelRaise k (p₀ ^ 0) g) = a𝔭 • levelRaise k (p₀ ^ 0) g
      rw [pow_zero, heckeU_levelRaise_coprime_of_dvd hk1 h𝔭₀ h𝔭𝔪 hndvd_1 (by simp) hgC, hg.2.2.1 𝔭, map_smul]
    · have hr : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ h𝔭𝔪 (by simpa [hr0] using h𝔭₀)
      have hj1_eq : gen j₁ = levelRaise k p₀ g := by simp only [gen, j₁, min_eq_left hr, pow_one]
      simp only [β, h𝔭𝔪, ↓reduceIte, hj1_eq]; change heckeU k 𝔫₀ p₀ (levelRaise k (p₀ ^ 0) g) = a𝔭 • levelRaise k (p₀ ^ 0) g - _ • levelRaise k p₀ g
      rw [pow_zero, heckeU_levelRaise_coprime_of_not_dvd hk1 h𝔭₀ h𝔭𝔪 hndvd_1 (by simp) hgC, hg.2.2.1 𝔭, map_smul, one_mul]
  have hstab : ∀ w ∈ M_𝔭, U w ∈ M_𝔭 := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨j, rfl⟩; by_cases hj0 : (j : ℕ) = 0
      · rw [show j = 0 from Fin.ext hj0, hU0]; exact M_𝔭.sub_mem (M_𝔭.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩)) (M_𝔭.smul_mem _ (Submodule.subset_span ⟨j₁, rfl⟩))
      · rw [show j = (⟨(j : ℕ) - 1, by omega⟩ : Fin r).succ from Fin.ext (by simp; omega), hU_succ]; exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp [M_𝔭.zero_mem] | add _ _ _ _ hx hy => rw [map_add]; exact M_𝔭.add_mem hx hy | smul c _ _ hx => rw [map_smul]; exact M_𝔭.smul_mem c hx
  have hli : LinearIndependent ℂ gen := by
    let φ : Fin (r + 1) → {𝔡 : (Ideal (𝓞 F))⁰ // (𝔪 * 𝔡).1 ∣ 𝔫₀.1} := fun j ↦ ⟨p₀ ^ (j : ℕ), mul_dvd_mul_left 𝔪.1 (pow_dvd_pow p₀.1 (Nat.le_of_lt_succ j.isLt))⟩
    refine (linearIndependent_levelRaise P hk (dvd_mul_right 𝔪.1 (p₀ ^ r).1) hg).comp φ fun a b h ↦ ?_
    have hp_gt1 : 1 < Ideal.absNorm 𝔭.asIdeal := by have := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot); have := Ideal.absNorm_eq_one_iff.not.mpr 𝔭.isPrime.ne_top; omega
    have hnorm : (Ideal.absNorm 𝔭.asIdeal) ^ (a : ℕ) = (Ideal.absNorm 𝔭.asIdeal) ^ (b : ℕ) := by
      simpa [φ, p₀, SubmonoidClass.coe_pow, map_pow, primeIdeal0_val] using congrArg (fun d : {𝔡 : (Ideal (𝓞 F))⁰ // (𝔪 * 𝔡).1 ∣ 𝔫₀.1} ↦ Ideal.absNorm d.1.1) h
    exact Fin.ext (Nat.pow_right_injective hp_gt1 hnorm)
  refine ⟨hstab, fun lam hlam v₁ v₂ hv₁ hv₂ he₁ he₂ hv₁0 ↦ ?_⟩
  have h1dim : ∀ v ∈ M_𝔭, U v = lam • v → ∃ c₀ : ℂ, v = c₀ • (gen 0 - (β / lam) • gen j₁) := fun v hv he ↦ by
    obtain ⟨c, rfl⟩ : ∃ c : Fin (r + 1) → ℂ, ∑ i, c i • gen i = v :=
      Submodule.span_induction (p := fun y _ ↦ ∃ c : Fin (r + 1) → ℂ, ∑ i, c i • gen i = y)
        (fun _ hy ↦ by rcases hy with ⟨i, rfl⟩; exact ⟨Function.update 0 i 1, by rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp⟩)
        ⟨0, by simp⟩ (fun _ _ _ _ ⟨cx, hxs⟩ ⟨cy, hys⟩ ↦ ⟨cx + cy, by simp [add_smul, Finset.sum_add_distrib, hxs, hys]⟩)
        (fun a _ _ ⟨cx, hxs⟩ ↦ ⟨fun i ↦ a * cx i, by simp_rw [mul_smul, ← Finset.smul_sum, hxs]⟩) hv
    let d : Fin (r + 1) → ℂ := fun j ↦ (if (j : ℕ) = 0 then c 0 * a𝔭 else 0) + (if (j : ℕ) = (j₁ : ℕ) then -(c 0 * β) else 0) + (if h : (j : ℕ) + 1 ≤ r then c ⟨(j : ℕ) + 1, by omega⟩ else 0)
    have hUv : U (∑ j : Fin (r + 1), c j • gen j) = ∑ j : Fin (r + 1), d j • gen j := by
      have hs0 : ∑ j : Fin (r + 1), (if (j : ℕ) = 0 then c 0 * a𝔭 else 0) • gen j = (c 0 * a𝔭) • gen 0 :=
        Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hs1 : ∑ j : Fin (r + 1), (if (j : ℕ) = (j₁ : ℕ) then -(c 0 * β) else 0) • gen j = -(c 0 * β) • gen j₁ := by
        rw [Finset.sum_eq_single j₁ (fun j _ hj ↦ by simp [show (j : ℕ) ≠ (j₁ : ℕ) from fun h ↦ hj (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      have hs2 : ∑ j : Fin (r + 1), (if h : (j : ℕ) + 1 ≤ r then c ⟨(j : ℕ) + 1, by omega⟩ else 0) • gen j = ∑ j : Fin r, c j.succ • gen j.castSucc := by
        rw [Fin.sum_univ_castSucc, dite_eq_right (fun h ↦ by simp at h), zero_smul, add_zero]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Nat.succ_le_of_lt j.isLt]; rfl
      rw [Fin.sum_univ_succ, map_add, map_smul, hU0, smul_sub, smul_smul, smul_smul, map_sum]
      simp_rw [map_smul, hU_succ, d, add_smul, Finset.sum_add_distrib]; rw [hs0, hs1, hs2, neg_smul, ← sub_eq_add_neg]
    have hcoeff : ∀ j : Fin (r + 1), d j = lam * c j := fun j ↦ sub_eq_zero.mp <| Fintype.linearIndependent_iff.mp hli
      (fun j ↦ d j - lam * c j) (by simp_rw [sub_smul, Finset.sum_sub_distrib, ← hUv, he, Finset.smul_sum, smul_smul, sub_self]) j
    have hzero_ge2 : ∀ n : ℕ, ∀ j : Fin (r + 1), 2 ≤ (j : ℕ) → r - n < (j : ℕ) → c j = 0 := by
      intro n; induction n with
      | zero => intro j _ hgt; omega
      | succ n ih =>
        intro j hj2 hgt; have hdj : d j = 0 := by
          have hj1_le : (j₁ : ℕ) ≤ 1 := min_le_left 1 r
          dsimp only [d]; rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_add, zero_add]
          split_ifs with hjr
          · exact ih ⟨(j : ℕ) + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          · rfl
        exact (mul_eq_zero.mp ((hcoeff j).symm.trans hdj)).resolve_left hlam
    refine ⟨c 0, ?_⟩
    by_cases hr0 : r = 0
    · subst hr0; have hβ0 : β = 0 := by simp [β, by simpa using h𝔭₀]
      simp [Fin.eq_zero, hβ0]
    · have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0; have hj1_val : (j₁ : ℕ) = 1 := min_eq_left hr
      have hc1 : c j₁ = -(c 0 * (β / lam)) := by
        have hd1 : d j₁ = -(c 0 * β) := by
          simp only [d, show (j₁ : ℕ) ≠ 0 by omega, ↓reduceIte, zero_add]
          split_ifs with h2r
          · rw [hzero_ge2 r ⟨(j₁ : ℕ) + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega), add_zero]
          · rw [add_zero]
        have heq1 : -(c 0 * β) = lam * c j₁ := hd1 ▸ hcoeff j₁; field_simp [hlam]; linear_combination -heq1
      rw [smul_sub, smul_smul, show c 0 * (β / lam) = -c j₁ by rw [hc1, neg_neg], neg_smul, sub_neg_eq_add, Fin.sum_univ_succ]
      congr 1; rw [Finset.sum_eq_single ⟨0, hr⟩ (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
      · rw [show (⟨0, hr⟩ : Fin r).succ = j₁ from Fin.ext (by simp [hj1_val])]
      · have hj2 : 2 ≤ ((j.succ : Fin (r + 1)) : ℕ) := by have : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h); rw [Fin.val_succ]; omega
        rw [hzero_ge2 r j.succ hj2 (by omega), zero_smul]
  obtain ⟨c₁, hc₁⟩ := h1dim v₁ hv₁ he₁; obtain ⟨c₂, hc₂⟩ := h1dim v₂ hv₂ he₂
  have hc₁0 : c₁ ≠ 0 := fun h0 ↦ hv₁0 (by simp [hc₁, h0])
  exact ⟨c₂ / c₁, by rw [hc₁, hc₂, smul_smul, div_mul_cancel₀ _ hc₁0]⟩

end Lib.HilbertModularForms
