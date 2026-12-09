module

public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.HilbertModularForms.Hecke.Commutative
import Lib.HilbertModularForms.Hecke.QExpCompat
import Lib.HilbertModularForms.Hecke.Stabilization
import Lib.HilbertModularForms.Newforms.NewSpace
import Mathlib.Tactic.TypeStar

/-!
# Action and annihilating polynomial of `U_𝔭` on oldclasses `oldSpanOfNewform`

Computes `heckeU k 𝔫 (primeIdeal0 𝔭)` on level-raised generators `levelRaise k 𝔡 f` of
`oldSpanOfNewform k 𝔫 𝔪 f`, distinguishing `𝔭 ∣ 𝔡` (`U_𝔭 (g | 𝔭) = g`) vs `¬ 𝔭 ∣ 𝔡` and
`𝔭 ∣ 𝔪` vs `¬ 𝔭 ∣ 𝔪`, and proves `heckeU_charpoly_on_oldSpan` matching
`HilbertNewformProp.heckeU_charpoly_on_oldSpan`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem CuspForms_antitone {k : ℤ} {K₁ K₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (h : K₁ ≤ K₂) :
    CuspForms (F := F) k K₂ ≤ CuspForms k K₁ :=
  fun _ hf ↦ ⟨ModularForms_antitone k h hf.1, hf.2⟩

private theorem levelRaise_mul' {k : ℤ} {𝔫 a b : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) :
    levelRaise k (a * b) f = levelRaise k a (levelRaise k b f) := by
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  have h1 : levelRaise k (a * b) f ∈ ModularForms k (K1 (𝔫 * (a * b))) := levelRaise_mem hf
  have h2 : levelRaise k a (levelRaise k b f) ∈ ModularForms k (K1 (𝔫 * (a * b))) := by
    rw [show 𝔫 * (a * b) = (𝔫 * b) * a by rw [mul_assoc, mul_comm a b]]
    exact levelRaise_mem (levelRaise_mem hf)
  refine qExp_injOn P k (𝔫 * (a * b)) h1 h2 ?_
  rw [qExp_levelRaise P hf, qExp_levelRaise P (levelRaise_mem hf), qExp_levelRaise P hf,
    levelRaiseQ_comp]

omit [NumberField.IsTotallyReal F] in
private theorem dvd_idealDiv_of_mul_dvd {𝔫 𝔮 𝔞 : (Ideal (𝓞 F))⁰}
    (h𝔮 : 𝔮.1 ∣ 𝔫.1) (h : (𝔮 * 𝔞).1 ∣ 𝔫.1) :
    𝔞.1 ∣ (idealDiv 𝔫 𝔮).1 := by
  have h' : 𝔮.1 * 𝔞.1 ∣ 𝔮.1 * (idealDiv 𝔫 𝔮).1 := by
    rw [← Submonoid.coe_mul, ← Submonoid.coe_mul, ← idealDiv_spec h𝔮]
    exact h
  exact (mul_dvd_mul_iff_left (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)).mp h'

omit [NumberField.IsTotallyReal F] in
private theorem mul_prime_dvd_of_not_dvd {𝔫 𝔞 : (Ideal (𝓞 F))⁰}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) (hndvd : ¬ 𝔭.asIdeal ∣ 𝔞.1)
    (h𝔞 : 𝔞.1 ∣ 𝔫.1) : (𝔞 * primeIdeal0 𝔭).1 ∣ 𝔫.1 := by
  have hcop : IsCoprime 𝔞.1 𝔭.asIdeal := by
    rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
    by_contra htop
    exact hndvd (Ideal.dvd_iff_le.mpr
      (le_sup_right.trans ((𝔭.isPrime.isMaximal 𝔭.ne_bot).eq_of_le htop le_sup_left).ge))
  exact hcop.mul_dvd h𝔞 h𝔭

omit [NumberField.IsTotallyReal F] in
private theorem exponent_mul (a b : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (a * b)).exponent v =
      (narrowRayModulus a).exponent v + (narrowRayModulus b).exponent v := by
  simp only [Modulus.exponent_def, narrowRayModulus_finitePart, Submonoid.coe_mul, ← Associates.mk_mul_mk]
  exact Associates.count_mul
    (Associates.mk_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero a.2))
    (Associates.mk_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero b.2))
    v.associates_irreducible

omit [NumberField.IsTotallyReal F] in
private theorem exponent_primeIdeal0 (𝔭 : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (primeIdeal0 𝔭)).exponent 𝔭 = 1 := by
  simp only [Modulus.exponent_def, narrowRayModulus_finitePart, primeIdeal0_val]
  exact Associates.count_self 𝔭.associates_irreducible

omit [NumberField.IsTotallyReal F] in
private theorem exponent_eq_zero_iff_not_dvd {a : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)} :
    (narrowRayModulus a).exponent 𝔭 = 0 ↔ ¬ 𝔭.asIdeal ∣ a.1 := by
  rw [← not_iff_not, not_not]
  change (narrowRayModulus a).exponent 𝔭 ≠ 0 ↔ 𝔭.asIdeal ∣ a.1
  rw [← Modulus.mem_support_iff_exponent_ne_zero, Modulus.mem_support_iff,
    narrowRayModulus_finitePart]

private theorem qExp_heckeU_eq_heckeQ (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) {g : AdelicFn F}
    (hg : g ∈ ModularForms k (K1 𝔫)) :
    qExp P k (heckeU k 𝔫 (primeIdeal0 𝔭) g) =
      heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) (primeIdeal0 𝔭) (qExp P k g) := by
  classical
  have hchar : charOnIdeal (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) 𝔭.asIdeal = 0 :=
    charOnIdeal_eq_zero_of_not_coprime _
      (not_mem_integralIdealsPrimeTo_of_dvd (𝔮 := primeIdeal0 𝔭) 𝔭.isPrime h𝔭)
  rw [qExp_heckeU_of_dvd P 𝔭.isPrime h𝔭 hg]
  ext <;> simp [heckeQ, hchar]

/-- For `𝔭 ∣ 𝔫`, `U_𝔭` is a left inverse to `levelRaise k (primeIdeal0 𝔭)` on
`CuspForms k (K1 (𝔫 / 𝔭))`. -/
theorem heckeU_levelRaise_self {k : ℤ} (hk : 1 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hdiv : 𝔭.asIdeal ∣ 𝔫.1) {g : AdelicFn F}
    (hg : g ∈ CuspForms k (K1 (idealDiv 𝔫 (primeIdeal0 𝔭)))) :
    heckeU k 𝔫 (primeIdeal0 𝔭) (levelRaise k (primeIdeal0 𝔭) g) = g := by
  let _ := hk
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  have hnl : idealDiv 𝔫 (primeIdeal0 𝔭) * primeIdeal0 𝔭 = 𝔫 :=
    (mul_comm _ _).trans (idealDiv_spec hdiv).symm
  have hlr : levelRaise k (primeIdeal0 𝔭) g ∈ ModularForms k (K1 𝔫) :=
    hnl ▸ levelRaise_mem hg.1
  have hg_mem : g ∈ ModularForms k (K1 𝔫) :=
    ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd (idealDiv_dvd_self hdiv))) hg.1
  refine qExp_injOn P k 𝔫 (heckeU_mem_ModularForms hlr) hg_mem ?_
  rw [qExp_heckeU_eq_heckeQ P hdiv hlr, qExp_levelRaise P hg.1]
  exact heckeQ_levelRaiseQ_self k 𝔭.isPrime hdiv 1 (qExp P k g)

/-- For `𝔭 ∣ 𝔫`, `¬ 𝔭 ∣ 𝔡`, and `(𝔪 * 𝔡) ∣ 𝔫`, `U_𝔭` at level `𝔫` commutes with `levelRaise k 𝔡`
on `CuspFormsChar k 𝔪 χ₀`:
* if `𝔭 ∣ 𝔪`, `U_𝔭 (levelRaise k 𝔡 f) = levelRaise k 𝔡 (heckeT k 𝔪 𝔭 f)`;
* if `¬ 𝔭 ∣ 𝔪`, `U_𝔭 (levelRaise k 𝔡 f) = levelRaise k 𝔡 (heckeT k 𝔪 𝔭 f) - χ₀(𝔭)(N𝔭)^{k-1} levelRaise k (𝔡 * 𝔭) f`. -/
theorem heckeU_levelRaise_coprime_of_dvd {k : ℤ} (hk : 1 ≤ k) {𝔫 𝔪 𝔡 : (Ideal (𝓞 F))⁰}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫.1) (h𝔭𝔪 : 𝔭.asIdeal ∣ 𝔪.1)
    (hndvd : ¬ 𝔭.asIdeal ∣ 𝔡.1) (h𝔡 : (𝔪 * 𝔡).1 ∣ 𝔫.1) {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔪 χ₀) :
    heckeU k 𝔫 (primeIdeal0 𝔭) (levelRaise k 𝔡 f) =
      levelRaise k 𝔡 (heckeT k 𝔪 (primeIdeal0 𝔭) f) := by
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  have hfC : f ∈ ModularFormsChar k 𝔪 χ₀ := CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hf
  have hlr : levelRaise k 𝔡 f ∈ ModularForms k (K1 𝔫) :=
    ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd h𝔡)) (levelRaise_mem hfC.1)
  have hrhs : levelRaise k 𝔡 (heckeT k 𝔪 (primeIdeal0 𝔭) f) ∈ ModularForms k (K1 𝔫) :=
    ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd h𝔡))
      (levelRaise_mem (heckeT_mem_ModularForms hfC.1))
  refine qExp_injOn P k 𝔫 (heckeU_mem_ModularForms hlr) hrhs ?_
  have hchar1 : charOnIdeal (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) 𝔭.asIdeal = 0 :=
    charOnIdeal_eq_zero_of_not_coprime _
      (not_mem_integralIdealsPrimeTo_of_dvd (𝔮 := primeIdeal0 𝔭) 𝔭.isPrime h𝔭𝔫)
  have hchar0 : charOnIdeal χ₀ 𝔭.asIdeal = 0 :=
    charOnIdeal_eq_zero_of_not_coprime _
      (not_mem_integralIdealsPrimeTo_of_dvd (𝔮 := primeIdeal0 𝔭) 𝔭.isPrime h𝔭𝔪)
  rw [qExp_heckeU_eq_heckeQ P h𝔭𝔫 hlr, qExp_levelRaise P hfC.1,
    qExp_levelRaise P (heckeT_mem_ModularForms hfC.1), qExp_heckeT P hk 𝔭.isPrime hfC]
  exact heckeQ_levelRaiseQ_comm_of_not_dvd k hndvd (hchar1.trans hchar0.symm) (qExp P k f)

/-- Coprime-`𝔡` identity when `¬ 𝔭 ∣ 𝔪`: `U_𝔭 (f | 𝔡) = (T_𝔭 f) | 𝔡 - χ₀(𝔭)(N 𝔭)^{k-1} (f | 𝔡 𝔭)`. -/
theorem heckeU_levelRaise_coprime_of_not_dvd {k : ℤ} (hk : 1 ≤ k) {𝔫 𝔪 𝔡 : (Ideal (𝓞 F))⁰}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫.1) (h𝔭𝔪 : ¬ 𝔭.asIdeal ∣ 𝔪.1)
    (hndvd : ¬ 𝔭.asIdeal ∣ 𝔡.1) (h𝔡 : (𝔪 * 𝔡).1 ∣ 𝔫.1) {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔪 χ₀) :
    heckeU k 𝔫 (primeIdeal0 𝔭) (levelRaise k 𝔡 f) =
      levelRaise k 𝔡 (heckeT k 𝔪 (primeIdeal0 𝔭) f) -
        (charOnIdeal χ₀ 𝔭.asIdeal * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (k - 1).toNat) •
          levelRaise k (𝔡 * primeIdeal0 𝔭) f := by
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  have hfC : f ∈ ModularFormsChar k 𝔪 χ₀ := CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hf
  have hndvd_md : ¬ 𝔭.asIdeal ∣ (𝔪 * 𝔡).1 := fun hd ↦ by
    rcases 𝔭.isPrime.mul_le.mp (Ideal.le_of_dvd hd) with h | h
    · exact h𝔭𝔪 (Ideal.dvd_iff_le.mpr h)
    · exact hndvd (Ideal.dvd_iff_le.mpr h)
  have hmdp : (𝔪 * (𝔡 * primeIdeal0 𝔭)).1 ∣ 𝔫.1 := by
    rw [← mul_assoc]
    exact mul_prime_dvd_of_not_dvd h𝔭𝔫 hndvd_md h𝔡
  have hlr : levelRaise k 𝔡 f ∈ ModularForms k (K1 𝔫) :=
    ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd h𝔡)) (levelRaise_mem hfC.1)
  have hrhs1 : levelRaise k 𝔡 (heckeT k 𝔪 (primeIdeal0 𝔭) f) ∈ ModularForms k (K1 𝔫) :=
    ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd h𝔡))
      (levelRaise_mem (heckeT_mem_ModularForms hfC.1))
  have hrhs2 : levelRaise k (𝔡 * primeIdeal0 𝔭) f ∈ ModularForms k (K1 𝔫) :=
    ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd hmdp)) (levelRaise_mem hfC.1)
  let c : ℂ := charOnIdeal χ₀ 𝔭.asIdeal * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (k - 1).toNat
  have hrhs : levelRaise k 𝔡 (heckeT k 𝔪 (primeIdeal0 𝔭) f) -
      c • levelRaise k (𝔡 * primeIdeal0 𝔭) f ∈ ModularForms k (K1 𝔫) :=
    (ModularForms k (K1 𝔫)).sub_mem hrhs1 ((ModularForms k (K1 𝔫)).smul_mem c hrhs2)
  refine qExp_injOn P k 𝔫 (heckeU_mem_ModularForms hlr) hrhs ?_
  have hchar1 : charOnIdeal (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) 𝔭.asIdeal = 0 :=
    charOnIdeal_eq_zero_of_not_coprime _
      (not_mem_integralIdealsPrimeTo_of_dvd (𝔮 := primeIdeal0 𝔭) 𝔭.isPrime h𝔭𝔫)
  let χ' := χ₀.comp (classMap (narrowRayModulus_dvd_mul 𝔪 (primeIdeal0 𝔭)))
  have hchar' : charOnIdeal χ' 𝔭.asIdeal = 0 :=
    charOnIdeal_eq_zero_of_not_coprime _
      (not_mem_integralIdealsPrimeTo_of_dvd (𝔮 := primeIdeal0 𝔭) 𝔭.isPrime (dvd_mul_left _ _))
  have hq_lhs : qExp P k (heckeU k 𝔫 (primeIdeal0 𝔭) (levelRaise k 𝔡 f)) =
      heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) (primeIdeal0 𝔭)
        (levelRaiseQ 𝔡 (qExp P k f)) := by
    rw [qExp_heckeU_eq_heckeQ P h𝔭𝔫 hlr, qExp_levelRaise P hfC.1]
  have hq_rhs : qExp P k (levelRaise k 𝔡 (heckeT k 𝔪 (primeIdeal0 𝔭) f) -
        c • levelRaise k (𝔡 * primeIdeal0 𝔭) f) =
      levelRaiseQ 𝔡 (heckeQ k (𝔪 * primeIdeal0 𝔭) χ' (primeIdeal0 𝔭) (qExp P k f)) := by
    have hsub := (qExpLinear P k).map_sub
      ⟨_, ModularForms_le_holomorphic k (K1 𝔫) hrhs1⟩
      ⟨c • levelRaise k (𝔡 * primeIdeal0 𝔭) f,
        ModularForms_le_holomorphic k (K1 𝔫) ((ModularForms k (K1 𝔫)).smul_mem c hrhs2)⟩
    have hsm := (qExpLinear P k).map_smul c
      ⟨_, ModularForms_le_holomorphic k (K1 𝔫) hrhs2⟩
    have heq : qExp P k (levelRaise k 𝔡 (heckeT k 𝔪 (primeIdeal0 𝔭) f) -
        c • levelRaise k (𝔡 * primeIdeal0 𝔭) f) =
        qExp P k (levelRaise k 𝔡 (heckeT k 𝔪 (primeIdeal0 𝔭) f)) -
          c • qExp P k (levelRaise k (𝔡 * primeIdeal0 𝔭) f) :=
      hsub.trans (congrArg (_ - ·) hsm)
    rw [heq, qExp_levelRaise P (heckeT_mem_ModularForms hfC.1), qExp_heckeT P hk 𝔭.isPrime hfC,
      qExp_levelRaise P hfC.1, ← levelRaiseQ_comp,
      heckeQ_eq_heckeQ_mul_add_levelRaiseQ k 𝔭.isPrime χ₀ (qExp P k f),
      map_add, map_smul]
    simp only [c, primeIdeal0_val, add_sub_cancel_right]
    rfl
  rw [hq_lhs, hq_rhs]
  exact heckeQ_levelRaiseQ_comm_of_not_dvd k hndvd (hchar1.trans hchar'.symm) (qExp P k f)

private theorem end_pow_succ_mul_comm {E : Type*} [Ring E] {U P : E} (hcomm : Commute U P)
    (m : ℕ) : U ^ (m + 1) * P = (U ^ m * P) * U := by
  calc U ^ (m + 1) * P = U ^ m * (U * P) := by rw [pow_succ, mul_assoc]
    _ = U ^ m * (P * U) := by rw [hcomm.eq]
    _ = (U ^ m * P) * U := by rw [← mul_assoc]

/-- **Annihilating polynomial of `U_𝔭` on `oldSpanOfNewform`** matching
`HilbertNewformProp.heckeU_charpoly_on_oldSpan` in frozen Wave 0 seam `S-#5`
(`Interface/HilbertNewforms.lean`). -/
theorem heckeU_charpoly_on_oldSpan (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k)
    (𝔫 𝔪 : (Ideal (𝓞 F))⁰) (hdiv : 𝔪.1 ∣ 𝔫.1) (χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ)
    (f : AdelicFn F) (hf : IsNormalizedNewform P k 𝔪 χ₀ f)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) :
    let U : Module.End ℂ (AdelicFn F) := heckeU k 𝔫 (primeIdeal0 𝔭)
    let b := (narrowRayModulus 𝔫).exponent 𝔭
    let a := (narrowRayModulus 𝔪).exponent 𝔭
    let c𝔭 := (qExp P k f).coeff (primeIdeal0 𝔭)
    ∀ g ∈ oldSpanOfNewform k 𝔫 𝔪 f,
      (𝔭.asIdeal ∣ 𝔪.1 →
        (U ^ (b - a) * (U - c𝔭 • (1 : Module.End ℂ (AdelicFn F)))) g = 0) ∧
      (¬ 𝔭.asIdeal ∣ 𝔪.1 →
        (U ^ (b - 1) * (U ^ 2 - c𝔭 • U +
          (charOnIdeal χ₀ 𝔭.asIdeal * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (k - 1).toNat) •
            (1 : Module.End ℂ (AdelicFn F)))) g = 0) := by
  intro U b a c𝔭 g hg
  let _ := hdiv
  have hk1 : 1 ≤ k := by omega
  have hfC : f ∈ CuspFormsChar k 𝔪 χ₀ := hf.1
  have hfM : f ∈ ModularForms k (K1 𝔪) := (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hfC).1
  have heig_f : heckeT k 𝔪 (primeIdeal0 𝔭) f = c𝔭 • f := hf.2.2.1 𝔭
  have hstep : ∀ {𝔡 : (Ideal (𝓞 F))⁰}, 𝔭.asIdeal ∣ 𝔡.1 → (𝔪 * 𝔡).1 ∣ 𝔫.1 →
      let 𝔡' := idealDiv 𝔡 (primeIdeal0 𝔭)
      (𝔪 * 𝔡').1 ∣ 𝔫.1 ∧
      (narrowRayModulus 𝔡').exponent 𝔭 + 1 = (narrowRayModulus 𝔡).exponent 𝔭 ∧
      U (levelRaise k 𝔡 f) = levelRaise k 𝔡' f := fun {𝔡} hpd h𝔡 ↦ by
    let 𝔡' := idealDiv 𝔡 (primeIdeal0 𝔭)
    have hd_eq : 𝔡 = primeIdeal0 𝔭 * 𝔡' := idealDiv_spec hpd
    have hmd'_div : (𝔪 * 𝔡').1 ∣ (idealDiv 𝔫 (primeIdeal0 𝔭)).1 := by
      refine dvd_idealDiv_of_mul_dvd h𝔭 ?_
      rwa [show primeIdeal0 𝔭 * (𝔪 * 𝔡') = 𝔪 * 𝔡 by rw [hd_eq, mul_left_comm]]
    have hmd'_n : (𝔪 * 𝔡').1 ∣ 𝔫.1 := hmd'_div.trans (idealDiv_dvd_self h𝔭)
    have hexp : (narrowRayModulus 𝔡').exponent 𝔭 + 1 = (narrowRayModulus 𝔡).exponent 𝔭 := by
      conv_rhs => rw [hd_eq, exponent_mul, exponent_primeIdeal0, add_comm]
    have hlr_cusp : levelRaise k 𝔡' f ∈ CuspForms k (K1 (idealDiv 𝔫 (primeIdeal0 𝔭))) :=
      CuspForms_antitone (level1_mono F (Ideal.le_of_dvd hmd'_div))
        (levelRaise_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔪 χ₀ hfC))
    have hU : U (levelRaise k 𝔡 f) = levelRaise k 𝔡' f := by
      change heckeU k 𝔫 (primeIdeal0 𝔭) (levelRaise k 𝔡 f) = levelRaise k 𝔡' f
      rw [hd_eq, levelRaise_mul' hfM]
      exact heckeU_levelRaise_self hk1 h𝔭 hlr_cusp
    exact ⟨hmd'_n, hexp, hU⟩
  have hexp_le : ∀ {𝔡 : (Ideal (𝓞 F))⁰}, (𝔪 * 𝔡).1 ∣ 𝔫.1 →
      a + (narrowRayModulus 𝔡).exponent 𝔭 ≤ b := fun {𝔡} h𝔡 ↦ by
    rw [← exponent_mul 𝔪 𝔡 𝔭]
    have hmod : narrowRayModulus (𝔪 * 𝔡) ∣ narrowRayModulus 𝔫 :=
      Modulus.dvd_iff.mpr ⟨by simpa only [narrowRayModulus_finitePart] using h𝔡, Finset.Subset.refl _⟩
    exact Modulus.exponent_mono hmod 𝔭
  let P₁ : Module.End ℂ (AdelicFn F) := U - c𝔭 • (1 : Module.End ℂ (AdelicFn F))
  have hcomm1 : Commute U P₁ := by
    change Commute U (U - c𝔭 • (1 : Module.End ℂ (AdelicFn F)))
    exact (Commute.refl U).sub_right ((Commute.one_right U).smul_right c𝔭)
  have hgen1 : 𝔭.asIdeal ∣ 𝔪.1 →
      ∀ (d : ℕ) (𝔡 : (Ideal (𝓞 F))⁰), (narrowRayModulus 𝔡).exponent 𝔭 = d →
        (𝔪 * 𝔡).1 ∣ 𝔫.1 → ∀ m : ℕ, d ≤ m → (U ^ m * P₁) (levelRaise k 𝔡 f) = 0 := by
    intro h𝔭𝔪 d
    induction d with
    | zero =>
      intro 𝔡 hd0 h𝔡 m _
      have hndvd : ¬ 𝔭.asIdeal ∣ 𝔡.1 := exponent_eq_zero_iff_not_dvd.mp hd0
      have hU : U (levelRaise k 𝔡 f) = c𝔭 • levelRaise k 𝔡 f := by
        change heckeU k 𝔫 (primeIdeal0 𝔭) (levelRaise k 𝔡 f) = _
        rw [heckeU_levelRaise_coprime_of_dvd hk1 h𝔭 h𝔭𝔪 hndvd h𝔡 hfC, heig_f, map_smul]
      have hP1 : P₁ (levelRaise k 𝔡 f) = 0 := by
        change U (levelRaise k 𝔡 f) - c𝔭 • levelRaise k 𝔡 f = 0
        rw [hU, sub_self]
      change (U ^ m) (P₁ (levelRaise k 𝔡 f)) = 0
      rw [hP1, map_zero]
    | succ d ih =>
      intro 𝔡 hd_eq h𝔡 m hm
      cases m with
      | zero => omega
      | succ m' =>
        have hpd : 𝔭.asIdeal ∣ 𝔡.1 := by
          rw [← not_not (a := 𝔭.asIdeal ∣ 𝔡.1), ← exponent_eq_zero_iff_not_dvd, hd_eq]
          exact Nat.succ_ne_zero d
        obtain ⟨hmd'_n, hexp', hU⟩ := hstep hpd h𝔡
        rw [end_pow_succ_mul_comm hcomm1 m', mul_apply_eq_comp, hU]
        exact ih _ (by omega) hmd'_n m' (by omega)
  let α : ℂ := charOnIdeal χ₀ 𝔭.asIdeal * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (k - 1).toNat
  let P₂ : Module.End ℂ (AdelicFn F) :=
    U ^ 2 - c𝔭 • U + α • (1 : Module.End ℂ (AdelicFn F))
  have hcomm2 : Commute U P₂ := by
    change Commute U (U ^ 2 - c𝔭 • U + α • (1 : Module.End ℂ (AdelicFn F)))
    exact (((Commute.refl U).pow_right 2).sub_right
      ((Commute.refl U).smul_right c𝔭)).add_right ((Commute.one_right U).smul_right α)
  have hP2_coprime : ¬ 𝔭.asIdeal ∣ 𝔪.1 →
      ∀ {𝔡₀ : (Ideal (𝓞 F))⁰}, ¬ 𝔭.asIdeal ∣ 𝔡₀.1 → (𝔪 * 𝔡₀).1 ∣ 𝔫.1 →
        P₂ (levelRaise k 𝔡₀ f) = 0 ∧ P₂ (levelRaise k (𝔡₀ * primeIdeal0 𝔭) f) = 0 := by
    intro h𝔭𝔪 𝔡₀ hndvd h𝔡₀
    have hU0 : U (levelRaise k 𝔡₀ f) =
        c𝔭 • levelRaise k 𝔡₀ f - α • levelRaise k (𝔡₀ * primeIdeal0 𝔭) f := by
      change heckeU k 𝔫 (primeIdeal0 𝔭) (levelRaise k 𝔡₀ f) = _
      rw [heckeU_levelRaise_coprime_of_not_dvd hk1 h𝔭 h𝔭𝔪 hndvd h𝔡₀ hfC, heig_f, map_smul]
    have hndvd_md0 : ¬ 𝔭.asIdeal ∣ (𝔪 * 𝔡₀).1 := fun hd ↦ by
      rcases 𝔭.isPrime.mul_le.mp (Ideal.le_of_dvd hd) with h | h
      · exact h𝔭𝔪 (Ideal.dvd_iff_le.mpr h)
      · exact hndvd (Ideal.dvd_iff_le.mpr h)
    have hmd0p_n : (𝔪 * (𝔡₀ * primeIdeal0 𝔭)).1 ∣ 𝔫.1 := by
      rw [← mul_assoc]
      exact mul_prime_dvd_of_not_dvd h𝔭 hndvd_md0 h𝔡₀
    have hmd0_div : (𝔪 * 𝔡₀).1 ∣ (idealDiv 𝔫 (primeIdeal0 𝔭)).1 := by
      refine dvd_idealDiv_of_mul_dvd h𝔭 ?_
      rw [show primeIdeal0 𝔭 * (𝔪 * 𝔡₀) = 𝔪 * (𝔡₀ * primeIdeal0 𝔭) by rw [mul_comm 𝔡₀, mul_left_comm]]
      exact hmd0p_n
    have hlr0_cusp : levelRaise k 𝔡₀ f ∈ CuspForms k (K1 (idealDiv 𝔫 (primeIdeal0 𝔭))) :=
      CuspForms_antitone (level1_mono F (Ideal.le_of_dvd hmd0_div))
        (levelRaise_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔪 χ₀ hfC))
    have hU1 : U (levelRaise k (𝔡₀ * primeIdeal0 𝔭) f) = levelRaise k 𝔡₀ f := by
      change heckeU k 𝔫 (primeIdeal0 𝔭) (levelRaise k (𝔡₀ * primeIdeal0 𝔭) f) = _
      rw [mul_comm 𝔡₀ (primeIdeal0 𝔭), levelRaise_mul' hfM]
      exact heckeU_levelRaise_self hk1 h𝔭 hlr0_cusp
    have hQ0 : P₂ (levelRaise k 𝔡₀ f) = 0 := by
      change (U ^ 2) (levelRaise k 𝔡₀ f) - c𝔭 • U (levelRaise k 𝔡₀ f) + α • levelRaise k 𝔡₀ f = 0
      conv_lhs => arg 1; arg 1; rw [pow_two, mul_apply_eq_comp, hU0, map_sub, map_smul, map_smul, hU1]
      abel
    have hQ1 : P₂ (levelRaise k (𝔡₀ * primeIdeal0 𝔭) f) = 0 := by
      change (U ^ 2) (levelRaise k (𝔡₀ * primeIdeal0 𝔭) f) -
        c𝔭 • U (levelRaise k (𝔡₀ * primeIdeal0 𝔭) f) +
        α • levelRaise k (𝔡₀ * primeIdeal0 𝔭) f = 0
      rw [pow_two, mul_apply_eq_comp, hU1, hU0]
      abel
    exact ⟨hQ0, hQ1⟩
  have hgen2 : ¬ 𝔭.asIdeal ∣ 𝔪.1 →
      ∀ (d : ℕ) (𝔡 : (Ideal (𝓞 F))⁰), (narrowRayModulus 𝔡).exponent 𝔭 = d →
        (𝔪 * 𝔡).1 ∣ 𝔫.1 → ∀ m : ℕ, d - 1 ≤ m → (U ^ m * P₂) (levelRaise k 𝔡 f) = 0 := by
    intro h𝔭𝔪 d
    induction d with
    | zero =>
      intro 𝔡 hd0 h𝔡 m _
      have hndvd : ¬ 𝔭.asIdeal ∣ 𝔡.1 := exponent_eq_zero_iff_not_dvd.mp hd0
      change (U ^ m) (P₂ (levelRaise k 𝔡 f)) = 0
      rw [(hP2_coprime h𝔭𝔪 hndvd h𝔡).1, map_zero]
    | succ d ih =>
      intro 𝔡 hd_eq h𝔡 m hm
      have hpd : 𝔭.asIdeal ∣ 𝔡.1 := by
        rw [← not_not (a := 𝔭.asIdeal ∣ 𝔡.1), ← exponent_eq_zero_iff_not_dvd, hd_eq]
        exact Nat.succ_ne_zero d
      obtain ⟨hmd'_n, hexp', hU⟩ := hstep hpd h𝔡
      by_cases hd0 : d = 0
      · have hndvd' : ¬ 𝔭.asIdeal ∣ (idealDiv 𝔡 (primeIdeal0 𝔭)).1 :=
          exponent_eq_zero_iff_not_dvd.mp (by omega)
        have hlr_eq : levelRaise k 𝔡 f = levelRaise k (idealDiv 𝔡 (primeIdeal0 𝔭) * primeIdeal0 𝔭) f := by
          congr 1; rw [mul_comm, ← idealDiv_spec hpd]
        change (U ^ m) (P₂ (levelRaise k 𝔡 f)) = 0
        rw [hlr_eq, (hP2_coprime h𝔭𝔪 hndvd' hmd'_n).2, map_zero]
      · cases m with
        | zero => omega
        | succ m' =>
          rw [end_pow_succ_mul_comm hcomm2 m', mul_apply_eq_comp, hU]
          exact ih _ (by omega) hmd'_n m' (by omega)
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨𝔡, h𝔡, rfl⟩
    refine ⟨fun h𝔭𝔪 ↦ ?_, fun h𝔭𝔪 ↦ ?_⟩
    · exact hgen1 h𝔭𝔪 ((narrowRayModulus 𝔡).exponent 𝔭) 𝔡 rfl h𝔡 (b - a)
        (Nat.le_sub_of_add_le' (hexp_le h𝔡))
    · have ha0 : a = 0 := exponent_eq_zero_iff_not_dvd.mpr h𝔭𝔪
      have hle : (narrowRayModulus 𝔡).exponent 𝔭 ≤ b := by
        have := hexp_le h𝔡; omega
      exact hgen2 h𝔭𝔪 ((narrowRayModulus 𝔡).exponent 𝔭) 𝔡 rfl h𝔡 (b - 1) (by omega)
  | zero => exact ⟨fun _ ↦ map_zero _, fun _ ↦ map_zero _⟩
  | add x y _ _ hx hy =>
    exact ⟨fun h ↦ by rw [map_add, hx.1 h, hy.1 h, add_zero],
      fun h ↦ by rw [map_add, hx.2 h, hy.2 h, add_zero]⟩
  | smul c x _ hx =>
    exact ⟨fun h ↦ by rw [map_smul, hx.1 h, smul_zero],
      fun h ↦ by rw [map_smul, hx.2 h, smul_zero]⟩

end Lib.HilbertModularForms
