module

public import Lib.HilbertModularForms.Analytic.PolarizationData
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalCyclotomic
public import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Nagata

/-!
# Elementary Matrices and Dedekind Ideal Approximation (`DedekindWhiteheadAux`)

Provides elementary unipotent matrices `E₁₂`, `E₂₁`, `W_mat`, `diagU1`, their `Gamma` membership
lemmas, and Dedekind ideal approximation helpers `exists_mem_frac_coprime` and
`exists_coprime_add_mul` for `GammaWhitehead`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ElementaryMatrices

section PureField
variable {F : Type} [Field F]

/-- Upper-triangular elementary unipotent `E₁₂(b) = [[1, b], [0, 1]]` in `GL₂(F)`. -/
def E12 (b : F) : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, b; 0, 1] (by simp [Matrix.det_fin_two])

/-- Lower-triangular elementary unipotent `E₂₁(c) = [[1, 0], [c, 1]]` in `GL₂(F)`. -/
def E21 (c : F) : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; c, 1] (by simp [Matrix.det_fin_two])

/-- Weyl involution matrix `W = [[0, -1], [1, 0]]` in `GL₂(F)`. -/
def W_mat : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by simp [Matrix.det_fin_two])

lemma E12_coe (b : F) : (E12 b : Matrix (Fin 2) (Fin 2) F) = !![1, b; 0, 1] := rfl
lemma E21_coe (c : F) : (E21 c : Matrix (Fin 2) (Fin 2) F) = !![1, 0; c, 1] := rfl
lemma W_mat_coe : (W_mat (F := F) : Matrix (Fin 2) (Fin 2) F) = !![0, -1; 1, 0] := rfl

lemma W_mat_inv_coe : (((W_mat (F := F))⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![0, 1; -1, 0] := by
  let W_inv : GL (Fin 2) F :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])
  have hinv : (W_mat (F := F))⁻¹ = W_inv := by
    apply inv_eq_of_mul_eq_one_right
    ext i j
    change ((W_mat (F := F) : Matrix (Fin 2) (Fin 2) F) *
      (W_inv : Matrix (Fin 2) (Fin 2) F)) i j = (1 : Matrix (Fin 2) (Fin 2) F) i j
    rw [W_mat_coe]; fin_cases i <;> fin_cases j <;> simp [W_inv]
  exact congrArg (fun g : GL (Fin 2) F ↦ (g : Matrix (Fin 2) (Fin 2) F)) hinv

lemma E21_eq_W_inv_E12_W (c : F) : E21 c = W_mat⁻¹ * E12 (-c) * W_mat := by
  ext i j
  change (E21 c : Matrix (Fin 2) (Fin 2) F) i j =
    ((((W_mat (F := F))⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
      (E12 (-c) : Matrix (Fin 2) (Fin 2) F) * (W_mat (F := F) : Matrix (Fin 2) (Fin 2) F)) i j
  rw [W_mat_inv_coe, E21_coe, E12_coe, W_mat_coe]; fin_cases i <;> fin_cases j <;> simp

end PureField

variable {F : Type} [Field F] [NumberField F]

/-- Diagonal unit matrix `diag(u, 1)` in `GL₂(F)`. -/
def diagU1 (u : (𝓞 F)ˣ) : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(u : F), 0; 0, 1] <| by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, sub_zero]
    exact (map_ne_zero_iff (algebraMap (𝓞 F) F) (FaithfulSMul.algebraMap_injective _ _)).mpr
      u.ne_zero

omit [NumberField F] in
lemma diagU1_coe (u : (𝓞 F)ˣ) : (diagU1 u : Matrix (Fin 2) (Fin 2) F) = !![(u : F), 0; 0, 1] := rfl

lemma E12_mem_GL2Plus (b : F) : E12 b ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff]; simp [E12_coe, Matrix.det_fin_two]

lemma E21_mem_GL2Plus (c : F) : E21 c ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff]; simp [E21_coe, Matrix.det_fin_two]

lemma W_mat_mem_GL2Plus : (W_mat (F := F)) ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff]; simp [W_mat_coe, Matrix.det_fin_two]

lemma diagU1_mem_GL2Plus {u : (𝓞 F)ˣ}
    (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) : diagU1 u ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff]; simpa [diagU1_coe, Matrix.det_fin_two] using hu

lemma E12_mem_gamma (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    {b : F} (hb : b ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)) : E12 b ∈ Gamma P 𝔫 cl :=
  (mem_Gamma_iff P 𝔫 cl).mpr
    ⟨E12_mem_GL2Plus b,
     by simp [E12_coe],
     by simpa [E12_coe] using hb,
     by simp [E12_coe]; exact Submodule.zero_mem _,
     by simp [E12_coe],
     by simp [E12_coe],
     ⟨1, by apply Units.ext; simp [E12_coe, Matrix.det_fin_two]⟩⟩

lemma E21_mem_gamma (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    {c : F} (hc : c ∈ ((periodIdeal P cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)) : E21 c ∈ Gamma P 𝔫 cl :=
  (mem_Gamma_iff P 𝔫 cl).mpr
    ⟨E21_mem_GL2Plus c,
     by simp [E21_coe],
     by simp [E21_coe]; exact Submodule.zero_mem _,
     by simpa [E21_coe] using hc,
     by simp [E21_coe],
     by simp [E21_coe],
     ⟨1, by apply Units.ext; simp [E21_coe, Matrix.det_fin_two]⟩⟩

lemma diagU1_mem_gamma (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) : diagU1 u ∈ Gamma P 𝔫 cl :=
  (mem_Gamma_iff P 𝔫 cl).mpr
    ⟨diagU1_mem_GL2Plus hu,
     by simp [diagU1_coe],
     by simp [diagU1_coe]; exact Submodule.zero_mem _,
     by simp [diagU1_coe]; exact Submodule.zero_mem _,
     by simp [diagU1_coe],
     by simp [diagU1_coe],
     ⟨u, by apply Units.ext; simp [diagU1_coe, Matrix.det_fin_two]⟩⟩

end ElementaryMatrices

section DedekindApproximation

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private lemma coeIdeal_comap_of_le_one {J : FractionalIdeal (𝓞 F)⁰ F} (hJ : J ≤ 1) :
    (((J : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F) : Ideal (𝓞 F)) :
      FractionalIdeal (𝓞 F)⁰ F) = J := by
  ext x; simp only [FractionalIdeal.mem_coeIdeal, Submodule.mem_comap, Algebra.linearMap_apply,
    FractionalIdeal.mem_coeToSubmodule]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ by
    obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hJ hx)
    exact ⟨y, hy.symm ▸ hx, hy⟩⟩

private lemma ideal_coprime_of_not_le_factors {K₀ 𝔪 : Ideal (𝓞 F)} (h𝔪 : 𝔪 ≠ ⊥)
    (hnot : ∀ p : Ideal (𝓞 F), p ∈ (UniqueFactorizationMonoid.factors 𝔪).toFinset → ¬ K₀ ≤ p) :
    K₀ ⊔ 𝔪 = ⊤ := by
  by_contra htop
  obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal (K₀ ⊔ 𝔪) htop
  have hm_ne_bot : m ≠ ⊥ := fun hbot ↦ h𝔪 (le_bot_iff.mp ((le_sup_right.trans hm_le).trans hbot.le))
  have hdvd : m ∣ (UniqueFactorizationMonoid.factors 𝔪).prod :=
    (Ideal.dvd_iff_le.mpr (le_sup_right.trans hm_le)).trans
      (UniqueFactorizationMonoid.factors_prod h𝔪).symm.dvd
  have hm_Prime : Prime m := Ideal.prime_of_isPrime hm_ne_bot hm_max.isPrime
  have hdvd_ex : ∃ p ∈ UniqueFactorizationMonoid.factors 𝔪, m ∣ p := by
    have h_aux : ∀ {s : Multiset (Ideal (𝓞 F))}, m ∣ s.prod → ∃ p ∈ s, m ∣ p := fun {s} ↦
      Multiset.induction_on s (fun h ↦ absurd h hm_Prime.not_dvd_one) fun a s ih h ↦ by
        rw [Multiset.prod_cons] at h
        rcases hm_Prime.dvd_or_dvd h with ha | hs
        · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
        · obtain ⟨p, hp, hmp⟩ := ih hs; exact ⟨p, Multiset.mem_cons_of_mem hp, hmp⟩
    exact h_aux hdvd
  obtain ⟨p, hp_mem, hmp⟩ := hdvd_ex
  have hp_prime := UniqueFactorizationMonoid.prime_of_factor p hp_mem
  have hp_max := (Ideal.isPrime_of_prime hp_prime).isMaximal hp_prime.ne_zero
  exact hnot p (Multiset.mem_toFinset.mpr hp_mem)
    ((hp_max.eq_of_le hm_max.isPrime.ne_top (Ideal.le_of_dvd hmp)).symm ▸ (le_sup_left.trans hm_le))

private lemma chineseRemainder_primes {S : Finset (Ideal (𝓞 F))}
    (hS : ∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥) (f : Ideal (𝓞 F) → 𝓞 F) :
    ∃ x : 𝓞 F, ∀ p ∈ S, x - f p ∈ p := by
  have hS_max : ∀ p ∈ S, p.IsMaximal := fun p hp ↦ (hS p hp).1.isMaximal (hS p hp).2
  have hcop : Pairwise (Function.onFun IsCoprime (fun i : S ↦ i.1)) := fun a b hab ↦
    Ideal.isCoprime_iff_sup_eq.mpr ((hS_max a.1 a.2).coprime_of_ne (hS_max b.1 b.2)
      (fun h ↦ hab (Subtype.ext h)))
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal (ι := S) hcop (fun i ↦ f i.1)
  exact ⟨x, fun p hp ↦ hx ⟨p, hp⟩⟩

lemma exists_mem_frac_coprime (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {𝔪 : Ideal (𝓞 F)}
    (h𝔪 : 𝔪 ≠ ⊥) :
    ∃ s ∈ (J : FractionalIdeal (𝓞 F)⁰ F),
      ∃ s_inv ∈ ((J⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F),
        s * s_inv - 1 ∈ (𝔪 : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨d, hd0, hdJ⟩ := (J : FractionalIdeal (𝓞 F)⁰ F).2
  have hdF : (d : F) ≠ 0 := (map_ne_zero_iff (algebraMap (𝓞 F) F)
    (FaithfulSMul.algebraMap_injective _ _)).mpr (nonZeroDivisors.ne_zero hd0)
  let Jd : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ (d : F) * J
  have hJd_le : Jd ≤ 1 := fun x hx ↦ by
    rw [FractionalIdeal.mem_singleton_mul] at hx; obtain ⟨y, hy, rfl⟩ := hx
    exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr (by obtain ⟨z, hz⟩ := hdJ y hy; exact ⟨z, hz⟩)
  let I : Ideal (𝓞 F) := (Jd : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)
  have hI_coe : (I : FractionalIdeal (𝓞 F)⁰ F) = Jd := coeIdeal_comap_of_le_one hJd_le
  have hI_ne : I ≠ ⊥ := fun h ↦ mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hdF)
    J.ne_zero (by change Jd = 0; rw [← hI_coe, h]; simp)
  have hI_frac_ne : (I : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by simpa using hI_ne
  let S := (UniqueFactorizationMonoid.factors 𝔪).toFinset
  have hS : ∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥ := fun p hp ↦
    let hp' := UniqueFactorizationMonoid.prime_of_factor p (Multiset.mem_toFinset.mp hp)
    ⟨Ideal.isPrime_of_prime hp', hp'.ne_zero⟩
  have hex_ap : ∀ p ∈ S, ∃ a : 𝓞 F, a ∈ I ∧ a ∉ p * I := fun p hp ↦
    IsConcreteLE.exists_of_lt <| lt_of_le_of_ne Ideal.mul_le_right fun heq ↦ (hS p hp).1.ne_top <| by
      have h1 : Associates.mk p * Associates.mk I = Associates.mk I :=
        (Associates.mk_mul_mk).trans (congrArg Associates.mk heq)
      have hp1 : Associates.mk p = 1 :=
        mul_right_cancel₀ (Associates.mk_ne_zero.mpr hI_ne) (h1.trans (one_mul _).symm)
      rwa [Associates.mk_eq_one, Ideal.isUnit_iff] at hp1
  choose ap hapI hap_not using hex_ap
  let a_pick : Ideal (𝓞 F) → 𝓞 F := fun p ↦ if hp : p ∈ S then ap p hp else 0
  have hap_mem : ∀ {p} (hp : p ∈ S), a_pick p ∈ I := fun {p} hp ↦ by
    dsimp only [a_pick]; simp only [hp, ↓reduceDIte]; exact hapI p hp
  have hex_ep : ∀ p₀ ∈ S, ∃ e : 𝓞 F, (e - 1 ∈ p₀) ∧ ∀ p ∈ S, p ≠ p₀ → e ∈ p := fun p₀ hp₀ ↦ by
    obtain ⟨e, he⟩ := chineseRemainder_primes hS (fun p ↦ if p = p₀ then 1 else 0)
    exact ⟨e, by simpa using he p₀ hp₀, fun p hp hne ↦ by simpa [hne] using he p hp⟩
  choose ep hep1 hep0 using hex_ep
  let s₀ : 𝓞 F := ∑ p ∈ S, (if hp : p ∈ S then ep p hp * a_pick p else 0)
  have hs₀_mem : s₀ ∈ I := I.sum_mem fun p _ ↦ by
    by_cases hp : p ∈ S
    · simp only [hp, ↓reduceDIte]; exact I.mul_mem_left _ (hap_mem hp)
    · simp only [hp, ↓reduceDIte]; exact I.zero_mem
  have hs₀_not : ∀ p₀ ∈ S, s₀ ∉ p₀ * I := fun p₀ hp₀ hs₀p ↦ by
    have hdiff : s₀ - a_pick p₀ ∈ p₀ * I := by
      have hs₀_eq : s₀ = ep p₀ hp₀ * a_pick p₀ +
          ∑ p ∈ S.erase p₀, (if hp : p ∈ S then ep p hp * a_pick p else 0) := by
        dsimp only [s₀]; rw [← Finset.add_sum_erase S _ hp₀]; simp [hp₀]
      rw [hs₀_eq, add_sub_right_comm, show ep p₀ hp₀ * a_pick p₀ - a_pick p₀ =
          (ep p₀ hp₀ - 1) * a_pick p₀ by ring]
      refine Ideal.add_mem _ (Ideal.mul_mem_mul (hep1 p₀ hp₀) (hap_mem hp₀))
        (Ideal.sum_mem _ fun p hp ↦ ?_)
      have hpm := (Finset.mem_erase.mp hp).2; have hne := (Finset.mem_erase.mp hp).1
      simp only [hpm, ↓reduceDIte]
      exact Ideal.mul_mem_mul (hep0 p hpm p₀ hp₀ hne.symm) (hap_mem hpm)
    have h_ap_mem := (p₀ * I).sub_mem hs₀p hdiff
    rw [sub_sub_cancel] at h_ap_mem
    have ha_eq : a_pick p₀ = ap p₀ hp₀ := by dsimp only [a_pick]; simp [hp₀]
    exact hap_not p₀ hp₀ (ha_eq ▸ h_ap_mem)
  let Kfrac : FractionalIdeal (𝓞 F)⁰ F :=
    FractionalIdeal.spanSingleton (𝓞 F)⁰ (s₀ : F) * (I : FractionalIdeal (𝓞 F)⁰ F)⁻¹
  have hK_le : Kfrac ≤ 1 := by
    calc Kfrac ≤ (I : FractionalIdeal (𝓞 F)⁰ F) * (I : FractionalIdeal (𝓞 F)⁰ F)⁻¹ :=
          mul_le_mul' (FractionalIdeal.spanSingleton_le_iff_mem.mpr
            ((FractionalIdeal.mem_coeIdeal _).mpr ⟨s₀, hs₀_mem, rfl⟩)) le_rfl
      _ = 1 := mul_inv_cancel₀ hI_frac_ne
  let K₀ : Ideal (𝓞 F) := (Kfrac : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)
  have hK₀_coe : (K₀ : FractionalIdeal (𝓞 F)⁰ F) = Kfrac := coeIdeal_comap_of_le_one hK_le
  have hK₀_cop : K₀ ⊔ 𝔪 = ⊤ := ideal_coprime_of_not_le_factors h𝔪 fun p hp hKp ↦ by
    have hs_mem : (s₀ : F) ∈ ((p * I : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.coeIdeal_mul]
      have h1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (s₀ : F) =
          Kfrac * (I : FractionalIdeal (𝓞 F)⁰ F) := by
        dsimp only [Kfrac]; rw [mul_assoc, inv_mul_cancel₀ hI_frac_ne, mul_one]
      have hle : Kfrac * (I : FractionalIdeal (𝓞 F)⁰ F) ≤
          (p : FractionalIdeal (𝓞 F)⁰ F) * (I : FractionalIdeal (𝓞 F)⁰ F) := by
        refine mul_le_mul' ?_ le_rfl
        rw [← hK₀_coe]; exact fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
          exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨y, hKp hy, rfl⟩
      exact hle (h1 ▸ FractionalIdeal.mem_spanSingleton_self _ _)
    obtain ⟨y, hy, hy_eq⟩ := (FractionalIdeal.mem_coeIdeal _).mp hs_mem
    exact hs₀_not p hp (IsFractionRing.injective (𝓞 F) F hy_eq ▸ hy)
  obtain ⟨k, hk, m, hm, hkm⟩ := Submodule.mem_sup.mp (by rw [hK₀_cop]; exact Submodule.mem_top :
    (1 : 𝓞 F) ∈ K₀ ⊔ 𝔪)
  have hk_mem : (k : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (s₀ : F) *
      (I : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    change (k : F) ∈ Kfrac; rw [← hK₀_coe]; exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨k, hk, rfl⟩
  rw [FractionalIdeal.mem_singleton_mul] at hk_mem; obtain ⟨t, htI, hst⟩ := hk_mem
  have htJ : (d : F) * t ∈ ((J⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    have hIinv : (I : FractionalIdeal (𝓞 F)⁰ F)⁻¹ =
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ (d : F))⁻¹ * ((J⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
          FractionalIdeal (𝓞 F)⁰ F) := by
      rw [hI_coe]; dsimp only [Jd]; rw [mul_inv, Units.val_inv_eq_inv_val]
    rw [hIinv, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at htI
    obtain ⟨u, hu, rfl⟩ := htI; rwa [← mul_assoc, mul_inv_cancel₀ hdF, one_mul]
  refine ⟨(d : F)⁻¹ * (s₀ : F), ?_, (d : F) * t, htJ, ?_⟩
  · have hs_mem : (s₀ : F) ∈ Jd := hI_coe ▸ (FractionalIdeal.mem_coeIdeal _).mpr ⟨s₀, hs₀_mem, rfl⟩
    rw [show Jd = FractionalIdeal.spanSingleton (𝓞 F)⁰ (d : F) * J from rfl,
      FractionalIdeal.mem_singleton_mul] at hs_mem
    obtain ⟨y, hy, hy_eq⟩ := hs_mem
    have hy' : (d : F)⁻¹ * (s₀ : F) = y := by
      rw [hy_eq, ← mul_assoc, inv_mul_cancel₀ hdF, one_mul]
    exact hy' ▸ hy
  · rw [show ((d : F)⁻¹ * (s₀ : F)) * ((d : F) * t) - 1 = (s₀ : F) * t - 1 by field_simp [hdF],
      ← hst, show (k : F) - 1 = -(m : F) by
        have hkm' := congrArg (algebraMap (𝓞 F) F) hkm; simp only [map_add, map_one] at hkm'
        linear_combination hkm']
    exact Submodule.neg_mem _ ((FractionalIdeal.mem_coeIdeal _).mpr ⟨m, hm, rfl⟩)

lemma exists_coprime_add_mul {𝔪 : Ideal (𝓞 F)} (h𝔪 : 𝔪 ≠ ⊥)
    {d g : 𝓞 F} (hcop : Ideal.span {d} ⊔ Ideal.span {g} ⊔ 𝔪 = ⊤) :
    ∃ z : 𝓞 F, Ideal.span {d + g * z} ⊔ 𝔪 = ⊤ := by
  let S := (UniqueFactorizationMonoid.factors 𝔪).toFinset
  have hS : ∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥ := fun p hp ↦
    let hp' := UniqueFactorizationMonoid.prime_of_factor p (Multiset.mem_toFinset.mp hp)
    ⟨Ideal.isPrime_of_prime hp', hp'.ne_zero⟩
  let zp : Ideal (𝓞 F) → 𝓞 F := fun p ↦ if d ∈ p then 1 else 0
  obtain ⟨z, hz⟩ := chineseRemainder_primes hS zp
  refine ⟨z, ideal_coprime_of_not_le_factors h𝔪 fun p hp hle ↦ ?_⟩
  have hdg : d + g * z ∈ p := hle (Ideal.subset_span (Set.mem_singleton _))
  by_cases hdp : d ∈ p
  · have hzm : z - 1 ∈ p := by simpa [zp, hdp] using hz p hp
    have hg_mem : g ∈ p := by
      have h1 := p.sub_mem hdg (p.mul_mem_left g hzm)
      rw [show d + g * z - g * (z - 1) = d + g by ring] at h1
      simpa using p.sub_mem h1 hdp
    have h𝔪p : 𝔪 ≤ p := Ideal.dvd_iff_le.mp ((Multiset.dvd_prod (Multiset.mem_toFinset.mp hp)).trans
      (UniqueFactorizationMonoid.factors_prod h𝔪).dvd)
    exact (hS p hp).1.ne_top <| top_le_iff.mp <| hcop ▸ sup_le (sup_le
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hdp))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg_mem))) h𝔪p
  · have hgz : g * z ∈ p := p.mul_mem_left g (by simpa [zp, hdp] using hz p hp)
    have hdg' := p.sub_mem hdg hgz
    rw [add_sub_cancel_right] at hdg'
    exact hdp hdg'

end DedekindApproximation

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
