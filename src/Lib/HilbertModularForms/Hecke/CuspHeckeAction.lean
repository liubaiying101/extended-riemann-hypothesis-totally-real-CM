module

public import Lib.HilbertModularForms.Hecke.CuspConstantTerms
public import Lib.HilbertModularForms.Interface.OrdinaryCuspidality
import Lib.HilbertModularForms.Hecke.CuspHeckeLocal
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Tactic.TypeStar

/-!
# Analytic Ordinary Cuspidality from the `U_𝔭` Action on Cusps (Dasgupta–Kakde 2021, Theorem 5.1)

Assembles `cuspidal_of_heckeU_ordinary` from `CuspHeckeLocal` by exponent reduction followed by
prime removal using `exists_pow_period_signedPerm` on `C_∞(𝔞, 𝔫) \ C_∞(𝔞 * 𝔮, 𝔫)`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms
variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem exists_pow_period_signedPerm {S : Type*} [Fintype S] [DecidableEq S]
    (σ : S → S) (ε : S → ℂ) (hε : ∀ s, ε s = 1 ∨ ε s = -1) :
    let P : Module.End ℂ (S → ℂ) :=
      { toFun := fun v s ↦ ε s * v (σ s)
        map_add' := fun _ _ ↦ funext fun s ↦ by simp [mul_add]
        map_smul' := fun c _ ↦ funext fun s ↦ by simp [mul_left_comm] }
    ∃ a r : ℕ, 1 ≤ r ∧ P ^ (a + r) = P ^ a := by
  intro P
  let sgn : S → Bool := fun s ↦ decide (ε s = -1)
  have hsgn_eq (s : S) : ε s = if sgn s then -1 else 1 := by
    rcases hε s with h | h <;> simp [sgn, h]
  let step : (S → Bool × S) → (S → Bool × S) := fun m s ↦
    (xor (sgn s) (m (σ s)).1, (m (σ s)).2)
  let seq : ℕ → (S → Bool × S) := fun n ↦ step^[n] (fun s ↦ (false, s))
  have hpow : ∀ (n : ℕ) (v : S → ℂ) (s : S),
      (P ^ n) v s = (if (seq n s).1 then -1 else 1) * v (seq n s).2 := fun n ↦ by
    induction n with
    | zero => intro v s; simp [seq]
    | succ n ih =>
      intro v s
      rw [pow_succ', mul_apply_eq_comp, show P ((P ^ n) v) s = ε s * (P ^ n) v (σ s) from rfl,
        ih v (σ s), hsgn_eq s, show seq (n + 1) s = step (seq n) s from
          congrFun (Function.iterate_succ_apply' step n _) s]
      dsimp only [step]
      have hbool : ∀ b₁ b₂ : Bool,
          (if b₁ then (-1 : ℂ) else 1) * (if b₂ then (-1 : ℂ) else 1) =
            if xor b₁ b₂ then -1 else 1 := by rintro (_ | _) (_ | _) <;> norm_num
      rw [← mul_assoc, hbool]
  let k := Fintype.card (S → Bool × S)
  obtain ⟨i, j, hij, hseq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (k + 1) ↦ seq i.1)
    (by simp [k])
  have hper_seq : ∃ a r : ℕ, 1 ≤ r ∧ seq (a + r) = seq a := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact ⟨i.1, j.1 - i.1, by omega, by rw [Nat.add_sub_of_le h.le]; exact hseq.symm⟩
    · exact ⟨j.1, i.1 - j.1, by omega, by rw [Nat.add_sub_of_le h.le]; exact hseq⟩
  obtain ⟨a, r, hr, hseq_eq⟩ := hper_seq
  refine ⟨a, r, hr, LinearMap.ext fun v ↦ funext fun s ↦ ?_⟩
  rw [hpow (a + r) v s, hpow a v s, hseq_eq]

private def vanishSub {k : ℤ} {𝔫 𝔞 : (Ideal (𝓞 F))⁰} {V : Submodule ℂ (AdelicFn F)}
    (hVM : V ≤ ModularForms k (K1 𝔫)) : Submodule ℂ V where
  carrier := {f | ∀ g, mkAdelicCusp 𝔫 g ∈ CInftySet 𝔞 𝔫 → rawConstTerm 𝔫 f.1 g = 0}
  zero_mem' := fun g _ ↦ by
    change fourierCoeff (cuspPeriodIdeal 𝔫 g) (0 : HilbertHalfSpace F → ℂ) 0 = 0
    exact fourierCoeff_zero _ 0
  add_mem' := fun {f₁ f₂} h₁ h₂ g hg ↦ by
    rw [Submodule.coe_add, rawConstTerm_add (hVM f₁.2) (hVM f₂.2), h₁ g hg, h₂ g hg, add_zero]
  smul_mem' := fun c {f} hf g hg ↦ by
    rw [Submodule.coe_smul_of_tower, rawConstTerm_smul c (hVM f.2), hf g hg, mul_zero]

private def restrictHeckeU {k : ℤ} {𝔫 𝔞 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) (h𝔮𝔫 : 𝔮.1 ∣ 𝔫.1)
    [Fintype (𝓞 F ⧸ 𝔮.1)] {V : Submodule ℂ (AdelicFn F)} (hVM : V ≤ ModularForms k (K1 𝔫))
    (hUstab : ∀ f ∈ V, heckeU k 𝔫 𝔮 f ∈ V) : Module.End ℂ (vanishSub (𝔞 := 𝔞) hVM) where
  toFun f := ⟨⟨heckeU k 𝔫 𝔮 f.1.1, hUstab f.1.1 f.1.2⟩, fun g hg ↦ by
    rw [rawConstTerm_heckeU h𝔮 h𝔮𝔫 (hVM f.1.2) g]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦
      f.2 _ (cuspInftyPred_heckeCosetRep_self h𝔮 r hg))⟩
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add _ _ _))
  map_smul' _ _ := Subtype.ext (Subtype.ext (map_smul _ _ _))

private theorem vanish_step_remove_prime (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k)
    {𝔫 𝔞 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) (h𝔮𝔫 : 𝔮.1 ∣ 𝔫.1) (h𝔮𝔞 : ¬ 𝔮.1 ∣ 𝔞.1)
    {V : Submodule ℂ (AdelicFn F)} [FiniteDimensional ℂ V] (hVM : V ≤ ModularForms k (K1 𝔫))
    (hUstab : ∀ f ∈ V, heckeU k 𝔫 𝔮 f ∈ V)
    (hUinj : ∀ f ∈ V, heckeU k 𝔫 𝔮 f = 0 → f = 0)
    (hUpoly : ∀ (r : ℕ), 1 ≤ r → ∀ f ∈ V,
      ((heckeU k 𝔫 𝔮) ^ r) f = (((Ideal.absNorm 𝔮.1 : ℂ) ^ (k - 1).toNat) ^ r) • f → f = 0) :
    ∀ f ∈ V, (∀ g, mkAdelicCusp 𝔫 g ∈ CInftySet (𝔞 * 𝔮) 𝔫 → rawConstTerm 𝔫 f g = 0) →
      ∀ g, mkAdelicCusp 𝔫 g ∈ CInftySet 𝔞 𝔫 → rawConstTerm 𝔫 f g = 0 := by
  classical
  have : Finite (𝓞 F ⧸ 𝔮.1) := Ideal.finiteQuotientOfFreeOfNeBot 𝔮.1
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)
  let : Fintype (𝓞 F ⧸ 𝔮.1) := Fintype.ofFinite _
  have : Finite (AdelicCusp F 𝔫) := finite_adelicCusp P 𝔫
  let W := vanishSub (𝔞 := 𝔞 * 𝔮) hVM
  let UW : Module.End ℂ W := restrictHeckeU h𝔮 h𝔮𝔫 hVM hUstab
  have hUW_pow : ∀ (n : ℕ) (f : W), ((UW ^ n) f).1.1 = ((heckeU k 𝔫 𝔮) ^ n) f.1.1 := fun n f ↦ by
    induction n generalizing f with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change heckeU k 𝔫 𝔮 ((UW ^ n) f).1.1 = _
      rw [ih f]
  have hUW_inj : Function.Injective UW := (injective_iff_map_eq_zero UW).mpr fun f hf ↦
    Subtype.ext (Subtype.ext (hUinj f.1.1 f.1.2 (congrArg (fun x : W ↦ x.1.1) hf)))
  let S := {C : AdelicCusp F 𝔫 // C ∈ CInftySet 𝔞 𝔫 ∧ C ∉ CInftySet (𝔞 * 𝔮) 𝔫}
  let : Fintype S := Fintype.ofFinite S
  set v₀ := primePlace 𝔮 h𝔮
  have hq_eq : 𝔮 = primeIdeal0 v₀ := Subtype.ext rfl
  have hq_exp_v₀ : (narrowRayModulus 𝔮).exponent v₀ = 1 := by
    rw [hq_eq]; exact narrowRayModulus_exponent_primeIdeal0_self v₀
  have ha_exp_v₀ : (narrowRayModulus 𝔞).exponent v₀ = 0 := by
    by_contra hne; exact h𝔮𝔞 ((Modulus.mem_support_iff (narrowRayModulus 𝔞) v₀).mp
      ((Modulus.mem_support_iff_exponent_ne_zero _ v₀).mpr hne))
  have hn_pos_v₀ : 0 < (narrowRayModulus 𝔫).exponent v₀ :=
    Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff _ v₀).mpr h𝔮𝔫)
  have hq_exp_ne : ∀ v, v ≠ v₀ → (narrowRayModulus 𝔮).exponent v = 0 := fun v hv ↦ by
    rw [hq_eq]; exact narrowRayModulus_exponent_primeIdeal0_ne hv
  have hle_of_S : ∀ s : S, Valued.v (invCol s.1.out 0 v₀) ≤ Valued.v (invCol s.1.out 1 v₀) := fun s ↦ by
    by_contra hgt; push Not at hgt
    apply s.2.2; rw [mem_CInftySet_out]
    intro v
    by_cases hv : v = v₀
    · subst hv
      rw [narrowRayModulus_exponent_mul, ha_exp_v₀, zero_add, hq_exp_v₀,
        min_eq_left hn_pos_v₀, max_eq_left hgt.le]
      rcases eq_or_ne (Valued.v (invCol s.1.out 1 v₀)) 0 with h0 | hne0
      · simp [h0]
      · have hx0 : Valued.v (invCol s.1.out 0 v₀) ≠ 0 := (pos_iff_ne_zero.mpr hne0 |>.trans hgt).ne'
        rw [← WithZero.exp_log hne0, ← WithZero.exp_log hx0] at hgt ⊢
        rw [← WithZero.exp_add]
        exact WithZero.exp_le_exp.mpr (by have := WithZero.exp_lt_exp.mp hgt; omega)
    · simpa [narrowRayModulus_exponent_mul, hq_exp_ne v hv] using (mem_CInftySet_out.mp s.2.1) v
  choose r₀ hr₀_le hr₀_other using fun s : S ↦ exists_unique_coset_of_le 𝔮 h𝔮 (hle_of_S s)
  have hmem_S : ∀ s : S, mkAdelicCusp 𝔫 (s.1.out * heckeCosetRep 𝔮 h𝔮 (r₀ s)) ∈
      CInftySet 𝔞 𝔫 ∧ mkAdelicCusp 𝔫 (s.1.out * heckeCosetRep 𝔮 h𝔮 (r₀ s)) ∉ CInftySet (𝔞 * 𝔮) 𝔫 := fun s ↦ by
    refine ⟨cuspInftyPred_heckeCosetRep_self h𝔮 (r₀ s) (mem_CInftySet_out.mp s.2.1), fun hmem ↦ ?_⟩
    have hv := hmem v₀
    rw [narrowRayModulus_exponent_mul, ha_exp_v₀, zero_add, hq_exp_v₀,
      min_eq_left hn_pos_v₀, max_eq_right (hr₀_le s)] at hv
    have hy0 : Valued.v (invCol (s.1.out * heckeCosetRep 𝔮 h𝔮 (r₀ s)) 1 v₀) ≠ 0 := fun h0 ↦
      max_invCol_ne_zero _ v₀ (by rw [max_eq_right (hr₀_le s), h0])
    have hlt := mul_lt_mul_of_pos_right (show WithZero.exp (-1 : ℤ) < 1 by simp) (pos_iff_ne_zero.mpr hy0)
    rw [one_mul] at hlt; exact (hv.trans_lt hlt).false
  let σ : S → S := fun s ↦ ⟨mkAdelicCusp 𝔫 (s.1.out * heckeCosetRep 𝔮 h𝔮 (r₀ s)), hmem_S s⟩
  have heq_out : ∀ s : S, (adelicCuspSetoid F 𝔫).r (σ s).1.out (s.1.out * heckeCosetRep 𝔮 h𝔮 (r₀ s)) := fun s ↦
    Quotient.exact (Quotient.out_eq (σ s).1)
  choose b_s hb_s u_s hu_s hrep_s using heq_out
  let ε : S → ℂ := fun s ↦ borelSign k ℂ (b_s s)
  have hε : ∀ s, ε s = 1 ∨ ε s = -1 := fun s ↦ by classical unfold ε borelSign; split_ifs <;> simp
  let ev : W →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun f s ↦ adelicNormConstTerm k 𝔫 f.1.1 s.1.out
      map_add' := fun f₁ f₂ ↦ funext fun s ↦ adelicNormConstTerm_add (hVM f₁.1.2) (hVM f₂.1.2) _
      map_smul' := fun c f ↦ funext fun s ↦ adelicNormConstTerm_smul c (hVM f.1.2) _ }
  let P_op : Module.End ℂ (S → ℂ) :=
    { toFun := fun v s ↦ ε s * v (σ s)
      map_add' := fun _ _ ↦ funext fun s ↦ by simp [mul_add]
      map_smul' := fun c _ ↦ funext fun s ↦ by simp [mul_left_comm] }
  set Nq : ℂ := (Ideal.absNorm 𝔮.1 : ℂ) ^ (k - 1).toNat
  have hev_U : ∀ f : W, ev (UW f) = Nq • P_op (ev f) := fun f ↦ funext fun s ↦ by
    have hother : ∀ r : 𝓞 F ⧸ 𝔮.1, r ≠ r₀ s →
        rawConstTerm 𝔫 f.1.1 (s.1.out * heckeCosetRep 𝔮 h𝔮 r) = 0 := fun r hr ↦ by
      refine f.2 _ fun v ↦ ?_
      by_cases hv : v = v₀
      · subst hv; rw [narrowRayModulus_exponent_mul, ha_exp_v₀, zero_add, hq_exp_v₀, min_eq_left hn_pos_v₀]
        exact (hr₀_other s r hr).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)
      · simpa [narrowRayModulus_exponent_mul, hq_exp_ne v hv,
          invCol_heckeCosetRep_ne 𝔮 h𝔮 r s.1.out 0 hv,
          invCol_heckeCosetRep_ne 𝔮 h𝔮 r s.1.out 1 hv] using (mem_CInftySet_out.mp s.2.1) v
    have hsum : ∑ r : 𝓞 F ⧸ 𝔮.1, rawConstTerm 𝔫 f.1.1 (s.1.out * heckeCosetRep 𝔮 h𝔮 r) =
        rawConstTerm 𝔫 f.1.1 (s.1.out * heckeCosetRep 𝔮 h𝔮 (r₀ s)) :=
      Finset.sum_eq_single (r₀ s) (fun r _ hr ↦ hother r hr) (fun h ↦ absurd (Finset.mem_univ _) h)
    have hnq_pos : (0 : ℝ) < Ideal.absNorm 𝔮.1 := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2))
    have hfac : (((Ideal.absNorm 𝔮.1 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * heckeNormFactor k 𝔮 = Nq := by
      unfold heckeNormFactor; dsimp only [Nq]
      have hk1R : ((k - 1).toNat : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [← Complex.ofReal_mul, ← Real.rpow_add hnq_pos,
        show (k : ℝ) / 2 + ((k : ℝ) / 2 - 1) = ((k - 1).toNat : ℝ) by linarith, Real.rpow_natCast]
      push_cast; rfl
    change adelicNormConstTerm k 𝔫 (heckeU k 𝔫 𝔮 f.1.1) s.1.out =
      Nq * (ε s * adelicNormConstTerm k 𝔫 f.1.1 (σ s).1.out)
    unfold adelicNormConstTerm
    rw [rawConstTerm_heckeU h𝔮 h𝔮𝔫 (hVM f.1.2), hsum,
      adelicConstWeight_heckeCosetRep_of_le k 𝔮 h𝔮 (r₀ s) (hle_of_S s) (hr₀_le s), Complex.ofReal_mul]
    rw [show (((Ideal.absNorm 𝔮.1 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
          (adelicConstWeight k (s.1.out * heckeCosetRep 𝔮 h𝔮 (r₀ s)) : ℂ) *
          (heckeNormFactor k 𝔮 * rawConstTerm 𝔫 f.1.1 (s.1.out * heckeCosetRep 𝔮 h𝔮 (r₀ s))) =
        ((((Ideal.absNorm 𝔮.1 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * heckeNormFactor k 𝔮) *
          adelicNormConstTerm k 𝔫 f.1.1 (s.1.out * heckeCosetRep 𝔮 h𝔮 (r₀ s)) by
        unfold adelicNormConstTerm; ring,
      hfac, hrep_s s, adelicNormConstTerm_mul_K1 (hVM f.1.2) (hu_s s),
      adelicNormConstTerm_mul_borel (hVM f.1.2) (hb_s s)]
    rfl
  have hev_pow : ∀ (n : ℕ) (f : W), ev ((UW ^ n) f) = (Nq ^ n) • (P_op ^ n) (ev f) := fun n ↦ by
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f; rw [pow_succ', pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        hev_U, ih, map_smul, smul_smul]
  obtain ⟨a, r, hr, hPper⟩ := exists_pow_period_signedPerm σ ε hε
  let L : Module.End ℂ W := (UW ^ r - (Nq ^ r) • (1 : Module.End ℂ W)) * (UW ^ a)
  have hL_ev : ∀ f : W, ev (L f) = 0 := fun f ↦ by
    change ev ((UW ^ r) ((UW ^ a) f) - (Nq ^ r) • ((UW ^ a) f)) = 0
    rw [map_sub, map_smul, ← mul_apply_eq_comp, ← pow_add, add_comm r a, hev_pow (a + r),
      hev_pow a, hPper, smul_smul, ← pow_add, add_comm r a, sub_self]
  have hUW_pow_inj : ∀ n : ℕ, Function.Injective (UW ^ n) := fun n ↦ by
    induction n with
    | zero => exact Function.injective_id
    | succ n ih =>
      have : ⇑(UW ^ (n + 1)) = ⇑UW ∘ ⇑(UW ^ n) := funext fun x ↦ by
        rw [pow_succ', mul_apply_eq_comp]; rfl
      rw [this]; exact hUW_inj.comp ih
  have hL_inj : Function.Injective L := by
    have hL_comp : ⇑L = ⇑(UW ^ r - (Nq ^ r) • (1 : Module.End ℂ W)) ∘ ⇑(UW ^ a) :=
      funext fun _ ↦ rfl
    rw [hL_comp]
    refine Function.Injective.comp ?_ (hUW_pow_inj a)
    refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ Subtype.ext (Subtype.ext ?_)
    have hsub : ((heckeU k 𝔫 𝔮) ^ r) f.1.1 - (Nq ^ r) • f.1.1 = 0 := by
      have h1 := congrArg (fun x : W ↦ x.1.1) hf
      simpa [hUW_pow r f] using h1
    exact hUpoly r hr f.1.1 f.1.2 (sub_eq_zero.mp hsub)
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  intro f hfV hf_van g hg
  by_cases hg' : mkAdelicCusp 𝔫 g ∈ CInftySet (𝔞 * 𝔮) 𝔫
  · exact hf_van g hg'
  · let s : S := ⟨mkAdelicCusp 𝔫 g, hg, hg'⟩
    obtain ⟨f₀, hf₀⟩ := hL_surj ⟨⟨f, hfV⟩, hf_van⟩
    have h0 : adelicNormConstTerm k 𝔫 f s.1.out = 0 := by
      have := congrFun (hL_ev f₀) s; simpa [ev, hf₀] using this
    obtain ⟨b, hb, u, hu, hgu⟩ := Quotient.exact (Quotient.out_eq s.1)
    have hg0 : adelicNormConstTerm k 𝔫 f g = 0 := by
      rw [hgu, adelicNormConstTerm_mul_K1 (hVM hfV) hu, adelicNormConstTerm_mul_borel (hVM hfV) hb,
        h0, mul_zero]
    exact (adelicNormConstTerm_eq_zero_iff k 𝔫 f g).mp hg0

/-- **Analytic DK21 Theorem 5.1 (Proof 2)**: any form `f` in a finite-dimensional `ℂ`-subspace
`V ≤ M_k(K₁(𝔫))` (`k ≥ 2`) on which every `U_𝔭` (`𝔭 ∈ pPrimesOfLevel p 𝔫`) acts injectively and
has no eigenvalue equal to a root of unity times `(N 𝔭)^{k - 1}`, whose constant terms vanish on
`CuspPUnram p 𝔫 = C_∞(𝔓, 𝔫)`, is a cusp form in `S_k(K₁(𝔫))`. -/
theorem cuspidal_of_heckeU_ordinary (P : PolarizationData F) {p : ℕ} {k : ℤ} (hk : 2 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {V : Submodule ℂ (AdelicFn F)} [FiniteDimensional ℂ V]
    (hVM : V ≤ ModularForms k (K1 𝔫))
    (hUstab : ∀ 𝔭 ∈ pPrimesOfLevel p 𝔫, ∀ f ∈ V, heckeU k 𝔫 (primeIdeal0 𝔭) f ∈ V)
    (hUinj : ∀ 𝔭 ∈ pPrimesOfLevel p 𝔫, ∀ f ∈ V, heckeU k 𝔫 (primeIdeal0 𝔭) f = 0 → f = 0)
    (hUpoly : ∀ 𝔭 ∈ pPrimesOfLevel p 𝔫, ∀ (r : ℕ), 1 ≤ r → ∀ f ∈ V,
      ((heckeU k 𝔫 (primeIdeal0 𝔭)) ^ r) f =
        (((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (k - 1).toNat) ^ r) • f → f = 0)
    {f : AdelicFn F} (hfV : f ∈ V)
    (hvan : ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 → normConstTerm P k 𝔫 f 𝒜 = 0) :
    f ∈ CuspForms k (K1 𝔫) := by
  classical
  have hvan_raw : ∀ g, mkAdelicCusp 𝔫 g ∈ CInftySet (pPartIdeal p 𝔫) 𝔫 → rawConstTerm 𝔫 f g = 0 :=
    fun g hg ↦ rawConstTerm_eq_zero_of_normConstTerm P (hVM hfV) hvan hg
  have hphaseA : ∀ (m : ℕ) (𝔞 : (Ideal (𝓞 F))⁰),
      (∀ v, (narrowRayModulus 𝔞).exponent v ≤ (narrowRayModulus 𝔫).exponent v) →
      (∀ v, 0 < (narrowRayModulus 𝔞).exponent v → v ∈ pPrimesOfLevel p 𝔫) →
      (∑ v ∈ pPrimesOfLevel p 𝔫, ((narrowRayModulus 𝔞).exponent v - 1)) = m →
      ∀ h ∈ V, (∀ g, mkAdelicCusp 𝔫 g ∈ CInftySet 𝔞 𝔫 → rawConstTerm 𝔫 h g = 0) →
        ∀ g, mkAdelicCusp 𝔫 g ∈ CInftySet (∏ v ∈ pPrimesOfLevel p 𝔫, primeIdeal0 v) 𝔫 →
          rawConstTerm 𝔫 h g = 0 := by
    intro m; induction m with
    | zero =>
      intro 𝔞 _ hsupp hsum h _ hh g hg; refine hh g fun v ↦ ?_
      have hle : (narrowRayModulus 𝔞).exponent v ≤
          (narrowRayModulus (∏ w ∈ pPrimesOfLevel p 𝔫, primeIdeal0 w)).exponent v := by
        by_cases h0 : (narrowRayModulus 𝔞).exponent v = 0
        · omega
        · have hvS := hsupp v (Nat.pos_of_ne_zero h0)
          have hsub0 := Finset.sum_eq_zero_iff.mp hsum v hvS
          have hprod_dvd : v.asIdeal ∣ (∏ w ∈ pPrimesOfLevel p 𝔫, primeIdeal0 w).1 := by
            rw [show (∏ w ∈ pPrimesOfLevel p 𝔫, primeIdeal0 w).1 =
                ∏ w ∈ pPrimesOfLevel p 𝔫, (primeIdeal0 w).1 from
              map_prod ((Ideal (𝓞 F))⁰).subtype (fun w ↦ primeIdeal0 w) (pPrimesOfLevel p 𝔫)]
            exact Finset.dvd_prod_of_mem (fun w ↦ (primeIdeal0 w).1) hvS
          have hpos : 0 < (narrowRayModulus (∏ w ∈ pPrimesOfLevel p 𝔫, primeIdeal0 w)).exponent v :=
            Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff _ v).mpr hprod_dvd)
          omega
      exact (hg v).trans (mul_le_mul_of_nonneg_right (WithZero.exp_le_exp.mpr (by omega)) zero_le)
    | succ m ih =>
      intro 𝔞 hle_n hsupp hsum h hhV hh
      obtain ⟨v₀, hv₀S, hv₀_gt⟩ : ∃ v₀ ∈ pPrimesOfLevel p 𝔫, 1 < (narrowRayModulus 𝔞).exponent v₀ := by
        by_contra! hall
        have : ∑ v ∈ pPrimesOfLevel p 𝔫, ((narrowRayModulus 𝔞).exponent v - 1) = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by have := hall v hv; omega
        omega
      have hv₀_dvd : v₀.asIdeal ∣ 𝔞.1 := (Modulus.mem_support_iff (narrowRayModulus 𝔞) v₀).mp
        ((Modulus.mem_support_iff_exponent_ne_zero _ v₀).mpr (by omega))
      let 𝔞' := idealDiv 𝔞 (primeIdeal0 v₀)
      have h𝔞_eq : 𝔞 = primeIdeal0 v₀ * 𝔞' := idealDiv_spec hv₀_dvd
      have hmul_exp : ∀ v, (narrowRayModulus 𝔞).exponent v =
          (if v = v₀ then 1 else 0) + (narrowRayModulus 𝔞').exponent v := fun v ↦ by
        rw [h𝔞_eq, narrowRayModulus_exponent_mul]
        by_cases hvv₀ : v = v₀
        · subst hvv₀; simp [narrowRayModulus_exponent_primeIdeal0_self]
        · simp [hvv₀, narrowRayModulus_exponent_primeIdeal0_ne hvv₀]
      have hv₀_dvd' : v₀.asIdeal ∣ 𝔞'.1 := (Modulus.mem_support_iff (narrowRayModulus 𝔞') v₀).mp
        ((Modulus.mem_support_iff_exponent_ne_zero _ v₀).mpr (by have := hmul_exp v₀; simp at this; omega))
      have : Finite (𝓞 F ⧸ (primeIdeal0 v₀).1) := Ideal.finiteQuotientOfFreeOfNeBot v₀.asIdeal v₀.ne_bot
      let : Fintype (𝓞 F ⧸ (primeIdeal0 v₀).1) := Fintype.ofFinite _
      let UW : Module.End ℂ (vanishSub (𝔞 := 𝔞) hVM) :=
        restrictHeckeU v₀.isPrime (pPrimesOfLevel_dvd p 𝔫 v₀ hv₀S) hVM (hUstab v₀ hv₀S)
      have hUW_surj : Function.Surjective UW := LinearMap.injective_iff_surjective.mp <|
        (injective_iff_map_eq_zero UW).mpr fun x hx ↦
          Subtype.ext (Subtype.ext (hUinj v₀ hv₀S x.1.1 x.1.2 (congrArg (fun y ↦ y.1.1) hx)))
      obtain ⟨h₀, hh₀⟩ := hUW_surj ⟨⟨h, hhV⟩, hh⟩
      have hh_van' : ∀ g, mkAdelicCusp 𝔫 g ∈ CInftySet 𝔞' 𝔫 → rawConstTerm 𝔫 h g = 0 := fun g hg ↦ by
        have heq : h = heckeU k 𝔫 (primeIdeal0 v₀) h₀.1.1 := (congrArg (fun y ↦ y.1.1) hh₀).symm
        rw [heq, rawConstTerm_heckeU v₀.isPrime (pPrimesOfLevel_dvd p 𝔫 v₀ hv₀S) (hVM h₀.1.2)]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦ h₀.2 _ ?_)
        rw [h𝔞_eq, mul_comm]
        exact cuspInftyPred_heckeCosetRep_step v₀.isPrime hv₀_dvd' (pPrimesOfLevel_dvd p 𝔫 v₀ hv₀S) r hg
      have hsum' : (∑ v ∈ pPrimesOfLevel p 𝔫, ((narrowRayModulus 𝔞').exponent v - 1)) = m := by
        have hdiff : ∑ v ∈ pPrimesOfLevel p 𝔫, ((narrowRayModulus 𝔞).exponent v - 1) =
            (∑ v ∈ pPrimesOfLevel p 𝔫, ((narrowRayModulus 𝔞').exponent v - 1)) + 1 := by
          rw [← Finset.add_sum_erase _ _ hv₀S, ← Finset.add_sum_erase (pPrimesOfLevel p 𝔫)
            (fun v ↦ (narrowRayModulus 𝔞').exponent v - 1) hv₀S]
          have h1 := hmul_exp v₀; simp at h1
          have h2 : ∑ v ∈ (pPrimesOfLevel p 𝔫).erase v₀, ((narrowRayModulus 𝔞).exponent v - 1) =
              ∑ v ∈ (pPrimesOfLevel p 𝔫).erase v₀, ((narrowRayModulus 𝔞').exponent v - 1) :=
            Finset.sum_congr rfl fun v hv ↦ by have := hmul_exp v; simp [Finset.ne_of_mem_erase hv] at this; omega
          omega
        omega
      refine ih 𝔞' (fun v ↦ ?_) (fun v hv ↦ hsupp v ?_) hsum' h hhV hh_van'
      · have hm := hmul_exp v; have hn := hle_n v
        by_cases hvv₀ : v = v₀
        · subst hvv₀; simp at hm; omega
        · simp [hvv₀] at hm; omega
      · have hm := hmul_exp v
        by_cases hvv₀ : v = v₀
        · subst hvv₀; simp at hm; omega
        · simp [hvv₀] at hm; omega
  have hpPart_exp : ∀ v, (narrowRayModulus (pPartIdeal p 𝔫)).exponent v =
      if v ∈ pPrimesOfLevel p 𝔫 then (narrowRayModulus 𝔫).exponent v else 0 := fun v ↦ by
    have hpow_exp : ∀ (w : HeightOneSpectrum (𝓞 F)) (e : ℕ),
        (narrowRayModulus (primeIdeal0 w ^ e)).exponent v = if v = w then e else 0 := fun w e ↦ by
      induction e with
      | zero => simp [narrowRayModulus_exponent_one]
      | succ e ih =>
        rw [pow_succ, narrowRayModulus_exponent_mul, ih]
        by_cases hvw : v = w
        · subst hvw; simp [narrowRayModulus_exponent_primeIdeal0_self]
        · simp [hvw, narrowRayModulus_exponent_primeIdeal0_ne hvw]
    have hprod_exp : ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
        (narrowRayModulus (∏ w ∈ s, primeIdeal0 w ^ (narrowRayModulus 𝔫).exponent w)).exponent v =
          if v ∈ s then (narrowRayModulus 𝔫).exponent v else 0 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [narrowRayModulus_exponent_one]
      | @insert w s hws ih =>
        rw [Finset.prod_insert hws, narrowRayModulus_exponent_mul, hpow_exp, ih]
        by_cases hvw : v = w
        · subst hvw; simp [hws]
        · simp [hvw]
    exact hprod_exp (pPrimesOfLevel p 𝔫)
  have hvan_sqfree : ∀ g, mkAdelicCusp 𝔫 g ∈ CInftySet (∏ v ∈ pPrimesOfLevel p 𝔫, primeIdeal0 v) 𝔫 →
      rawConstTerm 𝔫 f g = 0 :=
    hphaseA _ (pPartIdeal p 𝔫) (fun v ↦ by rw [hpPart_exp]; split_ifs <;> omega)
      (fun v hv ↦ by rw [hpPart_exp] at hv; split_ifs at hv with h; exact h; omega) rfl f hfV hvan_raw
  have hnot_dvd_prod : ∀ (v₀ : HeightOneSpectrum (𝓞 F)) (U : Finset (HeightOneSpectrum (𝓞 F))),
      v₀ ∉ U → ¬ v₀.asIdeal ∣ (∏ v ∈ U, primeIdeal0 v).1 := fun v₀ U ↦ by
    induction U using Finset.induction_on with
    | empty =>
      intro _ h; rw [Finset.prod_empty, Submonoid.coe_one, Ideal.one_eq_top] at h
      exact v₀.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd h))
    | @insert w U' hwU' ihU =>
      intro hmem h; rw [Finset.prod_insert hwU', Submonoid.coe_mul] at h
      rcases (Ideal.prime_of_isPrime v₀.ne_bot v₀.isPrime).dvd_or_dvd h with hvw | hd'
      · exact hmem (HeightOneSpectrum.ext ((w.isPrime.isMaximal w.ne_bot).eq_of_le
          v₀.isPrime.ne_top (Ideal.le_of_dvd hvw)).symm ▸ Finset.mem_insert_self w U')
      · exact ihU (fun hm ↦ hmem (Finset.mem_insert_of_mem hm)) hd'
  have hphaseB : ∀ T : Finset (HeightOneSpectrum (𝓞 F)), T ⊆ pPrimesOfLevel p 𝔫 →
      ∀ h ∈ V, (∀ g, mkAdelicCusp 𝔫 g ∈ CInftySet (∏ v ∈ T, primeIdeal0 v) 𝔫 → rawConstTerm 𝔫 h g = 0) →
        ∀ g, rawConstTerm 𝔫 h g = 0 := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _ h _ hh g; exact hh g fun v ↦ by simp [narrowRayModulus_exponent_one]
    | @insert v₀ T hv₀T ih =>
      intro hTsub h hhV hh
      have hv₀S : v₀ ∈ pPrimesOfLevel p 𝔫 := hTsub (Finset.mem_insert_self v₀ T)
      have hstep := vanish_step_remove_prime P hk v₀.isPrime (pPrimesOfLevel_dvd p 𝔫 v₀ hv₀S)
        (hnot_dvd_prod v₀ T hv₀T) hVM (hUstab v₀ hv₀S) (hUinj v₀ hv₀S) (hUpoly v₀ hv₀S) h hhV
        (by simpa [Finset.prod_insert hv₀T, mul_comm] using hh)
      exact ih (Finset.Subset.trans (Finset.subset_insert v₀ T) hTsub) h hhV hstep
  exact (mem_CuspForms_iff_rawConstTerm_eq_zero (hVM hfV)).mpr
    (hphaseB (pPrimesOfLevel p 𝔫) Finset.Subset.rfl f hfV hvan_sqfree)

end Lib.HilbertModularForms
