module

public import Lib.HilbertModularForms.Eisenstein.ModifiedW
public import Lib.HilbertModularForms.Silliman.Dyadic.DiagRestrictForm
public import Lib.HilbertModularForms.Silliman.Dyadic.DyadicDiamondSlashCore
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import Lib.HilbertModularForms.Newforms.DescentAux
import Lib.HilbertModularForms.Silliman.Dyadic.DyadicDiamondSlashK1
import Lib.HilbertModularForms.Silliman.Dyadic.DyadicU2Norm
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma

/-!
# Nebentypus of the diagonal restrictions of `W_1(ψ, 1)` under `Γ₀(2^b) ∩ Γ₁(M')`

`exists_dyadic_diamond_slash`: there is a homomorphism `δ : (ℤ/2^b)ˣ → Cl⁺_𝔠` such that for every
`γ ∈ Γ₀(2^b) ∩ Γ₁(M')` there is `u` with `F_ψ ∣ γ = ψ(δ u) F_ψ` for all `ψ`, where
`F_ψ = diagRestrictForm (analyticWk P 1 𝔠 T ∅ ψ .one)`.

`δ u` is the inverse of the narrow ray class mod `𝔠` of a positive lift of `u`
(`residueSignRayClass` of `(u mod 𝔠, +)`), using `2^b ∈ 𝔠` (`two_pow_mem`).
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

namespace DyadicDiamond

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
  CongruenceSubgroup TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField MatrixGroups

variable {F : Type} [Field F] [NumberField F]

/-- A positive integer `α` with `α γ₁₁ ≡ 1 (mod N)` for `γ ∈ Γ₀(N)`. -/
lemma exists_alpha {N : ℕ} (hN : 1 < N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ∃ α : ℕ, α ≠ 0 ∧ (N : ℤ) ∣ α * γ 1 1 - 1 ∧ Nat.Coprime α N := by
  have : Fact (1 < N) := ⟨hN⟩
  have hd := γ.det_coe
  rw [Matrix.det_fin_two] at hd
  rw [Gamma0_mem] at hγ
  have hmod : ((γ 0 0 : ℤ) : ZMod N) * (γ 1 1 : ZMod N) = 1 := by
    have h := congrArg (fun x : ℤ ↦ (x : ZMod N)) hd
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, hγ, mul_zero, sub_zero] at h
    exact h
  set α := ((γ 0 0 : ℤ) : ZMod N).val with hαdef
  have hαcast : ((α : ℕ) : ZMod N) = ((γ 0 0 : ℤ) : ZMod N) := ZMod.natCast_zmod_val _
  have hdvd : (N : ℤ) ∣ α * γ 1 1 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hαcast, hmod, sub_self]
  refine ⟨α, fun h0 ↦ ?_, hdvd, ?_⟩
  · rw [h0] at hαcast
    rw [← hαcast] at hmod
    simp at hmod
  · obtain ⟨t, ht⟩ := hdvd
    exact Nat.isCoprime_iff_coprime.mp ⟨γ 1 1, -t, by linear_combination ht⟩

omit [NumberField F] in
/-- An integer coprime to `N ∈ 𝔫` avoids every prime dividing `𝔫`. -/
lemma natCast_notMem {𝔫 : (Ideal (𝓞 F))⁰} {N : ℕ} (hN𝔫 : (N : 𝓞 F) ∈ 𝔫.1) {α : ℕ}
    (hcop : Nat.Coprime α N) :
    ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (α : 𝓞 F) ∉ v.asIdeal := by
  intro v hv hα
  have h := (Nat.isCoprime_iff_coprime.mpr hcop).intCast (R := 𝓞 F)
  simp only [Int.cast_natCast] at h
  obtain ⟨u, w, huw⟩ := h
  have hNv : (N : 𝓞 F) ∈ v.asIdeal := Ideal.le_of_dvd hv hN𝔫
  apply v.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← huw]
  exact add_mem (Ideal.mul_mem_left _ _ hα) (Ideal.mul_mem_left _ _ hNv)

/-- `2^b ∈ 𝔠` when `2^b M' ∈ 𝔠`, `M'` is odd and every prime of `𝔠` lies over `2`. -/
lemma two_pow_mem {𝔠 : (Ideal (𝓞 F))⁰}
    (h𝔠_p : ∀ v ∈ (narrowRayModulus 𝔠).support, (2 : 𝓞 F) ∈ v.asIdeal)
    {b M' : ℕ} (hM'odd : Odd M') (hN : ((2 ^ b * M' : ℕ) : 𝓞 F) ∈ 𝔠.1) :
    ((2 ^ b : ℕ) : 𝓞 F) ∈ 𝔠.1 := by
  have hcop : 𝔠.1 ⊔ Ideal.span {(M' : 𝓞 F)} = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have h𝔠m : 𝔠.1 ≤ m := le_sup_left.trans hle
    have hMm : (M' : 𝓞 F) ∈ m := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hm0 : m ≠ ⊥ := fun h ↦ ne_zero_ideal0 𝔠 (eq_bot_iff.mpr (h ▸ h𝔠m))
    let v : HeightOneSpectrum (𝓞 F) := ⟨m, hm.isPrime, hm0⟩
    have h2 : (2 : 𝓞 F) ∈ m :=
      h𝔠_p v ((Modulus.mem_support_iff _ v).mpr (Ideal.dvd_iff_le.mpr h𝔠m))
    obtain ⟨k, hk⟩ := hM'odd
    have h1 : (1 : 𝓞 F) ∈ m := by
      have : (1 : 𝓞 F) = (M' : 𝓞 F) - 2 * k := by rw [hk]; push_cast; ring
      rw [this]; exact sub_mem hMm (Ideal.mul_mem_right _ _ h2)
    exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have h1 : (1 : 𝓞 F) ∈ 𝔠.1 ⊔ Ideal.span {(M' : 𝓞 F)} := hcop ▸ Submodule.mem_top
  obtain ⟨c, hc, r, hr, hcr⟩ := Submodule.mem_sup.mp h1
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  have : ((2 ^ b : ℕ) : 𝓞 F) = (2 : 𝓞 F) ^ b * c + s * ((2 ^ b * M' : ℕ) : 𝓞 F) := by
    calc ((2 ^ b : ℕ) : 𝓞 F) = (2 : 𝓞 F) ^ b * (c + s * M') := by rw [hcr]; push_cast; ring
      _ = _ := by push_cast; ring
  rw [this]
  exact add_mem (Ideal.mul_mem_left _ _ hc) (Ideal.mul_mem_left _ _ hN)

/-- Reduction `ℤ/2^b → 𝓞_F/𝔠` (for `2^b ∈ 𝔠`). -/
def residueZMod {𝔠 : (Ideal (𝓞 F))⁰} (b : ℕ) (h2b : ((2 ^ b : ℕ) : 𝓞 F) ∈ 𝔠.1) :
    ZMod (2 ^ b) →+* 𝓞 F ⧸ 𝔠.1 :=
  (Ideal.Quotient.lift (Ideal.span {((2 ^ b : ℕ) : ℤ)}) (Int.castRingHom _) fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have h0 : (((2 ^ b : ℕ) : ℤ) : 𝓞 F ⧸ 𝔠.1) = 0 := by
      rw [Int.cast_natCast, ← map_natCast (Ideal.Quotient.mk 𝔠.1), Ideal.Quotient.eq_zero_iff_mem]
      exact h2b
    rw [map_mul, eq_intCast (Int.castRingHom _) ((2 ^ b : ℕ) : ℤ), h0, mul_zero]).comp
    (Int.quotientSpanNatEquivZMod (2 ^ b)).symm.toRingHom

/-- `δ u = [(lift of u)]⁻¹ ∈ Cl⁺_𝔠`. -/
def deltaHom (𝔠 : (Ideal (𝓞 F))⁰) (b : ℕ) (h2b : ((2 ^ b : ℕ) : 𝓞 F) ∈ 𝔠.1) :
    (ZMod (2 ^ b))ˣ →* NarrowRayClassGroup 𝔠 :=
  ((residueSignRayClass (narrowRayModulus 𝔠)).comp
    ((Units.map (residueZMod b h2b).toMonoidHom).prod 1))⁻¹

lemma valuation_natUnit {α : ℕ} (hα0 : α ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (hv : (α : 𝓞 F) ∉ v.asIdeal) :
    v.valuation F ((natUnit (F := F) α hα0 : Fˣ) : F) = 1 := by
  rw [show ((natUnit (F := F) α hα0 : Fˣ) : F) = algebraMap (𝓞 F) F (α : 𝓞 F) by
      simp [natUnit],
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  exact hv

/-- The ray class mod `𝔠` of `(α)⁻¹` is `δ (α mod 2^b)`. -/
lemma classMap_invNatIdeal {𝔠 𝔫 : (Ideal (𝓞 F))⁰} (h : narrowRayModulus 𝔠 ∣ narrowRayModulus 𝔫)
    {b : ℕ} (h2b : ((2 ^ b : ℕ) : 𝓞 F) ∈ 𝔠.1) {α : ℕ} (hα0 : α ≠ 0)
    (hαv : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (α : 𝓞 F) ∉ v.asIdeal)
    (hcop2 : Nat.Coprime α (2 ^ b)) :
    classMap h (rayClassMk (narrowRayModulus 𝔫) (invNatIdeal 𝔫 α hα0 hαv)) =
      deltaHom 𝔠 b h2b (ZMod.unitOfCoprime α hcop2) := by
  have hmem : natUnit (F := F) α hα0 ∈ primeToSubgroup (narrowRayModulus 𝔠) :=
    mem_primeToSubgroup.mpr fun v hv ↦
      valuation_natUnit hα0 (hαv v (hv.trans (Modulus.dvd_iff.mp h).1))
  set x : primeToSubgroup (narrowRayModulus 𝔠) := ⟨natUnit α hα0, hmem⟩ with hx
  have hLHS : classMap h (rayClassMk (narrowRayModulus 𝔫) (invNatIdeal 𝔫 α hα0 hαv)) =
      principalRayClass (narrowRayModulus 𝔠) x⁻¹ := by
    rw [classMap_rayClassMk, principalRayClass_apply]
    congr 1
    apply Subtype.ext
    rw [TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion,
      TauCeti.NumberFieldArithmetic.coe_principalIdealAway, coe_invNatIdeal]
    rfl
  have hres : residueSignHom (narrowRayModulus 𝔠) x =
      ((Units.map (residueZMod b h2b).toMonoidHom).prod 1) (ZMod.unitOfCoprime α hcop2) := by
    refine Prod.ext ?_ ?_
    · rw [residueSignHom_fst]
      ext
      rw [coe_residueHom, residue_eq x (a := (α : 𝓞 F)) (b := 1) (by simp) (by simp [x, natUnit])]
      simp [residueZMod]
      exact map_natCast (Ideal.Quotient.mk (𝔠 : Ideal (𝓞 F))) α
    · rw [residueSignHom_snd]
      refine (modulusSignHom_eq_one_iff _).mpr fun w _ ↦ ?_
      simp only [x, natUnit, Units.val_mk0, map_natCast]
      exact_mod_cast Nat.pos_of_ne_zero hα0
  rw [hLHS, ← residueSignRayClass_residueSignHom, map_inv, map_inv, hres]
  rfl

lemma coe_diagRestrictForm [NumberField.IsTotallyReal F] (P : PolarizationData F)
    (hP : P.t 1 = 1) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {N : ℕ} [NeZero N]
    (hN : ((N : 𝓞 F) : F) ∈ ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F))
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    ⇑(diagRestrictForm P hP hN hf) = diagRestrictFun P f := rfl

end DyadicDiamond

open IsDedekindDomain NumberField Lib.HilbertModularForms CongruenceSubgroup
  TauCeti.GlobalNumberFields DyadicDiamond
open scoped MatrixGroups nonZeroDivisors NumberField ModularForm

/-- **Nebentypus of the diagonal restrictions under `Γ₀(2^b) ∩ Γ₁(M')`.** -/
theorem exists_dyadic_diamond_slash {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (hP : P.t 1 = 1)
    {𝔠 : (Ideal (𝓞 F))⁰} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (h𝔠_p : ∀ v ∈ (narrowRayModulus 𝔠).support, (2 : 𝓞 F) ∈ v.asIdeal)
    {b M' : ℕ} [NeZero (2 ^ b * M')] (hb : 1 ≤ b) (hM'odd : Odd M')
    (hN_dvd : (((2 ^ b * M' : ℕ) : 𝓞 F) : F) ∈
      ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
        ((wkLevel 𝔠 T ∅ .one).1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ δ : (ZMod (2 ^ b))ˣ →* NarrowRayClassGroup 𝔠,
      ∀ γ : SL(2, ℤ), γ ∈ Gamma0 (2 ^ b) → γ ∈ Gamma1 M' →
        ∃ u : (ZMod (2 ^ b))ˣ, ∀ (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ)
          (hhas : HasEisensteinVariant P 1 𝔠 ∅ ψ .one),
          (⇑(diagRestrictForm P hP hN_dvd (ModularFormsChar_le 1 (wkLevel 𝔠 T ∅ .one) _
              (analyticWk_mem_char P 1 𝔠 T ∅ ψ .one hhas))) ∣[(Module.finrank ℚ F : ℤ) * 1] γ) =
            ((ψ (δ u) : ℂˣ) : ℂ) • ⇑(diagRestrictForm P hP hN_dvd
              (ModularFormsChar_le 1 (wkLevel 𝔠 T ∅ .one) _
                (analyticWk_mem_char P 1 𝔠 T ∅ ψ .one hhas))) := by
  have hN𝔫 : ((2 ^ b * M' : ℕ) : 𝓞 F) ∈ (wkLevel 𝔠 T ∅ .one).1 := N_mem_ideal P hP hN_dvd
  have hN𝔠 : ((2 ^ b * M' : ℕ) : 𝓞 F) ∈ 𝔠.1 :=
    Ideal.le_of_dvd (dvd_mul_right 𝔠.1 (prodIdeal T).1) hN𝔫
  have h2b := two_pow_mem h𝔠_p hM'odd hN𝔠
  refine ⟨deltaHom 𝔠 b h2b, fun γ hγ0 hγ1 ↦ ?_⟩
  have hγN : γ ∈ Gamma0 (2 ^ b * M') :=
    DyadicU2.gammaMixed_le_Gamma0 hM'odd (Subgroup.mem_inf.mpr ⟨hγ0, hγ1⟩)
  have hN1 : 1 < 2 ^ b * M' := by
    have h2 : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    have hM : 1 ≤ M' := hM'odd.pos
    nlinarith
  obtain ⟨α, hα0, hα, hcop⟩ := exists_alpha hN1 hγN
  have hαv := natCast_notMem hN𝔫 hcop
  have hcop2 : Nat.Coprime α (2 ^ b) := Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hcop
  refine ⟨ZMod.unitOfCoprime α hcop2, fun ψ hhas ↦ ?_⟩
  rw [coe_diagRestrictForm]
  funext τ
  rw [diagRestrictFun_slash, slash_component_eq_char P hP
    (analyticWk_mem_char P 1 𝔠 T ∅ ψ .one hhas) hN_dvd hγN hα0 hα hαv]
  have hχ : ((wkChar 𝔠 T ∅ .one ψ (rayClassMk (narrowRayModulus (wkLevel 𝔠 T ∅ .one))
      (invNatIdeal (wkLevel 𝔠 T ∅ .one) α hα0 hαv)) : ℂˣ) : ℂ) =
      ((ψ (deltaHom 𝔠 b h2b (ZMod.unitOfCoprime α hcop2)) : ℂˣ) : ℂ) := by
    simp only [wkChar, MonoidHom.comp_apply]
    rw [classMap_invNatIdeal (narrowRayModulus_dvd_wkLevel 𝔠 T ∅ .one) h2b hα0 hαv hcop2]
  rw [Pi.smul_apply, Pi.smul_apply, hχ]
  rfl

end Lib.HilbertModularForms.Silliman.Dyadic
