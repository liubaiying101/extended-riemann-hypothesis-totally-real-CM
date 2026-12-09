module

public import Lib.BrumerStark.DyadicEq.CyclotomicDVR
public import Lib.BrumerStark.Statement.DyadicTarget
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Dyadic Inertia Norm, High Ring `R_hi`, and Product Embedding `R_hi ↪ ∏ R_{Φ_j}`

Formalizes the group-ring decomposition of BS2 Lemma 1.2(3) (`L112–114`):

* Cyclic `2`-group parameters `gammaExp`, `tauExp`, `inertiaLevel` (`r`), and `hiRange` (`Ioc r N`)
  for `G = Gal(H/F) = ⟨c⟩ × ⟨γ⟩` and `τ = γ^n` in `DyadicData F H`, with `galEquivProd`.
* The canonical `ℤ_2`-algebra homomorphisms `dyadicHiRingToComp : R_hi →ₐ[ℤ_2] dyadicCompRing j`
  and product embedding `dyadicHiRingPiMap : R_hi →ₐ[ℤ_2] ∏_{j ∈ Ioc r N} dyadicCompRing j`,
  proved injective with finite-index image.
* The degenerate edge case `D.τ = 1`, where `dyadicHiRing F H D.τ` is a subsingleton.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra IsMulCommutative

namespace Lib.BrumerStark

/-! ### Cyclic `2`-group parameters of `DyadicData` -/

section GroupStructure

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- The exponent `N` such that `orderOf D.γ = 2 ^ N`. -/
def DyadicData.gammaExp (D : DyadicData F H) : ℕ :=
  padicValNat 2 (orderOf D.γ)

/-- The exponent `m` such that `orderOf D.τ = 2 ^ m`. -/
def DyadicData.tauExp (D : DyadicData F H) : ℕ :=
  padicValNat 2 (orderOf D.τ)

/-- The inertia level `r = N - m` such that `⟨D.τ⟩ = ⟨D.γ ^ (2 ^ r)⟩`. -/
def DyadicData.inertiaLevel (D : DyadicData F H) : ℕ :=
  D.gammaExp - D.tauExp

/-- The index set `Ioc r N = {r + 1, ..., N}` of high-level cyclotomic components `Φ_j`. -/
def DyadicData.hiRange (D : DyadicData F H) : Finset ℕ :=
  Finset.Ioc D.inertiaLevel D.gammaExp

/-- Every `DyadicData` has nonempty `S = S_2(F)` (since `2` is a non-unit in `𝓞 F`). -/
theorem DyadicData.S_nonempty (D : DyadicData F H) : D.S.Nonempty := by
  have hne : Ideal.span {(2 : 𝓞 F)} ≠ ⊤ := fun htop ↦ by
    have h1 := congrArg Ideal.absNorm htop
    rw [show (2 : 𝓞 F) = ((2 : ℕ) : 𝓞 F) by norm_num, Ideal.absNorm_span_natCast, Ideal.absNorm_top, RingOfIntegers.rank] at h1
    have hlt : 1 < 2 ^ Module.finrank ℚ F := one_lt_pow₀ (by norm_num) (by have := D.hF; omega); omega
  obtain ⟨M, hM, h2M⟩ := Ideal.exists_le_maximal _ hne
  exact ⟨⟨M, hM.isPrime, fun h ↦ two_ne_zero (Ideal.mem_bot.mp (h ▸ h2M (Ideal.subset_span rfl)))⟩, D.hS_all _ (h2M (Ideal.subset_span rfl))⟩

private lemma DyadicData.orderOf_eq_two_pow_padicVal (D : DyadicData F H) (g : H ≃ₐ[F] H) :
    orderOf g = 2 ^ padicValNat 2 (orderOf g) := by
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp D.hG_two) g; rw [hk, Nat.padicValNat_def, Nat.multiplicity_prime_pow]

/-- `orderOf D.γ = 2 ^ D.gammaExp`. -/
theorem DyadicData.orderOf_gamma_eq_two_pow (D : DyadicData F H) : orderOf D.γ = 2 ^ D.gammaExp := D.orderOf_eq_two_pow_padicVal D.γ

/-- `orderOf D.τ = 2 ^ D.tauExp`. -/
theorem DyadicData.orderOf_tau_eq_two_pow (D : DyadicData F H) : orderOf D.τ = 2 ^ D.tauExp := D.orderOf_eq_two_pow_padicVal D.τ

/-- `D.tauExp ≤ D.gammaExp`. -/
theorem DyadicData.tauExp_le_gammaExp (D : DyadicData F H) : D.tauExp ≤ D.gammaExp := by
  refine (Nat.pow_dvd_pow_iff_le_right one_lt_two).mp ?_; rw [← D.orderOf_tau_eq_two_pow]
  exact orderOf_dvd_of_pow_eq_one (by change (D.γ ^ D.n) ^ (2 ^ D.gammaExp) = 1; rw [← pow_mul, mul_comm, pow_mul, ← D.orderOf_gamma_eq_two_pow, pow_orderOf_eq_one, one_pow])

/-- `D.τ = 1` iff `D.inertiaLevel = D.gammaExp` (equivalently `D.hiRange = ∅`). -/
theorem DyadicData.tau_eq_one_iff (D : DyadicData F H) : D.τ = 1 ↔ D.inertiaLevel = D.gammaExp := by
  have hle := D.tauExp_le_gammaExp; rw [DyadicData.inertiaLevel, ← orderOf_eq_one_iff, D.orderOf_tau_eq_two_pow]
  have h1 : 2 ^ D.tauExp = 1 ↔ D.tauExp = 0 := by simp
  rw [h1]; omega

/-- `⟨D.τ⟩ = ⟨D.γ ^ (2 ^ D.inertiaLevel)⟩` in `Gal(H/F)`. -/
theorem DyadicData.zpowers_tau_eq_zpowers_gamma_pow (D : DyadicData F H) :
    Subgroup.zpowers D.τ = Subgroup.zpowers (D.γ ^ (2 ^ D.inertiaLevel)) := by
  have hle := D.tauExp_le_gammaExp; have hr : D.inertiaLevel + D.tauExp = D.gammaExp := Nat.sub_add_cancel hle
  have hdvd : 2 ^ D.gammaExp ∣ D.n * 2 ^ D.tauExp := by
    rw [← D.orderOf_gamma_eq_two_pow]; refine orderOf_dvd_of_pow_eq_one ?_
    rw [pow_mul]; change D.τ ^ 2 ^ D.tauExp = 1; rw [← D.orderOf_tau_eq_two_pow, pow_orderOf_eq_one]
  obtain ⟨k, hk⟩ : 2 ^ D.inertiaLevel ∣ D.n := by rw [← hr, pow_add] at hdvd; exact Nat.dvd_of_mul_dvd_mul_right (pow_pos two_pos _) hdvd
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ⟨(k : ℤ), by simp [DyadicData.τ, hk, pow_mul]⟩) ?_
  rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow', D.orderOf_gamma_eq_two_pow, D.orderOf_tau_eq_two_pow,
    Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (Nat.sub_le D.gammaExp D.tauExp) : 2 ^ D.inertiaLevel ∣ 2 ^ D.gammaExp),
    ← hr, pow_add, Nat.mul_div_cancel_left _ (pow_pos two_pos _)]
  exact pow_ne_zero _ two_ne_zero

/-- `D.γ ^ (2 ^ D.gammaExp) = 1`. -/
theorem DyadicData.gamma_pow_two_pow_gammaExp (D : DyadicData F H) : D.γ ^ (2 ^ D.gammaExp) = 1 := by
  rw [← D.orderOf_gamma_eq_two_pow]; exact pow_orderOf_eq_one D.γ

/-- Auxiliary homomorphism `Multiplicative (ZMod m) →* M` sending `1 ↦ g` when `g ^ m = 1`. -/
def zmodPowHom {M : Type*} [Monoid M] (g : M) {m : ℕ} [NeZero m] (hg : g ^ m = 1) : Multiplicative (ZMod m) →* M where
  toFun x := g ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, ZMod.val_add, ← pow_add]; conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) m]
    rw [pow_add, pow_mul, hg, one_pow, one_mul]

private lemma zmodPowHom_ofAdd_one {M : Type*} [Monoid M] {g : M} {m : ℕ} [NeZero m] (hg : g ^ m = 1) :
    zmodPowHom g hg (Multiplicative.ofAdd 1) = g := by
  change g ^ (1 : ZMod m).val = g; by_cases hm : m = 1
  · subst hm; rw [show (1 : ZMod 1) = 0 from Subsingleton.elim _ _, ZMod.val_zero, pow_zero]; exact (by simpa using hg : g = 1).symm
  · have : Fact (1 < m) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne m, hm⟩⟩; rw [ZMod.val_one, pow_one]

/-- The group homomorphism `(ℤ/2ℤ) × (ℤ/2^N ℤ) → Gal(H/F)` sending `(ε, k) ↦ c^ε * γ^k`. -/
def DyadicData.galFromProd (D : DyadicData F H) : Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ D.gammaExp)) →* (H ≃ₐ[F] H) :=
  letI : NeZero (2 ^ D.gammaExp) := ⟨pow_ne_zero D.gammaExp two_ne_zero⟩
  (zmodPowHom (cmConjAut F H) (by rw [sq, cmConjAut_mul_self])).coprod (zmodPowHom D.γ D.gamma_pow_two_pow_gammaExp)

/-- `D.galFromProd` is bijective (`Gal(H/F) ≅ (ℤ/2ℤ) × (ℤ/2^N ℤ)`). -/
theorem DyadicData.galFromProd_bijective (D : DyadicData F H) : Function.Bijective D.galFromProd := by
  let : NeZero (2 ^ D.gammaExp) := ⟨pow_ne_zero D.gammaExp two_ne_zero⟩
  refine ⟨(injective_iff_map_eq_one D.galFromProd).mpr fun ⟨a, b⟩ hab ↦ ?_, fun σ ↦ ?_⟩
  · change (cmConjAut F H) ^ (Multiplicative.toAdd a).val * D.γ ^ (Multiplicative.toAdd b).val = 1 at hab
    rcases (by have := ZMod.val_lt (Multiplicative.toAdd a); omega : (Multiplicative.toAdd a).val = 0 ∨ (Multiplicative.toAdd a).val = 1) with ha | ha
    · have ha0 : Multiplicative.toAdd a = 0 := ZMod.val_injective 2 (by simpa using ha)
      have hdvd : orderOf D.γ ∣ (Multiplicative.toAdd b).val := orderOf_dvd_of_pow_eq_one (by simpa [ha] using hab)
      rw [D.orderOf_gamma_eq_two_pow] at hdvd
      have hb0 : Multiplicative.toAdd b = 0 := ZMod.val_injective _ (by simpa using Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (Multiplicative.toAdd b)))
      ext <;> simp [ha0, hb0]
    · rw [ha, pow_one] at hab; exact absurd (by rw [← one_mul (D.γ ^ _), ← cmConjAut_mul_self F H, mul_assoc, hab, mul_one]) (D.hc (Multiplicative.toAdd b).val)
  · obtain ⟨ε, k, rfl⟩ := D.hγ σ; refine ⟨(if ε then Multiplicative.ofAdd (1 : ZMod 2) else 1, Multiplicative.ofAdd (k : ZMod (2 ^ D.gammaExp))), ?_⟩
    have hpow : zmodPowHom D.γ D.gamma_pow_two_pow_gammaExp (Multiplicative.ofAdd (k : ZMod (2 ^ D.gammaExp))) = D.γ ^ k := by
      change D.γ ^ (k : ZMod (2 ^ D.gammaExp)).val = D.γ ^ k; rw [ZMod.val_natCast]
      conv_rhs => rw [← Nat.div_add_mod k (2 ^ D.gammaExp)]; rw [pow_add, pow_mul, D.gamma_pow_two_pow_gammaExp, one_pow, one_mul]
    cases ε <;> simp [DyadicData.galFromProd, zmodPowHom_ofAdd_one, hpow]

/-- The canonical group isomorphism `Gal(H/F) ≃* (ℤ/2ℤ) × (ℤ/2^N ℤ)`. -/
def DyadicData.galEquivProd (D : DyadicData F H) : (H ≃ₐ[F] H) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ D.gammaExp)) :=
  (MulEquiv.ofBijective D.galFromProd D.galFromProd_bijective).symm

@[simp] theorem DyadicData.galEquivProd_cmConjAut (D : DyadicData F H) :
    D.galEquivProd (cmConjAut F H) = (Multiplicative.ofAdd (1 : ZMod 2), 1) := by
  rw [DyadicData.galEquivProd, MulEquiv.symm_apply_eq]; simp [DyadicData.galFromProd, zmodPowHom_ofAdd_one]

@[simp] theorem DyadicData.galEquivProd_gamma (D : DyadicData F H) :
    D.galEquivProd D.γ = (1, Multiplicative.ofAdd (1 : ZMod (2 ^ D.gammaExp))) := by
  rw [DyadicData.galEquivProd, MulEquiv.symm_apply_eq]; simp [DyadicData.galFromProd, zmodPowHom_ofAdd_one]

end GroupStructure

/-! ### Component projections `R_hi → R_{Φ_j}` and finite-index product embedding -/

section HiRingDecomposition

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- The group homomorphism `Gal(H/F) →* dyadicCompRing j` sending `c ↦ -1`, `γ ↦ root`. -/
def DyadicData.compMonoidHom (D : DyadicData F H) (j : ℕ) (hj : j ∈ D.hiRange) : (H ≃ₐ[F] H) →* dyadicCompRing j :=
  letI : NeZero (2 ^ D.gammaExp) := ⟨pow_ne_zero D.gammaExp two_ne_zero⟩
  have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
  have hjN : j ≤ D.gammaExp := (Finset.mem_Ioc.mp hj).2
  ((zmodPowHom (-1 : dyadicCompRing j) (by norm_num)).coprod (zmodPowHom (AdjoinRoot.root (dyadicCyclotomicPoly j)) (root_pow_two_pow_eq_one hj1 hjN))).comp D.galEquivProd.toMonoidHom

@[simp] theorem DyadicData.compMonoidHom_cmConjAut (D : DyadicData F H) (j : ℕ) (hj : j ∈ D.hiRange) :
    D.compMonoidHom j hj (cmConjAut F H) = -1 := by simp [DyadicData.compMonoidHom, zmodPowHom_ofAdd_one]

@[simp] theorem DyadicData.compMonoidHom_gamma (D : DyadicData F H) (j : ℕ) (hj : j ∈ D.hiRange) :
    D.compMonoidHom j hj D.γ = AdjoinRoot.root (dyadicCyclotomicPoly j) := by simp [DyadicData.compMonoidHom, zmodPowHom_ofAdd_one]

/-- Helper: `compMonoidHom` kills `1 + c` in `ℤ_2[G]`. -/
theorem DyadicData.lift_compMonoidHom_one_add_conj (D : DyadicData F H) (j : ℕ) (hj : j ∈ D.hiRange) :
    MonoidAlgebra.lift ℤ_[2] (dyadicCompRing j) (H ≃ₐ[F] H) (D.compMonoidHom j hj)
      (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ_[2]) + MonoidAlgebra.single (cmConjAut F H) (1 : ℤ_[2])) = 0 := by simp [D.compMonoidHom_cmConjAut j hj]

/-- The `ℤ_2`-algebra projection `twoMinusGroupRing F H →ₐ[ℤ_2] dyadicCompRing j`. -/
def DyadicData.twoMinusToComp (D : DyadicData F H) (j : ℕ) (hj : j ∈ D.hiRange) : twoMinusGroupRing F H →ₐ[ℤ_[2]] dyadicCompRing j :=
  Ideal.Quotient.liftₐ _ (MonoidAlgebra.lift ℤ_[2] (dyadicCompRing j) (H ≃ₐ[F] H) (D.compMonoidHom j hj))
    (fun a ha ↦ by rw [Ideal.mem_span_singleton] at ha; obtain ⟨b, rfl⟩ := ha; rw [map_mul, D.lift_compMonoidHom_one_add_conj j hj, zero_mul])

private lemma zpow_eq_pow_nat {G : Type*} [Group G] [Finite G] (g : G) (k : ℤ) : ∃ m : ℕ, g ^ m = g ^ k := by
  refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩; have hpos : (0 : ℤ) < orderOf g := Int.natCast_pos.mpr (orderOf_pos g)
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')]
  conv_rhs => rw [← Int.mul_ediv_add_emod k (orderOf g : ℤ), zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]

private lemma twoMinus_algebraMap_single (g : H ≃ₐ[F] H) :
    algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (twoMinusGroupRing F H) (MonoidAlgebra.single g 1) = Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : ℤ_[2])) := by
  change Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (algebraMap ℤ ℤ_[2]) (MonoidAlgebra.single g 1)) = _; rw [MonoidAlgebra.mapRingHom_single, map_one]

/-- `twoMinusToComp` maps `τ - 1` to a nonzero element of `dyadicCompRing j`, hence vanishes on `Ann_{R₂}(τ - 1)`. -/
theorem DyadicData.twoMinusToComp_eq_zero_of_mem_ann (D : DyadicData F H) (j : ℕ) (hj : j ∈ D.hiRange) (a : twoMinusGroupRing F H)
    (ha : a ∈ annihilatorIdeal (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (twoMinusGroupRing F H) (MonoidAlgebra.single D.τ (1 : ℤ) - 1))) : D.twoMinusToComp j hj a = 0 := by
  have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
  have : IsDomain (dyadicCompRing j) := isDomain_dyadicCompRing hj1
  have hmul : D.twoMinusToComp j hj (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (twoMinusGroupRing F H) (MonoidAlgebra.single D.τ (1 : ℤ) - 1)) * D.twoMinusToComp j hj a = 0 := by
    rw [← map_mul]; exact (congrArg (D.twoMinusToComp j hj) ha).trans (map_zero _)
  refine (mul_eq_zero.mp hmul).resolve_left fun hzero ↦ ?_
  have hτ_eq : D.compMonoidHom j hj D.τ = 1 := by
    rw [map_sub, map_sub, map_one, map_one, twoMinus_algebraMap_single] at hzero
    have h1 : D.twoMinusToComp j hj (Ideal.Quotient.mk _ (MonoidAlgebra.single D.τ (1 : ℤ_[2]))) = D.compMonoidHom j hj D.τ := by
      change MonoidAlgebra.lift ℤ_[2] (dyadicCompRing j) (H ≃ₐ[F] H) (D.compMonoidHom j hj) (MonoidAlgebra.single D.τ 1) = _; simp
    exact sub_eq_zero.mp (h1 ▸ hzero)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (D.zpowers_tau_eq_zpowers_gamma_pow ▸ Subgroup.mem_zpowers (D.γ ^ (2 ^ D.inertiaLevel)))
  obtain ⟨m, hm⟩ := zpow_eq_pow_nat D.τ k
  have hpow_r : (AdjoinRoot.root (dyadicCyclotomicPoly j)) ^ (2 ^ D.inertiaLevel) = 1 := by rw [← D.compMonoidHom_gamma j hj, ← map_pow, ← hk, ← hm, map_pow, hτ_eq, one_pow]
  have hsplit : 2 ^ (j - 1) = 2 ^ D.inertiaLevel * 2 ^ (j - 1 - D.inertiaLevel) := by have := (Finset.mem_Ioc.mp hj).1; rw [← pow_add]; congr 1; omega
  have hneg1 : (-1 : dyadicCompRing j) = 1 := by rw [← root_pow_half_eq_neg_one j, hsplit, pow_mul, hpow_r, one_pow]
  have h2 : algebraMap ℤ_[2] (dyadicCompRing j) 2 = 0 := by rw [map_ofNat]; linear_combination -hneg1
  have : FaithfulSMul ℤ_[2] (dyadicCompRing j) := AdjoinRoot.faithfulSMul_of_monic_of_degree_pos (dyadicCyclotomicPoly_monic j) (natDegree_pos_iff_degree_pos.mp (by rw [dyadicCyclotomicPoly_natDegree]; positivity))
  exact (by norm_num : (2 : ℤ_[2]) ≠ 0) (FaithfulSMul.algebraMap_injective ℤ_[2] _ (h2.trans (map_zero _).symm))

/-- The canonical `ℤ_2`-algebra projection `R_hi →ₐ[ℤ_2] dyadicCompRing j` for `j ∈ Ioc r N`. -/
def DyadicData.dyadicHiRingToComp (D : DyadicData F H) (j : ℕ) (hj : j ∈ D.hiRange) : dyadicHiRing F H D.τ →ₐ[ℤ_[2]] dyadicCompRing j :=
  Ideal.Quotient.liftₐ _ (D.twoMinusToComp j hj) (D.twoMinusToComp_eq_zero_of_mem_ann j hj)

/-- The product homomorphism `R_hi →ₐ[ℤ_2] ∏_{j ∈ Ioc r N} R_{Φ_j}`. -/
def DyadicData.dyadicHiRingPiMap (D : DyadicData F H) : dyadicHiRing F H D.τ →ₐ[ℤ_[2]] (∀ j : D.hiRange, dyadicCompRing j.1) :=
  AlgHom.pi fun j ↦ D.dyadicHiRingToComp j.1 j.2

private lemma DyadicData.exists_aeval_eq (D : DyadicData F H) (x : dyadicHiRing F H D.τ) :
    ∃ f : Polynomial ℤ_[2], x = Ideal.Quotient.mk _ (Polynomial.aeval (Ideal.Quotient.mk _ (MonoidAlgebra.single D.γ (1 : ℤ_[2]))) f) := by
  let I₂ : Ideal (MonoidAlgebra ℤ_[2] (H ≃ₐ[F] H)) := Ideal.span {MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ_[2]) + MonoidAlgebra.single (cmConjAut F H) 1}
  let γ₂ : twoMinusGroupRing F H := Ideal.Quotient.mk I₂ (MonoidAlgebra.single D.γ (1 : ℤ_[2]))
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  suffices ∃ f : Polynomial ℤ_[2], Ideal.Quotient.mk I₂ z = Polynomial.aeval γ₂ f by obtain ⟨f, hf⟩ := this; exact ⟨f, congrArg (Ideal.Quotient.mk _) hf⟩
  have hc₂ : Ideal.Quotient.mk I₂ (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ_[2])) = -1 := by symm; rw [neg_eq_iff_add_eq_zero]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  induction z using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb => obtain ⟨fa, ha⟩ := ha; obtain ⟨fb, hb⟩ := hb; exact ⟨fa + fb, by simp [ha, hb]⟩
  | single σ r =>
    obtain ⟨ε, k, rfl⟩ := D.hγ σ; refine ⟨Polynomial.C (if ε then -r else r) * Polynomial.X ^ k, ?_⟩
    have hmul : MonoidAlgebra.single ((if ε then cmConjAut F H else 1) * D.γ ^ k) r =
        MonoidAlgebra.single (1 : H ≃ₐ[F] H) r * (if ε then MonoidAlgebra.single (cmConjAut F H) 1 else 1) * (MonoidAlgebra.single D.γ 1) ^ k := by
      cases ε <;> simp [MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single]
    have hr : Ideal.Quotient.mk I₂ (MonoidAlgebra.single (1 : H ≃ₐ[F] H) r) = algebraMap ℤ_[2] (twoMinusGroupRing F H) r := by
      change Ideal.Quotient.mk I₂ (MonoidAlgebra.single 1 r) = Ideal.Quotient.mk I₂ (algebraMap ℤ_[2] _ r)
      rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hmul, map_mul, map_mul, map_pow]; cases ε <;> simp [γ₂, hr, hc₂, map_neg]

private lemma DyadicData.dyadicHiRingToComp_aeval (D : DyadicData F H) (j : ℕ) (hj : j ∈ D.hiRange) (f : Polynomial ℤ_[2]) :
    D.dyadicHiRingToComp j hj (Ideal.Quotient.mk _ (Polynomial.aeval (Ideal.Quotient.mk _ (MonoidAlgebra.single D.γ (1 : ℤ_[2]))) f)) = AdjoinRoot.mk (dyadicCyclotomicPoly j) f := by
  have hcomp : D.dyadicHiRingToComp j hj (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MonoidAlgebra.single D.γ (1 : ℤ_[2])))) = AdjoinRoot.root (dyadicCyclotomicPoly j) := by
    change MonoidAlgebra.lift ℤ_[2] (dyadicCompRing j) (H ≃ₐ[F] H) (D.compMonoidHom j hj) (MonoidAlgebra.single D.γ 1) = _; simp [D.compMonoidHom_gamma j hj]
  rw [← AdjoinRoot.aeval_eq, ← hcomp]; induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a => simp

private lemma coprime_dyadicCyclotomicPoly {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k) :
    ∃ p q : Polynomial ℤ_[2], p * dyadicCyclotomicPoly j + q * dyadicCyclotomicPoly k = 2 := by
  have hlt : ∀ {u v : ℕ}, 1 ≤ u → u < v → ∃ p q : Polynomial ℤ_[2], p * dyadicCyclotomicPoly u + q * dyadicCyclotomicPoly v = 2 := by
    intro u v hu huv; let a := 2 ^ (u - 1); let b := 2 ^ (v - u - 1)
    have hexp : 2 ^ (v - 1) = (2 * a) * b := by rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
    refine ⟨-(Polynomial.X ^ a - (1 : Polynomial ℤ_[2])) * ∑ t ∈ Finset.range b, (Polynomial.X ^ (2 * a)) ^ t, 1, ?_⟩
    have hgeom : (Polynomial.X ^ (2 * a) - (1 : Polynomial ℤ_[2])) * ∑ t ∈ Finset.range b, (Polynomial.X ^ (2 * a)) ^ t = (Polynomial.X ^ (2 * a)) ^ b - 1 := by rw [mul_comm, geom_sum_mul]
    have hsq : dyadicCyclotomicPoly u * (Polynomial.X ^ a - 1) = Polynomial.X ^ (2 * a) - 1 := by simp only [dyadicCyclotomicPoly, a]; rw [two_mul, pow_add]; ring
    calc (-(Polynomial.X ^ a - (1 : Polynomial ℤ_[2])) * ∑ t ∈ Finset.range b, (Polynomial.X ^ (2 * a)) ^ t) * dyadicCyclotomicPoly u + 1 * dyadicCyclotomicPoly v
        = -(dyadicCyclotomicPoly u * (Polynomial.X ^ a - 1) * ∑ t ∈ Finset.range b, (Polynomial.X ^ (2 * a)) ^ t) + (Polynomial.X ^ (2 ^ (v - 1)) + 1) := by simp [dyadicCyclotomicPoly]; ring
      _ = -((Polynomial.X ^ (2 * a)) ^ b - 1) + (Polynomial.X ^ ((2 * a) * b) + 1) := by rw [hsq, hgeom, hexp]
      _ = 2 := by rw [← pow_mul]; ring
  rcases lt_trichotomy j k with h | rfl | h
  · exact hlt hj h
  · exact absurd rfl hjk
  · obtain ⟨p, q, hpq⟩ := hlt hk h; exact ⟨q, p, by rw [add_comm, hpq]⟩

/-- `dyadicHiRingPiMap` is injective (hence `R_hi` is reduced and `ℤ_2`-torsion-free). -/
theorem DyadicData.dyadicHiRingPiMap_injective (D : DyadicData F H) : Function.Injective D.dyadicHiRingPiMap := by
  rw [injective_iff_map_eq_zero]; intro x hx; obtain ⟨f, rfl⟩ := D.exists_aeval_eq x
  have hdvd : ∀ j ∈ D.hiRange, dyadicCyclotomicPoly j ∣ f := fun j hj ↦ by
    have h0 := congrArg (fun φ ↦ φ ⟨j, hj⟩) hx; rwa [DyadicData.dyadicHiRingPiMap, AlgHom.pi_apply, D.dyadicHiRingToComp_aeval j hj, Pi.zero_apply, AdjoinRoot.mk_eq_zero] at h0
  let ι : Polynomial ℤ_[2] →+* Polynomial ℚ_[2] := Polynomial.mapRingHom (algebraMap ℤ_[2] ℚ_[2])
  have hcop : Set.Pairwise (D.hiRange : Set ℕ) fun j k ↦ IsCoprime (ι (dyadicCyclotomicPoly j)) (ι (dyadicCyclotomicPoly k)) := fun j hj k hk hne ↦ by
    obtain ⟨p, q, hpq⟩ := coprime_dyadicCyclotomicPoly (by have := (Finset.mem_Ioc.mp hj).1; omega) (by have := (Finset.mem_Ioc.mp hk).1; omega) hne
    refine ⟨Polynomial.C (2 : ℚ_[2])⁻¹ * ι p, Polynomial.C (2 : ℚ_[2])⁻¹ * ι q, ?_⟩; have h := congrArg ι hpq; simp only [map_add, map_mul, map_ofNat] at h
    calc (Polynomial.C (2 : ℚ_[2])⁻¹ * ι p) * ι (dyadicCyclotomicPoly j) + (Polynomial.C (2 : ℚ_[2])⁻¹ * ι q) * ι (dyadicCyclotomicPoly k)
        = Polynomial.C (2 : ℚ_[2])⁻¹ * (ι p * ι (dyadicCyclotomicPoly j) + ι q * ι (dyadicCyclotomicPoly k)) := by ring
      _ = 1 := by rw [h]; simp [← Polynomial.C_ofNat, ← map_mul]
  have hQ := dyadicHiPoly_monic D.inertiaLevel D.gammaExp
  have hprod_dvd : ι (dyadicHiPoly D.inertiaLevel D.gammaExp) ∣ ι f := by rw [dyadicHiPoly, map_prod]; exact Finset.prod_dvd_of_coprime hcop fun j hj ↦ map_dvd ι (hdvd j hj)
  have hrem0 : f %ₘ dyadicHiPoly D.inertiaLevel D.gammaExp = 0 := by
    by_contra hne
    have hrem_dvd : ι (dyadicHiPoly D.inertiaLevel D.gammaExp) ∣ ι (f %ₘ dyadicHiPoly D.inertiaLevel D.gammaExp) := by
      have h1 := congrArg ι (Polynomial.modByMonic_add_div f (dyadicHiPoly D.inertiaLevel D.gammaExp))
      rw [map_add, map_mul] at h1; exact (dvd_add_left (dvd_mul_right _ _)).mp (h1 ▸ hprod_dvd)
    have hι_ne : ι (f %ₘ dyadicHiPoly D.inertiaLevel D.gammaExp) ≠ 0 := fun h0 ↦ hne <| by
      ext n; have := congrArg (fun p : Polynomial ℚ_[2] ↦ p.coeff n) h0
      rw [Polynomial.coeff_zero] at this; change ((f %ₘ _).map (algebraMap ℤ_[2] ℚ_[2])).coeff n = 0 at this
      rw [Polynomial.coeff_map] at this; simpa using PadicInt.coe_eq_zero.mp this
    have h1 := Polynomial.natDegree_le_of_dvd hrem_dvd hι_ne; have h2 := Polynomial.natDegree_modByMonic_lt f hQ (fun h1 ↦ hne (by simp [h1]))
    have h3 : (ι (dyadicHiPoly D.inertiaLevel D.gammaExp)).natDegree = (dyadicHiPoly D.inertiaLevel D.gammaExp).natDegree := hQ.natDegree_map _
    have h4 : (ι (f %ₘ dyadicHiPoly D.inertiaLevel D.gammaExp)).natDegree ≤ (f %ₘ dyadicHiPoly D.inertiaLevel D.gammaExp).natDegree := Polynomial.natDegree_map_le
    omega
  obtain ⟨g, hg⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hQ).mp hrem0
  rw [Ideal.Quotient.eq_zero_iff_mem]; simp only [annihilatorIdeal, LinearMap.mem_ker, LinearMap.mulLeft_apply]
  let γ₂ : twoMinusGroupRing F H := Ideal.Quotient.mk _ (MonoidAlgebra.single D.γ (1 : ℤ_[2]))
  have hγ₂_pow : γ₂ ^ (2 ^ D.gammaExp) = 1 := by
    change Ideal.Quotient.mk _ ((MonoidAlgebra.single D.γ (1 : ℤ_[2])) ^ (2 ^ D.gammaExp)) = 1; rw [MonoidAlgebra.single_pow, one_pow, D.gamma_pow_two_pow_gammaExp]; rfl
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (D.zpowers_tau_eq_zpowers_gamma_pow ▸ Subgroup.mem_zpowers D.τ)
  obtain ⟨m, hm⟩ := zpow_eq_pow_nat (D.γ ^ (2 ^ D.inertiaLevel)) k
  have hs : MonoidAlgebra.single (D.γ ^ (2 ^ D.inertiaLevel * m)) (1 : ℤ_[2]) = (MonoidAlgebra.single D.γ (1 : ℤ_[2])) ^ (2 ^ D.inertiaLevel * m) := by rw [MonoidAlgebra.single_pow, one_pow]
  have hu : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (twoMinusGroupRing F H) (MonoidAlgebra.single D.τ (1 : ℤ) - 1) =
      (∑ i ∈ Finset.range m, (γ₂ ^ (2 ^ D.inertiaLevel)) ^ i) * (γ₂ ^ (2 ^ D.inertiaLevel) - 1) := by
    have h1 : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (twoMinusGroupRing F H) (MonoidAlgebra.single D.τ (1 : ℤ) - 1) = (γ₂ ^ (2 ^ D.inertiaLevel)) ^ m - 1 := by
      rw [map_sub, map_one, twoMinus_algebraMap_single, ← hk, ← hm, ← pow_mul, hs]; change (Ideal.Quotient.mk _ (MonoidAlgebra.single D.γ (1 : ℤ_[2]))) ^ (2 ^ D.inertiaLevel * m) - 1 = _; rw [pow_mul]
    rw [h1, geom_sum_mul]
  have hkill : (γ₂ ^ (2 ^ D.inertiaLevel) - 1) * Polynomial.aeval γ₂ f = 0 := by
    have hfac := congrArg (Polynomial.aeval γ₂) (poly_factor_two_pow (Nat.sub_le D.gammaExp D.tauExp))
    have hfac2 : (γ₂ ^ (2 ^ D.inertiaLevel) - 1) * Polynomial.aeval γ₂ (dyadicHiPoly D.inertiaLevel D.gammaExp) = 0 := by
      change (γ₂ ^ (2 ^ (D.gammaExp - D.tauExp)) - 1) * Polynomial.aeval γ₂ (dyadicHiPoly (D.gammaExp - D.tauExp) D.gammaExp) = 0; simpa [hγ₂_pow] using hfac
    rw [hg, map_mul, ← mul_assoc, hfac2, zero_mul]
  rw [hu, mul_assoc, hkill, mul_zero]

/-- The image of `R_hi` in `∏_{j ∈ Ioc r N} R_{Φ_j}` has finite additive index. -/
theorem DyadicData.dyadicHiRingPiMap_finiteIndex (D : DyadicData F H) : D.dyadicHiRingPiMap.range.toSubring.toAddSubgroup.FiniteIndex := by
  let K := D.hiRange.card - 1
  have hpow2 : ∀ (s : Finset ℕ) (I : ℕ → Ideal (Polynomial ℤ_[2])) (J : Ideal (Polynomial ℤ_[2])),
      (∀ k ∈ s, (2 : Polynomial ℤ_[2]) ∈ I k ⊔ J) → (2 : Polynomial ℤ_[2]) ^ s.card ∈ (∏ k ∈ s, I k) ⊔ J := by
    intro s I J hs; induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.card_insert_of_notMem hk, Finset.prod_insert hk, pow_succ']
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hs k (Finset.mem_insert_self k s))
      obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.mp (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
      rw [← hcd, ← hab]; exact Submodule.mem_sup.mpr ⟨a * c, Ideal.mul_mem_mul ha hc, c * b + d * a + d * b,
        J.add_mem (J.add_mem (J.mul_mem_left c hb) (J.mul_mem_right a hd)) (J.mul_mem_right b hd), by ring⟩
  let γ₂ : twoMinusGroupRing F H := Ideal.Quotient.mk _ (MonoidAlgebra.single D.γ (1 : ℤ_[2]))
  have hcoord : ∀ j : D.hiRange, ∃ e : dyadicHiRing F H D.τ, ∀ i : D.hiRange, D.dyadicHiRingPiMap e i = if i = j then (2 : dyadicCompRing i.1) ^ K else 0 := by
    intro j
    have hj_mem : (2 : Polynomial ℤ_[2]) ^ (D.hiRange.erase j.1).card ∈ (∏ k ∈ D.hiRange.erase j.1, Ideal.span {dyadicCyclotomicPoly k}) ⊔ Ideal.span {dyadicCyclotomicPoly j.1} := by
      refine hpow2 _ _ _ fun k hk ↦ ?_; obtain ⟨hk_ne, hk_in⟩ := Finset.mem_erase.mp hk
      obtain ⟨p, q, hpq⟩ := coprime_dyadicCyclotomicPoly (by have := (Finset.mem_Ioc.mp hk_in).1; omega) (by have := (Finset.mem_Ioc.mp j.2).1; omega) hk_ne
      exact Submodule.mem_sup.mpr ⟨p * dyadicCyclotomicPoly k, Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), q * dyadicCyclotomicPoly j.1, Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), hpq⟩
    rw [Finset.card_erase_of_mem j.2, Ideal.prod_span_singleton] at hj_mem
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hj_mem; obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine ⟨Ideal.Quotient.mk _ (Polynomial.aeval γ₂ ((∏ k ∈ D.hiRange.erase j.1, dyadicCyclotomicPoly k) * u)), fun i ↦ ?_⟩
    rw [DyadicData.dyadicHiRingPiMap, AlgHom.pi_apply, D.dyadicHiRingToComp_aeval i.1 i.2]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; have hb0 : AdjoinRoot.mk (dyadicCyclotomicPoly i.1) b = 0 := AdjoinRoot.mk_eq_zero.mpr (Ideal.mem_span_singleton.mp hb)
      have := congrArg (AdjoinRoot.mk (dyadicCyclotomicPoly i.1)) hab; simp only [map_add, map_pow, map_ofNat, hb0, add_zero] at this; exact this
    · simp only [hij, ↓reduceIte, AdjoinRoot.mk_eq_zero]; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨fun h ↦ hij (Subtype.ext h), i.2⟩)) u
  choose e he using hcoord
  have hpow2_mem : ∀ y : (∀ j : D.hiRange, dyadicCompRing j.1), (2 : ℤ_[2]) ^ K • y ∈ D.dyadicHiRingPiMap.range.toSubring.toAddSubgroup := by
    intro y; choose g hg using fun j : D.hiRange ↦ AdjoinRoot.mk_surjective (y j)
    refine ⟨∑ j : D.hiRange, Ideal.Quotient.mk _ (Polynomial.aeval γ₂ (g j)) * e j, funext fun i ↦ ?_⟩
    change D.dyadicHiRingPiMap (∑ j : D.hiRange, Ideal.Quotient.mk _ (Polynomial.aeval γ₂ (g j)) * e j) i = _; rw [map_sum, Finset.sum_apply]
    have hgi : D.dyadicHiRingPiMap (Ideal.Quotient.mk _ (Polynomial.aeval γ₂ (g i))) i = y i := by rw [DyadicData.dyadicHiRingPiMap, AlgHom.pi_apply, D.dyadicHiRingToComp_aeval i.1 i.2, hg i]
    have hterm : ∀ x : D.hiRange, D.dyadicHiRingPiMap (Ideal.Quotient.mk _ (Polynomial.aeval γ₂ (g x)) * e x) i = if x = i then y i * (2 : dyadicCompRing i.1) ^ K else 0 := fun x ↦ by
      rw [map_mul, Pi.mul_apply, he]; by_cases hxi : x = i
      · subst hxi; simp [hgi]
      · simp [hxi, Ne.symm hxi]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]; simp [Algebra.smul_def, mul_comm]; rw [map_ofNat]
  let B (j : D.hiRange) := AdjoinRoot.powerBasisAux' (dyadicCyclotomicPoly_monic j.1)
  let rep (c : ∀ j : D.hiRange, Fin (dyadicCyclotomicPoly j.1).natDegree → ZMod (2 ^ K)) : (∀ j : D.hiRange, dyadicCompRing j.1) := fun j ↦ ∑ t, ((c j t).val : ℤ_[2]) • B j t
  let φ : (∀ j : D.hiRange, Fin (dyadicCyclotomicPoly j.1).natDegree → ZMod (2 ^ K)) → (∀ j : D.hiRange, dyadicCompRing j.1) ⧸ D.dyadicHiRingPiMap.range.toSubring.toAddSubgroup := fun c ↦ QuotientAddGroup.mk (rep c)
  have hφ : Function.Surjective φ := fun q ↦ by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    let c : ∀ j : D.hiRange, Fin (dyadicCyclotomicPoly j.1).natDegree → ZMod (2 ^ K) := fun j t ↦ PadicInt.toZModPow K ((B j).repr (y j) t)
    have hd_ex : ∀ j : D.hiRange, ∀ t, ∃ d : ℤ_[2], (B j).repr (y j) t - ((c j t).val : ℤ_[2]) = (2 : ℤ_[2]) ^ K * d := fun j t ↦ by
      have hker : (B j).repr (y j) t - ((c j t).val : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow K) := by rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
      rwa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
    choose d hd using hd_ex; refine ⟨c, QuotientAddGroup.eq.mpr ?_⟩
    have hdiff : -rep c + y = (2 : ℤ_[2]) ^ K • fun j ↦ ∑ t, d j t • B j t := by
      ext j; have hyj : y j = ∑ t, (B j).repr (y j) t • B j t := ((B j).sum_repr (y j)).symm
      dsimp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, rep]; rw [hyj, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [add_comm, ← sub_eq_add_neg, ← sub_smul, hd j t, smul_smul]
    exact hdiff ▸ hpow2_mem _
  have : NeZero (2 ^ K) := ⟨pow_ne_zero K two_ne_zero⟩
  have : Finite ((∀ j : D.hiRange, dyadicCompRing j.1) ⧸ D.dyadicHiRingPiMap.range.toSubring.toAddSubgroup) := Finite.of_surjective φ hφ
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- Edge case `D.τ = 1`: `Ann_{R₂}(0) = ⊤`, so `R_hi` is a subsingleton. -/
theorem DyadicData.dyadicHiRing_subsingleton_of_tau_eq_one (D : DyadicData F H) (hτ : D.τ = 1) : Subsingleton (dyadicHiRing F H D.τ) := by
  refine Ideal.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_); simp [annihilatorIdeal, hτ, ← MonoidAlgebra.one_def]

end HiRingDecomposition

end Lib.BrumerStark
