module

public import Lib.Adelic.Adeles.Basic
public import Lib.ClassField.Places.GaloisDefs
import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.Places.ProfiniteGalois
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helpers for ramified prime-degree totally real base-change steps

1. `exists_prime_place_mod_one`: Chebotarev existence of a prime place `r₀ ∉ S` with `r₀.q` prime,
   `p ∣ r₀.q - 1`, `(p : 𝓞 F) ∉ r₀.asIdeal`, and a place `A₀` of `New.Ω` over `r₀`.
2. `exists_local_unit_char_zmod_surj`: when `p ∣ r₀.q - 1`, constructs a surjective local unit
   character `(New.LocInt r₀)ˣ →* Multiplicative (ZMod p)`.
3. `norm_group_coset_gen_of_prime_index`: if `[G : N] = p` prime (`N.Normal`) and `I ≤ H` with
   `¬ I ≤ N`, then every coset `g * H` meets `N`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial

namespace Lib.HilbertGalois.BaseChange

section RamifiedStepHelpers

private lemma exists_root_of_unity_ne_one {p : ℕ} (hp : p.Prime) :
    ∃ ζ : New.Ω, ζ ≠ 1 ∧ ζ ^ p = 1 := by
  let Q : New.Ω[X] := ∑ i ∈ Finset.range p, X ^ i
  have hQ_deg : Q.degree ≠ 0 := by
    intro h0
    have hC := Polynomial.eq_C_of_degree_le_zero (le_of_eq h0)
    have h1 := congrArg (evalRingHom (1 : New.Ω)) hC
    have h0e := congrArg (evalRingHom (0 : New.Ω)) hC
    simp only [Q, map_sum, map_pow, coe_evalRingHom, eval_X, eval_C] at h1 h0e
    have hsum1 : ∑ x ∈ Finset.range p, (1 : New.Ω) ^ x = p := by simp
    have hsum0 : ∑ x ∈ Finset.range p, (0 : New.Ω) ^ x = 1 := by
      rw [Finset.sum_eq_single 0 (fun i _ hi ↦ zero_pow hi) (fun h ↦ absurd (Finset.mem_range.mpr hp.pos) h), pow_zero]
    rw [hsum1] at h1; rw [hsum0] at h0e
    exact hp.ne_one (Nat.cast_injective (h1.trans h0e.symm))
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root Q hQ_deg
  have hζ_eval : ∑ i ∈ Finset.range p, ζ ^ i = 0 := by
    simpa [Q, Polynomial.IsRoot.def, eval_sum, eval_pow, eval_X] using hζ
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [h1] at hζ_eval
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_eq_zero] at hζ_eval
    exact hp.ne_zero hζ_eval
  have hζ_pow : ζ ^ p = 1 := by
    have hmul : (1 - ζ) * ∑ i ∈ Finset.range p, ζ ^ i = 1 - ζ ^ p := by
      rw [mul_comm]; exact geom_sum_mul_neg ζ p
    rw [hζ_eval, mul_zero] at hmul
    exact (sub_eq_zero.mp hmul.symm).symm
  exact ⟨ζ, hζ_ne, hζ_pow⟩

private lemma valuationSubring_val_eq_one_of_pow_eq_one (A : New.ClosurePlace) {x : New.Ω} {p : ℕ}
    (hp : 0 < p) (hx : x ^ p = 1) : A.valuation x = 1 := by
  have hpow : (A.valuation x) ^ p = 1 := by rw [← map_pow, hx, map_one]
  rcases lt_trichotomy (A.valuation x) 1 with hlt | heq | hgt
  · exact absurd (hpow.symm.trans_lt (pow_lt_one₀ zero_le hlt hp.ne')) (lt_irrefl _)
  · exact heq
  · exact absurd (hpow ▸ one_lt_pow₀ hgt hp.ne') (lt_irrefl _)

private lemma valuationSubring_sum_le (A : New.ClosurePlace) {ι : Type*} (s : Finset ι)
    (f : ι → New.Ω) {b : A.ValueGroup} (hb : 0 ≤ b) (hf : ∀ i ∈ s, A.valuation (f i) ≤ b) :
    A.valuation (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction with
  | empty => simp [hb]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (A.valuation.map_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma valuationSubring_sum_lt_one (A : New.ClosurePlace) {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (f : ι → New.Ω) (hf : ∀ i ∈ s, A.valuation (f i) < 1) :
    A.valuation (∑ i ∈ s, f i) < 1 := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | @cons a s ha hs ih =>
    rw [Finset.sum_cons]
    exact (A.valuation.map_add _ _).trans_lt (max_lt (hf a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

/-- Existence of a prime place `r₀ ∉ S` with `r₀.q` prime, `p ∣ r₀.q - 1`, `(p : 𝓞 F) ∉ r₀.asIdeal`,
and an overlying valuation subring `A₀ : New.ClosurePlace`. -/
theorem exists_prime_place_mod_one {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {p : ℕ} (hp : p.Prime) (S : Finset (New.FinPlace F)) :
    ∃ r₀ : New.FinPlace F,
      r₀ ∉ S ∧ r₀.q.Prime ∧ p ∣ r₀.q - 1 ∧ (p : 𝓞 F) ∉ r₀.asIdeal ∧
      ∃ A₀ : New.ClosurePlace, New.IsPlaceOver A₀ r₀ := by
  classical
  obtain ⟨ζ, hζ_ne, hζ_pow⟩ := exists_root_of_unity_ne_one hp
  let I_p : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F)}
  have hI_p : I_p ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  let S_all : Finset (New.FinPlace F) := S ∪ (Ideal.finite_factors hI_p).toFinset
  let W : Set Gal(New.Ω/F) := (MulAction.stabilizer Gal(New.Ω/F) ζ : Set Gal(New.Ω/F))
  have hW_open : IsOpen W := New.IsProGalois.isOpen_stabilizer (Γ := Gal(New.Ω/F)) (K := F) ζ
  obtain ⟨r₀, hr₀_not, hr₀_pr, A₀, hA₀, σ, hσ_W, hσ_frob, _⟩ :=
    New.chebotarev hW_open ⟨1, one_mem _⟩ S_all.finite_toSet
  have hr₀_S : r₀ ∉ S := fun h ↦ hr₀_not (Finset.mem_union_left _ h)
  have hp_not : (p : 𝓞 F) ∉ r₀.asIdeal := by
    intro hmem
    apply hr₀_not
    refine Finset.mem_union_right _ ((Ideal.finite_factors hI_p).mem_toFinset.mpr ?_)
    exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
  refine ⟨r₀, hr₀_S, hr₀_pr, ?_, hp_not, A₀, hA₀⟩
  by_contra hp_ndvd
  have hord : orderOf ζ = p :=
    (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hζ_pow)).resolve_left
      (fun h ↦ hζ_ne (orderOf_eq_one_iff.mp h))
  let ω : New.Ω := ζ ^ (r₀.q - 1)
  have hω_ne : ω ≠ 1 := fun h ↦ hp_ndvd (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr h)
  have hω_pow : ω ^ p = 1 := by
    dsimp only [ω]; rw [← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
  have hω_sum : ∑ i ∈ Finset.range p, ω ^ i = 0 := by
    have hmul : (1 - ω) * ∑ i ∈ Finset.range p, ω ^ i = 1 - ω ^ p := by
      rw [mul_comm]; exact geom_sum_mul_neg ω p
    rw [hω_pow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω_ne.symm)
  have hζ_val : A₀.valuation ζ = 1 := valuationSubring_val_eq_one_of_pow_eq_one A₀ hp.pos hζ_pow
  have hω_val : A₀.valuation ω = 1 := valuationSubring_val_eq_one_of_pow_eq_one A₀ hp.pos hω_pow
  have hσ_ζ : σ • ζ = ζ := hσ_W
  have hfrob_sub : A₀.valuation (ζ - ζ ^ r₀.q) < 1 := by
    have h := hσ_frob.2 ζ hζ_val.le
    rwa [hσ_ζ] at h
  have h1_sub : A₀.valuation (1 - ω) < 1 := by
    have hq_eq : ζ - ζ ^ r₀.q = ζ * (1 - ω) := by
      dsimp only [ω]
      conv_lhs => rw [← Nat.sub_add_cancel hr₀_pr.pos, pow_add, pow_one]
      ring
    rw [hq_eq, map_mul, hζ_val, one_mul] at hfrob_sub
    exact hfrob_sub
  have hterm : ∀ i ∈ Finset.range p, A₀.valuation (1 - ω ^ i) < 1 := fun i _ ↦ by
    rw [← geom_sum_mul_neg ω i, map_mul]
    have hsum_le : A₀.valuation (∑ j ∈ Finset.range i, ω ^ j) ≤ 1 :=
      valuationSubring_sum_le A₀ (Finset.range i) (fun j ↦ ω ^ j) zero_le_one
        fun j _ ↦ by rw [map_pow, hω_val, one_pow]
    rw [mul_comm]; exact (mul_le_of_le_one_right' hsum_le).trans_lt h1_sub
  have hp_sum : (p : New.Ω) = ∑ i ∈ Finset.range p, (1 - ω ^ i) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      hω_sum, sub_zero]
  have hp_lt : A₀.valuation (algebraMap F New.Ω ((p : 𝓞 F) : F)) < 1 := by
    have hcast : algebraMap F New.Ω ((p : 𝓞 F) : F) = (p : New.Ω) := by simp
    rw [hcast, hp_sum]
    exact valuationSubring_sum_lt_one A₀ (Finset.range p) ⟨0, Finset.mem_range.mpr hp.pos⟩ _ hterm
  exact hp_not ((hA₀ (p : 𝓞 F)).mp hp_lt)

/-- When `p ∣ r₀.q - 1`, constructs a surjective homomorphism
`(New.LocInt r₀)ˣ →* Multiplicative (ZMod p)`. -/
theorem exists_local_unit_char_zmod_surj {F : Type} [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) {r₀ : New.FinPlace F} (hdvd : p ∣ r₀.q - 1) :
    ∃ ψ : (New.LocInt r₀)ˣ →* Multiplicative (ZMod p), Function.Surjective ψ := by
  classical
  let res := IsLocalRing.residue (New.LocInt r₀)
  have hres_surj : Function.Surjective (Units.map res.toMonoidHom) := fun y ↦ by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.val
    have hxu : IsUnit x := (IsLocalRing.notMem_maximalIdeal).mp fun hm ↦ by
      have hx0 : res x = 0 := (IsLocalRing.residue_eq_zero_iff x).mpr hm
      exact y.ne_zero (hx.symm.trans hx0)
    exact ⟨hxu.unit, Units.ext hx⟩
  let G := (New.ResField r₀)ˣ
  have : Fintype (New.ResField r₀) := Fintype.ofFinite _
  have hcardG : Nat.card G = r₀.q - 1 := by
    dsimp only [G]
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, New.card_ResField]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = r₀.q - 1 := by
    rw [← hcardG, ← Nat.card_zpowers g, show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ ↦ hg x,
      Subgroup.card_top]
  have hpow : ∀ x : G, ∃ k : ℕ, g ^ k = x := fun x ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    have hpos : 0 < orderOf g := by rw [hord]; exact Nat.sub_pos_of_lt r₀.one_lt_q
    refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
    have hm : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hpos.ne')
    rw [← zpow_natCast, Int.toNat_of_nonneg hm, zpow_mod_orderOf, hk]
  let pick (x : G) : ℕ := (hpow x).choose
  have hpick (x : G) : g ^ pick x = x := (hpow x).choose_spec
  have hmod_le : ∀ {a b : ℕ}, a ≤ b → g ^ a = g ^ b → ((a : ZMod p) = (b : ZMod p)) := by
    intro a b hle hab
    have hdiff : g ^ (b - a) = 1 := by
      rw [← mul_right_inj (g ^ a), ← pow_add, Nat.add_sub_of_le hle, mul_one, hab]
    have hd : p ∣ b - a := hdvd.trans (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hdiff)
    have h0 : ((b - a : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (b - a) p).mpr hd
    rw [Nat.cast_sub hle, sub_eq_zero] at h0
    exact h0.symm
  have hmod : ∀ {a b : ℕ}, g ^ a = g ^ b → ((a : ZMod p) = (b : ZMod p)) := fun {a b} hab ↦
    (le_total a b).elim (fun h ↦ hmod_le h hab) (fun h ↦ (hmod_le h hab.symm).symm)
  let φ : G →* Multiplicative (ZMod p) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((pick x : ZMod p))
      map_one' := by
        change Multiplicative.ofAdd (pick (1 : G) : ZMod p) = Multiplicative.ofAdd (0 : ZMod p)
        congr 1; rw [← Nat.cast_zero]; exact hmod ((hpick 1).trans (pow_zero g).symm)
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd (pick (x * y) : ZMod p) =
          Multiplicative.ofAdd ((pick x : ZMod p) + (pick y : ZMod p))
        congr 1; rw [← Nat.cast_add]
        exact hmod (by rw [hpick, pow_add, hpick, hpick]) }
  have : NeZero p := ⟨hp.ne_zero⟩
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    refine ⟨g ^ (Multiplicative.toAdd z).val, ?_⟩
    change Multiplicative.ofAdd (pick (g ^ (Multiplicative.toAdd z).val) : ZMod p) = z
    have h1 := hmod (hpick (g ^ (Multiplicative.toAdd z).val))
    rw [h1, ZMod.natCast_zmod_val]; rfl
  exact ⟨φ.comp (Units.map res.toMonoidHom), hφ_surj.comp hres_surj⟩

/-- If `[G : N] = p` is prime (`N.Normal`) and `I ≤ H` with `¬ I ≤ N`, then every coset `g * H`
meets `N`. -/
theorem norm_group_coset_gen_of_prime_index {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {p : ℕ} (hp : p.Prime) (hidx : N.index = p) {I H : Subgroup G} (hIN : ¬ I ≤ N)
    (hIH : I ≤ H) (g : G) : ∃ h ∈ H, g * h ∈ N := by
  have : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero (by change N.index ≠ 0; rw [hidx]; exact hp.ne_zero)
  obtain ⟨x, hxI, hxN⟩ := IsConcreteLE.not_le_iff_exists.mp hIN
  let q : G ⧸ N := QuotientGroup.mk x
  have hq1 : q ≠ 1 := fun h ↦ hxN ((QuotientGroup.eq_one_iff x).mp h)
  have hcard : Nat.card (G ⧸ N) = p := hidx
  have hord : orderOf q = p := by
    have hdvd : orderOf q ∣ p := hcard ▸ orderOf_dvd_natCard q
    exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h ↦ hq1 (orderOf_eq_one_iff.mp h))
  have htop : Subgroup.zpowers q = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, hord, hcard])
  have hmem : (QuotientGroup.mk g : G ⧸ N)⁻¹ ∈ Subgroup.zpowers q := htop ▸ trivial
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  refine ⟨x ^ k, zpow_mem (hIH hxI) k, ?_⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, hk, mul_inv_cancel]

end RamifiedStepHelpers

end Lib.HilbertGalois.BaseChange
