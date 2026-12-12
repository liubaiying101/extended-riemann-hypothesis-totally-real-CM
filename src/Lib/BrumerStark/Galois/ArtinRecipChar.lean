module

public import Lib.BrumerStark.Galois.DVRClosure
public import Lib.ClassField.Global.ArtinMap
public import Lib.ClassField.Global.ArtinReciprocity
public import Lib.ClassField.Global.NormTheorems
public import Lib.ClassField.Local.ArtinMap
public import TauCeti.FieldTheory.IsSepClosed
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Adically Continuous Characters and Global Artin Reciprocity

Class-field-theoretic toolkit for `Irreducibility` and `RibetWrench`:
* `pow_prime_pow_sub_one_mem`: universal binomial lemma `x - 1 ∈ I ∧ p ∈ I → x ^ (p ^ k) - 1 ∈ I ^ (k + 1)`.
* `finite_residueField_of_finite_padicInt`: finite `ℤ_[ℓ]`-DVRs have finite residue fields and
  `(ℓ : O') ∈ maximalIdeal O'`.
* `charLift`: lifts any `𝔪`-adically continuous character `χ : Gal(New.Ω/K) →* O'ˣ` to
  `TopologicalAbelianization Gal(New.Ω/K) →* O'ˣ`, with product formula on ideles
  (`charLift_artinMap_eq_prod`).
* `exists_pow_eq_one_of_open_local_ker`: global finite-order criterion via
  `New.finiteIndex_idele_subgroup_of_isOpen`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField

namespace Lib.BrumerStark.Galois

/-! ### Universal binomial congruence and finite residue fields -/

section BinomialAndResidue

/-- Universal binomial lemma: if `x - 1 ∈ I` and `(p : R) ∈ I` in a commutative ring `R`, then
`x ^ (p ^ k) - 1 ∈ I ^ (k + 1)` for all `k : ℕ`. -/
lemma pow_prime_pow_sub_one_mem {R : Type*} [CommRing R] {I : Ideal R} {p : ℕ}
    (hp : (p : R) ∈ I) {x : R} (hx : x - 1 ∈ I) :
    ∀ k : ℕ, x ^ (p ^ k) - 1 ∈ I ^ (k + 1) := by
  intro k
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    set y : R := x ^ (p ^ k)
    set d : R := y - 1
    have hd : d ∈ I ^ (k + 1) := ih
    have hy : y = d + 1 := (sub_add_cancel y 1).symm
    have hpow : x ^ (p ^ (k + 1)) - 1 = ∑ i ∈ Finset.range p, d ^ (i + 1) * (p.choose (i + 1) : R) := by
      rw [pow_succ, pow_mul, ← show y = x ^ (p ^ k) from rfl, hy, add_pow, Finset.sum_range_succ']
      simp [add_sub_cancel_right]
    rw [hpow]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    rcases i with _ | j
    · simp only [zero_add, pow_one, Nat.choose_one_right]
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pow_succ]
      exact Ideal.mul_mem_mul hd hp
    · rw [show d ^ (j + 2) = d * d * d ^ j by ring, mul_assoc]
      refine Ideal.mul_mem_right _ _ ?_
      have hle : I ^ (k + 1) * I ^ (k + 1) ≤ I ^ (k + 1 + 1) := by
        rw [← pow_add]; exact Ideal.pow_le_pow_right (by omega)
      exact hle (Ideal.mul_mem_mul hd hd)

/-- For a finite `ℤ_[ℓ]`-DVR `O'`, `(ℓ : O') ∈ IsLocalRing.maximalIdeal O'`. -/
lemma ell_mem_maximalIdeal_of_finite_padicInt (ℓ : ℕ) [Fact ℓ.Prime] (O' : Type) [CommRing O']
    [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] :
    (ℓ : O') ∈ IsLocalRing.maximalIdeal O' :=
  (IsLocalRing.mem_maximalIdeal _).mpr (not_isUnit_ell_of_finite_padicInt ℓ (R := O'))

/-- For a finite `ℤ_[ℓ]`-DVR `O'`, the residue field `IsLocalRing.ResidueField O'` is finite. -/
lemma finite_residueField_of_finite_padicInt (ℓ : ℕ) [Fact ℓ.Prime] (O' : Type) [CommRing O']
    [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] :
    Finite (IsLocalRing.ResidueField O') := by
  classical
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ_[ℓ]) (M := O')
  let k := IsLocalRing.ResidueField O'
  let res : O' →+* k := IsLocalRing.residue O'
  have hℓk : (ℓ : k) = 0 := by
    rw [show (ℓ : k) = res (ℓ : O') by simp [res]]
    exact (IsLocalRing.residue_eq_zero_iff (ℓ : O')).mpr (ell_mem_maximalIdeal_of_finite_padicInt ℓ O')
  let f : (S → ZMod ℓ) → k := fun c ↦ ∑ s : S, ((c s).val : k) * res s.1
  refine Finite.of_surjective f fun y ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx : x ∈ Submodule.span ℤ_[ℓ] (S : Set O') := hS ▸ Submodule.mem_top
  rw [Submodule.mem_span_finset] at hx
  obtain ⟨g, _, rfl⟩ := hx
  refine ⟨fun s ↦ PadicInt.toZMod (g s.1), ?_⟩
  simp only [f, map_sum, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Algebra.smul_def, map_mul]
  congr 1
  have hdvd : (ℓ : ℤ_[ℓ]) ∣ g s.1 - ((PadicInt.toZMod (g s.1)).val : ℤ_[ℓ]) := by
    have hz : PadicInt.toZMod (g s.1 - ((PadicInt.toZMod (g s.1)).val : ℤ_[ℓ])) = 0 := by
      rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    have hmem : g s.1 - ((PadicInt.toZMod (g s.1)).val : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
      rw [← PadicInt.ker_toZMod]; exact hz
    exact (PadicInt.norm_lt_one_iff_dvd _).mp
      (PadicInt.not_isUnit_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hmem))
  obtain ⟨q, hq⟩ := hdvd
  have h0 : res (algebraMap ℤ_[ℓ] O' (g s.1)) - ((PadicInt.toZMod (g s.1)).val : k) = 0 := by
    have := congrArg (res.comp (algebraMap ℤ_[ℓ] O')) hq
    simp only [RingHom.comp_apply, map_sub, map_mul, map_natCast, hℓk, zero_mul] at this
    exact this
  exact (sub_eq_zero.mp h0).symm

end BinomialAndResidue

/-! ### Adically continuous characters and global abelianization lift -/

section AdicChar

variable {K O' : Type} [Field K] [Algebra K New.Ω]
  [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']

/-- `𝔪`-adic continuity of a character `χ : Gal(New.Ω/K) →* O'ˣ`. -/
def IsAdicContinuousChar (χ : Gal(New.Ω/K) →* O'ˣ) : Prop :=
  ∀ n : ℕ, IsOpen {g : Gal(New.Ω/K) | (χ g : O') - 1 ∈ IsLocalRing.maximalIdeal O' ^ n}

/-- Reduction of `χ : Gal(New.Ω/K) →* O'ˣ` modulo `𝔪^n`. -/
def charModHom (χ : Gal(New.Ω/K) →* O'ˣ) (n : ℕ) :
    Gal(New.Ω/K) →* (O' ⧸ IsLocalRing.maximalIdeal O' ^ n)ˣ :=
  (Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O' ^ n)).toMonoidHom).comp χ

lemma mem_ker_charModHom_iff (χ : Gal(New.Ω/K) →* O'ˣ) (n : ℕ) (g : Gal(New.Ω/K)) :
    g ∈ (charModHom χ n).ker ↔ (χ g : O') - 1 ∈ IsLocalRing.maximalIdeal O' ^ n := by
  rw [MonoidHom.mem_ker, Units.ext_iff]
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal O' ^ n) (χ g : O') =
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal O' ^ n) 1 ↔ _
  rw [Ideal.Quotient.eq]

lemma isOpen_ker_charModHom {χ : Gal(New.Ω/K) →* O'ˣ} (hχ : IsAdicContinuousChar χ) (n : ℕ) :
    ((charModHom χ n).ker : Subgroup Gal(New.Ω/K)).IsOpen := by
  convert hχ n using 1
  ext g; exact mem_ker_charModHom_iff χ n g

lemma continuous_charModHom_discrete {χ : Gal(New.Ω/K) →* O'ˣ} (hχ : IsAdicContinuousChar χ) (n : ℕ) :
    letI : TopologicalSpace (O' ⧸ IsLocalRing.maximalIdeal O' ^ n)ˣ := ⊥
    Continuous (charModHom χ n) := by
  let _ : TopologicalSpace (O' ⧸ IsLocalRing.maximalIdeal O' ^ n)ˣ := ⊥
  have : DiscreteTopology (O' ⧸ IsLocalRing.maximalIdeal O' ^ n)ˣ := ⟨rfl⟩
  exact (charModHom χ n).continuous_of_isOpen_ker (isOpen_ker_charModHom hχ n)

/-- Descent of `charModHom χ n` to `TopologicalAbelianization Gal(New.Ω/K)`. -/
def charModLift {χ : Gal(New.Ω/K) →* O'ˣ} (hχ : IsAdicContinuousChar χ) (n : ℕ) :
    TopologicalAbelianization Gal(New.Ω/K) →* (O' ⧸ IsLocalRing.maximalIdeal O' ^ n)ˣ :=
  QuotientGroup.lift (commutator Gal(New.Ω/K)).topologicalClosure (charModHom χ n) <| by
    have hcl : IsClosed ((charModHom χ n).ker : Set Gal(New.Ω/K)) :=
      (charModHom χ n).ker.isClosed_of_isOpen (isOpen_ker_charModHom hχ n)
    have hcomm : commutator Gal(New.Ω/K) ≤ (charModHom χ n).ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_inv]
      rw [mul_assoc ((charModHom χ n) a * (charModHom χ n) b), ← mul_inv_rev,
        mul_comm ((charModHom χ n) b), mul_inv_cancel]
    exact fun g hg ↦ (Subgroup.topologicalClosure_minimal (commutator Gal(New.Ω/K)) hcomm hcl) hg

@[simp]
lemma charModLift_mk {χ : Gal(New.Ω/K) →* O'ˣ} (hχ : IsAdicContinuousChar χ) (n : ℕ)
    (g : Gal(New.Ω/K)) : charModLift hχ n (g : TopologicalAbelianization Gal(New.Ω/K)) =
      charModHom χ n g := rfl

lemma continuous_charModLift_discrete {χ : Gal(New.Ω/K) →* O'ˣ} (hχ : IsAdicContinuousChar χ)
    (n : ℕ) :
    letI : TopologicalSpace (O' ⧸ IsLocalRing.maximalIdeal O' ^ n)ˣ := ⊥
    Continuous (charModLift hχ n) := by
  let _ : TopologicalSpace (O' ⧸ IsLocalRing.maximalIdeal O' ^ n)ˣ := ⊥
  exact (continuous_charModHom_discrete hχ n).quotient_lift _

/-- Global descent of an `𝔪`-adically continuous character `χ : Gal(New.Ω/K) →* O'ˣ` to
`TopologicalAbelianization Gal(New.Ω/K) →* O'ˣ`. -/
def charLift {χ : Gal(New.Ω/K) →* O'ˣ} (hχ : IsAdicContinuousChar χ) :
    TopologicalAbelianization Gal(New.Ω/K) →* O'ˣ :=
  QuotientGroup.lift (commutator Gal(New.Ω/K)).topologicalClosure χ <| by
    have hker_eq : (χ.ker : Set Gal(New.Ω/K)) = ⋂ n : ℕ, ((charModHom χ n).ker : Set Gal(New.Ω/K)) := by
      ext g
      rw [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter]
      simp_rw [SetLike.mem_coe, mem_ker_charModHom_iff]
      constructor
      · intro hg n; rw [hg]; simp
      · intro h
        apply Units.ext; rw [← sub_eq_zero]
        exact (inferInstance : IsHausdorff (IsLocalRing.maximalIdeal O') O').haus _ fun n ↦ by
          rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]; exact h n
    have hcl : IsClosed (χ.ker : Set Gal(New.Ω/K)) := by
      rw [hker_eq]
      exact isClosed_iInter fun n ↦ (charModHom χ n).ker.isClosed_of_isOpen (isOpen_ker_charModHom hχ n)
    have hcomm : commutator Gal(New.Ω/K) ≤ χ.ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_inv]
      rw [mul_assoc (χ a * χ b), ← mul_inv_rev, mul_comm (χ b), mul_inv_cancel]
    exact fun g hg ↦ (Subgroup.topologicalClosure_minimal (commutator Gal(New.Ω/K)) hcomm hcl) hg

@[simp]
lemma charLift_mk {χ : Gal(New.Ω/K) →* O'ˣ} (hχ : IsAdicContinuousChar χ) (g : Gal(New.Ω/K)) :
    charLift hχ (g : TopologicalAbelianization Gal(New.Ω/K)) = χ g := rfl

lemma charModLift_eq_map_charLift {χ : Gal(New.Ω/K) →* O'ˣ} (hχ : IsAdicContinuousChar χ) (n : ℕ)
    (x : TopologicalAbelianization Gal(New.Ω/K)) :
    charModLift hχ n x =
      Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O' ^ n)).toMonoidHom (charLift hχ x) :=
  QuotientGroup.induction_on x fun _ ↦ rfl

/-- If `a : (New.𝔸f K)ˣ` is a unit at all places outside a finite set `T`, and `χ` is unramified
outside `T`, then `charLift hχ (artinMap a) = ∏ v ∈ T, charLift hχ (artinAt v (ideleAt v a))`. -/
lemma charLift_artinMap_eq_prod [NumberField K] {χ : Gal(New.Ω/K) →* O'ˣ}
    (hχ : IsAdicContinuousChar χ) (T : Finset (New.FinPlace K)) (a : (New.𝔸f K)ˣ)
    (ha : ∀ v ∉ T, Valued.v (a.1 v) = 1)
    (hunr : ∀ v ∉ T, ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
      ∀ g ∈ New.inertiaGroup Gal(New.Ω/K) A, χ g = 1) :
    charLift hχ (New.artinMap Gal(New.Ω/K) a) =
      ∏ v ∈ T, charLift hχ (New.artinAt Gal(New.Ω/K) v (New.ideleAt v a)) := by
  classical
  let aT : (New.𝔸f K)ˣ := ∏ v ∈ T, New.locIdele v (New.ideleAt v a)
  let b : (New.𝔸f K)ˣ := aT⁻¹ * a
  have ha_split : a = aT * b := (mul_inv_cancel_left aT a).symm
  have haT : charLift hχ (New.artinMap Gal(New.Ω/K) aT) =
      ∏ v ∈ T, charLift hχ (New.artinAt Gal(New.Ω/K) v (New.ideleAt v a)) := by
    simp [aT, map_prod, New.artinMap_locIdele]
  suffices hb : charLift hχ (New.artinMap Gal(New.Ω/K) b) = 1 by
    conv_lhs => rw [ha_split]
    rw [map_mul, map_mul, haT, hb, mul_one]
  apply Units.ext; rw [← sub_eq_zero]
  refine (inferInstance : IsHausdorff (IsLocalRing.maximalIdeal O') O').haus _ fun n ↦ ?_
  rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
  rw [← Ideal.Quotient.eq (I := IsLocalRing.maximalIdeal O' ^ n)]
  change ((Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O' ^ n)).toMonoidHom
      (charLift hχ (New.artinMap Gal(New.Ω/K) b)) : _ˣ) : O' ⧸ IsLocalRing.maximalIdeal O' ^ n) = 1
  rw [← charModLift_eq_map_charLift hχ n]
  let f : (New.𝔸f K)ˣ →* (O' ⧸ IsLocalRing.maximalIdeal O' ^ n)ˣ :=
    (charModLift hχ n).comp (New.artinMap Gal(New.Ω/K))
  suffices hb_mem : b ∈ f.ker by
    change ((f b : _ˣ) : O' ⧸ IsLocalRing.maximalIdeal O' ^ n) = 1
    rw [MonoidHom.mem_ker.mp hb_mem]; rfl
  let _ : TopologicalSpace (O' ⧸ IsLocalRing.maximalIdeal O' ^ n)ˣ := ⊥
  have hf_cont : Continuous f := (continuous_charModLift_discrete hχ n).comp New.continuous_artinMap
  have hf_open : f.ker.IsOpen := hf_cont.isOpen_preimage {1} trivial
  refine New.mem_of_locIdele_mem (f.ker.isClosed_of_isOpen hf_open) fun v ↦ ?_
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, New.artinMap_locIdele, charModLift_eq_map_charLift]
  by_cases hv : v ∈ T
  · have hbv : New.ideleAt v b = 1 := by
      dsimp only [b, aT]; rw [map_mul, map_inv, New.ideleAt_prod_locIdele]; simp [hv]
    rw [hbv, map_one, map_one, map_one]
  · have hbv_eq : New.ideleAt v b = New.ideleAt v a := by
      dsimp only [b, aT]; rw [map_mul, map_inv, New.ideleAt_prod_locIdele]; simp [hv]
    have hval : Valued.v (New.ideleAt v b).1 = 1 := by rw [hbv_eq]; exact ha v hv
    obtain ⟨g, hg_ine, hg_art⟩ :=
      v.isPlaceOver_placeOver.exists_mem_inertiaGroup_localArtin_eq (Γ := Gal(New.Ω/K)) hval
    rw [v.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq hg_art, charLift_mk,
      hunr v hv _ v.isPlaceOver_placeOver g hg_ine, map_one]

/-- Global finite-order criterion: if `χ : Gal(New.Ω/K) →* O'ˣ` is `𝔪`-adically continuous,
unramified outside a finite set `S` of places, and for every `v ∈ S` there is an open subgroup of
`(LocField v)ˣ` of local units killed by `charLift hχ ∘ artinAt v`, then `χ` has finite order. -/
theorem exists_pow_eq_one_of_open_local_ker [NumberField K]
    {χ : Gal(New.Ω/K) →* O'ˣ} (hχ : IsAdicContinuousChar χ)
    (S : Finset (New.FinPlace K))
    (hunr : ∀ v ∉ S, ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
      ∀ g ∈ New.inertiaGroup Gal(New.Ω/K) A, χ g = 1)
    (hloc : ∀ v ∈ S, ∃ U : Subgroup (New.LocField v)ˣ, U.IsOpen ∧
      ∀ x ∈ U, Valued.v x.1 = 1 ∧ charLift hχ (New.artinAt Gal(New.Ω/K) v x) = 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ g : Gal(New.Ω/K), χ g ^ N = 1 := by
  classical
  let H : Subgroup (New.𝔸f K)ˣ := ((charLift hχ).comp (New.artinMap Gal(New.Ω/K))).ker
  have hH_pos : ∀ x : Kˣ, New.IsTotallyPositive x.1 → New.principalIdele x ∈ H := fun x hx ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
      New.artinMap_principalIdele_eq_one_of_isTotallyPositive hx, map_one]
  choose U hU_open hU_prop using fun v : S ↦ hloc v.1 v.2
  let W : Subgroup (New.𝔸f K)ˣ :=
    New.idelesUnitOff (S : Set (New.FinPlace K)) ⊓ ⨅ v : S, (U v).comap (New.ideleAt v.1)
  have hW_open : W.IsOpen := by
    have hI : IsOpen (⋂ v : S, ((U v).comap (New.ideleAt v.1) : Set (New.𝔸f K)ˣ)) :=
      isOpen_iInter_of_finite fun v ↦ (hU_open v).preimage (New.continuous_ideleAt v.1)
    have hI' : (⨅ v : S, (U v).comap (New.ideleAt v.1)).IsOpen := by
      have hset : ((⨅ v : S, (U v).comap (New.ideleAt v.1) : Subgroup (New.𝔸f K)ˣ) : Set (New.𝔸f K)ˣ) =
          ⋂ v : S, ((U v).comap (New.ideleAt v.1) : Set (New.𝔸f K)ˣ) := by
        ext x; simp
      change IsOpen ((⨅ v : S, (U v).comap (New.ideleAt v.1) : Subgroup (New.𝔸f K)ˣ) : Set (New.𝔸f K)ˣ)
      rw [hset]; exact hI
    exact (New.isOpen_idelesUnitOff _).inter hI'
  have hW_le : W ≤ H := fun a ha ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    have ha_out : ∀ v ∉ S, Valued.v (a.1 v) = 1 := fun v hv ↦
      New.mem_idelesUnitOff.mp ha.1 v hv
    rw [charLift_artinMap_eq_prod hχ S a ha_out hunr]
    refine Finset.prod_eq_one fun v hv ↦ (hU_prop ⟨v, hv⟩ (New.ideleAt v a) ?_).2
    exact Subgroup.mem_iInf.mp ha.2 ⟨v, hv⟩
  have hH_open : H.IsOpen := Subgroup.isOpen_mono hW_le hW_open
  have hH_fin : H.FiniteIndex := New.finiteIndex_idele_subgroup_of_isOpen H hH_open hH_pos
  refine ⟨H.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, fun g ↦ ?_⟩
  obtain ⟨a, ha⟩ := New.artinMap_surjective Gal(New.Ω/K) (g : TopologicalAbelianization Gal(New.Ω/K))
  have hpow : a ^ H.index ∈ H := H.pow_index_mem a
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_pow, ha, map_pow, charLift_mk] at hpow
  exact hpow

end AdicChar

end Lib.BrumerStark.Galois
