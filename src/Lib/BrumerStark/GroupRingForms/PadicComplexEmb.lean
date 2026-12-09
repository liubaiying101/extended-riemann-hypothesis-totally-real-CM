module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.Hecke.Ordinary
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# `p`-Adic Algebra Helpers: Completeness, Locality, and `ℂ`-Embeddings

Provides algebraic properties for finite `ℤ_[p]`-algebras and group rings over finite
`ℤ_[p]`-DVRs:
* `isNoetherianRing_of_finite_padicInt`, `isAdicComplete_span_prime_of_finite`,
  `finite_quot_span_prime_of_finite`: Noetherianity, `(p)`-adic completeness, and finite mod-`p`
  quotients for any finite `ℤ_[p]`-algebra (used in `ordProjCuspForms`).
* `nonempty_algClosure_fractionRing_ringEquiv_complex`: isomorphism
  `AlgebraicClosure (FractionRing O) ≃+* ℂ` for any finite `ℤ_[p]`-DVR `O`.
* `isLocalRing_monoidAlgebra_of_isPGroup` and `isLocalRing_quotient_of_isLocalRing`: locality of
  `O[P]` for finite `p`-groups `P` and of nontrivial quotients of local rings.
-/

@[expose] public section

noncomputable section

open scoped MonoidAlgebra

namespace Lib.BrumerStark

section PadicFinite

variable {p : ℕ} [Fact p.Prime]

/-- Any module-finite `ℤ_[p]`-algebra is Noetherian. -/
theorem isNoetherianRing_of_finite_padicInt (A : Type*) [CommRing A] [Algebra ℤ_[p] A]
    [Module.Finite ℤ_[p] A] : IsNoetherianRing A :=
  IsNoetherianRing.of_finite ℤ_[p] A

/-- Any module-finite `ℤ_[p]`-algebra `A` is `(p)`-adically complete.

Proof sketch: `ℤ_[p]` is `maximalIdeal ℤ_[p]`-adically complete and
`PadicInt.maximalIdeal_eq_span_p` identifies `maximalIdeal ℤ_[p] = Ideal.span {(p : ℤ_[p])}`.
Apply `Lib.HilbertModularForms.isAdicComplete_of_finite` to get `IsAdicComplete` for the
`ℤ_[p]`-ideal `Ideal.span {(p : ℤ_[p])}` acting on `A`, then transport along the identity
`((Ideal.span {(p : ℤ_[p])}) ^ n • ⊤ : Submodule ℤ_[p] A) = ((Ideal.span {(p : A)}) ^ n • ⊤)`. -/
theorem isAdicComplete_span_prime_of_finite (A : Type*) [CommRing A] [Algebra ℤ_[p] A]
    [Module.Finite ℤ_[p] A] :
    IsAdicComplete (Ideal.span {(p : A)}) A := by
  have : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] :=
    PadicInt.maximalIdeal_eq_span_p (p := p) ▸ inferInstance
  have : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) A :=
    Lib.HilbertModularForms.isAdicComplete_of_finite (Ideal.span {(p : ℤ_[p])})
  have hmap : (Ideal.span {(p : ℤ_[p])}).map (algebraMap ℤ_[p] A) = Ideal.span {(p : A)} := by
    simp [Ideal.map_span]
  exact {
    toIsHausdorff := hmap ▸ IsHausdorff.map_algebraMap_iff.mpr inferInstance
    toIsPrecomplete := hmap ▸ IsPrecomplete.map_algebraMap_iff.mpr inferInstance }

/-- Any module-finite `ℤ_[p]`-algebra `A` has finite quotient `A ⧸ Ideal.span {(p : A)}`.

Proof sketch: `ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}` is finite (embeds into `ZMod p` via
`PadicInt.toZMod`). Apply `Lib.HilbertModularForms.finite_quot_pow_smul_top` at `r = 1` and
identify the quotient with `A ⧸ Ideal.span {(p : A)}`. -/
theorem finite_quot_span_prime_of_finite (A : Type*) [CommRing A] [Algebra ℤ_[p] A]
    [Module.Finite ℤ_[p] A] :
    Finite (A ⧸ Ideal.span {(p : A)}) := by
  have : Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) := by
    have hkeq : RingHom.ker PadicInt.toZMod = Ideal.span {(p : ℤ_[p])} :=
      PadicInt.ker_toZMod.trans PadicInt.maximalIdeal_eq_span_p
    rw [← hkeq]
    exact Finite.of_injective _ (RingHom.kerLift_injective PadicInt.toZMod)
  have hfin := Lib.HilbertModularForms.finite_quot_pow_smul_top (M := A)
    (Ideal.span {(p : ℤ_[p])}) 1
  have hle : (Ideal.span {(p : ℤ_[p])} ^ 1 • ⊤ : Submodule ℤ_[p] A).toAddSubgroup ≤
      (Ideal.span {(p : A)}).toAddSubgroup := fun x hx ↦ by
    rw [pow_one] at hx
    exact Submodule.smul_induction_on hx
      (fun r hr m _ ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
        rw [Algebra.smul_def, map_mul, map_natCast, mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
      (fun _ _ ha hb ↦ Ideal.add_mem _ ha hb)
  let q : A ⧸ (Ideal.span {(p : ℤ_[p])} ^ 1 • ⊤ : Submodule ℤ_[p] A) →
      A ⧸ Ideal.span {(p : A)} :=
    Quotient.lift (Ideal.Quotient.mk _) fun a b hab ↦
      Ideal.Quotient.eq.mpr (by
        rw [← Ideal.neg_mem_iff, neg_sub, sub_eq_add_neg, add_comm]
        exact hle ((QuotientAddGroup.leftRel_apply).mp hab))
  exact Finite.of_surjective q fun y ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- Any finite `ℤ_[p]`-DVR `O` has `AlgebraicClosure (FractionRing O) ≃+* ℂ`.

Proof sketch: `ℤ_[p]` has cardinality `Cardinal.continuum` (inject `(ℕ → Fin 2) ↪ ℤ_[p]` via
`∑ a_n p^n` and `ℤ_[p] ↪ (ℕ → ZMod (p^n))` via `PadicInt.toZModPow`). Since `ℤ_[p] → O` is
injective (`Ribet.algebraMap_padicInt_injective_of_dvr`) and `Module.Finite ℤ_[p] O`, both `O` and
`FractionRing O` have cardinality `continuum`, hence `AlgebraicClosure (FractionRing O)` has
cardinality `continuum = #ℂ` (`Complex.mk_complex` / `Cardinal.mk_algebraicClosure`). Conclude by
`IsAlgClosed.ringEquiv_of_equiv_of_charZero`. -/
theorem nonempty_algClosure_fractionRing_ringEquiv_complex (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] :
    Nonempty (AlgebraicClosure (FractionRing O) ≃+* ℂ) := by
  classical
  have hinj : Function.Injective (algebraMap ℤ_[p] O) :=
    Ribet.algebraMap_padicInt_injective_of_dvr
  have : CharZero O := ⟨fun m n h ↦ CharZero.cast_injective <| hinj <| by simpa using h⟩
  have hinjOK : Function.Injective (algebraMap O (FractionRing O)) :=
    IsFractionRing.injective O (FractionRing O)
  have hinjKbar : Function.Injective
      (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O))) :=
    (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O))).injective
  have : CharZero (AlgebraicClosure (FractionRing O)) :=
    ⟨fun m n h ↦ CharZero.cast_injective <| hinjOK <| hinjKbar <| by simpa using h⟩
  let partialSum (a : ℕ → Bool) (n : ℕ) : ℤ :=
    ∑ k ∈ Finset.range n, (if a k then (1 : ℤ) else 0) * (p : ℤ) ^ k
  have hstep : ∀ a i, (p : ℤ) ^ i ∣ partialSum a (i + 1) - partialSum a i := fun a i ↦ by
    simp only [partialSum, Finset.sum_range_succ, add_sub_cancel_left]
    exact dvd_mul_left _ _
  let embPadic (a : ℕ → Bool) : ℤ_[p] :=
    PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (partialSum a) p (hstep a))
  have hemb_inj : Function.Injective embPadic := fun a b hab ↦ by
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hmod := congrArg (PadicInt.toZModPow (n + 1)) hab
      rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (hi := hstep a),
        PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (hi := hstep b)] at hmod
      have hdvd : ((p ^ (n + 1) : ℕ) : ℤ) ∣ partialSum a (n + 1) - partialSum b (n + 1) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simpa using hmod.symm)
      have hdiff : partialSum a (n + 1) - partialSum b (n + 1) =
          ((if a n then (1 : ℤ) else 0) - (if b n then (1 : ℤ) else 0)) * (p : ℤ) ^ n := by
        simp only [partialSum, Finset.sum_range_succ]
        have hlt : ∑ k ∈ Finset.range n, (if a k then (1 : ℤ) else 0) * (p : ℤ) ^ k =
            ∑ k ∈ Finset.range n, (if b k then (1 : ℤ) else 0) * (p : ℤ) ^ k :=
          Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
        rw [hlt]; ring
      rw [hdiff, Nat.cast_pow, pow_succ'] at hdvd
      have hp0 : (p : ℤ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      have hdvd1 : (p : ℤ) ∣ (if a n then (1 : ℤ) else 0) - (if b n then (1 : ℤ) else 0) :=
        (mul_dvd_mul_iff_right hp0).mp hdvd
      have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      cases ha : a n <;> cases hb : b n
      · rfl
      · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, zero_sub, dvd_neg] at hdvd1
        linarith [Int.le_of_dvd zero_lt_one hdvd1]
      · simp only [ha, hb, ↓reduceIte, Bool.false_eq_true, sub_zero] at hdvd1
        linarith [Int.le_of_dvd zero_lt_one hdvd1]
      · rfl
  have hcont_le_padic : (Cardinal.continuum : Cardinal.{0}) ≤ Cardinal.mk ℤ_[p] := by
    have hbool : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
      simp [Cardinal.two_power_aleph0]
    exact hbool ▸ Cardinal.mk_le_of_injective hemb_inj
  have hpadic_le_cont : Cardinal.mk ℤ_[p] ≤ Cardinal.continuum := by
    let f : ℤ_[p] → (ℕ → ℕ) := fun x n ↦ (x.toZModPow n).val
    have hf : Function.Injective f := fun x y hxy ↦
      PadicInt.ext_of_toZModPow.mp fun n ↦ ZMod.val_injective _ (congrFun hxy n)
    calc Cardinal.mk ℤ_[p] ≤ Cardinal.mk (ℕ → ℕ) := Cardinal.mk_le_of_injective hf
      _ = Cardinal.continuum := by simp [Cardinal.aleph0_power_aleph0]
  have hpadic_eq : Cardinal.mk ℤ_[p] = Cardinal.continuum :=
    le_antisymm hpadic_le_cont hcont_le_padic
  have hO_le : Cardinal.mk O ≤ Cardinal.continuum := by
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' ℤ_[p] O
    calc Cardinal.mk O ≤ Cardinal.mk (Fin m → ℤ_[p]) := Cardinal.mk_le_of_surjective hf
      _ = Cardinal.mk ℤ_[p] ^ (m : Cardinal) := by simp
      _ ≤ Cardinal.continuum ^ (Cardinal.aleph0 : Cardinal) := by
          rw [hpadic_eq]
          exact Cardinal.power_le_power_left Cardinal.continuum_ne_zero
            Cardinal.natCast_lt_aleph0.le
      _ = Cardinal.continuum := Cardinal.continuum_power_aleph0
  have hK_le : Cardinal.mk (FractionRing O) ≤ Cardinal.continuum := by
    let surj : O × O → FractionRing O :=
      fun q ↦ algebraMap O (FractionRing O) q.1 / algebraMap O (FractionRing O) q.2
    have hsurj : Function.Surjective surj := fun x ↦ by
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := O) x
      exact ⟨(a, b), rfl⟩
    calc Cardinal.mk (FractionRing O) ≤ Cardinal.mk (O × O) := Cardinal.mk_le_of_surjective hsurj
      _ = Cardinal.mk O * Cardinal.mk O := by simp
      _ ≤ Cardinal.continuum * Cardinal.continuum := mul_le_mul' hO_le hO_le
      _ = Cardinal.continuum := Cardinal.continuum_mul_self
  have hKbar_le : Cardinal.mk (AlgebraicClosure (FractionRing O)) ≤ Cardinal.continuum :=
    (Algebra.IsAlgebraic.cardinalMk_le_max (FractionRing O)
      (AlgebraicClosure (FractionRing O))).trans
      (max_le hK_le Cardinal.aleph0_le_continuum)
  have hcont_le_Kbar : Cardinal.continuum ≤ Cardinal.mk (AlgebraicClosure (FractionRing O)) :=
    hpadic_eq ▸ Cardinal.mk_le_of_injective (hinjKbar.comp (hinjOK.comp hinj))
  have hKbar_eq : Cardinal.mk (AlgebraicClosure (FractionRing O)) = Cardinal.mk ℂ := by
    rw [le_antisymm hKbar_le hcont_le_Kbar, Cardinal.mk_complex]
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (Cardinal.aleph0_lt_continuum.trans_le hcont_le_Kbar) (Cardinal.eq.mp hKbar_eq)

/-- For a finite `ℤ_[p]`-DVR `O` and a finite `p`-group `P`, the group ring `O[P]` is a local ring.

Proof sketch: let `aug : MonoidAlgebra O P →+* IsLocalRing.ResidueField O` send `single g a ↦
IsLocalRing.residue O a`. Note `(p : O) ∈ IsLocalRing.maximalIdeal O` (since `O` is finite over
`ℤ_[p]` and `IsLocalRing.maximalIdeal O` lies over `maximalIdeal ℤ_[p] = (p)`), so `ResidueField O`
has characteristic `p`. For every `z ∈ RingHom.ker aug`, write `z` as a sum of `single 1 b`
(`b ∈ maximalIdeal O`) and `c • (single g 1 - 1)`. In `O[P]`, `(single g 1 - 1)^{p^k} ∈ (p)` (as
`g^{p^k} = 1`), and since `O` is a DVR with `(p) ≠ 0`, `(maximalIdeal O)^e ≤ (p)` for some `e`.
Thus some power `z^K ∈ Ideal.span {(p : MonoidAlgebra O P)}`. By
`isAdicComplete_span_prime_of_finite`, `(p) ≤ Ideal.jacobson ⊥`, so `z ∈ Ideal.jacobson ⊥` and
`1 + z` is a unit. Hence every element outside `RingHom.ker aug` is a unit. -/
theorem isLocalRing_monoidAlgebra_of_isPGroup (O P : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    [CommGroup P] [Finite P] (hP : IsPGroup p P) :
    IsLocalRing (MonoidAlgebra O P) := by
  classical
  have : IsAdicComplete (Ideal.span {(p : O)}) O := isAdicComplete_span_prime_of_finite O
  have hp_max : (p : O) ∈ IsLocalRing.maximalIdeal O := by
    have h1 : Ideal.span {(p : O)} ≤ Ring.jacobson O := IsAdicComplete.le_jacobson _
    rw [← Ideal.jacobson_bot, Ideal.jacobson_bot, IsLocalRing.ringJacobson_eq_maximalIdeal] at h1
    exact h1 (Ideal.subset_span rfl)
  have hinj : Function.Injective (algebraMap ℤ_[p] O) :=
    Ribet.algebraMap_padicInt_injective_of_dvr
  have hp_ne0 : (p : O) ≠ 0 := fun h0 ↦ by
    have : (p : ℤ_[p]) = 0 := hinj (by simpa using h0)
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) this
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨e, u, hpe⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp_ne0 hϖ
  have hmax_pow : IsLocalRing.maximalIdeal O ^ e ≤ Ideal.span {(p : O)} := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff,
      SetLike.mem_coe, Ideal.mem_span_singleton, hpe]
    exact ⟨(u⁻¹ : Oˣ), by rw [mul_right_comm, Units.mul_inv, one_mul]⟩
  have : Module.Finite ℤ_[p] (MonoidAlgebra O P) :=
    Module.Finite.trans O (MonoidAlgebra O P)
  have : IsAdicComplete (Ideal.span {(p : MonoidAlgebra O P)}) (MonoidAlgebra O P) :=
    isAdicComplete_span_prime_of_finite (MonoidAlgebra O P)
  let I : Ideal (MonoidAlgebra O P) := Ideal.span {(p : MonoidAlgebra O P)}
  have hI_jac : I ≤ Ring.jacobson (MonoidAlgebra O P) := IsAdicComplete.le_jacobson I
  let ε : MonoidAlgebra O P →ₐ[O] O := MonoidAlgebra.lift O O P (1 : P →* O)
  have hε_single : ∀ g a, ε (MonoidAlgebra.single g a) = a := fun g a ↦ by simp [ε]
  let aug : MonoidAlgebra O P →+* IsLocalRing.ResidueField O :=
    (IsLocalRing.residue O).comp ε.toRingHom
  have haug_surj : Function.Surjective aug := fun y ↦ by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨MonoidAlgebra.single 1 a, by simp [aug, hε_single]⟩
  have hker_nil : ∀ z ∈ RingHom.ker aug, ∃ K : ℕ, z ^ K ∈ I := fun z hz ↦ by
    let Q := MonoidAlgebra O P ⧸ I
    let q : MonoidAlgebra O P →+* Q := Ideal.Quotient.mk I
    have hq_p : (p : Q) = 0 := by
      rw [← map_natCast q, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    have hadd_pow : ∀ x y : Q, (x + y) ^ p = x ^ p + y ^ p := fun x y ↦ by
      rw [add_pow]
      have hsub : Finset.range (p + 1) = insert p (insert 0 (Finset.Ioo 0 p)) := by
        ext k; simp [Finset.mem_Ioo]; omega
      rw [hsub, Finset.sum_insert, Finset.sum_insert]
      · have hmid : ∑ k ∈ Finset.Ioo 0 p, x ^ k * y ^ (p - k) * ↑(p.choose k) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_Ioo] at hk
          obtain ⟨c, hc⟩ := (Fact.out : p.Prime).dvd_choose_self hk.1.ne' hk.2
          rw [hc, Nat.cast_mul, hq_p, zero_mul, mul_zero]
        rw [hmid, add_zero, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
          Nat.cast_one, mul_one, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
          Nat.cast_one, mul_one, add_comm]
      · simp
      · simp [Nat.Prime.ne_zero Fact.out]
    have hsub_one_pow : ∀ (x : Q) (k : ℕ), (x - 1) ^ (p ^ k) = x ^ (p ^ k) - 1 := fun x k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_mul, ih, pow_mul]
        have h1 : (x ^ (p ^ k) - 1 + 1) ^ p = (x ^ (p ^ k) - 1) ^ p + 1 ^ p := hadd_pow _ 1
        rw [sub_add_cancel, one_pow] at h1
        exact eq_sub_of_add_eq h1.symm
    have hnil_diff : ∀ g : P, IsNilpotent (q (MonoidAlgebra.single g (1 : O) - 1)) := fun g ↦ by
      obtain ⟨k, hk⟩ := hP.exists_pow_pow_eq_one g
      refine ⟨p ^ k, ?_⟩
      rw [map_sub, map_one, hsub_one_pow, ← map_pow, MonoidAlgebra.single_pow, one_pow, hk]
      change q 1 - 1 = 0
      rw [map_one, sub_self]
    have hnil_sub : ∀ y : MonoidAlgebra O P,
        IsNilpotent (q (y - MonoidAlgebra.single 1 (ε y))) := fun y ↦ by
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [map_add, MonoidAlgebra.single_add,
          show a + b - (MonoidAlgebra.single 1 (ε a) + MonoidAlgebra.single 1 (ε b)) =
            (a - MonoidAlgebra.single 1 (ε a)) + (b - MonoidAlgebra.single 1 (ε b)) by abel,
          map_add]
        exact (Commute.all _ _).isNilpotent_add ha hb
      | single g a =>
        rw [hε_single, show MonoidAlgebra.single g a - MonoidAlgebra.single (1 : P) a =
            MonoidAlgebra.single (1 : P) a * (MonoidAlgebra.single g 1 - 1) by
          simp [mul_sub, MonoidAlgebra.single_mul_single], map_mul]
        exact (Commute.all _ _).isNilpotent_mul_left (hnil_diff g)
    have hs_mem : ε z ∈ IsLocalRing.maximalIdeal O := by
      rw [← IsLocalRing.ker_residue, RingHom.mem_ker]
      exact RingHom.mem_ker.mp hz
    have hnil_s : IsNilpotent (q (MonoidAlgebra.single 1 (ε z))) := ⟨e, by
      rw [← map_pow, MonoidAlgebra.single_pow, one_pow, Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hmax_pow (Ideal.pow_mem_pow hs_mem e))
      have hp_single : (p : MonoidAlgebra O P) = MonoidAlgebra.single (1 : P) (p : O) :=
        (map_natCast (MonoidAlgebra.singleOneRingHom : O →+* MonoidAlgebra O P) p).symm
      rw [hc, ← one_mul (1 : P), ← MonoidAlgebra.single_mul_single, ← hp_single]
      exact I.mul_mem_right _ (Ideal.subset_span rfl)⟩
    have hnil_qz : IsNilpotent (q z) := by
      have hz_split : z = MonoidAlgebra.single 1 (ε z) + (z - MonoidAlgebra.single 1 (ε z)) := by
        abel
      rw [hz_split, map_add]
      exact (Commute.all _ _).isNilpotent_add hnil_s (hnil_sub z)
    obtain ⟨K, hK⟩ := hnil_qz
    exact ⟨K, Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [q] using hK)⟩
  have hker_jac : ∀ z ∈ RingHom.ker aug, z ∈ Ring.jacobson (MonoidAlgebra O P) := fun z hz ↦ by
    obtain ⟨K, hK⟩ := hker_nil z hz
    rw [← Ideal.jacobson_bot, Ideal.jacobson]
    refine Ideal.mem_sInf.mpr fun M ⟨_, hM⟩ ↦ ?_
    have hKM : z ^ K ∈ M := by
      have hz_jac : z ^ K ∈ (⊥ : Ideal (MonoidAlgebra O P)).jacobson := by
        rw [Ideal.jacobson_bot]
        exact hI_jac hK
      exact (Ideal.mem_sInf.mp hz_jac) ⟨bot_le, hM⟩
    exact hM.isPrime.mem_of_pow_mem K hKM
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
  by_cases hx : aug x = 0
  · right
    have hx_jac := hker_jac x (RingHom.mem_ker.mpr hx)
    simpa [sub_eq_add_neg, add_comm] using Ring.mem_jacobson_iff.mp hx_jac (-1)
  · left
    obtain ⟨y, hy⟩ := haug_surj (aug x)⁻¹
    have h1xy : 1 - x * y ∈ RingHom.ker aug := by
      rw [RingHom.mem_ker, map_sub, map_one, map_mul, hy, mul_inv_cancel₀ hx, sub_self]
    have hunit : IsUnit (x * y) := by
      have h := Ring.mem_jacobson_iff.mp (hker_jac _ h1xy) (-1)
      simpa [sub_eq_add_neg, add_comm] using h
    exact isUnit_of_mul_isUnit_left hunit

/-- Any nontrivial quotient of a local ring is a local ring.

Proof sketch: by `IsLocalRing.of_nonunits_add`, if `a, b ∈ A ⧸ I` are nonunits, lift to `a', b' ∈ A`
(necessarily nonunits, since `mk` preserves units), so `a' + b'` is a nonunit; wait: even simpler,
use `IsLocalRing.of_isUnit_or_isUnit_one_sub_self` (or `IsLocalRing.of_surjective'`), since for any
`x' ∈ A`, either `IsUnit x'` or `IsUnit (1 - x')` in `A`, and `Ideal.Quotient.mk I` preserves units! -/
theorem isLocalRing_quotient_of_isLocalRing {A : Type*} [CommRing A] [IsLocalRing A]
    (I : Ideal A) [Nontrivial (A ⧸ I)] :
    IsLocalRing (A ⧸ I) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

end PadicFinite

end Lib.BrumerStark
