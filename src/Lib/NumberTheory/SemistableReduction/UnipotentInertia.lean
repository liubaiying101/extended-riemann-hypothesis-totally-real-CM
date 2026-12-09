module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.LocalField.Tame.PadicCharacter
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
import TauCeti.NumberTheory.Padics.GeneralLinearGroup.Integral
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder

/-! # Unipotent inertia and the `ℓ`-adic monodromy operator -/

@[expose] public section

open scoped TensorProduct Pointwise
open TauCeti Polynomial Matrix _root_.ValuativeRel
namespace Lib.NumberTheory.SemistableReduction

private lemma pow_prime_pow_of_one_add_mul {R : Type*} [Ring R] {ℓ : ℕ} [hp : Fact ℓ.Prime] (k : ℕ) (y : R) :
    (ℓ : R) ^ (1 + k) ∣ (1 + (ℓ : R) * y) ^ ℓ ^ k - 1 := by
  have step {m} (hm : 1 ≤ m) (w : R) : (ℓ : R) ^ (m + 1) ∣ (1 + (ℓ : R) ^ m * w) ^ ℓ - 1 := by
    rw [add_comm 1 ((ℓ : R) ^ m * w), (Commute.one_right _).add_pow, Finset.sum_range_succ',
      pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
    refine Finset.dvd_sum fun j hj ↦ ?_
    rw [one_pow, mul_one, Commute.mul_pow (Commute.pow_left (Nat.cast_comm ℓ w) m), ← pow_mul]
    by_cases htop : j + 1 = ℓ
    · exact (pow_dvd_pow _ (by have := hp.out.two_le; nlinarith)).trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    · obtain ⟨d, hd⟩ := hp.out.dvd_choose_self (Nat.succ_ne_zero j) (lt_of_le_of_ne (Finset.mem_range.mp hj) htop)
      rw [hd, Nat.cast_mul, mul_assoc, ← mul_assoc (w ^ _), ← Nat.cast_comm ℓ, ← mul_assoc, ← mul_assoc, ← pow_succ]
      exact (pow_dvd_pow _ (by nlinarith)).trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  induction k with
  | zero => simp
  | succ k ih => obtain ⟨z, hz⟩ := ih; rw [pow_succ, pow_mul, eq_add_of_sub_eq' hz]; simpa [add_assoc] using step (by omega : 1 ≤ 1 + k) z

private lemma eq_zero_of_forall_padicInt_pow_dvd {ℓ : ℕ} [Fact ℓ.Prime] {x : ℤ_[ℓ]} (h : ∀ n, (ℓ : ℤ_[ℓ]) ^ n ∣ x) : x = 0 := by
  by_contra hx; obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt ℓ (norm_pos_iff.mpr hx)
  linarith [(PadicInt.norm_le_pow_iff_mem_span_pow x n).mpr (Ideal.mem_span_singleton.mpr (h n))]

/-- Root-of-unity rigidity: if `lam ^ m = 1` (`m ≠ 0`) and `(lam - 1) / ℓ ^ 2` is integral over `ℤ_[ℓ]`, then `lam = 1`. -/
theorem eq_one_of_pow_eq_one_of_sub_one_dvd_sq {ℓ : ℕ} [hp : Fact ℓ.Prime]
    {L : Type*} [Field L] [Algebra ℚ_[ℓ] L] [Algebra ℤ_[ℓ] L] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] L]
    {lam : L} {m : ℕ} (hm : m ≠ 0) (hpow : lam ^ m = 1) (hint : IsIntegral ℤ_[ℓ] ((lam - 1) / (ℓ : L) ^ 2)) : lam = 1 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] L).injective; let A := integralClosure ℤ_[ℓ] L
  have hinj : Function.Injective (algebraMap ℤ_[ℓ] A) := fun _ _ h ↦ (show Function.Injective (algebraMap ℤ_[ℓ] L) by
    rw [IsScalarTower.algebraMap_eq ℤ_[ℓ] ℚ_[ℓ] L]; exact (algebraMap ℚ_[ℓ] L).injective.comp Subtype.val_injective) (congrArg Subtype.val h)
  have : FaithfulSMul ℤ_[ℓ] A := (faithfulSMul_iff_algebraMap_injective ℤ_[ℓ] A).mpr hinj
  have hℓ_nu : ¬ IsUnit (ℓ : A) := by
    rw [← map_natCast (algebraMap ℤ_[ℓ] A), isUnit_map_iff]
    exact PadicInt.not_isUnit_iff.mpr (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  let ζ : A := ⟨lam, ⟨X ^ m - 1, monic_X_pow_sub_C 1 hm, by simp [hpow]⟩⟩; let μ : A := ⟨(lam - 1) / (ℓ : L) ^ 2, hint⟩
  have hζ_sub : ζ - 1 = (ℓ : A) ^ 2 * μ := Subtype.ext <| by simp [ζ, μ, mul_div_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero) : (ℓ : L) ^ 2 ≠ 0)]
  by_contra hne; have hζ1 : ζ ≠ 1 := fun h ↦ hne (congrArg Subtype.val h); set k := orderOf ζ
  have hk_pos : 0 < k := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, Nat.pos_of_ne_zero hm, Subtype.ext hpow⟩)
  by_cases hdvd : ℓ ∣ k
  · obtain ⟨r, hr⟩ := hdvd; have hr_pos : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ hk_pos)
    have hprim : IsPrimitiveRoot (ζ ^ r) ℓ := IsPrimitiveRoot.of_pow_eq_one_of_ne_one
      (by rw [← pow_mul, mul_comm, ← hr]; exact pow_orderOf_eq_one ζ)
      (fun h ↦ Nat.not_lt_of_ge (Nat.le_of_dvd hr_pos (orderOf_dvd_of_pow_eq_one h)) (by change r < k; rw [hr]; exact lt_mul_of_one_lt_left hr_pos hp.out.one_lt))
    obtain ⟨c, hc⟩ : (ℓ : A) ^ 2 ∣ (ℓ : A) := (pow_dvd_pow (ℓ : A) (by have := hp.out.two_le; omega : 2 ≤ 2 * (ℓ - 1))).trans
      (by rw [pow_mul]; exact (pow_dvd_pow_of_dvd ((dvd_mul_right _ μ).trans
            (hζ_sub ▸ show ζ - 1 ∣ ζ ^ r - 1 by simpa using sub_dvd_pow_sub_pow ζ 1 r)) (ℓ - 1)).trans hprim.associated_sub_one_pow_prime.dvd)
    exact hℓ_nu (isUnit_iff_exists_inv.mpr ⟨c, mul_left_cancel₀ (show (ℓ : A) ≠ 0 from fun h0 ↦ hp.out.ne_zero (Nat.cast_eq_zero.mp (hinj (by simpa using h0))))
      (by rw [← mul_assoc, ← sq, ← hc, mul_one])⟩)
  · have hunit := TauCeti.isUnit_sub_one_of_pow_eq_one (pow_orderOf_eq_one ζ) hζ1
      (by simpa using (PadicInt.isUnit_natCast_of_coprime (hp.out.coprime_iff_not_dvd.mpr hdvd)).map (algebraMap ℤ_[ℓ] A))
    rw [hζ_sub, sq, mul_assoc] at hunit; exact hℓ_nu (isUnit_of_mul_isUnit_left hunit)

section BaseDefs
variable {K : Type*} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] {T : Type*} [AddCommGroup T] [Module ℤ_[ℓ] T]
/-- Scalar extension of `ρ` to `V := ℚ_[ℓ] ⊗[ℤ_[ℓ]] T`. -/
noncomputable def padicBaseChangeRep (ρ : Representation ℤ_[ℓ] (Field.absoluteGaloisGroup K) T) :
    Representation ℚ_[ℓ] (Field.absoluteGaloisGroup K) (ℚ_[ℓ] ⊗[ℤ_[ℓ]] T) := (Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] T).toMonoidHom.comp ρ
@[simp] lemma padicBaseChangeRep_apply (ρ : Representation ℤ_[ℓ] (Field.absoluteGaloisGroup K) T) (g : Field.absoluteGaloisGroup K) :
    padicBaseChangeRep ρ g = (ρ g).baseChange ℚ_[ℓ] := rfl
/-- The monodromy operator `N := IsNilpotent.log (ρV γ)`. -/
noncomputable def monodromyOp (ρ : Representation ℤ_[ℓ] (Field.absoluteGaloisGroup K) T) (γ : Field.absoluteGaloisGroup K) :
    Module.End ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] T) := IsNilpotent.log (padicBaseChangeRep ρ γ)
theorem commute_monodromyOp (ρ : Representation ℤ_[ℓ] (Field.absoluteGaloisGroup K) T) (γ : Field.absoluteGaloisGroup K)
    {f : Module.End ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] T)} (hf : Commute f (padicBaseChangeRep ρ γ)) : Commute f (monodromyOp ρ γ) := by
  rw [monodromyOp, IsNilpotent.log_def]; exact Commute.sum_right _ _ _ fun i _ ↦ ((hf.sub_right (Commute.one_right f)).pow_right i).smul_right _
end BaseDefs

section MatrixHelpers
variable {K : Type*} [Field K] {ℓ : ℕ} [hp : Fact ℓ.Prime] {T : Type*} [AddCommGroup T] [Module ℤ_[ℓ] T]
  [Module.Finite ℤ_[ℓ] T] [Module.Free ℤ_[ℓ] T] (ρ : Representation ℤ_[ℓ] (Field.absoluteGaloisGroup K) T)
private lemma mem_pow_smul_top_iff (n : ℕ) (t : T) :
    t ∈ ((ℓ : ℤ_[ℓ]) ^ n • (⊤ : Submodule ℤ_[ℓ] T)) ↔ ∀ i, (ℓ : ℤ_[ℓ]) ^ n ∣ (Module.Free.chooseBasis ℤ_[ℓ] T).repr t i := by
  let b := Module.Free.chooseBasis ℤ_[ℓ] T; let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ_[ℓ] T)
  refine ⟨fun ⟨s, _, hs⟩ i ↦ by subst hs; simp [map_smul, smul_eq_mul], fun h ↦ ?_⟩
  choose c hc using h; exact ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm c), Submodule.mem_top, b.repr.injective (by ext i; simp [b, map_smul, smul_eq_mul, hc])⟩
private noncomputable def repToGL : Field.absoluteGaloisGroup K →* GL (Module.Free.ChooseBasisIndex ℤ_[ℓ] T) ℤ_[ℓ] := by
  classical letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ_[ℓ] T)
  exact (Units.map (LinearMap.toMatrixAlgEquiv (Module.Free.chooseBasis ℤ_[ℓ] T)).toRingEquiv.toMonoidHom).comp ρ.asGroupHom
private noncomputable def repModPow (n : ℕ) : Field.absoluteGaloisGroup K →* GL (Module.Free.ChooseBasisIndex ℤ_[ℓ] T) (ZMod (ℓ ^ n)) := by
  classical letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ_[ℓ] T)
  exact (GeneralLinearGroup.map (PadicInt.toZModPow (p := ℓ) n)).comp (repToGL ρ)
private lemma repToGL_entry (g : Field.absoluteGaloisGroup K) (i j : Module.Free.ChooseBasisIndex ℤ_[ℓ] T) :
    (repToGL ρ g).val i j = (Module.Free.chooseBasis ℤ_[ℓ] T).repr (ρ g (Module.Free.chooseBasis ℤ_[ℓ] T j)) i := by
  classical exact LinearMap.toMatrix_apply (Module.Free.chooseBasis ℤ_[ℓ] T) _ (ρ g) i j
private lemma mem_ker_repModPow_iff (n : ℕ) (g : Field.absoluteGaloisGroup K) :
    g ∈ (repModPow ρ n).ker ↔ ∀ j, ρ g (Module.Free.chooseBasis ℤ_[ℓ] T j) - Module.Free.chooseBasis ℤ_[ℓ] T j ∈ ((ℓ : ℤ_[ℓ]) ^ n • (⊤ : Submodule ℤ_[ℓ] T)) := by
  classical let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ_[ℓ] T)
  rw [MonoidHom.mem_ker, repModPow, MonoidHom.comp_apply, Units.ext_iff, Units.val_one, ← Matrix.ext_iff]
  simp only [GeneralLinearGroup.map_apply, mem_pow_smul_top_iff]; rw [forall_comm]
  refine forall_congr' fun j ↦ forall_congr' fun i ↦ ?_
  rw [← show (repToGL ρ g).val i j - (1 : Matrix _ _ ℤ_[ℓ]) i j =
      (Module.Free.chooseBasis ℤ_[ℓ] T).repr (ρ g (Module.Free.chooseBasis ℤ_[ℓ] T j) - Module.Free.chooseBasis ℤ_[ℓ] T j) i by
      simp [repToGL_entry, Matrix.one_apply, map_sub, Module.Basis.repr_self, Finsupp.single_apply, eq_comm],
    show (1 : Matrix _ _ (ZMod (ℓ ^ n))) i j = PadicInt.toZModPow n ((1 : Matrix _ _ ℤ_[ℓ]) i j) by by_cases h : i = j <;> simp [Matrix.one_apply, h],
    eq_comm, PadicInt.toZModPow_eq_iff_dvd_sub]
private lemma isOpen_ker_repModPow (hcont : ∀ n t, IsOpen {g : Field.absoluteGaloisGroup K | ρ g t - t ∈ ((ℓ : ℤ_[ℓ]) ^ n • (⊤ : Submodule ℤ_[ℓ] T))})
    (n : ℕ) : IsOpen ((repModPow ρ n).ker : Set (Field.absoluteGaloisGroup K)) := by
  rw [show ((repModPow ρ n).ker : Set (Field.absoluteGaloisGroup K)) = ⋂ j, {g | ρ g (Module.Free.chooseBasis ℤ_[ℓ] T j) -
    Module.Free.chooseBasis ℤ_[ℓ] T j ∈ ((ℓ : ℤ_[ℓ]) ^ n • (⊤ : Submodule ℤ_[ℓ] T))} by ext g; exact (mem_ker_repModPow_iff ρ n g).trans (by simp)]
  exact isOpen_iInter_of_finite fun j ↦ hcont n _
private lemma repModPow_pow_eq_one (hcong : ∀ g t, ρ g t - t ∈ ((ℓ : ℤ_[ℓ]) ^ 2 • (⊤ : Submodule ℤ_[ℓ] T)))
    (n : ℕ) (g : Field.absoluteGaloisGroup K) : repModPow ρ n g ^ ℓ ^ n = 1 := by
  classical let I := Module.Free.ChooseBasisIndex ℤ_[ℓ] T; let _ := Fintype.ofFinite I
  obtain ⟨C, hC⟩ := PadicInt.exists_eq_one_add_pow_smul_of_mem_ker (m := 2) ((mem_ker_repModPow_iff ρ 2 g).mpr fun j ↦ hcong g _)
  let Y := (PadicInt.toZModPow (p := ℓ) n).mapMatrix ((ℓ : ℤ_[ℓ]) • C)
  have hval : (repModPow ρ n g).val = 1 + (ℓ : Matrix I I (ZMod (ℓ ^ n))) * Y := by
    rw [show (ℓ : Matrix I I (ZMod (ℓ ^ n))) * Y = (ℓ : ZMod (ℓ ^ n)) • Y by rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n))]]
    ext i j; rw [repModPow, MonoidHom.comp_apply, GeneralLinearGroup.map_apply, hC]; by_cases h : i = j <;> simp [Y, sq, mul_assoc, h]
  obtain ⟨Z, hZ⟩ := pow_prime_pow_of_one_add_mul (ℓ := ℓ) n Y
  apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one, hval, eq_add_of_sub_eq' hZ,
    show (ℓ : Matrix I I (ZMod (ℓ ^ n))) ^ (1 + n) = 0 by rw [← Nat.cast_pow]; ext i j; simp [Matrix.natCast_apply, pow_add], zero_mul, add_zero]
private lemma eq_one_of_forall_repModPow_eq_one {g : Field.absoluteGaloisGroup K} (h : ∀ n, repModPow ρ n g = 1) : ρ g = 1 := by
  let b := Module.Free.chooseBasis ℤ_[ℓ] T; refine b.ext fun j ↦ sub_eq_zero.mp (b.repr.injective (Finsupp.ext fun i ↦ ?_))
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact eq_zero_of_forall_padicInt_pow_dvd fun n ↦ (mem_pow_smul_top_iff n _).mp ((mem_ker_repModPow_iff ρ n g).mp (h n) j) i
end MatrixHelpers

/-- Chosen generator of tame `ℓ`-inertia via `inertiaPadicTameCharacter_surjective` and `nonempty_continuousAddEquiv`. -/
noncomputable def tameInertiaGen (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ_cop : ℓ.Coprime (ringChar 𝓀[K])) : TauCeti.inertiaSubgroup K :=
  haveI : ∀ n, HasEnoughRootsOfUnity (AlgebraicClosure K) (ℓ ^ n) := fun n ↦ TauCeti.hasEnoughRootsOfUnity_algebraicClosure_of_coprime_ringChar K (hℓ_cop.pow_left n)
  (TauCeti.inertiaPadicTameCharacter_surjective K hℓ_cop (Multiplicative.ofAdd ((PadicTateTwist.nonempty_continuousAddEquiv ℓ (AlgebraicClosure K)).some.symm 1))).choose

theorem topologicalClosure_zpowers_tameInertiaGen (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ_cop : ℓ.Coprime (ringChar 𝓀[K])) :
    (Subgroup.zpowers (TauCeti.inertiaPadicTameCharacter K hℓ_cop (tameInertiaGen K hℓ_cop))).topologicalClosure = ⊤ := by
  have : ∀ n, HasEnoughRootsOfUnity (AlgebraicClosure K) (ℓ ^ n) := fun n ↦ TauCeti.hasEnoughRootsOfUnity_algebraicClosure_of_coprime_ringChar K (hℓ_cop.pow_left n)
  let e := (PadicTateTwist.nonempty_continuousAddEquiv ℓ (AlgebraicClosure K)).some; let em := e.symm.toMultiplicative
  rw [show TauCeti.inertiaPadicTameCharacter K hℓ_cop (tameInertiaGen K hℓ_cop) = Multiplicative.ofAdd (e.symm 1) from
    (TauCeti.inertiaPadicTameCharacter_surjective K hℓ_cop (Multiplicative.ofAdd (e.symm 1))).choose_spec, Subgroup.zpowers_eq_closure]
  have hmap := congrArg (Subgroup.map em.toMulEquiv.toMonoidHom) (TauCeti.topologicallyGenerates_ofAdd_one_padicInt ℓ)
  rw [em.toMulEquiv.toMonoidHom.map_topologicalClosure em.continuous _ (Subgroup.isClosed_topologicalClosure _).isCompact,
    MonoidHom.map_closure, Set.image_singleton, Subgroup.map_top_of_surjective _ em.surjective] at hmap; simpa [em] using hmap

section Main
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {ℓ : ℕ} [hp : Fact ℓ.Prime] (hℓ_cop : ℓ.Coprime (ringChar 𝓀[K]))
  {T : Type*} [AddCommGroup T] [Module ℤ_[ℓ] T] [Module.Finite ℤ_[ℓ] T] [Module.Free ℤ_[ℓ] T]
  {ρ : Representation ℤ_[ℓ] (Field.absoluteGaloisGroup K) T}
  (hcont : ∀ (n : ℕ) (t : T), IsOpen {g : Field.absoluteGaloisGroup K | ρ g t - t ∈ ((ℓ : ℤ_[ℓ]) ^ n • (⊤ : Submodule ℤ_[ℓ] T))})
  (hcong : ∀ (g : Field.absoluteGaloisGroup K) (t : T), ρ g t - t ∈ ((ℓ : ℤ_[ℓ]) ^ 2 • (⊤ : Submodule ℤ_[ℓ] T)))
include hℓ_cop hcont hcong

/-- Wild inertia acts trivially. -/
theorem wildInertia_trivial : ∀ g ∈ TauCeti.wildInertiaSubgroup K, ρ g = 1 := fun g hg ↦
  eq_one_of_forall_repModPow_eq_one ρ fun n ↦ by
    let f := (repModPow ρ n).domRestrict (TauCeti.wildInertiaSubgroup K)
    have hp_grp : IsPGroup (ringChar 𝓀[K]) f.range :=
      (TauCeti.isProP_wildInertiaSubgroup K (ringChar 𝓀[K])).isPGroup_range f ((isOpen_ker_repModPow ρ hcont n).preimage continuous_subtypeVal)
    have hℓ_grp : IsPGroup ℓ f.range := fun ⟨_, ⟨x, _⟩, hx⟩ ↦ ⟨n, Subtype.ext (hx ▸ repModPow_pow_eq_one ρ hcong n x)⟩
    exact congrArg Subtype.val ((hℓ_grp.subsingleton_of_coprime hp_grp hℓ_cop).elim ⟨f ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩ 1)

/-- Tame inertia factors through the `ℓ`-adic tame character `t_ℓ`. -/
theorem eq_one_of_inertiaPadicTameCharacter_eq_one {g : Field.absoluteGaloisGroup K}
    (hg : g ∈ TauCeti.inertiaSubgroup K) (ht : TauCeti.inertiaPadicTameCharacter K hℓ_cop ⟨g, hg⟩ = 1) : ρ g = 1 :=
  eq_one_of_forall_repModPow_eq_one ρ fun n ↦ by
    let ψ := QuotientGroup.lift ((TauCeti.wildInertiaSubgroup K).subgroupOf (TauCeti.inertiaSubgroup K))
      ((repModPow ρ n).domRestrict (TauCeti.inertiaSubgroup K)) fun ⟨w, _⟩ hw ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.domRestrict_apply, ← MonoidHom.mem_ker, mem_ker_repModPow_iff]; intro j; simp [wildInertia_trivial hℓ_cop hcont hcong w hw]
    let e := (TauCeti.quotientWildInertiaSubgroupEquiv K).trans (TauCeti.PrimeToPTateModule.continuousMulEquivPiPadicTateTwist (ringChar 𝓀[K]) (AlgebraicClosure K))
    let φ := ψ.comp e.symm.toMulEquiv.toMonoidHom; set x := e (QuotientGroup.mk ⟨g, hg⟩)
    have hxℓ : x ⟨ℓ, hp.out, hℓ_cop⟩ = 1 := by simpa [x, e, TauCeti.inertiaPadicTameCharacter_apply] using ht
    have hdiv (r : {r : ℕ // r.Prime ∧ r.Coprime (ringChar 𝓀[K])}) : ∃ y : Multiplicative (PadicTateTwist r.1 (AlgebraicClosure K)), y ^ ℓ ^ n = x r := by
      by_cases hr : r.1 = ℓ
      · have : r = ⟨ℓ, hp.out, hℓ_cop⟩ := Subtype.ext hr; subst this; exact ⟨1, by simp [hxℓ]⟩
      · have : Fact r.1.Prime := ⟨r.2.1⟩
        have hu : IsUnit ((ℓ : ℤ_[r.1]) ^ n) := (PadicInt.isUnit_natCast_of_coprime ((Nat.coprime_primes r.2.1 hp.out).mpr hr)).pow n
        exact ⟨Multiplicative.ofAdd (hu.unit⁻¹.val • (x r).toAdd), by
          rw [← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[r.1], Nat.cast_pow, smul_smul, hu.mul_val_inv, one_smul, ofAdd_toAdd]⟩
    choose y hy using hdiv; rw [show repModPow ρ n g = φ x by simp [φ, x, ψ], show x = y ^ ℓ ^ n from (funext hy).symm, map_pow]
    obtain ⟨⟨h, _⟩, hmk⟩ := QuotientGroup.mk'_surjective _ (e.symm y)
    rw [show φ y = repModPow ρ n h by simpa [φ, ψ, QuotientGroup.mk'_apply] using congrArg ψ hmk.symm]; exact repModPow_pow_eq_one ρ hcong n h

/-- Frobenius conjugation on `T`: `ρ σ * ρ γ * ρ σ⁻¹ = (ρ γ) ^ q`. -/
theorem conj_eq_pow_of_isArithFrobeniusLift {σ γ : Field.absoluteGaloisGroup K}
    (hσ : TauCeti.IsArithFrobeniusLift K σ) (hγ : γ ∈ TauCeti.inertiaSubgroup K) : ρ σ * ρ γ * ρ σ⁻¹ = ρ γ ^ Nat.card 𝓀[K] := by
  have hconj := (TauCeti.inertiaSubgroup_normal K).conj_mem γ hγ σ
  have hmem : σ * γ * σ⁻¹ * (γ ^ Nat.card 𝓀[K])⁻¹ ∈ TauCeti.inertiaSubgroup K := mul_mem hconj (inv_mem (pow_mem hγ _))
  have h1 := eq_one_of_inertiaPadicTameCharacter_eq_one hℓ_cop hcont hcong hmem (by
    rw [show (⟨_, hmem⟩ : TauCeti.inertiaSubgroup K) = ⟨σ * γ * σ⁻¹, hconj⟩ * (⟨γ, hγ⟩ ^ Nat.card 𝓀[K])⁻¹ by ext; simp, map_mul, map_inv, map_pow]
    exact mul_inv_eq_one.mpr (hσ.inertiaPadicTameCharacter_conj (hℓ := hℓ_cop) hγ))
  rw [map_mul, map_mul, map_mul] at h1
  calc ρ σ * ρ γ * ρ σ⁻¹ = (ρ σ * ρ γ * ρ σ⁻¹ * ρ (γ ^ Nat.card 𝓀[K])⁻¹) * ρ (γ ^ Nat.card 𝓀[K]) := by simp only [mul_assoc, ← map_mul, inv_mul_cancel, mul_one]
    _ = ρ γ ^ Nat.card 𝓀[K] := by rw [h1, one_mul, map_pow]

/-- Frobenius conjugation on `V`: `ρV σ * ρV γ * ρV σ⁻¹ = (ρV γ) ^ q`. -/
theorem padicBaseChangeRep_conj_eq_pow {σ γ : Field.absoluteGaloisGroup K} (hσ : TauCeti.IsArithFrobeniusLift K σ) (hγ : γ ∈ TauCeti.inertiaSubgroup K) :
    padicBaseChangeRep ρ σ * padicBaseChangeRep ρ γ * padicBaseChangeRep ρ σ⁻¹ = padicBaseChangeRep ρ γ ^ Nat.card 𝓀[K] := by
  simpa [padicBaseChangeRep] using congrArg (Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] T) (conj_eq_pow_of_isArithFrobeniusLift hℓ_cop hcont hcong hσ hγ)

/-- Inertia invariants on `V` equal `ker (ρV γ - 1)`. -/
theorem fixedPoints_inertiaSubgroup_eq_ker_sub_one {γ : TauCeti.inertiaSubgroup K}
    (hγ : (Subgroup.zpowers (TauCeti.inertiaPadicTameCharacter K hℓ_cop γ)).topologicalClosure = ⊤) :
    {v : ℚ_[ℓ] ⊗[ℤ_[ℓ]] T | ∀ g ∈ TauCeti.inertiaSubgroup K, padicBaseChangeRep ρ g v = v} =
      (LinearMap.ker (padicBaseChangeRep ρ γ.1 - 1) : Set (ℚ_[ℓ] ⊗[ℤ_[ℓ]] T)) := by
  let I := Module.Free.ChooseBasisIndex ℤ_[ℓ] T; let b := Module.Free.chooseBasis ℤ_[ℓ] T; let bV := b.baseChange ℚ_[ℓ]; let _ := Fintype.ofFinite I
  have hpow_mod (n : ℕ) (g : TauCeti.inertiaSubgroup K) : ∃ k : ℤ, repModPow ρ n (γ.1 ^ k) = repModPow ρ n g.1 := by
    have : CompactSpace (TauCeti.inertiaSubgroup K) := isCompact_iff_compactSpace.1 (TauCeti.isClosed_inertiaSubgroup K).isCompact
    let _ : TopologicalSpace (GL I (ZMod (ℓ ^ n))) := ⊥; have : DiscreteTopology (GL I (ZMod (ℓ ^ n))) := ⟨rfl⟩
    let t := TauCeti.inertiaPadicTameCharacter K hℓ_cop; let f := (repModPow ρ n).domRestrict (TauCeti.inertiaSubgroup K)
    have hf_cont : Continuous f := continuous_def.mpr fun s _ ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦
      Filter.mem_of_superset (((isOpen_ker_repModPow ρ hcont n).preimage continuous_subtypeVal).preimage (continuous_const_mul x⁻¹) |>.mem_nhds (by simp))
        fun y hy ↦ by have hxy : f (x⁻¹ * y) = 1 := hy; rw [map_mul, map_inv, inv_mul_eq_one] at hxy; simpa [← hxy] using hx
    have hker : t.toMonoidHom.ker ≤ f.ker := fun x hx ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.domRestrict_apply, ← MonoidHom.mem_ker, mem_ker_repModPow_iff]; intro j; simp [eq_one_of_inertiaPadicTameCharacter_eq_one hℓ_cop hcont hcong x.2 hx]
    let ψ := t.toMonoidHom.liftOfSurjective (TauCeti.inertiaPadicTameCharacter_surjective K hℓ_cop) ⟨f, hker⟩
    have hψt (x) : ψ (t x) = f x := MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨f, hker⟩ x
    have hψ_cont : Continuous ψ := ((t.continuous.isClosedMap.isQuotientMap t.continuous
      (TauCeti.inertiaPadicTameCharacter_surjective K hℓ_cop)).continuous_iff).mpr (by simpa [Function.comp_def, hψt] using hf_cont)
    have hH : (Subgroup.zpowers (f γ)).comap ψ = ⊤ := eq_top_iff.mpr <| hγ ▸ Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.mpr (by rw [Subgroup.mem_comap, hψt]; exact Subgroup.mem_zpowers (f γ))) ((isClosed_discrete _).preimage hψ_cont)
    obtain ⟨k, hk⟩ : f g ∈ Subgroup.zpowers (f γ) := by have := hH.ge (Subgroup.mem_top (t g)); rwa [Subgroup.mem_comap, hψt] at this
    exact ⟨k, by simpa [f, map_zpow] using hk⟩
  have hT (t : T) (ht : ρ γ.1 t = t) (g : Field.absoluteGaloisGroup K) (hg : g ∈ TauCeti.inertiaSubgroup K) : ρ g t = t := by
    let stab : Subgroup (Field.absoluteGaloisGroup K) := ⟨⟨⟨{x | ρ x t = t}, fun ha hc ↦ by rw [Set.mem_ofPred_eq, map_mul, mul_apply_eq_comp, hc, ha]⟩, by simp⟩,
      fun {x} hx ↦ by have := congrArg (ρ x⁻¹) hx; rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at this; exact this.symm⟩
    refine sub_eq_zero.mp (b.repr.injective (Finsupp.ext fun i ↦ ?_)); rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    refine eq_zero_of_forall_padicInt_pow_dvd fun n ↦ ?_
    obtain ⟨k, hk⟩ := hpow_mod n ⟨g, hg⟩; have hγk : ρ (γ.1 ^ k) t = t := stab.zpow_mem ht k
    have hdiff : g * (γ.1 ^ k)⁻¹ ∈ (repModPow ρ n).ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hk, mul_inv_cancel]
    rw [show ρ g t = ρ (g * (γ.1 ^ k)⁻¹) t by (conv_lhs => rw [show g = g * (γ.1 ^ k)⁻¹ * γ.1 ^ k by simp]); rw [map_mul, mul_apply_eq_comp, hγk]]
    refine (mem_pow_smul_top_iff n _).mp ?_ i
    rw [show ρ (g * (γ.1 ^ k)⁻¹) t - t = ∑ j, (b.repr t) j • (ρ (g * (γ.1 ^ k)⁻¹) (b j) - b j) by
      (conv_lhs => rw [← b.sum_repr t]); rw [map_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_sub]]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ((mem_ker_repModPow_iff ρ n _).mp hdiff j)
  ext v; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
  refine ⟨fun h ↦ h γ.1 γ.2, fun h g hg ↦ ?_⟩
  obtain ⟨m, hm⟩ := Padic.exists_forall_norm_pow_mul_le_one (fun i ↦ bV.repr v i)
  let t : T := ∑ i, Padic.lift ((ℓ : ℚ_[ℓ]) ^ m * bV.repr v i) (hm i) • b i
  have hmt : (ℓ : ℚ_[ℓ]) ^ m • v = (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] t := by
    (conv_lhs => rw [← bV.sum_repr v]); rw [Finset.smul_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [b.baseChange_apply ℚ_[ℓ], smul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul (Padic.lift _ (hm i)) (1 : ℚ_[ℓ]) (b i)]
    congr 1; rw [Algebra.smul_def, mul_one]; rfl
  have ht : ρ γ.1 t = t := b.repr.injective <| Finsupp.ext fun i ↦ Subtype.val_injective <| by
    have := congrArg (fun w ↦ bV.repr (padicBaseChangeRep ρ γ.1 w) i) hmt
    rw [map_smul, h, hmt, padicBaseChangeRep_apply, LinearMap.baseChange_tmul] at this; simpa [bV, Algebra.smul_def, PadicInt.algebraMap_apply] using this.symm
  exact smul_right_injective _ (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero) : (ℓ : ℚ_[ℓ]) ^ m ≠ 0) <| by
    dsimp only; rw [← map_smul, hmt, padicBaseChangeRep_apply, LinearMap.baseChange_tmul, hT t ht g hg]

/-- Characteristic polynomial of inertia: `(ρV γ).charpoly = (X - 1) ^ dim V`. -/
theorem charpoly_padicBaseChangeRep_eq_X_sub_one_pow {γ : Field.absoluteGaloisGroup K} (hγ : γ ∈ TauCeti.inertiaSubgroup K) :
    (padicBaseChangeRep ρ γ).charpoly = (X - 1) ^ Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] T) := by
  classical let I := Module.Free.ChooseBasisIndex ℤ_[ℓ] T; let _ := Fintype.ofFinite I
  let b := Module.Free.chooseBasis ℤ_[ℓ] T; let bV := b.baseChange ℚ_[ℓ]; let Ω := AlgebraicClosure ℚ_[ℓ]
  let gToΩ := (GeneralLinearGroup.map (algebraMap ℤ_[ℓ] Ω)).comp (repToGL ρ); let AΩ : Matrix I I Ω := (gToΩ γ).val
  rw [← LinearMap.charpoly_toMatrix _ bV, show LinearMap.toMatrix bV bV (padicBaseChangeRep ρ γ) = (repToGL ρ γ).val.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) by
    ext i j; simp [bV, b, repToGL_entry, LinearMap.toMatrix_apply, padicBaseChangeRep_apply, Algebra.smul_def], Module.finrank_eq_card_basis bV]
  refine Polynomial.map_injective (algebraMap ℚ_[ℓ] Ω) (algebraMap ℚ_[ℓ] Ω).injective ?_
  rw [← Matrix.charpoly_map _ (algebraMap ℚ_[ℓ] Ω), show ((repToGL ρ γ).val.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map (algebraMap ℚ_[ℓ] Ω) = AΩ by
    ext i j; simp [AΩ, gToΩ, IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] Ω]]
  have hsplit := IsAlgClosed.splits AΩ.charpoly; have hmonic := AΩ.charpoly_monic
  have hasEig (M : Matrix I I Ω) (x : Ω) : M.charpoly.eval x = 0 ↔ ∃ v ≠ 0, M *ᵥ v = x • v := by
    rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]; refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    rw [sub_mulVec, show Matrix.scalar I x *ᵥ v = x • v by ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal], sub_eq_zero, eq_comm]
  have hgl_inj (u : GL I Ω) {v} (hv : u.val *ᵥ v = 0) : v = 0 := by
    have := congrArg (u⁻¹.val *ᵥ ·) hv; rwa [Matrix.mulVec_mulVec, u.inv_mul, one_mulVec, mulVec_zero] at this
  have hroots_one : ∀ lam ∈ AΩ.charpoly.roots, lam = 1 := fun lam hlam ↦ by
    let _ := Classical.decEq Ω; let σ := TauCeti.arithFrobLift K; let q := Nat.card 𝓀[K]
    have hconjΩ : gToΩ σ * gToΩ γ * (gToΩ σ)⁻¹ = gToΩ γ ^ q := by
      simpa [gToΩ] using congrArg (GeneralLinearGroup.map (algebraMap ℤ_[ℓ] Ω)) (Units.ext <| by
        have hρ := congrArg (LinearMap.toMatrixAlgEquiv b)
          (conj_eq_pow_of_isArithFrobeniusLift hℓ_cop hcont hcong (TauCeti.isArithFrobeniusLift_arithFrobLift K) hγ)
        rw [map_mul, map_mul, map_pow] at hρ; exact hρ : repToGL ρ σ * repToGL ρ γ * (repToGL ρ σ)⁻¹ = repToGL ρ γ ^ q)
    have hstep : ∀ x ∈ AΩ.charpoly.roots, x ≠ 0 ∧ x ^ q ∈ AΩ.charpoly.roots := fun x hx ↦ by
      obtain ⟨v, hv0, hv⟩ := (hasEig AΩ x).mp ((mem_roots hmonic.ne_zero).mp hx)
      have hpow (k : ℕ) : AΩ ^ k *ᵥ v = x ^ k • v := Nat.rec (by simp) (fun k ih ↦ by rw [pow_succ', ← Matrix.mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, pow_succ]) k
      have hcomm : AΩ * (gToΩ σ)⁻¹.val = (gToΩ σ)⁻¹.val * AΩ ^ q := by
        simpa [AΩ, Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val
          (show gToΩ γ * (gToΩ σ)⁻¹ = (gToΩ σ)⁻¹ * gToΩ γ ^ q by rw [← hconjΩ, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul])
      exact ⟨fun h0 ↦ hv0 (hgl_inj (gToΩ γ) (by simpa [AΩ, h0] using hv)),
        (mem_roots hmonic.ne_zero).mpr ((hasEig AΩ _).mpr ⟨_, fun hw ↦ hv0 (hgl_inj (gToΩ σ)⁻¹ hw),
          by rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hpow q, mulVec_smul]⟩)⟩
    have hpow_mem (n : ℕ) : lam ^ q ^ n ∈ AΩ.charpoly.roots.toFinset :=
      Nat.rec (by simpa using hlam) (fun n ih ↦ by rw [pow_succ, pow_mul]; exact Multiset.mem_toFinset.mpr (hstep _ (Multiset.mem_toFinset.mp ih)).2) n
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (⟨lam ^ q ^ n, hpow_mem n⟩ : AΩ.charpoly.roots.toFinset))
    have hpeq : lam ^ q ^ i = lam ^ q ^ j := congrArg Subtype.val heq; clear heq
    wlog hlt : i < j generalizing i j; · exact this j i hij.symm hpeq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hq_lt : q ^ i < q ^ j := Nat.pow_lt_pow_right Finite.one_lt_card hlt
    have hlam_pow : lam ^ (q ^ j - q ^ i) = 1 :=
      mul_left_cancel₀ (pow_ne_zero _ (hstep lam hlam).1) (by rw [← pow_add, Nat.add_sub_of_le hq_lt.le, mul_one, hpeq])
    obtain ⟨C, hC⟩ := PadicInt.exists_eq_one_add_pow_smul_of_mem_ker (m := 2) ((mem_ker_repModPow_iff ρ 2 γ).mpr fun j ↦ hcong γ _)
    obtain ⟨v, hv0, hv⟩ := (hasEig AΩ lam).mp ((mem_roots hmonic.ne_zero).mp hlam); let CΩ : Matrix I I Ω := C.map (algebraMap ℤ_[ℓ] Ω)
    have hAΩ_C : AΩ = 1 + (ℓ : Ω) ^ 2 • CΩ := by ext i j; by_cases h : i = j <;> simp [AΩ, gToΩ, CΩ, hC, smul_eq_mul, h]
    have hCv : CΩ *ᵥ v = ((lam - 1) / (ℓ : Ω) ^ 2) • v := by
      have hℓ0 : (ℓ : Ω) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      exact smul_right_injective _ hℓ0 (by dsimp only; rw [smul_smul, mul_div_cancel₀ _ hℓ0, sub_smul, one_smul]; exact eq_sub_of_add_eq' (by simpa [hAΩ_C, add_mulVec, smul_mulVec] using hv))
    refine eq_one_of_pow_eq_one_of_sub_one_dvd_sq (Nat.sub_ne_zero_of_lt hq_lt) hlam_pow ⟨C.charpoly, C.charpoly_monic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map C (algebraMap ℤ_[ℓ] Ω)]; exact (hasEig CΩ _).mpr ⟨v, hv0, hCv⟩
  rw [hsplit.eq_prod_roots_of_monic hmonic, Multiset.eq_replicate_of_mem hroots_one,
    Multiset.map_replicate, Multiset.prod_replicate, ← hsplit.natDegree_eq_card_roots, AΩ.charpoly_natDegree_eq_dim]; simp [I]

/-- Unipotence of inertia: `ρV γ - 1` is nilpotent for every `γ ∈ I_K`. -/
theorem isNilpotent_padicBaseChangeRep_sub_one {γ : Field.absoluteGaloisGroup K} (hγ : γ ∈ TauCeti.inertiaSubgroup K) :
    IsNilpotent ((padicBaseChangeRep ρ γ : Module.End ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] T)) - 1) := by
  have h := LinearMap.aeval_self_charpoly (padicBaseChangeRep ρ γ)
  rw [charpoly_padicBaseChangeRep_eq_X_sub_one_pow hℓ_cop hcont hcong hγ, map_pow, map_sub, aeval_X, map_one] at h; exact ⟨_, h⟩
theorem isNilpotent_monodromyOp {γ : Field.absoluteGaloisGroup K} (hγ : γ ∈ TauCeti.inertiaSubgroup K) :
    IsNilpotent (monodromyOp ρ γ) := IsNilpotent.isNilpotent_log (isNilpotent_padicBaseChangeRep_sub_one hℓ_cop hcont hcong hγ)
theorem exp_monodromyOp {γ : Field.absoluteGaloisGroup K} (hγ : γ ∈ TauCeti.inertiaSubgroup K) :
    IsNilpotent.exp (monodromyOp ρ γ) = padicBaseChangeRep ρ γ := IsNilpotent.exp_log (isNilpotent_padicBaseChangeRep_sub_one hℓ_cop hcont hcong hγ)
theorem ker_monodromyOp_eq_fixedPoints {γ : TauCeti.inertiaSubgroup K}
    (hγ : (Subgroup.zpowers (TauCeti.inertiaPadicTameCharacter K hℓ_cop γ)).topologicalClosure = ⊤) :
    (LinearMap.ker (monodromyOp ρ γ.1) : Set (ℚ_[ℓ] ⊗[ℤ_[ℓ]] T)) = {v | ∀ g ∈ TauCeti.inertiaSubgroup K, padicBaseChangeRep ρ g v = v} := by
  rw [fixedPoints_inertiaSubgroup_eq_ker_sub_one hℓ_cop hcont hcong hγ]
  obtain ⟨u, hcomm, hu⟩ := IsNilpotent.exists_commute_mul_eq_exp_sub_one (isNilpotent_monodromyOp hℓ_cop hcont hcong γ.2)
  rw [exp_monodromyOp hℓ_cop hcont hcong γ.2] at hu; ext v; simp only [SetLike.mem_coe, LinearMap.mem_ker]; rw [← hu, hcomm.eq, mul_apply_eq_comp]
  exact ⟨fun hv ↦ by rw [hv, map_zero], fun hv ↦ by have := congrArg u⁻¹.val hv; rwa [← mul_apply_eq_comp, u.inv_mul, one_apply_eq_self, map_zero] at this⟩
theorem monodromyOp_eq_zero_iff {γ : TauCeti.inertiaSubgroup K}
    (hγ : (Subgroup.zpowers (TauCeti.inertiaPadicTameCharacter K hℓ_cop γ)).topologicalClosure = ⊤) :
    monodromyOp ρ γ.1 = 0 ↔ ∀ g ∈ TauCeti.inertiaSubgroup K, padicBaseChangeRep ρ g = 1 :=
  ⟨fun h0 g hg ↦ LinearMap.ext fun v ↦ by
    have hv : v ∈ (LinearMap.ker (monodromyOp ρ γ.1) : Set (ℚ_[ℓ] ⊗[ℤ_[ℓ]] T)) := by simp [h0]
    rw [ker_monodromyOp_eq_fixedPoints hℓ_cop hcont hcong hγ] at hv; exact hv g hg,
   fun h ↦ by rw [monodromyOp, h γ.1 γ.2, IsNilpotent.log_one]⟩
/-- Frobenius-monodromy relation: `(ρV σ) ∘ₗ N = q • (N ∘ₗ ρV σ)`. -/
theorem frobenius_comp_monodromyOp {σ γ : Field.absoluteGaloisGroup K} (hσ : TauCeti.IsArithFrobeniusLift K σ) (hγ : γ ∈ TauCeti.inertiaSubgroup K) :
    padicBaseChangeRep ρ σ ∘ₗ monodromyOp ρ γ = (Nat.card 𝓀[K] : ℚ_[ℓ]) • (monodromyOp ρ γ ∘ₗ padicBaseChangeRep ρ σ) := by
  let u := (padicBaseChangeRep ρ).asGroupHom γ; let v := (padicBaseChangeRep ρ).asGroupHom σ
  have hlog := congrArg IsNilpotent.log (show (v : Module.End ℚ_[ℓ] _) * (u : Module.End ℚ_[ℓ] _) * v⁻¹.val = (u ^ (Nat.card 𝓀[K] : ℤ)).val by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]; exact padicBaseChangeRep_conj_eq_pow hℓ_cop hcont hcong hσ hγ)
  rw [Units.log_conj v u, Units.log_zpow u (isNilpotent_padicBaseChangeRep_sub_one hℓ_cop hcont hcong hγ)] at hlog
  have hmul := congrArg (· * v.val) hlog; simp only [mul_assoc, Units.inv_mul, mul_one, zsmul_eq_mul, Int.cast_natCast] at hmul
  change v.val * IsNilpotent.log u.val = (Nat.card 𝓀[K] : ℚ_[ℓ]) • (IsNilpotent.log u.val * v.val); simpa [Nat.cast_smul_eq_nsmul, smul_mul_assoc] using hmul
end Main

/-- H19 Tate-curve sanity check for `localCyclotomicCharacter`, `inertiaPadicTameCharacter`, and 2×2 matrices `G, F, N`. -/
theorem tateCurve_monodromy_sanity (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ_cop : ℓ.Coprime (ringChar 𝓀[K])) (γ : TauCeti.inertiaSubgroup K) :
    let q := Nat.card 𝓀[K]; let σ := TauCeti.arithFrobLift K
    let G : Matrix (Fin 2) (Fin 2) ℚ_[ℓ] := !![1, 1; 0, 1]; let F : Matrix (Fin 2) (Fin 2) ℚ_[ℓ] := !![(q : ℚ_[ℓ]), 0; 0, 1]
    let N := IsNilpotent.log G
    (TauCeti.localCyclotomicCharacter ℓ K σ : ℤ_[ℓ]) = q ∧
    TauCeti.inertiaPadicTameCharacter K hℓ_cop ⟨σ * γ.1 * σ⁻¹, (TauCeti.inertiaSubgroup_normal K).conj_mem γ.1 γ.2 σ⟩ =
      TauCeti.inertiaPadicTameCharacter K hℓ_cop γ ^ q ∧
    F * G * F⁻¹ = G ^ q ∧ N = !![0, 1; 0, 0] ∧ F * N = (q : ℚ_[ℓ]) • (N * F) ∧
    (∀ v : Fin 2 → ℚ_[ℓ], N *ᵥ v = 0 → F *ᵥ v = (q : ℚ_[ℓ]) • v) := by
  intro q σ G F N; have hσ := TauCeti.isArithFrobeniusLift_arithFrobLift K; have hq0 : (q : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hGpow (n : ℕ) : G ^ n = !![(1 : ℚ_[ℓ]), (n : ℚ_[ℓ]); 0, 1] := Nat.rec (by ext i j; fin_cases i <;> fin_cases j <;> simp [G])
    (fun n ih ↦ by rw [pow_succ, ih]; ext i j; fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_two, add_comm]) n
  have hFinv : F⁻¹ = !![(q : ℚ_[ℓ])⁻¹, 0; 0, 1] := Matrix.inv_eq_right_inv <| by ext i j; fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply, Fin.sum_univ_two, hq0]
  have hN : N = !![(0 : ℚ_[ℓ]), 1; 0, 0] := by
    have hsq : (G - 1) ^ 2 = 0 := by rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show N = IsNilpotent.log G from rfl, IsNilpotent.log_eq_sum hsq, Finset.sum_range_succ, Finset.sum_range_one]; ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  refine ⟨hσ.coe_localCyclotomicCharacter ℓ hℓ_cop, hσ.inertiaPadicTameCharacter_conj γ.2,
    by rw [hFinv, hGpow q]; ext i j; fin_cases i <;> fin_cases j <;> simp [F, G, Matrix.mul_apply, Fin.sum_univ_two, hq0],
    hN, by rw [hN]; ext i j; fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply, Fin.sum_univ_two], fun v hv ↦ by
      have hv1 : v 1 = 0 := by simpa [hN, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
      ext i; fin_cases i <;> simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]⟩

end Lib.NumberTheory.SemistableReduction
