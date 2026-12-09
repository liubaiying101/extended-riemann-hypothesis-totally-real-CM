module

public import Lib.BrumerStark.Statement.OddTarget
import Lib.BrumerStark.ClassNumber.ChiComponent
import Mathlib.Tactic.TypeStar

/-!
# Decomposition of the Minus Part into Odd Character Components

For a finite abelian group `G` with `#G` prime to `ℓ`, an involution `c ≠ 1`, and a finite
`ℤ[G]`-module `M`, the minus group ring `O[G]⁻ = O[G] / (1 + c)` is the product of the odd
character components `O_α = O[G]_α` (`G' = ⊤`), so
`∏_{α odd} #(O[G]_α ⊗_{ℤ[G]} M) = #(O[G]⁻ ⊗_{ℤ[G]} M)` (Dasgupta–Kakde (2023), Lemma 5.3,
eq. (64)).
-/

@[expose] public section

noncomputable section

open scoped MonoidAlgebra AlgebraMonoidAlgebra TensorProduct

namespace Lib.BrumerStark.ClassNumber

/-- If `n` is coprime to `ℓ`, then `(n : O)` is a unit in any `ℤ_[ℓ]`-algebra `O`. -/
private theorem isUnit_natCast_of_coprime {ℓ : ℕ} [Fact ℓ.Prime] {O : Type}
    [CommRing O] [Algebra ℤ_[ℓ] O] {n : ℕ} (hcop : Nat.Coprime n ℓ) : IsUnit (n : O) := by
  have hu : IsUnit (n : ℤ_[ℓ]) := by
    by_contra hnu
    obtain ⟨a, ha⟩ := (PadicInt.norm_lt_one_iff_dvd (n : ℤ_[ℓ])).mp
      (PadicInt.not_isUnit_iff.mp hnu)
    have hval := congrArg PadicInt.toZMod ha
    rw [map_natCast, map_mul,
      show (PadicInt.toZMod (ℓ : ℤ_[ℓ]) : ZMod ℓ) = 0 from by rw [map_natCast, ZMod.natCast_self],
      zero_mul] at hval
    exact (Fact.out : ℓ.Prime).not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff n ℓ).mp hval) dvd_rfl)
  simpa only [map_natCast] using hu.map (algebraMap ℤ_[ℓ] O)

/-- Tensor product over `A` distributes over a finite product on the left. -/
private def piTensorLeftEquiv {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    (R : ι → Type*) [∀ i, AddCommGroup (R i)] [∀ i, Module A (R i)]
    (M : Type*) [AddCommGroup M] [Module A M] :
    ((∀ i, R i) ⊗[A] M) ≃ₗ[A] (∀ i, R i ⊗[A] M) := by
  classical
  let fwd : ((∀ i, R i) ⊗[A] M) →ₗ[A] (∀ i, R i ⊗[A] M) :=
    LinearMap.pi fun i ↦ (LinearMap.proj i).rTensor M
  let bwd : (∀ i, R i ⊗[A] M) →ₗ[A] ((∀ i, R i) ⊗[A] M) :=
    ∑ i : ι, ((LinearMap.single A R i).rTensor M).comp (LinearMap.proj i)
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext
    intro y
    ext j
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, LinearMap.pi_apply,
      LinearMap.sum_apply, LinearMap.proj_apply, map_sum]
    have hcomp : ∀ i : ι,
        ((LinearMap.proj (R := A) (φ := R) j).rTensor M)
          (((LinearMap.single A R i).rTensor M) (y i)) =
        if i = j then y j else 0 := by
      intro i
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
      split_ifs with h
      · subst h
        have h1 : (LinearMap.proj (R := A) (φ := R) i).comp (LinearMap.single A R i) =
            LinearMap.id := by
          ext r; simp
        rw [h1, LinearMap.rTensor_id, LinearMap.id_apply]
      · have h0 : (LinearMap.proj (R := A) (φ := R) j).comp (LinearMap.single A R i) = 0 := by
          ext r; simp [Pi.single_eq_of_ne (Ne.symm h)]
        rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply]
    simp [hcomp]
  · apply TensorProduct.ext'
    intro r m
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, LinearMap.sum_apply,
      LinearMap.proj_apply, LinearMap.pi_apply, LinearMap.rTensor_tmul,
      LinearMap.single_apply, ← TensorProduct.sum_tmul, Finset.univ_sum_single]

/-- **Odd-character decomposition of `O[G]⁻ ⊗ M`.**

Proof sketch: `minusGroupRingEquivMinusCharGroupRing` identifies `O[G]⁻` with
`minusCharGroupRing O G c ⊆ (oddCharacters O G c → O)`, which is all of `∏_{α odd} O` because `#G`
is a unit in `O` (character idempotents `e_α = #G⁻¹ ∑ α(g⁻¹) g`). Hence
`O[G]⁻ ⊗_{ℤ[G]} M ≃ ∏_{α odd} (O[G]⁻ e_α ⊗ M)` and `O[G]⁻ e_α ≃ O[G]_α = chiComponent O G ⊤ α|_⊤`
(`chiComponentEquivCharGroupRing` with one character). Conclude with `Nat.card_pi`. -/
theorem prod_card_chiComponent_top_odd_eq_card_minus
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    {O G : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [CommGroup G] [Finite G]
    [HasEnoughRootsOfUnity O (Monoid.exponent G)] (hcop : Nat.Coprime (Nat.card G) ℓ)
    {c : G} (hc : c * c = 1) (hc_ne : c ≠ 1)
    [Fintype (oddCharacters O G c)]
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] [Finite M] :
    ∏ α : oddCharacters O G c,
        Nat.card (chiComponent O G ⊤ (α.1.comp (⊤ : Subgroup G).subtype) ⊗[MonoidAlgebra ℤ G] M) =
      Nat.card (minusGroupRing O G c ⊗[MonoidAlgebra ℤ G] M) := by
  classical
  have h2 : IsUnit (2 : O) := by
    simpa using isUnit_natCast_of_coprime (O := O) ((Nat.coprime_primes Nat.prime_two Fact.out).mpr hℓ.symm)
  have htop_cop : Nat.Coprime (Nat.card (⊤ : Subgroup G)) ℓ := by
    simpa [Nat.card_congr Subgroup.topEquiv.toEquiv] using hcop
  have htop : IsUnit (Nat.card (⊤ : Subgroup G) : O) :=
    isUnit_natCast_of_coprime htop_cop
  let e := minusGroupRingEquivPiChi hc hc_ne h2 (Subgroup.mem_top c) htop
  let eLin : minusGroupRing O G c ≃ₗ[MonoidAlgebra ℤ G]
      (∀ χ : oddSubgroupChars O G ⊤ c, chiComponent O G ⊤ χ.1) :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun z r ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1 }
  let eChar : oddCharacters O G c ≃ oddSubgroupChars O G ⊤ c :=
    { toFun := fun α ↦ ⟨α.1.comp (⊤ : Subgroup G).subtype, fun g hg ↦ by
        have hgc : (g : G) = c := hg
        change α.1 (g : G) = -1
        rw [hgc]
        exact α.2⟩
      invFun := fun χ ↦ ⟨χ.1.comp Subgroup.topEquiv.symm.toMonoidHom, by
        change χ.1 (Subgroup.topEquiv.symm c) = -1
        exact χ.2 _ rfl⟩
      left_inv := fun α ↦ Subtype.ext (MonoidHom.ext fun g ↦ by simp)
      right_inv := fun χ ↦ Subtype.ext (MonoidHom.ext fun g ↦ rfl) }
  let _ : Fintype (oddSubgroupChars O G ⊤ c) := Fintype.ofEquiv _ eChar
  let eTens : (minusGroupRing O G c ⊗[MonoidAlgebra ℤ G] M) ≃
      (∀ α : oddCharacters O G c,
        chiComponent O G ⊤ (α.1.comp (⊤ : Subgroup G).subtype) ⊗[MonoidAlgebra ℤ G] M) :=
    (eLin.rTensor M).toEquiv.trans
      ((piTensorLeftEquiv (fun χ : oddSubgroupChars O G ⊤ c ↦ chiComponent O G ⊤ χ.1) M).toEquiv.trans
        (Equiv.piCongrLeft' (fun χ : oddSubgroupChars O G ⊤ c ↦
          chiComponent O G ⊤ χ.1 ⊗[MonoidAlgebra ℤ G] M) eChar.symm))
  rw [Nat.card_congr eTens, Nat.card_pi]

end Lib.BrumerStark.ClassNumber
