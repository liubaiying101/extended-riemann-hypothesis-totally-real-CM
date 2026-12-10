module

public import Lib.BrumerStark.Selmer.DepletionShiftMap
public import Lib.BrumerStark.Selmer.SmoothingMap
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Module.CharacterModule

/-!
# Quadratic Presentation of `residueUnitsDualModule F H v` at an Unramified Prime

Proves that for any finite prime `v` of `F` unramified in `H / F`, there is a `ℤ[Gal(H/F)]`-linear
isomorphism
`(MonoidAlgebra ℤ (H ≃ₐ[F] H) ⧸ Ideal.span {smoothEulerFactor F H v}) ≃ₗ[ℤ[G]] residueUnitsDualModule F H v`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative Classical Pointwise

namespace Lib.BrumerStark

section SmoothingFactor

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  [IsAbelianGalois F H]

omit [NumberField F] [NumberField H] [IsAbelianGalois F H] in
private lemma ringOfIntegers_mapRingEquiv_eq_smul (σ : H ≃ₐ[F] H) (x : 𝓞 H) :
    RingOfIntegers.mapRingEquiv σ.toRingEquiv x = σ • x :=
  RingOfIntegers.ext (algebraMap_smul_eq_apply σ x).symm

omit [IsAbelianGalois F H] in
private lemma rayIdeal_eq_iInf_primesOver (v : HeightOneSpectrum (𝓞 F))
    (hunram : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    rayIdeal F H v = ⨅ Q : (v.asIdeal.primesOver (𝓞 H)).toFinset, Q.1 := by
  have heq : rayIdeal F H v = ⨅ Q ∈ (v.asIdeal.primesOver (𝓞 H)).toFinset, Q := by
    calc rayIdeal F H v
        = ∏ Q ∈ v.asIdeal.primesOver (𝓞 H), Q ^ Q.ramificationIdx (𝓞 F) :=
          Ideal.map_algebraMap_eq_finsetProd_pow v.ne_bot
      _ = ∏ Q ∈ (v.asIdeal.primesOver (𝓞 H)).toFinset, Q := by
          refine Finset.prod_congr rfl fun Q hQ ↦ ?_
          obtain ⟨hQp, hQo⟩ := Set.mem_toFinset.mp hQ
          have : Q.IsPrime := hQp
          rw [hunram.ramificationIdx_eq_one hQo, pow_one]
      _ = ⨅ Q ∈ (v.asIdeal.primesOver (𝓞 H)).toFinset, Q := by
          refine Ideal.prod_eq_iInf_of_pairwise_isCoprime fun Q hQ Q' hQ' hne ↦ ?_
          have := (Set.mem_toFinset.mp hQ).1
          have := (Set.mem_toFinset.mp hQ).2
          have := (Set.mem_toFinset.mp hQ').1
          have := (Set.mem_toFinset.mp hQ').2
          have := Ideal.IsMaximal.of_liesOver_isMaximal Q v.asIdeal
          have := Ideal.IsMaximal.of_liesOver_isMaximal Q' v.asIdeal
          exact Ideal.isCoprime_of_isMaximal hne
  rw [heq, iInf_subtype']

private lemma quotient_smoothEulerFactor_card_le (v : HeightOneSpectrum (𝓞 F))
    (hunram : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    let G := H ≃ₐ[F] H
    let σ_v := ideleClassArtinMap F H (primeIdeleClass F v)
    let D := Subgroup.zpowers σ_v
    let N := (Ideal.absNorm v.asIdeal) ^ (orderOf σ_v) - 1
    Finite (MonoidAlgebra ℤ G ⧸ Ideal.span {smoothEulerFactor F H v}) ∧
      Nat.card (MonoidAlgebra ℤ G ⧸ Ideal.span {smoothEulerFactor F H v}) ≤
        N ^ Nat.card (G ⧸ D) := by
  let _ := hunram
  dsimp only
  let G := H ≃ₐ[F] H
  let σ_v := ideleClassArtinMap F H (primeIdeleClass F v)
  let D := Subgroup.zpowers σ_v
  let q := Ideal.absNorm v.asIdeal
  let d := orderOf σ_v
  let N := q ^ d - 1
  let I : Ideal (MonoidAlgebra ℤ G) := Ideal.span {smoothEulerFactor F H v}
  let Qring := MonoidAlgebra ℤ G ⧸ I
  have hq_gt : 1 < q := by
    dsimp only [q]
    rw [Ideal.absNorm_eq_natCard]
    let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    exact Finite.one_lt_card
  have hd_pos : 0 < d := orderOf_pos σ_v
  have hqd_gt : 1 < q ^ d := one_lt_pow₀ hq_gt hd_pos.ne'
  have hN_pos : 0 < N := Nat.sub_pos_of_lt hqd_gt
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hmk_inv : Ideal.Quotient.mk I (MonoidAlgebra.single σ_v⁻¹ (1 : ℤ)) =
      (q : ℤ) • (1 : Qring) := by
    rw [← sub_eq_zero]
    have hmul : MonoidAlgebra.single σ_v⁻¹ (1 : ℤ) - (q : ℤ) • (1 : MonoidAlgebra ℤ G) =
        MonoidAlgebra.single σ_v⁻¹ (1 : ℤ) * smoothEulerFactor F H v := by
      rw [smoothEulerFactor, mul_sub, mul_one, MonoidAlgebra.single_mul_single, inv_mul_cancel,
        one_mul, MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    change Ideal.Quotient.mk I (MonoidAlgebra.single σ_v⁻¹ (1 : ℤ)) -
      (q : ℤ) • Ideal.Quotient.mk I (1 : MonoidAlgebra ℤ G) = 0
    rw [← map_zsmul, ← map_sub, hmul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left I _ (Ideal.subset_span (Set.mem_singleton _)))
  have hmk_pow : ∀ k : ℕ, Ideal.Quotient.mk I (MonoidAlgebra.single (σ_v⁻¹ ^ k) (1 : ℤ)) =
      (q ^ k : ℕ) • (1 : Qring) := fun k ↦ by
    induction k with
    | zero => simp; rfl
    | succ k ih =>
      rw [pow_succ, show MonoidAlgebra.single (σ_v⁻¹ ^ k * σ_v⁻¹) (1 : ℤ) =
        MonoidAlgebra.single (σ_v⁻¹ ^ k) 1 * MonoidAlgebra.single σ_v⁻¹ 1 by
          rw [MonoidAlgebra.single_mul_single, mul_one], map_mul, ih, hmk_inv,
        nsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one, pow_succ, nsmul_eq_mul, mul_one]
      push_cast; ring
  have hN_kill : ∀ x : Qring, N • x = 0 := fun x ↦ by
    have h1 : (q ^ d : ℕ) • (1 : Qring) = 1 := by
      rw [← hmk_pow d, inv_pow, pow_orderOf_eq_one, inv_one]; rfl
    have hN1 : N • (1 : Qring) = 0 := by
      have hadd : N + 1 = q ^ d := Nat.sub_add_cancel hqd_gt.le
      have h2 : N • (1 : Qring) + (1 : Qring) = (1 : Qring) := by
        rw [← succ_nsmul, hadd, h1]
      exact add_right_cancel (h2.trans (zero_add _).symm)
    rw [nsmul_eq_mul, ← mul_one x, ← mul_assoc, mul_comm (N : Qring) x, mul_assoc,
      ← nsmul_eq_mul, hN1, mul_zero]
  let _ : Fintype (G ⧸ D) := Fintype.ofFinite _
  let surjMap : (G ⧸ D → ZMod N) → Qring := fun f ↦
    ∑ c : G ⧸ D, (f c).val • Ideal.Quotient.mk I (MonoidAlgebra.single (Quotient.out c) (1 : ℤ))
  have hsurj : Function.Surjective surjMap := by
    have hspan_z : ∀ x : Qring, ∃ a : G ⧸ D → ℤ,
        x = ∑ c : G ⧸ D, a c • Ideal.Quotient.mk I (MonoidAlgebra.single (Quotient.out c) (1 : ℤ)) := by
      intro x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      induction r using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add r₁ r₂ h₁ h₂ =>
        obtain ⟨a₁, ha₁⟩ := h₁; obtain ⟨a₂, ha₂⟩ := h₂
        refine ⟨a₁ + a₂, ?_⟩
        rw [map_add, ha₁, ha₂, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [Pi.add_apply, add_zsmul]
      | single g n =>
        let c₀ : G ⧸ D := QuotientGroup.mk g
        have hmem : (Quotient.out c₀)⁻¹ * g ∈ D := by
          have hq : QuotientGroup.mk (Quotient.out c₀) = c₀ := Quotient.out_eq c₀
          exact (QuotientGroup.eq).mp hq
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
        have hg_eq : g = Quotient.out c₀ * (σ_v⁻¹ ^ ((-k) % (d : ℤ)).toNat) := by
          have h1 : (σ_v⁻¹) ^ (-k) = σ_v ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
          have h2 : (σ_v⁻¹) ^ (((-k) % (d : ℤ)).toNat) = (σ_v⁻¹) ^ (-k) := by
            have hmod : (((-k) % (d : ℤ)).toNat : ℤ) = (-k) % (d : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hd_pos.ne'))
            have heq_mod : (-k) % (d : ℤ) = -k + (d : ℤ) * (-((-k) / (d : ℤ))) := by
              have hdiv := Int.emod_add_mul_ediv (-k) (d : ℤ)
              linarith
            rw [← zpow_natCast, hmod, heq_mod, zpow_add, zpow_mul, zpow_natCast, inv_pow,
              pow_orderOf_eq_one, inv_one, one_zpow, mul_one]
          rw [h2, h1, hk, mul_inv_cancel_left]
        set m := ((-k) % (d : ℤ)).toNat
        refine ⟨Pi.single c₀ (n * (q ^ m : ℕ)), ?_⟩
        rw [Finset.sum_eq_single c₀ (fun c _ hc ↦ by simp [Pi.single_eq_of_ne hc])
          (fun h ↦ absurd (Finset.mem_univ c₀) h), Pi.single_eq_same]
        rw [show MonoidAlgebra.single g n = n • (MonoidAlgebra.single (Quotient.out c₀) (1 : ℤ) *
            MonoidAlgebra.single (σ_v⁻¹ ^ m) (1 : ℤ)) by
              rw [MonoidAlgebra.single_mul_single, one_mul, ← hg_eq, MonoidAlgebra.smul_single,
                smul_eq_mul, mul_one],
          map_zsmul, map_mul, hmk_pow m, nsmul_eq_mul, mul_one, mul_comm, ← nsmul_eq_mul,
          ← natCast_zsmul, ← mul_zsmul]
    intro x
    obtain ⟨a, rfl⟩ := hspan_z x
    refine ⟨fun c ↦ (a c : ZMod N), Finset.sum_congr rfl fun c _ ↦ ?_⟩
    have hmod : ((a c : ZMod N).val : ℤ) ≡ a c [ZMOD (N : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have heq : ((a c : ZMod N).val : ℤ) = a c + (N : ℤ) * t := by linarith
    rw [← natCast_zsmul, heq, add_zsmul, mul_comm (N : ℤ) t, mul_zsmul, natCast_zsmul, hN_kill,
      zsmul_zero, add_zero]
  have hfin : Finite Qring := Finite.of_surjective surjMap hsurj
  refine ⟨hfin, ?_⟩
  calc Nat.card Qring
      ≤ Nat.card (G ⧸ D → ZMod N) := Nat.card_le_card_of_surjective surjMap hsurj
    _ = N ^ Nat.card (G ⧸ D) := by
        rw [Nat.card_fun, Nat.card_zmod]

/-- **DK Lemma 4.3 Euler factor identification:** for any finite prime `v` of `F` unramified in
`H / F`, `ℤ[G] ⧸ (1 - N(v) σ_v)` is `ℤ[G]`-linearly isomorphic to `((𝓞 H ⧸ v 𝓞_H)ˣ)^∨`. -/
theorem smoothEulerFactor_equiv_residueUnitsDual (v : HeightOneSpectrum (𝓞 F))
    (hunram : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    Nonempty ((MonoidAlgebra ℤ (H ≃ₐ[F] H) ⧸ Ideal.span {smoothEulerFactor F H v}) ≃ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
      residueUnitsDualModule F H v) := by
  let G := H ≃ₐ[F] H
  let σ_v := ideleClassArtinMap F H (primeIdeleClass F v)
  let D := Subgroup.zpowers σ_v
  let q := Ideal.absNorm v.asIdeal
  let d := orderOf σ_v
  let N := q ^ d - 1
  let eR := (residueUnitsDualRep F H v).asModuleEquiv
  let P_set := (v.asIdeal.primesOver (𝓞 H)).toFinset
  obtain ⟨⟨w₀, hw₀p, hw₀lo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
  have : w₀.IsPrime := hw₀p
  have : w₀.LiesOver v.asIdeal := hw₀lo
  have : w₀.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal w₀ v.asIdeal
  have : Algebra.IsUnramifiedAt (𝓞 F) w₀ := hunram w₀ hw₀p hw₀lo
  have hσ : IsArithFrobAt (𝓞 F) σ_v w₀ := ideleClassArtinMap_isArithFrobAt H v w₀
  have hstab : D = MulAction.stabilizer G w₀ := Ideal.zpowers_eq_stabilizer_of_isArithFrobAt w₀ hσ
  have hd_eq : d = w₀.inertiaDeg (𝓞 F) := by
    calc d = Nat.card D := (Nat.card_zpowers σ_v).symm
      _ = Nat.card (MulAction.stabilizer G w₀) := by rw [hstab]
      _ = w₀.ramificationIdx (𝓞 F) * w₀.inertiaDeg (𝓞 F) :=
          Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (G := G) (R := 𝓞 F) w₀
      _ = 1 * w₀.inertiaDeg (𝓞 F) := by rw [hunram.ramificationIdx_eq_one hw₀lo]
      _ = w₀.inertiaDeg (𝓞 F) := one_mul _
  have hq_card : q = Nat.card (𝓞 F ⧸ v.asIdeal) := Ideal.absNorm_eq_natCard v.asIdeal
  have hqd_card : q ^ d = Nat.card (𝓞 H ⧸ w₀) := by
    rw [hd_eq, Ideal.absNorm_pow_inertiaDeg v.asIdeal w₀, Ideal.absNorm_eq_natCard w₀]
  have hq_gt : 1 < q := by
    rw [hq_card]; let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    exact Finite.one_lt_card
  have hN_pos : 0 < N := Nat.sub_pos_of_lt (one_lt_pow₀ hq_gt (orderOf_pos σ_v).ne')
  let _ : Field (𝓞 H ⧸ w₀) := Ideal.Quotient.field w₀
  have hcard_u₀ : Nat.card (𝓞 H ⧸ w₀)ˣ = N := by rw [Nat.card_units, ← hqd_card]
  have hpair : Pairwise fun Q₁ Q₂ : P_set ↦ IsCoprime Q₁.1 Q₂.1 := fun Q₁ Q₂ hne ↦ by
    have := (Set.mem_toFinset.mp Q₁.2).1; have := (Set.mem_toFinset.mp Q₁.2).2
    have := (Set.mem_toFinset.mp Q₂.2).1; have := (Set.mem_toFinset.mp Q₂.2).2
    have := Ideal.IsMaximal.of_liesOver_isMaximal Q₁.1 v.asIdeal
    have := Ideal.IsMaximal.of_liesOver_isMaximal Q₂.1 v.asIdeal
    exact Ideal.isCoprime_of_isMaximal fun h ↦ hne (Subtype.ext h)
  let eRing : (𝓞 H ⧸ rayIdeal F H v) ≃+* (∀ Q : P_set, 𝓞 H ⧸ Q.1) :=
    (Ideal.quotEquivOfEq (rayIdeal_eq_iInf_primesOver F H v hunram)).trans
      (Ideal.quotientInfRingEquivPiQuotient (fun Q : P_set ↦ Q.1) hpair)
  let eProd : (𝓞 H ⧸ rayIdeal F H v)ˣ ≃* (∀ Q : P_set, (𝓞 H ⧸ Q.1)ˣ) :=
    (Units.mapEquiv eRing.toMulEquiv).trans MulEquiv.piUnits
  have heProd_mk : ∀ (u : (𝓞 H ⧸ rayIdeal F H v)ˣ) (x : 𝓞 H)
      (hx : Ideal.Quotient.mk (rayIdeal F H v) x = u.val) (Q : P_set),
      ((eProd u Q : (𝓞 H ⧸ Q.1)ˣ) : 𝓞 H ⧸ Q.1) = Ideal.Quotient.mk Q.1 x := fun u x hx Q ↦ by
    change eRing u.1 Q = Ideal.Quotient.mk Q.1 x
    rw [← hx]; rfl
  have htrans : ∀ Q : P_set, ∃ g : G, g • w₀ = Q.1 := fun Q ↦ by
    have := (Set.mem_toFinset.mp Q.2).1; have := (Set.mem_toFinset.mp Q.2).2
    exact Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w₀ Q.1 G
  have hmap_ideal : ∀ (g : G) (J : Ideal (𝓞 H)),
      Ideal.map (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom J = g • J := fun g J ↦ by
    rw [Ideal.pointwise_smul_def]; congr 1
  have hcard_dual : Nat.card (residueUnitsDualModule F H v) = N ^ Nat.card (G ⧸ D) := by
    have hcard_Q : ∀ Q : P_set, Nat.card (𝓞 H ⧸ Q.1)ˣ = N := fun Q ↦ by
      obtain ⟨g, hg⟩ := htrans Q
      let eg : (𝓞 H ⧸ w₀) ≃+* (𝓞 H ⧸ Q.1) :=
        Ideal.quotientEquiv w₀ Q.1 (RingOfIntegers.mapRingEquiv g.toRingEquiv)
          ((hmap_ideal g w₀).trans hg).symm
      rw [← hcard_u₀]
      exact (Nat.card_congr (Units.mapEquiv eg.toMulEquiv).toEquiv).symm
    have hcard_P : Nat.card P_set = Nat.card (G ⧸ D) := by
      have horb : (v.asIdeal.primesOver (𝓞 H)).ncard * Nat.card (MulAction.stabilizer G w₀) =
          Nat.card G := by
        rw [← Algebra.IsInvariant.orbit_eq_primesOver (𝓞 F) (𝓞 H) G v.asIdeal w₀,
          ← MulAction.index_stabilizer, Subgroup.index_mul_card]
      have hG : Nat.card (G ⧸ D) * Nat.card D = Nat.card G := Subgroup.index_mul_card D
      rw [← hstab] at horb
      have hnc : Nat.card P_set = (v.asIdeal.primesOver (𝓞 H)).ncard := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe, Set.ncard_eq_toFinset_card']
      rw [hnc]
      exact mul_right_cancel₀ Nat.card_pos.ne' (horb.trans hG.symm)
    rw [show Nat.card (residueUnitsDualModule F H v) =
        Nat.card (Additive (𝓞 H ⧸ rayIdeal F H v)ˣ →+ AddCircle (1 : ℚ)) from
          Nat.card_congr eR.toEquiv,
      show Nat.card (Additive (𝓞 H ⧸ rayIdeal F H v)ˣ →+ AddCircle (1 : ℚ)) =
        Nat.card (Additive (𝓞 H ⧸ rayIdeal F H v)ˣ) from TauCeti.natCard_characterModule _,
      Nat.card_congr Additive.toMul, Nat.card_congr eProd.toEquiv, Nat.card_pi,
      Finset.prod_congr rfl (fun Q _ ↦ hcard_Q Q), Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcard_P]
  -- Pick a generator `χ₀` of `((𝓞 H ⧸ w₀)ˣ)^∨`
  have : Finite (𝓞 H ⧸ w₀) := Nat.finite_of_card_ne_zero (by rw [← hqd_card]; positivity)
  let _ : Fintype (𝓞 H ⧸ w₀) := Fintype.ofFinite _
  obtain ⟨u₀, hu₀⟩ := IsCyclic.exists_generator (α := (𝓞 H ⧸ w₀)ˣ)
  have hord_u₀ : addOrderOf (Additive.ofMul u₀) = N := by
    rw [addOrderOf_ofMul_eq_orderOf, orderOf_eq_card_of_forall_mem_zpowers hu₀, hcard_u₀]
  obtain ⟨χ₀', hχ₀⟩ := TauCeti.CharacterModule.exists_apply_eq_inv_addOrderOf (Additive.ofMul u₀)
  let χ₀ : Additive (𝓞 H ⧸ w₀)ˣ →+ AddCircle (1 : ℚ) := χ₀'
  rw [hord_u₀] at hχ₀
  have hχ₀_gen : ∀ ψ : Additive (𝓞 H ⧸ w₀)ˣ →+ AddCircle (1 : ℚ), ∃ k : ℤ, k • χ₀ = ψ := fun ψ ↦ by
    have hkill : N • ψ (Additive.ofMul u₀) = 0 := by
      rw [← map_nsmul, ← hord_u₀, addOrderOf_nsmul_eq_zero, map_zero]
    obtain ⟨k, hk⟩ := AddCircle.exists_zsmul_eq_of_mem_torsionBy (1 : ℚ)
      (Nat.cast_ne_zero.mpr hN_pos.ne')
      (AddSubgroup.torsionBy.nsmul_iff (A := AddCircle (1 : ℚ)) (n := N) |>.mpr hkill)
    refine ⟨k, AddMonoidHom.ext fun x ↦ ?_⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hu₀ (Additive.toMul x))
    have hx : x = m • Additive.ofMul u₀ := by
      apply Additive.toMul.injective; simpa [toMul_zsmul] using hm.symm
    rw [hx, map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply]
    change m • (k • χ₀' (Additive.ofMul u₀)) = m • ψ (Additive.ofMul u₀)
    rw [hχ₀, hk]
  let w₀' : P_set := ⟨w₀, Set.mem_toFinset.mpr ⟨hw₀p, hw₀lo⟩⟩
  let χ0 : residueUnitsDualModule F H v :=
    eR.symm (χ₀.comp (MonoidHom.toAdditive
      ((Pi.evalMonoidHom (fun Q : P_set ↦ (𝓞 H ⧸ Q.1)ˣ) w₀').comp eProd.toMonoidHom)))
  let Φ : MonoidAlgebra ℤ G →ₗ[MonoidAlgebra ℤ G] residueUnitsDualModule F H v :=
    LinearMap.toSpanSingleton (MonoidAlgebra ℤ G) _ χ0
  have hΦ_single : ∀ (g : G) (u : (𝓞 H ⧸ rayIdeal F H v)ˣ),
      (eR (Φ (MonoidAlgebra.single g (1 : ℤ)))) (Additive.ofMul u) =
        χ₀ (Additive.ofMul (eProd (mapResidueUnits F H v g⁻¹ u) w₀')) := fun g u ↦ by
    change (eR ((MonoidAlgebra.single g (1 : ℤ)) • χ0)) (Additive.ofMul u) = _
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul,
      eR.apply_symm_apply]
    rfl
  have hker_le : Ideal.span {smoothEulerFactor F H v} ≤ LinearMap.ker Φ := by
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
    apply eR.injective; rw [map_zero]; refine AddMonoidHom.ext fun u ↦ ?_
    set u₀' := Additive.toMul u
    have hq_smul : Φ (smoothEulerFactor F H v) =
        Φ (MonoidAlgebra.single 1 1) - (q : ℤ) • Φ (MonoidAlgebra.single σ_v 1) := by
      rw [smoothEulerFactor, map_sub, MonoidAlgebra.one_def,
        show MonoidAlgebra.single σ_v (q : ℤ) = (q : ℤ) • MonoidAlgebra.single σ_v (1 : ℤ) by
          simp [MonoidAlgebra.smul_single], map_zsmul]
    rw [hq_smul, map_sub, map_zsmul]
    change (eR (Φ (MonoidAlgebra.single 1 1))) (Additive.ofMul u₀') -
      (q : ℤ) • (eR (Φ (MonoidAlgebra.single σ_v 1))) (Additive.ofMul u₀') = 0
    rw [hΦ_single 1 u₀', hΦ_single σ_v u₀', sub_eq_zero]
    rw [natCast_zsmul, ← map_nsmul, ← ofMul_pow]
    congr 2
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective u₀'.val
    apply Units.ext; rw [Units.val_pow_eq_pow_val]
    have hx1 : Ideal.Quotient.mk (rayIdeal F H v) ((1 : G)⁻¹ • x) = mapResidueUnits F H v 1⁻¹ u₀' := by
      rw [← ringOfIntegers_mapRingEquiv_eq_smul, ← mapResidueRing_mk, hx]; rfl
    have hxσ : Ideal.Quotient.mk (rayIdeal F H v) (σ_v⁻¹ • x) = mapResidueUnits F H v σ_v⁻¹ u₀' := by
      rw [← ringOfIntegers_mapRingEquiv_eq_smul, ← mapResidueRing_mk, hx]; rfl
    rw [heProd_mk _ _ hx1 w₀', heProd_mk _ _ hxσ w₀', inv_one, one_smul]
    have hfrob := hσ.mk_apply (σ_v⁻¹ • x)
    change Ideal.Quotient.mk w₀ (σ_v • (σ_v⁻¹ • x)) = _ at hfrob
    rw [smul_inv_smul, ← Ideal.over_def w₀ v.asIdeal, ← hq_card] at hfrob
    exact hfrob
  have hsurj : Function.Surjective Φ := by
    intro ψ
    have hcomp_gen : ∀ Q : P_set, ∃ g : G, ∃ k : ℤ,
        ∀ u : (𝓞 H ⧸ rayIdeal F H v)ˣ,
          (eR (Φ (MonoidAlgebra.single g k))) (Additive.ofMul u) =
            (eR ψ) (Additive.ofMul (eProd.symm (Pi.mulSingle Q (eProd u Q)))) := fun Q ↦ by
      obtain ⟨g, hg⟩ := htrans Q
      let eg : (𝓞 H ⧸ w₀) ≃+* (𝓞 H ⧸ Q.1) :=
        Ideal.quotientEquiv w₀ Q.1 (RingOfIntegers.mapRingEquiv g.toRingEquiv)
          ((hmap_ideal g w₀).trans hg).symm
      let egU : (𝓞 H ⧸ w₀)ˣ ≃* (𝓞 H ⧸ Q.1)ˣ := Units.mapEquiv eg.toMulEquiv
      let ψQ : Additive (𝓞 H ⧸ w₀)ˣ →+ AddCircle (1 : ℚ) :=
        (eR ψ).comp (MonoidHom.toAdditive
          (eProd.symm.toMonoidHom.comp ((MonoidHom.mulSingle (fun Q' : P_set ↦ (𝓞 H ⧸ Q'.1)ˣ) Q).comp
            egU.toMonoidHom)))
      obtain ⟨k, hk⟩ := hχ₀_gen ψQ
      refine ⟨g, k, fun u ↦ ?_⟩
      rw [show MonoidAlgebra.single g k = k • MonoidAlgebra.single g (1 : ℤ) by
        simp [MonoidAlgebra.smul_single], map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply,
        hΦ_single g u]
      have hrel : egU (eProd (mapResidueUnits F H v g⁻¹ u) w₀') = eProd u Q := by
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective u.val
        have hx' : Ideal.Quotient.mk (rayIdeal F H v) (g⁻¹ • x) = mapResidueUnits F H v g⁻¹ u := by
          rw [← ringOfIntegers_mapRingEquiv_eq_smul, ← mapResidueRing_mk, hx]; rfl
        apply Units.ext
        change eg ((eProd (mapResidueUnits F H v g⁻¹ u) w₀' : (𝓞 H ⧸ w₀)ˣ) : 𝓞 H ⧸ w₀) = _
        rw [heProd_mk _ _ hx' w₀', heProd_mk _ _ hx Q]
        change Ideal.Quotient.mk Q.1 (RingOfIntegers.mapRingEquiv g.toRingEquiv (g⁻¹ • x)) = _
        rw [ringOfIntegers_mapRingEquiv_eq_smul, smul_inv_smul]
      have hval := DFunLike.congr_fun hk (Additive.ofMul (eProd (mapResidueUnits F H v g⁻¹ u) w₀'))
      change k • χ₀ _ = (eR ψ) (Additive.ofMul (eProd.symm (Pi.mulSingle Q (egU _)))) at hval
      rw [hval, toMul_ofMul, hrel]
    choose gQ kQ hQ using hcomp_gen
    refine ⟨∑ Q : P_set, MonoidAlgebra.single (gQ Q) (kQ Q), eR.injective (AddMonoidHom.ext fun u ↦ ?_)⟩
    set u₀' := Additive.toMul u
    have hsum_apply : ∀ (s : Finset P_set) (f : P_set → Additive (𝓞 H ⧸ rayIdeal F H v)ˣ →+ AddCircle (1 : ℚ)),
        (∑ Q ∈ s, f Q) (Additive.ofMul u₀') = ∑ Q ∈ s, f Q (Additive.ofMul u₀') := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => simp [Finset.sum_insert ha, ih]
    rw [map_sum, map_sum, show u = Additive.ofMul u₀' from rfl, hsum_apply]
    simp_rw [hQ]
    have hprod_single : (∏ Q : P_set, Pi.mulSingle Q (eProd u₀' Q)) = eProd u₀' := by
      ext Q; simp [Finset.prod_apply]
    rw [← map_sum, ← ofMul_prod, ← map_prod, hprod_single, MulEquiv.symm_apply_apply]
  let Φbar : (MonoidAlgebra ℤ G ⧸ Ideal.span {smoothEulerFactor F H v}) →ₗ[MonoidAlgebra ℤ G]
      residueUnitsDualModule F H v :=
    (Ideal.span {smoothEulerFactor F H v}).liftQ Φ hker_le
  have hsurj_bar : Function.Surjective Φbar := fun y ↦
    (hsurj y).elim fun r hr ↦ ⟨Submodule.Quotient.mk r, hr⟩
  obtain ⟨hfin_Q, hle_Q⟩ := quotient_smoothEulerFactor_card_le F H v hunram
  have : Finite (MonoidAlgebra ℤ G ⧸ Ideal.span {smoothEulerFactor F H v}) := hfin_Q
  let _ : Fintype (MonoidAlgebra ℤ G ⧸ Ideal.span {smoothEulerFactor F H v}) := Fintype.ofFinite _
  have : Finite (residueUnitsDualModule F H v) :=
    Finite.of_surjective Φbar hsurj_bar
  let _ : Fintype (residueUnitsDualModule F H v) := Fintype.ofFinite _
  have hcard_le : Fintype.card (MonoidAlgebra ℤ G ⧸ Ideal.span {smoothEulerFactor F H v}) ≤
      Fintype.card (residueUnitsDualModule F H v) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_dual]
    exact hle_Q
  have hbij : Function.Bijective Φbar :=
    ⟨(Fintype.bijective_iff_surjective_and_card Φbar).mpr
      ⟨hsurj_bar, le_antisymm hcard_le (Fintype.card_le_of_surjective Φbar hsurj_bar)⟩ |>.1,
      hsurj_bar⟩
  exact ⟨LinearEquiv.ofBijective Φbar hbij⟩

end SmoothingFactor

end Lib.BrumerStark
