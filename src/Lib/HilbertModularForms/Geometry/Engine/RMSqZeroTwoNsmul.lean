module

public import Lib.HilbertModularForms.Geometry.Engine.RMActCoordPull
public import Lib.Shimura.AbelianScheme.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma two_nsmul_eq_zero_of_pull_sqZero_charTwo
    {k : Type} [Field k] [CharP k 2]
    {B B' : Type} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    (φ : B →ₐ[k] B') (hφ_surj : Function.Surjective φ)
    (hφ_sq : ∀ a b : B, φ a = 0 → φ b = 0 → a * b = 0)
    {A_B : Over (Spec (.of B))}
    (L : Pic A_B.left)
    (hL_red :
      let A_B' := (Over.pullback (specMap φ.toRingHom)).obj A_B
      let ιφ : A_B'.left ⟶ A_B.left := pullback.fst A_B.hom (specMap φ.toRingHom)
      L.pull ιφ = 0) :
    2 • L = 0 := by
  let A_B' := (Over.pullback (specMap φ.toRingHom)).obj A_B
  let ιφ : A_B'.left ⟶ A_B.left := pullback.fst A_B.hom (specMap φ.toRingHom)
  have h_red : L.pull ιφ = 0 := hL_red
  obtain ⟨κ, M, rfl⟩ := L.exists_picClass_eq
  obtain ⟨u, hu⟩ : ∃ u : κ → PointFn A_B'.left, (M.pull ιφ).IsFrame u :=
    exists_isFrame_of_picClass_eq_zero h_red
  let M2 : LineBundle A_B.left κ :=
    { opens := M.opens
      transition i j := M.transition i j * M.transition i j
      regular i j := ((M.regular i j).mul (M.regular i j)).mono (le_inf le_rfl le_rfl)
      transition_self i C t hi := by simp [M.transition_self i C t hi]
      transition_trans i j l C t hi hj hl := by
        dsimp only [Pi.mul_apply]
        rw [mul_mul_mul_comm, M.transition_trans i j l C t hi hj hl] }
  have hM2_cls : 2 • M.picClass = M2.picClass := by
    rw [two_nsmul, ← LineBundle.picClass_mul]
    exact LineBundle.picClass_eq_of_le (fun i ↦ (i, i)) (fun _ ↦ le_inf le_rfl le_rfl)
      fun _ _ _ _ _ ↦ rfl
  rw [hM2_cls, ← LineBundle.picClass_one, LineBundle.picClass_eq_iff]
  have h_sq_C {C : CommRingCat} (t : Spec C ⟶ A_B.left) :
      ∀ x ∈ Ideal.map (Spec.preimage (t ≫ A_B.hom)).hom (RingHom.ker φ.toRingHom),
        ∀ y ∈ Ideal.map (Spec.preimage (t ≫ A_B.hom)).hom (RingHom.ker φ.toRingHom),
          x * y = 0 := fun x hx y hy ↦
    sqZero_quotient_ideal_map_mul_eq_zero _ (fun a b ha hb ↦ hφ_sq a b ha hb) x y hx hy
  have h_two_C {C : CommRingCat} (t : Spec C ⟶ A_B.left) : (2 : C) = 0 := by
    have h2k : (2 : k) = 0 := CharP.cast_eq_zero k 2
    have h2B : (2 : B) = 0 := by rw [← map_ofNat (algebraMap k B) 2, h2k, map_zero]
    rw [← map_ofNat (Spec.preimage (t ≫ A_B.hom)).hom 2, h2B, map_zero]
  have h_sq_eq {C : CommRingCat} (t : Spec C ⟶ A_B.left) {a₁ a₂ : C}
      (h : Ideal.Quotient.mk (Ideal.map (Spec.preimage (t ≫ A_B.hom)).hom (RingHom.ker φ.toRingHom)) a₁ =
        Ideal.Quotient.mk _ a₂) :
      a₁ ^ 2 = a₂ ^ 2 := by
    have hdiff : a₁ - a₂ ∈ Ideal.map (Spec.preimage (t ≫ A_B.hom)).hom (RingHom.ker φ.toRingHom) :=
      Ideal.Quotient.eq.mp h
    have h0 := h_sq_C t (a₁ - a₂) hdiff (a₁ - a₂) hdiff
    have h2 := h_two_C t
    linear_combination h0 + (a₁ - a₂) * a₂ * h2
  let w (i : κ) (C : CommRingCat) (t : Spec C ⟶ A_B.left) : C :=
    (Classical.choose (Ideal.Quotient.mk_surjective
      (u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t)))) ^ 2
  have hw_eq (i : κ) (C : CommRingCat) (t : Spec C ⟶ A_B.left) (a : C)
      (ha : Ideal.Quotient.mk (Ideal.map (Spec.preimage (t ≫ A_B.hom)).hom (RingHom.ker φ.toRingHom)) a =
        u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t)) :
      w i C t = a ^ 2 :=
    h_sq_eq t ((Classical.choose_spec (Ideal.Quotient.mk_surjective
      (u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t)))).trans ha.symm)
  have ht_lift_lands {i : κ} {C : CommRingCat} {t : Spec C ⟶ A_B.left} (ht : LandsIn t (M.opens i)) :
      LandsIn (sqZeroPullbackLift φ.toRingHom hφ_surj t) ((M.pull ιφ).opens i) := by
    change LandsIn (sqZeroPullbackLift φ.toRingHom hφ_surj t ≫ ιφ) (M.opens i)
    rw [sqZeroPullbackLift_fst]
    exact ht.comp _
  have hw_frame : M2.IsFrame w := by
    refine ⟨⟨fun i C D ψ t ht ↦ ?_, fun i j C t hi hj ↦ ?_⟩, fun i C t hi ↦ ?_⟩
    · let I_C := Ideal.map (Spec.preimage (t ≫ A_B.hom)).hom (RingHom.ker φ.toRingHom)
      let I_D := Ideal.map (Spec.preimage ((Spec.map ψ ≫ t) ≫ A_B.hom)).hom (RingHom.ker φ.toRingHom)
      have h_le : I_C ≤ I_D.comap ψ.hom := by
        intro x hx
        have hr : (Spec.preimage ((Spec.map ψ ≫ t) ≫ A_B.hom)).hom =
            ψ.hom.comp (Spec.preimage (t ≫ A_B.hom)).hom := by
          rw [Category.assoc, Spec.preimage_comp, Spec.preimage_map]; rfl
        rw [Ideal.mem_comap]
        change ψ.hom x ∈ Ideal.map (Spec.preimage ((Spec.map ψ ≫ t) ≫ A_B.hom)).hom
          (RingHom.ker φ.toRingHom)
        rw [hr, ← Ideal.map_map]
        exact Ideal.mem_map_of_mem ψ.hom hx
      let ψ' := CommRingCat.ofHom (Ideal.quotientMap I_D ψ.hom h_le)
      let a := Classical.choose (Ideal.Quotient.mk_surjective
        (u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t)))
      have ha : Ideal.Quotient.mk I_C a = u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t) :=
        Classical.choose_spec (Ideal.Quotient.mk_surjective
          (u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t)))
      have ha_D : Ideal.Quotient.mk I_D (ψ.hom a) =
          u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj (Spec.map ψ ≫ t)) := by
        rw [← sqZeroPullbackLift_comp φ.toRingHom hφ_surj ψ t,
          hu.1.1 i ψ' (sqZeroPullbackLift φ.toRingHom hφ_surj t) (ht_lift_lands ht)]
        change Ideal.Quotient.mk I_D (ψ.hom a) =
          Ideal.quotientMap I_D ψ.hom h_le (u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t))
        rw [← ha, Ideal.quotientMap_mk]
      rw [hw_eq i D (Spec.map ψ ≫ t) (ψ.hom a) ha_D, map_pow]
    · let I_C := Ideal.map (Spec.preimage (t ≫ A_B.hom)).hom (RingHom.ker φ.toRingHom)
      let a_i := Classical.choose (Ideal.Quotient.mk_surjective
        (u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t)))
      let a_j := Classical.choose (Ideal.Quotient.mk_surjective
        (u j _ (sqZeroPullbackLift φ.toRingHom hφ_surj t)))
      have ha_i : Ideal.Quotient.mk I_C a_i = u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t) :=
        Classical.choose_spec (Ideal.Quotient.mk_surjective
          (u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t)))
      have ha_j : Ideal.Quotient.mk I_C a_j = u j _ (sqZeroPullbackLift φ.toRingHom hφ_surj t) :=
        Classical.choose_spec (Ideal.Quotient.mk_surjective
          (u j _ (sqZeroPullbackLift φ.toRingHom hφ_surj t)))
      have h_coc := hu.1.2 i j _ (sqZeroPullbackLift φ.toRingHom hφ_surj t)
        (ht_lift_lands hi) (ht_lift_lands hj)
      change u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t) =
        M.transition i j _ (sqZeroPullbackLift φ.toRingHom hφ_surj t ≫ ιφ) *
          u j _ (sqZeroPullbackLift φ.toRingHom hφ_surj t) at h_coc
      rw [sqZeroPullbackLift_fst, M.regular i j _ t (landsIn_inf.2 ⟨hi, hj⟩)] at h_coc
      have h_mk : Ideal.Quotient.mk I_C a_i =
          Ideal.Quotient.mk I_C (M.transition i j C t * a_j) := by
        rw [ha_i, h_coc, map_mul, ← ha_j]; rfl
      calc w i C t = a_i ^ 2 := rfl
        _ = (M.transition i j C t * a_j) ^ 2 := h_sq_eq t h_mk
        _ = (M.transition i j C t * M.transition i j C t) * a_j ^ 2 := by ring
    · let I_C := Ideal.map (Spec.preimage (t ≫ A_B.hom)).hom (RingHom.ker φ.toRingHom)
      let a := Classical.choose (Ideal.Quotient.mk_surjective
        (u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t)))
      have ha : Ideal.Quotient.mk I_C a = u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t) :=
        Classical.choose_spec (Ideal.Quotient.mk_surjective
          (u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t)))
      have hu_unit : IsUnit (u i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t)) :=
        hu.2 i _ (sqZeroPullbackLift φ.toRingHom hφ_surj t) (ht_lift_lands hi)
      obtain ⟨b', hb'⟩ := hu_unit.exists_right_inv
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
      have hε : a * b - 1 ∈ I_C := Ideal.Quotient.eq.mp (by rw [map_mul, ha, hb', map_one])
      have hε2 : (a * b - 1) * (a * b - 1) = 0 := h_sq_C t (a * b - 1) hε (a * b - 1) hε
      have ha_unit : IsUnit a := IsUnit.of_mul_eq_one (b * (2 - a * b)) (by linear_combination -hε2)
      exact ha_unit.pow 2
  exact ⟨fun p ↦ w p.1, hw_frame.comp_of_le Prod.fst (fun _ ↦ inf_le_left) fun _ _ _ _ _ ↦ by simp⟩

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma over_comp_nsmul {S : Scheme.{0}} {X Y A : Over S} [AddObj A] (k : ℕ)
    (f : X ⟶ Y) (g : Y ⟶ A) : f ≫ (k • g) = k • (f ≫ g) := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, AddMonObj.comp_add, ih, ← succ_nsmul]

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma finiteLocal_maximalIdeal_pow_eq_bot
    {k B : Type} [Field k] [CommRing B] [IsLocalRing B] [Algebra k B] [FiniteDimensional k B]
    (π_B : B →ₐ[k] k) : ∃ N : ℕ, IsLocalRing.maximalIdeal B ^ N = ⊥ := by
  have hker_π : RingHom.ker π_B.toRingHom = IsLocalRing.maximalIdeal B :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π_B.toRingHom
      fun x ↦ ⟨algebraMap k B x, by simp⟩)
  have : IsArtinianRing B := IsArtinianRing.of_finite k B
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_nilradical B
  have h_eq : IsLocalRing.maximalIdeal B ≤ nilradical B := fun x hx ↦ by
    rw [mem_nilradical]
    let p_min := minpoly k x
    have hp_ne : p_min ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
    have h_ev0 : p_min.eval 0 = 0 := by
      have h1 : Polynomial.aeval x p_min = 0 := minpoly.aeval k x
      have h2 := congrArg π_B h1
      rw [← Polynomial.aeval_algHom_apply π_B x p_min, map_zero] at h2
      have hx0 : π_B x = 0 := by
        rw [← RingHom.mem_ker]; exact (hker_π ▸ hx : x ∈ RingHom.ker π_B.toRingHom)
      rw [hx0] at h2
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      simpa [Polynomial.aeval_def] using h2
    obtain ⟨q, hq_eq, hq0⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p_min hp_ne 0
    simp only [map_zero, sub_zero] at hq_eq hq0
    have hq_ev0 : q.eval 0 ≠ 0 := fun h0 ↦ hq0 (by simpa using Polynomial.dvd_iff_isRoot.mpr h0)
    have hq_unit : IsUnit (Polynomial.aeval x q) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← hker_π, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, ← Polynomial.aeval_algHom_apply π_B x q]
      have hx0 : π_B x = 0 := by
        rw [← RingHom.mem_ker]; exact (hker_π ▸ hx : x ∈ RingHom.ker π_B.toRingHom)
      rw [hx0]
      rw [← Polynomial.coeff_zero_eq_eval_zero] at hq_ev0
      simpa [Polynomial.aeval_def] using hq_ev0
    refine ⟨p_min.rootMultiplicity 0, ?_⟩
    have h_mul0 : x ^ p_min.rootMultiplicity 0 * Polynomial.aeval x q = 0 := by
      have h1 : Polynomial.aeval x p_min = 0 := minpoly.aeval k x
      rw [hq_eq, map_mul, map_pow, Polynomial.aeval_X] at h1
      exact h1
    exact hq_unit.mul_left_eq_zero.mp h_mul0
  exact ⟨N, le_bot_iff.mp ((pow_le_pow_left' h_eq N).trans hN.le)⟩


end Lib.HilbertModularForms.Geometry.Engine
