module

public import Lib.HilbertModularForms.Geometry.RMModuli.CartierIsoDeg1
public import Mathlib.Algebra.MvPolynomial.Expand

/-!
# Auxiliary Lemmas for the Polynomial Degree-1 Cartier Isomorphism

Provides the Frobenius-twist polynomial algebra equivalence, Kähler coordinate equivalence,
explicit Cartier projection `cartierProj`, modular inverse mod `p`, closedness symmetry of
partial derivatives, and coordinate bijection for `Ω[R[X]^(p) / FrobBase R p hR]`.
-/

@[expose] public section

noncomputable section

open KaehlerDifferential TensorProduct TauCeti TauCeti.DeRham MvPolynomial
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.RMModuli

universe u

section MvPolynomialCartierAux

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) (g : ℕ)

/-- `FrobBase R p hR ⊗[R] R[X₁,…,X_g] ≃ₐ[FrobBase] (FrobBase)[X₁,…,X_g]`. -/
def frobTwistMvPolyAlgEquiv :
    FrobTwist R (MvPolynomial (Fin g) R) p hR ≃ₐ[FrobBase R p hR]
      MvPolynomial (Fin g) (FrobBase R p hR) :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift
      (Algebra.ofId (FrobBase R p hR) (MvPolynomial (Fin g) (FrobBase R p hR)))
      (MvPolynomial.aeval (fun i : Fin g ↦ MvPolynomial.X i))
      (fun _ _ ↦ Commute.all _ _))
    (MvPolynomial.aeval (fun i : Fin g ↦ (1 : FrobBase R p hR) ⊗ₜ[R] MvPolynomial.X i))
    (by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, aeval_X]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, aeval_X])
    (by
      apply Algebra.TensorProduct.ext
      · ext
      · apply MvPolynomial.algHom_ext; intro i
        change (MvPolynomial.aeval (fun j : Fin g ↦ (1 : FrobBase R p hR) ⊗ₜ[R] MvPolynomial.X j))
          ((Algebra.TensorProduct.lift
            (Algebra.ofId (FrobBase R p hR) (MvPolynomial (Fin g) (FrobBase R p hR)))
            (MvPolynomial.aeval (fun j : Fin g ↦ MvPolynomial.X j))
            (fun _ _ ↦ Commute.all _ _)) ((1 : FrobBase R p hR) ⊗ₜ[R] MvPolynomial.X i)) =
          (1 : FrobBase R p hR) ⊗ₜ[R] MvPolynomial.X i
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, aeval_X, aeval_X])

@[simp]
theorem frobTwistMvPolyAlgEquiv_tmul_X (i : Fin g) :
    frobTwistMvPolyAlgEquiv R p hR g ((1 : FrobBase R p hR) ⊗ₜ[R] MvPolynomial.X i) =
      MvPolynomial.X i := by
  change Algebra.TensorProduct.lift
    (Algebra.ofId (FrobBase R p hR) (MvPolynomial (Fin g) (FrobBase R p hR)))
    (MvPolynomial.aeval (fun j : Fin g ↦ MvPolynomial.X j))
    (fun _ _ ↦ Commute.all _ _) ((1 : FrobBase R p hR) ⊗ₜ[R] MvPolynomial.X i) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, aeval_X]

@[simp]
theorem frobTwistMvPolyAlgEquiv_tmul_one (c : FrobBase R p hR) :
    frobTwistMvPolyAlgEquiv R p hR g (c ⊗ₜ[R] (1 : MvPolynomial (Fin g) R)) =
      MvPolynomial.C c := by
  change Algebra.TensorProduct.lift
    (Algebra.ofId (FrobBase R p hR) (MvPolynomial (Fin g) (FrobBase R p hR)))
    (MvPolynomial.aeval (fun j : Fin g ↦ MvPolynomial.X j))
    (fun _ _ ↦ Commute.all _ _) (c ⊗ₜ[R] (1 : MvPolynomial (Fin g) R)) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl

/-- Ring equivalence `FrobTwist R R[X₁,…,X_g] p hR ≃+* R[X₁,…,X_g]`. -/
def frobTwistMvPolyRingEquiv :
    FrobTwist R (MvPolynomial (Fin g) R) p hR ≃+* MvPolynomial (Fin g) R :=
  (frobTwistMvPolyAlgEquiv R p hR g).toRingEquiv.trans
    (MvPolynomial.mapEquiv (Fin g) (FrobBase.toRingEquiv (hR := hR)))

/-- `Ω[S[X₁,…,X_g] / S] ≃ₗ[S[X₁,…,X_g]] (Fin g → S[X₁,…,X_g])`. -/
def mvPolyKaehlerEquiv (S : Type u) [CommRing S] :
    Ω[MvPolynomial (Fin g) S ⁄ S] ≃ₗ[MvPolynomial (Fin g) S] (Fin g → MvPolynomial (Fin g) S) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun i ↦ (MvPolynomial.pderiv (R := S) i).liftKaehlerDifferential)
    (∑ i : Fin g, (LinearMap.proj i).smulRight
      (KaehlerDifferential.D S (MvPolynomial (Fin g) S) (MvPolynomial.X i)))
    (by
      ext f i m
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, LinearMap.pi_apply, map_sum, map_smul, smul_eq_mul,
        Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.pderiv_X,
        LinearMap.id_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true])
    (by
      apply Derivation.liftKaehlerDifferential_unique
      ext q
      simp [Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.pderiv_X, Pi.single_apply])

theorem mvPolyKaehlerEquiv_symm_apply (S : Type u) [CommRing S]
    (f : Fin g → MvPolynomial (Fin g) S) :
    (mvPolyKaehlerEquiv g S).symm f =
      ∑ i : Fin g, f i • KaehlerDifferential.D S (MvPolynomial (Fin g) S) (MvPolynomial.X i) := by
  change (∑ i : Fin g, (LinearMap.proj (R := MvPolynomial (Fin g) S) i).smulRight
    (KaehlerDifferential.D S (MvPolynomial (Fin g) S) (MvPolynomial.X i))) f = _
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]

/-- Coordinate Cartier projection extracting the `p • α + e_i (p - 1)` coefficients. -/
def cartierProjCoord (i : Fin g) (f : MvPolynomial (Fin g) R) : MvPolynomial (Fin g) R :=
  ∑ α ∈ f.support.image (fun β ↦ β.mapRange (· / p) (Nat.zero_div p)),
    MvPolynomial.monomial α (f.coeff (p • α + Finsupp.single i (p - 1)))

@[simp]
theorem coeff_cartierProjCoord (i : Fin g) (f : MvPolynomial (Fin g) R) (α : Fin g →₀ ℕ) :
    (cartierProjCoord R p g i f).coeff α = f.coeff (p • α + Finsupp.single i (p - 1)) := by
  rw [cartierProjCoord, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hα
  · rfl
  · symm; by_contra hne
    apply hα
    rw [Finset.mem_image]
    refine ⟨p • α + Finsupp.single i (p - 1), MvPolynomial.mem_support_iff.mpr hne, ?_⟩
    have hp : p.Prime := Fact.out
    ext j
    simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    split_ifs
    · rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (Nat.sub_lt hp.pos Nat.one_pos), add_zero]
    · rw [add_zero, Nat.mul_div_right _ hp.pos]

/-- Explicit `R`-linear Cartier projection on polynomial 1-form coordinate tuples. -/
def cartierProj : (Fin g → MvPolynomial (Fin g) R) →ₗ[R] (Fin g → MvPolynomial (Fin g) R) where
  toFun f i := cartierProjCoord R p g i (f i)
  map_add' f₁ f₂ := funext fun i ↦ MvPolynomial.ext _ _ fun α ↦ by
    change (cartierProjCoord R p g i (f₁ i + f₂ i)).coeff α =
      (cartierProjCoord R p g i (f₁ i) + cartierProjCoord R p g i (f₂ i)).coeff α
    simp only [coeff_cartierProjCoord, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' r f := funext fun i ↦ MvPolynomial.ext _ _ fun α ↦ by
    change (cartierProjCoord R p g i (r • f i)).coeff α =
      (r • cartierProjCoord R p g i (f i)).coeff α
    simp only [coeff_cartierProjCoord, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]

include hR in
/-- The Cartier projection vanishes on gradients `(∂_i h)_i`. -/
theorem cartierProj_pderiv (h : MvPolynomial (Fin g) R) :
    cartierProj R p g (fun i ↦ MvPolynomial.pderiv i h) = 0 := by
  funext i
  refine MvPolynomial.ext _ _ fun α ↦ ?_
  simp only [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  change (cartierProjCoord R p g i (MvPolynomial.pderiv i h)).coeff α = 0
  rw [coeff_cartierProjCoord, MvPolynomial.coeff_pderiv]
  have hp : p.Prime := Fact.out
  have hdeg : (p • α + Finsupp.single i (p - 1)) i + 1 = p * (α i + 1) := by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same]
    rw [mul_add, mul_one, add_assoc, Nat.sub_add_cancel hp.one_le]
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, hdeg, Nat.cast_mul, hR, zero_mul, mul_zero]

include hR in
/-- Any integer `m` not divisible by `p` is invertible in any `𝔽_p`-ring `R`. -/
theorem invUnitModP (m : ℕ) (hm : ¬ p ∣ m) : ∃ u : ℕ, ((u : R) * (m : R)) = 1 := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hm
  refine ⟨(Nat.gcdB p m).natMod p, ?_⟩
  have hbez : (p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m = 1 := by
    simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab p m).symm
  have hcast : ((p : ℕ) : R) * (Nat.gcdA p m : R) + ((m : ℕ) : R) * (Nat.gcdB p m : R) = 1 := by
    have := congrArg (Int.cast : ℤ → R) hbez
    simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using this
  rw [hR, zero_mul, zero_add] at hcast
  have hmod : ((Int.natMod (Nat.gcdB p m) p : ℕ) : R) = (Nat.gcdB p m : R) := by
    have hd : (p : ℤ) ∣ Nat.gcdB p m - (Int.natMod (Nat.gcdB p m) p : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod (Nat.gcdB p m) (p : ℤ)
      have hnn : 0 ≤ Nat.gcdB p m % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero)
      have hnm : (Int.natMod (Nat.gcdB p m) p : ℤ) = Nat.gcdB p m % (p : ℤ) :=
        Int.toNat_of_nonneg hnn
      exact ⟨Nat.gcdB p m / (p : ℤ), by linarith⟩
    obtain ⟨q, hq⟩ := hd
    have hqR := congrArg (Int.cast : ℤ → R) hq
    push_cast at hqR; rw [hR, zero_mul, sub_eq_zero] at hqR; exact hqR.symm
  rw [hmod, mul_comm]; exact hcast

/-- Closed 1-forms on `R[X₁,…,X_g]` satisfy `∂_i f_j = ∂_j f_i`. -/
theorem closed_pderiv_comm
    (ω : Forms R (MvPolynomial (Fin g) R) 1) (hω : ω ∈ deRhamCycles1 R (MvPolynomial (Fin g) R))
    (i j : Fin g) :
    let eForm1 :=
      (exteriorPower.oneEquiv (MvPolynomial (Fin g) R) Ω[MvPolynomial (Fin g) R ⁄ R]).trans
        (mvPolyKaehlerEquiv g R)
    MvPolynomial.pderiv i (eForm1 ω j) = MvPolynomial.pderiv j (eForm1 ω i) := by
  intro eForm1
  by_cases hij : i = j
  · subst hij; rfl
  let f := eForm1 ω
  have hω_eq : ω = ∑ k : Fin g, elementary R (f k) ![MvPolynomial.X k] := by
    apply (exteriorPower.oneEquiv _ _).injective
    rw [map_sum]
    have hterm (k : Fin g) :
        exteriorPower.oneEquiv (MvPolynomial (Fin g) R) Ω[MvPolynomial (Fin g) R ⁄ R]
          (elementary R (f k) ![MvPolynomial.X k]) =
        f k • KaehlerDifferential.D R (MvPolynomial (Fin g) R) (MvPolynomial.X k) := by
      rw [elementary_def, map_smul, exteriorPower.oneEquiv_ιMulti]; rfl
    simp_rw [hterm]
    rw [← mvPolyKaehlerEquiv_symm_apply g R f]
    exact ((mvPolyKaehlerEquiv g R).symm_apply_apply (exteriorPower.oneEquiv _ _ ω)).symm
  let φ : AlternatingMap (MvPolynomial (Fin g) R) Ω[MvPolynomial (Fin g) R ⁄ R]
      (MvPolynomial (Fin g) R) (Fin 2) :=
    AlternatingMap.mk
      { toFun v :=
          (MvPolynomial.pderiv i).liftKaehlerDifferential (v 0) *
            (MvPolynomial.pderiv j).liftKaehlerDifferential (v 1) -
          (MvPolynomial.pderiv j).liftKaehlerDifferential (v 0) *
            (MvPolynomial.pderiv i).liftKaehlerDifferential (v 1)
        map_update_add' m k x y := by fin_cases k <;> simp [Function.update, add_mul, mul_add] <;> ring
        map_update_smul' m k c x := by fin_cases k <;> simp [Function.update] <;> ring }
      (fun v a b h hab ↦ by
        have : v 0 = v 1 := by
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact h | exact h.symm
        dsimp only; rw [this, mul_comm, sub_self])
  have hφ0 := congrArg (exteriorPower.alternatingMapLinearEquiv φ)
    (hω : TauCeti.DeRham.d R _ 1 ω = 0)
  rw [map_zero, hω_eq, map_sum, map_sum] at hφ0
  have hterm (k : Fin g) :
      exteriorPower.alternatingMapLinearEquiv φ
        (TauCeti.DeRham.d R _ 1 (elementary R (f k) ![MvPolynomial.X k])) =
      (if k = j then MvPolynomial.pderiv i (f j) else 0) -
        (if k = i then MvPolynomial.pderiv j (f i) else 0) := by
    rw [TauCeti.DeRham.d_elementary, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    simp only [φ, AlternatingMap.coe_mk, MultilinearMap.coe_mk, Fin.cons_zero, Fin.cons_one,
      Matrix.cons_val_zero, Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.pderiv_X,
      Pi.single_apply]
    split_ifs with h1 h2 <;> subst_vars <;> simp_all
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hφ0
  exact sub_eq_zero.mp hφ0

/-- Coordinate parametrization `(Fin g → R[X]) → Ω[R[X]^(p) / FrobBase R p hR]`. -/
def frobTwistMvPolyCoordMap (f : Fin g → MvPolynomial (Fin g) R) :
    Ω[FrobTwist R (MvPolynomial (Fin g) R) p hR ⁄ FrobBase R p hR] :=
  ∑ i : Fin g, ((frobTwistMvPolyRingEquiv R p hR g).symm (f i)) •
    KaehlerDifferential.D (FrobBase R p hR) (FrobTwist R (MvPolynomial (Fin g) R) p hR)
      ((1 : FrobBase R p hR) ⊗ₜ[R] MvPolynomial.X i)

/-- The coordinate map `(Fin g → R[X]) → Ω[R[X]^(p) / FrobBase R p hR]` is bijective. -/
theorem bijective_frobTwistMvPolyCoordMap :
    Function.Bijective (frobTwistMvPolyCoordMap R p hR g) := by
  let eAlg := frobTwistMvPolyAlgEquiv R p hR g
  let eTwist := frobTwistMvPolyRingEquiv R p hR g
  let _ : Module (FrobTwist R (MvPolynomial (Fin g) R) p hR)
      (MvPolynomial (Fin g) (FrobBase R p hR)) := Module.compHom _ eAlg.toRingHom
  have hsmul_eAlg (x : FrobTwist R (MvPolynomial (Fin g) R) p hR)
      (q : MvPolynomial (Fin g) (FrobBase R p hR)) : x • q = eAlg x * q := rfl
  let _ : IsScalarTower (FrobBase R p hR) (FrobTwist R (MvPolynomial (Fin g) R) p hR)
      (MvPolynomial (Fin g) (FrobBase R p hR)) :=
    ⟨fun c x q ↦ by rw [hsmul_eAlg, hsmul_eAlg, map_smul, smul_mul_assoc]⟩
  let dCoord (i : Fin g) : Derivation (FrobBase R p hR)
      (FrobTwist R (MvPolynomial (Fin g) R) p hR) (MvPolynomial (Fin g) (FrobBase R p hR)) :=
    { toLinearMap := (MvPolynomial.pderiv i).toLinearMap.comp eAlg.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' x y := by
        change MvPolynomial.pderiv i (eAlg (x * y)) =
          x • MvPolynomial.pderiv i (eAlg y) + y • MvPolynomial.pderiv i (eAlg x)
        rw [map_mul, Derivation.leibniz, hsmul_eAlg, hsmul_eAlg, smul_eq_mul, smul_eq_mul] }
  let Ψ : Ω[FrobTwist R (MvPolynomial (Fin g) R) p hR ⁄ FrobBase R p hR] →
      (Fin g → MvPolynomial (Fin g) R) :=
    fun ω i ↦ MvPolynomial.map (FrobBase.toRingEquiv (hR := hR)).toRingHom
      ((dCoord i).liftKaehlerDifferential ω)
  have hΨ_Φ : Function.LeftInverse Ψ (frobTwistMvPolyCoordMap R p hR g) := fun f ↦ by
    funext j
    simp only [Ψ, frobTwistMvPolyCoordMap, map_sum, map_smul, hsmul_eAlg,
      Derivation.liftKaehlerDifferential_comp_D]
    have hdX (i : Fin g) : dCoord j ((1 : FrobBase R p hR) ⊗ₜ[R] MvPolynomial.X i) =
        if i = j then 1 else 0 := by
      change MvPolynomial.pderiv j (eAlg ((1 : FrobBase R p hR) ⊗ₜ[R] MvPolynomial.X i)) = _
      rw [frobTwistMvPolyAlgEquiv_tmul_X, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
    simp_rw [hdX, mul_ite, mul_one, mul_zero, apply_ite (MvPolynomial.map _), map_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact eTwist.apply_symm_apply (f j)
  have hΦ_Ψ : Function.RightInverse Ψ (frobTwistMvPolyCoordMap R p hR g) := fun ω ↦ by
    suffices h : ∀ x : FrobTwist R (MvPolynomial (Fin g) R) p hR,
        frobTwistMvPolyCoordMap R p hR g (Ψ (x • ω)) = x • ω by
      simpa [one_smul] using h 1
    have hmem : ω ∈ Submodule.span (FrobTwist R (MvPolynomial (Fin g) R) p hR)
        (Set.range (KaehlerDifferential.D (FrobBase R p hR)
          (FrobTwist R (MvPolynomial (Fin g) R) p hR))) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_
      (fun _ ↦ by
        rw [smul_zero]
        change ∑ i : Fin g, (eTwist.symm (Ψ 0 i)) • _ = 0
        dsimp only [Ψ]; simp only [map_zero, zero_smul, Finset.sum_const_zero])
      (fun ω₁ ω₂ _ _ h₁ h₂ x ↦ by
        have hadd : ∀ i, Ψ (x • (ω₁ + ω₂)) i = Ψ (x • ω₁) i + Ψ (x • ω₂) i := fun i ↦ by
          simp [Ψ, smul_add]
        have hsum : frobTwistMvPolyCoordMap R p hR g (Ψ (x • (ω₁ + ω₂))) =
            frobTwistMvPolyCoordMap R p hR g (Ψ (x • ω₁)) +
              frobTwistMvPolyCoordMap R p hR g (Ψ (x • ω₂)) := by
          simp only [frobTwistMvPolyCoordMap, hadd, map_add, add_smul, Finset.sum_add_distrib]
        rw [hsum, h₁ x, h₂ x, smul_add])
      (fun w _ _ hω x ↦ by rw [← mul_smul]; exact hω (x * w)) hmem
    rintro _ ⟨y, rfl⟩ x
    have hΨ_smul (i : Fin g) :
        Ψ (x • KaehlerDifferential.D _ _ y) i =
          eTwist x * MvPolynomial.map (FrobBase.toRingEquiv (hR := hR)).toRingHom
            (MvPolynomial.pderiv i (eAlg y)) := by
      simp only [Ψ, map_smul, hsmul_eAlg, Derivation.liftKaehlerDifferential_comp_D, map_mul]
      rfl
    have hD_expand :
        KaehlerDifferential.D (FrobBase R p hR) (FrobTwist R (MvPolynomial (Fin g) R) p hR) y =
          ∑ i : Fin g, (eAlg.symm (MvPolynomial.pderiv i (eAlg y))) •
            KaehlerDifferential.D (FrobBase R p hR) (FrobTwist R (MvPolynomial (Fin g) R) p hR)
              ((1 : FrobBase R p hR) ⊗ₜ[R] MvPolynomial.X i) := by
      let q := eAlg y
      have hy : y = eAlg.symm q := (eAlg.symm_apply_apply y).symm
      rw [hy]; simp only [AlgEquiv.apply_symm_apply]
      induction q using MvPolynomial.induction_on with
      | C c =>
        have hC : eAlg.symm (MvPolynomial.C c) = algebraMap (FrobBase R p hR) _ c := by
          apply eAlg.injective; rw [AlgEquiv.apply_symm_apply]
          exact (frobTwistMvPolyAlgEquiv_tmul_one R p hR g c).symm
        rw [hC, Derivation.map_algebraMap]; simp
      | add q₁ q₂ hq₁ hq₂ => simp only [map_add, add_smul, Finset.sum_add_distrib, hq₁, hq₂]
      | mul_X q i hq =>
        have hX : eAlg.symm (MvPolynomial.X i) =
            (1 : FrobBase R p hR) ⊗ₜ[R] MvPolynomial.X i := by
          apply eAlg.injective; rw [AlgEquiv.apply_symm_apply]
          exact (frobTwistMvPolyAlgEquiv_tmul_X R p hR g i).symm
        rw [map_mul, Derivation.leibniz, hq, hX, Finset.smul_sum]
        simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, mul_ite,
          mul_one, mul_zero, map_add, map_mul, add_smul, Finset.sum_add_distrib, hX, smul_smul]
        have hsing : ∑ x : Fin g,
            (eAlg.symm (if i = x then q else 0)) •
              KaehlerDifferential.D (FrobBase R p hR) (FrobTwist R (MvPolynomial (Fin g) R) p hR)
                ((1 : FrobBase R p hR) ⊗ₜ[R] MvPolynomial.X x) =
            eAlg.symm q • KaehlerDifferential.D (FrobBase R p hR)
              (FrobTwist R (MvPolynomial (Fin g) R) p hR)
              ((1 : FrobBase R p hR) ⊗ₜ[R] MvPolynomial.X i) := by
          simp [apply_ite]
        rw [hsing, add_comm]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
    simp only [frobTwistMvPolyCoordMap, hΨ_smul, map_mul]
    rw [hD_expand, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]; congr 1
    rw [eTwist.symm_apply_apply]
    congr 1
    apply eAlg.injective
    rw [AlgEquiv.apply_symm_apply]
    change eAlg (eAlg.symm ((MvPolynomial.mapEquiv (Fin g) (FrobBase.toRingEquiv (hR := hR))).symm
      ((MvPolynomial.mapEquiv (Fin g) (FrobBase.toRingEquiv (hR := hR)))
        (MvPolynomial.pderiv i (eAlg y))))) = MvPolynomial.pderiv i (eAlg y)
    rw [AlgEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]
  exact ⟨hΨ_Φ.injective, hΦ_Ψ.surjective⟩

/-- Under `frobTwistMvPolyRingEquiv`, the relative Frobenius is `MvPolynomial.expand p`. -/
theorem relFrobHom_frobTwistMvPolyRingEquiv_symm (q : MvPolynomial (Fin g) R) :
    relFrobHom R (MvPolynomial (Fin g) R) p hR ((frobTwistMvPolyRingEquiv R p hR g).symm q) =
      MvPolynomial.expand p q := by
  let eTwist := frobTwistMvPolyRingEquiv R p hR g
  induction q using MvPolynomial.induction_on with
  | C r =>
    have hC : eTwist.symm (MvPolynomial.C r) =
        (FrobBase.mk r) ⊗ₜ[R] (1 : MvPolynomial (Fin g) R) := by
      apply eTwist.injective
      rw [RingEquiv.apply_symm_apply]; symm
      change MvPolynomial.map (FrobBase.toRingEquiv (hR := hR)).toRingHom
        (frobTwistMvPolyAlgEquiv R p hR g ((FrobBase.mk r) ⊗ₜ[R] 1)) = MvPolynomial.C r
      rw [frobTwistMvPolyAlgEquiv_tmul_one, MvPolynomial.map_C]; rfl
    rw [hC, relFrobHom_tmul, one_pow, mul_one, MvPolynomial.expand_C]; rfl
  | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X q i hq =>
    have hX : eTwist.symm (MvPolynomial.X i) = (1 : FrobBase R p hR) ⊗ₜ[R] MvPolynomial.X i := by
      apply eTwist.injective
      rw [RingEquiv.apply_symm_apply]; symm
      change MvPolynomial.map (FrobBase.toRingEquiv (hR := hR)).toRingHom
        (frobTwistMvPolyAlgEquiv R p hR g ((1 : FrobBase R p hR) ⊗ₜ[R] MvPolynomial.X i)) = _
      rw [frobTwistMvPolyAlgEquiv_tmul_X, MvPolynomial.map_X]
    rw [map_mul, map_mul, hq, hX, relFrobHom_tmul, map_mul, MvPolynomial.expand_X]
    have h1 : (1 : FrobBase R p hR).val = 1 := map_one (FrobBase.toRingEquiv (hR := hR))
    rw [h1, map_one, one_mul]

end MvPolynomialCartierAux

end Lib.HilbertModularForms.Geometry.RMModuli
