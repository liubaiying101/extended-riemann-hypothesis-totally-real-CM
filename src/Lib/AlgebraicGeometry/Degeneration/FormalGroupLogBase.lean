module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.RingTheory.MvPowerSeries.ImplicitFunction
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Formal Logarithm and Exponential of Commutative Formal Group Laws

Constructs the `g`-dimensional commutative formal group law `CommFormalGroupLaw`, its
Jacobian `jacobian`, invariant differentials `invariantForm`, formal logarithm `formalLog`,
formal exponential `formalExp`, their functional equations (`formalLog_add`, `formalExp_add`),
and the ultrametric nat-cast lower bound `exists_pos_pow_le_norm_natCast`.
-/

@[expose] public section

namespace Lib.AlgebraicGeometry.Degeneration

open MvPowerSeries

/-- In a char-0 ultrametric normed field `K`, `∃ c ∈ (0, 1]` with `c ^ n ≤ ‖(n : K)‖` for `n > 0`. -/
theorem exists_pos_pow_le_norm_natCast {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CharZero K] : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ n : ℕ, 0 < n → c ^ n ≤ ‖(n : K)‖ := by
  have hcop {a b : ℕ} (hab : Nat.Coprime a b) : 1 ≤ max ‖(a : K)‖ ‖(b : K)‖ := by
    have hbez : (1 : K) = (a : K) * (Nat.gcdA a b : K) + (b : K) * (Nat.gcdB a b : K) := by
      exact_mod_cast (hab.gcd_eq_one ▸ Nat.gcd_eq_gcd_ab a b)
    have hle (x : ℕ) (y : ℤ) : ‖(x : K) * (y : K)‖ ≤ ‖(x : K)‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _))
    exact norm_one.symm.trans_le ((hbez ▸ IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hle _ _) (hle _ _)))
  by_cases hp : ∃ p : ℕ, p.Prime ∧ ‖(p : K)‖ < 1
  · rcases hp with ⟨p, hp, hplt⟩
    refine ⟨‖(p : K)‖, norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero), hplt.le, fun n hn ↦ ?_⟩
    induction n using Nat.strong_induction_on with | _ n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd; have hm₀ := Nat.pos_of_mul_pos_left hn
      calc ‖(p : K)‖ ^ (p * m) ≤ ‖(p : K)‖ ^ (m + 1) := pow_le_pow_of_le_one (norm_nonneg _) hplt.le (by nlinarith [hp.two_le])
        _ = ‖(p : K)‖ * ‖(p : K)‖ ^ m := by rw [pow_succ']
        _ ≤ ‖(p : K)‖ * ‖(m : K)‖ := mul_le_mul_of_nonneg_left (ih m (lt_mul_of_one_lt_left hm₀ hp.one_lt) hm₀) (norm_nonneg _)
        _ = ‖((p * m : ℕ) : K)‖ := by rw [Nat.cast_mul, norm_mul]
    · exact (pow_le_one₀ (norm_nonneg _) hplt.le).trans ((le_max_iff.mp (hcop (hp.coprime_iff_not_dvd.mpr hd))).resolve_left (not_le.mpr hplt))
  · push Not at hp; refine ⟨1, zero_lt_one, le_rfl, fun n hn ↦ ?_⟩; rw [one_pow]
    induction n using Nat.strong_induction_on with | _ n ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
    · simp
    · let q := n.minFac; have hq := Nat.minFac_prime hn1.ne'; have hdiv := Nat.minFac_dvd n
      have hmul : (1 : ℝ) ≤ ‖(q : K)‖ * ‖((n / q : ℕ) : K)‖ := by
        simpa using mul_le_mul (hp q hq) (ih (n / q) (Nat.div_lt_self hn hq.one_lt) (Nat.div_pos (Nat.le_of_dvd hn hdiv) hq.pos)) zero_le_one (norm_nonneg _)
      rwa [← norm_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdiv] at hmul

/-- A `g`-dimensional commutative formal group law over a commutative ring `K`. -/
structure CommFormalGroupLaw (K : Type*) [CommRing K] (g : ℕ) where
  toFun : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K
  zero_left : ∀ i, (toFun i).subst (Sum.elim (0 : Fin g → MvPowerSeries (Fin g) K) (fun j ↦ MvPowerSeries.X j)) = MvPowerSeries.X i
  zero_right : ∀ i, (toFun i).subst (Sum.elim (fun j ↦ MvPowerSeries.X j) (0 : Fin g → MvPowerSeries (Fin g) K)) = MvPowerSeries.X i
  comm : ∀ i, (toFun i).subst (Sum.elim (fun j ↦ MvPowerSeries.X (Sum.inr j)) (fun j ↦ MvPowerSeries.X (Sum.inl j))) = toFun i
  assoc : ∀ i,
    (toFun i).subst (Sum.elim (fun j ↦ (toFun j).subst (Sum.elim (fun k ↦ (MvPowerSeries.X (Sum.inl k) :
        MvPowerSeries (Fin g ⊕ (Fin g ⊕ Fin g)) K)) (fun k ↦ MvPowerSeries.X (Sum.inr (Sum.inl k)))))
      (fun j ↦ MvPowerSeries.X (Sum.inr (Sum.inr j)))) =
    (toFun i).subst (Sum.elim (fun j ↦ (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin g ⊕ (Fin g ⊕ Fin g)) K))
      (fun j ↦ (toFun j).subst (Sum.elim (fun k ↦ MvPowerSeries.X (Sum.inr (Sum.inl k))) (fun k ↦ MvPowerSeries.X (Sum.inr (Sum.inr k))))))

namespace CommFormalGroupLaw

section Ring

variable {K : Type*} [CommRing K] {g : ℕ} (F : CommFormalGroupLaw K g)

theorem hasSubst_X0 : HasSubst (Sum.elim X (0 : Fin g → MvPowerSeries (Fin g) K)) := hasSubst_of_constantCoeff_zero (by rintro (s | s) <;> simp)
theorem hasSubst_inl : HasSubst (fun j ↦ (X (Sum.inl j) : MvPowerSeries (Fin g ⊕ Fin g) K)) := hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_X _)
theorem hasSubst_inr : HasSubst (fun j ↦ (X (Sum.inr j) : MvPowerSeries (Fin g ⊕ Fin g) K)) := hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_X _)

theorem constantCoeff_toFun (i : Fin g) : constantCoeff (F.toFun i) = 0 := by
  have h := congrArg constantCoeff (F.zero_left i)
  rwa [constantCoeff_subst_of_constantCoeff_zero (hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)) (by rintro (j | j) <;> simp),
    Algebra.algebraMap_self, RingHom.id_apply, constantCoeff_X] at h

theorem hasSubst_toFun : HasSubst F.toFun := hasSubst_of_constantCoeff_zero F.constantCoeff_toFun

private theorem pderiv_comm_local {σ R : Type*} [CommSemiring R] (i j : σ) (f : MvPowerSeries σ R) : pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  ext α; simp only [coeff_pderiv]; obtain rfl | hij := eq_or_ne i j <;> simp_all [add_right_comm]; ring

private theorem pderiv_subst_single {ι τ R : Type*} [Fintype ι] [CommRing R] {v : ι → MvPowerSeries τ R}
    (hv : HasSubst v) {x : τ} (k : ι) (hk : pderiv x (v k) = 1) (hj : ∀ j ≠ k, pderiv x (v j) = 0) (f : MvPowerSeries ι R) :
    pderiv x (f.subst v) = (pderiv k f).subst v := by
  rw [pderiv_subst hv, Finset.sum_eq_single k (fun j _ h ↦ by simp [hj j h]) (by simp), hk, mul_one]

theorem coeff_subst_X0 (f : MvPowerSeries (Fin g ⊕ Fin g) K) (β : Fin g →₀ ℕ) :
    coeff β (f.subst (Sum.elim X (0 : Fin g → MvPowerSeries (Fin g) K))) = coeff (Finsupp.mapDomain Sum.inl β) f := by
  have hprod (b : Fin g →₀ ℕ) : b.prod (fun s e ↦ (X s : MvPowerSeries (Fin g) K) ^ e) = monomial b 1 := by
    simpa using (monomial_eq (R := K) b (fun _ ↦ 1)).symm
  rw [coeff_subst (hasSubst_X0 (K := K)), finsum_eq_single _ (Finsupp.mapDomain Sum.inl β)]
  · simp [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), hprod β]
  · intro d hd; by_cases hdr : ∃ m : Fin g, d (Sum.inr m) ≠ 0
    · obtain ⟨m, hm⟩ := hdr
      have hp0 : (d.prod fun s e ↦ Sum.elim X (0 : Fin g → MvPowerSeries (Fin g) K) s ^ e) = 0 := by
        rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hm) (by simp [zero_pow hm])
      simp [hp0]
    · push Not at hdr; let d₀ := d.comapDomain Sum.inl Sum.inl_injective.injOn
      have hd₀ := Finsupp.mapDomain_comapDomain Sum.inl Sum.inl_injective d (by rintro (j | j) h; exact ⟨j, rfl⟩; simp_all)
      have hp : (d.prod fun s e ↦ Sum.elim X (0 : Fin g → MvPowerSeries (Fin g) K) s ^ e) = monomial d₀ 1 := by
        rw [← hd₀, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]; exact hprod d₀
      have hne : d₀ ≠ β := fun h ↦ hd (h ▸ hd₀.symm); simp [hp, coeff_monomial, hne.symm]

theorem coeff_single_inl (i k : Fin g) : coeff (Finsupp.single (Sum.inl k : Fin g ⊕ Fin g) 1) (F.toFun i) = if i = k then 1 else 0 := by
  have h := congrArg (coeff (Finsupp.single k 1)) (F.zero_right i)
  rw [coeff_subst_X0, Finsupp.mapDomain_single, coeff_X] at h; simpa [Finsupp.single_eq_single_iff, eq_comm] using h

theorem coeff_single_inr (i k : Fin g) : coeff (Finsupp.single (Sum.inr k : Fin g ⊕ Fin g) 1) (F.toFun i) = if i = k then 1 else 0 := by
  have hsw : HasSubst (Sum.elim (fun j ↦ (X (Sum.inr j) : MvPowerSeries (Fin g ⊕ Fin g) K)) (fun j ↦ X (Sum.inl j))) :=
    hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
  have hc := congrArg (fun f ↦ constantCoeff (pderiv (Sum.inr k) f)) (F.comm i)
  rw [pderiv_subst_single hsw (Sum.inl k) (by simp) (by rintro (j | j) h; exact pderiv_X_of_ne fun e ↦ h (congrArg Sum.inl (Sum.inr.inj e)); exact pderiv_X_of_ne (by simp)),
    constantCoeff_subst_of_constantCoeff_zero hsw (by rintro (j | j) <;> simp), Algebra.algebraMap_self, RingHom.id_apply] at hc
  simpa [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, F.coeff_single_inl] using hc.symm

/-- The Jacobian matrix `J(X)_{i, j} = (∂_{Y_j} F_i)(X, 0)`. -/
noncomputable def jacobian : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g) K) := fun i j ↦ (pderiv (Sum.inr j) (F.toFun i)).subst (Sum.elim X 0)

theorem constantCoeff_jacobian (i j : Fin g) : constantCoeff (F.jacobian i j) = if i = j then 1 else 0 := by
  rw [jacobian, constantCoeff_subst_of_constantCoeff_zero hasSubst_X0 (by rintro (s | s) <;> simp), Algebra.algebraMap_self,
    RingHom.id_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]; simpa using F.coeff_single_inr i j

theorem isUnit_det_jacobian : IsUnit F.jacobian.det := by
  have hm : (constantCoeff : MvPowerSeries (Fin g) K →+* K).mapMatrix F.jacobian = 1 := Matrix.ext fun i j ↦ by simp [constantCoeff_jacobian, Matrix.one_apply]
  rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, hm, Matrix.det_one]; exact isUnit_one

/-- The matrix of invariant differentials `Ω = J⁻¹`. -/
noncomputable def invariantForm : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g) K) := F.jacobian⁻¹
theorem invariantForm_mul_jacobian : F.invariantForm * F.jacobian = 1 := Matrix.nonsing_inv_mul F.jacobian F.isUnit_det_jacobian
theorem jacobian_mul_invariantForm : F.jacobian * F.invariantForm = 1 := Matrix.mul_nonsing_inv F.jacobian F.isUnit_det_jacobian
theorem constantCoeff_invariantForm (i j : Fin g) : constantCoeff (F.invariantForm i j) = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, F.constantCoeff_jacobian] using
    congrArg (fun M : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g) K) ↦ constantCoeff (M i j)) F.invariantForm_mul_jacobian

private theorem subst_X0_inr :
    (fun s ↦ (Sum.elim X (0 : Fin g → MvPowerSeries (Fin g) K) s).subst (fun r ↦ (X (Sum.inr r) : MvPowerSeries (Fin g ⊕ Fin g) K))) =
      Sum.elim (fun r ↦ (X (Sum.inr r) : MvPowerSeries (Fin g ⊕ Fin g) K)) 0 := by
  ext1 s; rcases s with r | r
  · simp [subst_X (hasSubst_inr (K := K))]
  · dsimp; rw [← substAlgHom_apply (hasSubst_inr (K := K)), map_zero]

private theorem jacobian_subst_toFun (i k : Fin g) :
    (F.jacobian i k).subst F.toFun = ∑ j, pderiv (Sum.inr j) (F.toFun i) * (F.jacobian j k).subst (fun r ↦ (X (Sum.inr r) : MvPowerSeries (Fin g ⊕ Fin g) K)) := by
  let u₁ : Fin g ⊕ Fin g → MvPowerSeries (Fin g ⊕ (Fin g ⊕ Fin g)) K := Sum.elim (fun r ↦ X (Sum.inl r)) (fun r ↦ X (Sum.inr (Sum.inl r)))
  let u₂ : Fin g ⊕ Fin g → MvPowerSeries (Fin g ⊕ (Fin g ⊕ Fin g)) K := Sum.elim (fun r ↦ X (Sum.inr (Sum.inl r))) (fun r ↦ X (Sum.inr (Sum.inr r)))
  let a₁ := Sum.elim (fun j ↦ (F.toFun j).subst u₁) (fun j ↦ (X (Sum.inr (Sum.inr j)) : MvPowerSeries (Fin g ⊕ (Fin g ⊕ Fin g)) K))
  let a₂ := Sum.elim (fun j ↦ (X (Sum.inl j) : MvPowerSeries (Fin g ⊕ (Fin g ⊕ Fin g)) K)) (fun j ↦ (F.toFun j).subst u₂)
  let z : Fin g ⊕ (Fin g ⊕ Fin g) → MvPowerSeries (Fin g ⊕ Fin g) K := Sum.elim (fun r ↦ X (Sum.inl r)) (Sum.elim (fun r ↦ X (Sum.inr r)) (0 : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K))
  have hu₁ : HasSubst u₁ := hasSubst_of_constantCoeff_zero (by rintro (r | r) <;> simp [u₁])
  have hu₂ : HasSubst u₂ := hasSubst_of_constantCoeff_zero (by rintro (r | r) <;> simp [u₂])
  have ha₁ : HasSubst a₁ := hasSubst_of_constantCoeff_zero (by rintro (j | j); exact constantCoeff_subst_eq_zero hu₁ (by rintro (r | r) <;> simp [u₁]) (F.constantCoeff_toFun j); simp [a₁])
  have ha₂ : HasSubst a₂ := hasSubst_of_constantCoeff_zero (by rintro (j | j); simp [a₂]; exact constantCoeff_subst_eq_zero hu₂ (by rintro (r | r) <;> simp [u₂]) (F.constantCoeff_toFun j))
  have hz : HasSubst z := hasSubst_of_constantCoeff_zero (by rintro (r | r | r) <;> simp [z])
  have hzu₁ : (fun s ↦ (u₁ s).subst z) = X := funext (by rintro (r | r) <;> simp [u₁, z, hz])
  have hzu₂ : (fun s ↦ (u₂ s).subst z) = Sum.elim (fun r ↦ (X (Sum.inr r) : MvPowerSeries (Fin g ⊕ Fin g) K)) 0 := funext (by rintro (r | r) <;> simp [u₂, z, hz])
  have hF_inr (j : Fin g) : (F.toFun j).subst (Sum.elim (fun r ↦ (X (Sum.inr r) : MvPowerSeries (Fin g ⊕ Fin g) K)) 0) = X (Sum.inr j) := by
    rw [← subst_X0_inr, ← subst_comp_subst_apply (hasSubst_X0 (K := K)) hasSubst_inr, F.zero_right j, subst_X hasSubst_inr]
  have hassoc := congrArg (fun f ↦ (pderiv (Sum.inr (Sum.inr k)) f).subst z) (F.assoc i)
  have h1 (j : Fin g) : pderiv (Sum.inr (Sum.inr k)) ((F.toFun j).subst u₁) = 0 := by
    rw [pderiv_subst hu₁]; exact Finset.sum_eq_zero fun s _ ↦ by rcases s with r | r <;> simp [u₁, pderiv_X_of_ne]
  rw [pderiv_subst_single ha₁ (Sum.inr k) (by simp [a₁]) (by rintro (j | j) h; simp [a₁, h1 j]; exact pderiv_X_of_ne fun e ↦ h (congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj e)))),
    subst_comp_subst_apply ha₁ hz] at hassoc
  have hlhs : (pderiv (Sum.inr k) (F.toFun i)).subst (fun s ↦ (a₁ s).subst z) = (F.jacobian i k).subst F.toFun := by
    rw [jacobian, subst_comp_subst_apply (hasSubst_X0 (K := K)) F.hasSubst_toFun]; congr 1; funext s; rcases s with j | j
    · simp [a₁, subst_comp_subst_apply hu₁ hz, hzu₁, subst_self, F.hasSubst_toFun]
    · dsimp [a₁]; rw [subst_X hz]; dsimp [z]; rw [← substAlgHom_apply F.hasSubst_toFun, map_zero]
  rw [hlhs, pderiv_subst ha₂, ← substAlgHom_apply hz, map_sum, Fintype.sum_sum_type,
    Finset.sum_eq_zero (fun j _ ↦ by dsimp only [a₂]; rw [Sum.elim_inl, pderiv_X_of_ne (by simp), mul_zero, map_zero]), zero_add] at hassoc
  refine hassoc.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  have h2 : pderiv (Sum.inr (Sum.inr k)) ((F.toFun j).subst u₂) = (pderiv (Sum.inr k) (F.toFun j)).subst u₂ :=
    pderiv_subst_single hu₂ (Sum.inr k) (by simp [u₂]) (by rintro (r | r) h; exact pderiv_X_of_ne (by simp); exact pderiv_X_of_ne fun e ↦ h (congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj e)))) _
  have ha₂z : (fun s ↦ (a₂ s).subst z) = X := funext (by rintro (r | r); simp [a₂, z, hz]; dsimp only [a₂]; rw [Sum.elim_inr, subst_comp_subst_apply hu₂ hz, hzu₂, hF_inr])
  have hj : (F.jacobian j k).subst (fun r ↦ X (Sum.inr r)) = (pderiv (Sum.inr k) (F.toFun j)).subst (Sum.elim (fun r ↦ (X (Sum.inr r) : MvPowerSeries (Fin g ⊕ Fin g) K)) 0) := by
    rw [jacobian, subst_comp_subst_apply (hasSubst_X0 (K := K)) hasSubst_inr, subst_X0_inr]
  rw [map_mul, substAlgHom_apply, substAlgHom_apply, subst_comp_subst_apply ha₂ hz, ha₂z, subst_self, id_eq]
  dsimp only [a₂]; rw [Sum.elim_inr, h2, subst_comp_subst_apply hu₂ hz, hzu₂, ← hj]

private theorem invariantForm_subst_toFun (i m : Fin g) :
    ∑ r, (F.invariantForm i r).subst F.toFun * pderiv (Sum.inr m) (F.toFun r) = (F.invariantForm i m).subst (fun r ↦ X (Sum.inr r)) := by
  let D : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g ⊕ Fin g) K) := fun r j ↦ pderiv (Sum.inr j) (F.toFun r)
  let JF := (substAlgHom F.hasSubst_toFun).mapMatrix F.jacobian
  let JY := (substAlgHom (hasSubst_inr (K := K))).mapMatrix F.jacobian
  let ΩF := (substAlgHom F.hasSubst_toFun).mapMatrix F.invariantForm
  let ΩY := (substAlgHom (hasSubst_inr (K := K))).mapMatrix F.invariantForm
  have hJF : JF = D * JY := Matrix.ext fun r k ↦ by rw [Matrix.mul_apply]; dsimp [JF, D, JY, RingHom.mapMatrix_apply]; simpa [substAlgHom_apply] using F.jacobian_subst_toFun r k
  have hΩJ : ΩF * JF = 1 := by rw [← map_mul (substAlgHom F.hasSubst_toFun).mapMatrix, F.invariantForm_mul_jacobian, map_one]
  have hJYΩ : JY * ΩY = 1 := by rw [← map_mul (substAlgHom (hasSubst_inr (K := K))).mapMatrix, F.jacobian_mul_invariantForm, map_one]
  have h : ΩF * D = ΩY := by rw [← Matrix.mul_one (ΩF * D), ← hJYΩ, ← Matrix.mul_assoc, Matrix.mul_assoc ΩF D JY, ← hJF, hΩJ, Matrix.one_mul]
  have hm := congrFun (congrFun h i) m; rw [Matrix.mul_apply] at hm; simpa [ΩF, D, ΩY, RingHom.mapMatrix_apply, substAlgHom_apply] using hm

private theorem pderiv_invariantForm_comm (i a b : Fin g) : pderiv a (F.invariantForm i b) = pderiv b (F.invariantForm i a) := by
  have h_const_sym (m n : Fin g) : constantCoeff (pderiv n (F.invariantForm i m)) = constantCoeff (pderiv m (F.invariantForm i n)) := by
    have h1 (p q : Fin g) : constantCoeff (pderiv p (F.invariantForm i q)) = -constantCoeff (pderiv p (F.jacobian i q)) := by
      have hm := congrArg (fun M : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g) K) ↦ constantCoeff (pderiv p (M i q))) F.invariantForm_mul_jacobian
      have hl : constantCoeff (pderiv p ((1 : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g) K)) i q)) = 0 := by rw [Matrix.one_apply]; split_ifs <;> simp
      rw [hl] at hm; simp only [Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, F.constantCoeff_invariantForm,
        F.constantCoeff_jacobian, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, reduceIte] at hm
      exact eq_neg_of_add_eq_zero_right hm
    have h2 (p q : Fin g) : constantCoeff (pderiv p (F.jacobian i q)) = coeff (Finsupp.single (Sum.inl p) 1 + Finsupp.single (Sum.inr q) 1) (F.toFun i) := by
      rw [jacobian, pderiv_subst_single hasSubst_X0 (Sum.inl p) (by simp) (by rintro (j | j) h; exact pderiv_X_of_ne fun e ↦ h (congrArg Sum.inl e); dsimp; simp),
        constantCoeff_subst_of_constantCoeff_zero hasSubst_X0 (by rintro (s | s) <;> simp), Algebra.algebraMap_self, RingHom.id_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, coeff_pderiv]; simp
    have hsw : HasSubst (Sum.elim (fun j ↦ (X (Sum.inr j) : MvPowerSeries (Fin g ⊕ Fin g) K)) (fun j ↦ X (Sum.inl j))) := hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
    have hc := congrArg (fun f ↦ constantCoeff (pderiv (Sum.inl n) (pderiv (Sum.inr m) f))) (F.comm i)
    rw [pderiv_subst_single hsw (Sum.inl m) (by simp) (by rintro (j | j) h; exact pderiv_X_of_ne fun e ↦ h (congrArg Sum.inl (Sum.inr.inj e)); exact pderiv_X_of_ne (by simp)),
      pderiv_subst_single hsw (Sum.inr n) (by simp) (by rintro (j | j) h; exact pderiv_X_of_ne (by simp); exact pderiv_X_of_ne fun e ↦ h (congrArg Sum.inr (Sum.inl.inj e))),
      constantCoeff_subst_of_constantCoeff_zero hsw (by rintro (j | j) <;> simp), Algebra.algebraMap_self, RingHom.id_apply,
      ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv] at hc
    rw [h1 m n, h1 n m, h2 m n, h2 n m]; simpa [add_comm, Finsupp.single_apply] using hc.symm
  have hdiff (m n : Fin g) :
      ∑ r, (∑ s, pderiv s (F.invariantForm i r) * F.jacobian s n) * F.jacobian r m +
        ∑ r, F.invariantForm i r * (pderiv (Sum.inr n) (pderiv (Sum.inr m) (F.toFun r))).subst (Sum.elim X 0) = C (constantCoeff (pderiv n (F.invariantForm i m))) := by
    have h := congrArg (fun f ↦ substAlgHom (hasSubst_X0 (K := K)) (pderiv (Sum.inr n) f)) (F.invariantForm_subst_toFun i m)
    have hF0 : (fun s ↦ (F.toFun s).subst (Sum.elim X 0)) = X := funext F.zero_right
    have hpinv (r : Fin g) : substAlgHom (hasSubst_X0 (K := K)) (pderiv (Sum.inr n) ((F.invariantForm i r).subst F.toFun)) = ∑ s, pderiv s (F.invariantForm i r) * F.jacobian s n := by
      rw [pderiv_subst F.hasSubst_toFun, map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_mul, substAlgHom_apply, substAlgHom_apply, subst_comp_subst_apply F.hasSubst_toFun hasSubst_X0, hF0, subst_self, id_eq]; rfl
    have hrhs : substAlgHom (hasSubst_X0 (K := K)) (pderiv (Sum.inr n) ((F.invariantForm i m).subst (fun r ↦ (X (Sum.inr r) : MvPowerSeries (Fin g ⊕ Fin g) K)))) =
        C (constantCoeff (pderiv n (F.invariantForm i m))) := by
      rw [pderiv_subst_single hasSubst_inr n (by simp) (fun j hj ↦ pderiv_X_of_ne fun e ↦ hj (Sum.inr.inj e)), substAlgHom_apply, subst_comp_subst_apply hasSubst_inr hasSubst_X0]
      have h0 : (fun s ↦ (X (Sum.inr s) : MvPowerSeries (Fin g ⊕ Fin g) K).subst (Sum.elim X 0)) = 0 := funext fun _ ↦ by rw [subst_X (hasSubst_X0 (K := K)), Sum.elim_inr]
      rw [h0, subst_zero_eq_C_constantCoeff]; simp
    rw [map_sum, map_sum] at h
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hpinv, substAlgHom_apply, subst_comp_subst_apply F.hasSubst_toFun hasSubst_X0, hF0, subst_self, id_eq, jacobian, hrhs, Finset.sum_add_distrib] at h
    rw [add_comm] at h; convert h using 2; refine Finset.sum_congr rfl fun r _ ↦ by simp only [jacobian]; ring
  have hzero (m n : Fin g) : ∑ r, ∑ s, (pderiv s (F.invariantForm i r) - pderiv r (F.invariantForm i s)) * F.jacobian s n * F.jacobian r m = 0 := by
    have hm := hdiff m n; have hn := hdiff n m
    have h2 : ∑ r, F.invariantForm i r * (pderiv (Sum.inr n) (pderiv (Sum.inr m) (F.toFun r))).subst (Sum.elim X 0) =
        ∑ r, F.invariantForm i r * (pderiv (Sum.inr m) (pderiv (Sum.inr n) (F.toFun r))).subst (Sum.elim X 0) := Finset.sum_congr rfl fun r _ ↦ by rw [pderiv_comm_local]
    rw [h_const_sym m n, ← hn, h2] at hm
    have hsub := sub_eq_zero.mpr hm; simp_rw [add_sub_add_right_eq_sub] at hsub
    refine Eq.trans ?_ hsub; simp_rw [Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
    congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  let C : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g) K) := fun r s ↦ pderiv s (F.invariantForm i r) - pderiv r (F.invariantForm i s)
  have hM : F.jacobian.transpose * C * F.jacobian = 0 := Matrix.ext fun m n ↦ by
    rw [Matrix.zero_apply, ← hzero m n, Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by dsimp [C]; ring
  have hT : F.invariantForm.transpose * F.jacobian.transpose = 1 := by rw [← Matrix.transpose_mul, F.jacobian_mul_invariantForm, Matrix.transpose_one]
  have hC0 : C = 0 := calc C = (F.invariantForm.transpose * F.jacobian.transpose) * C * (F.jacobian * F.invariantForm) := by rw [hT, F.jacobian_mul_invariantForm, Matrix.one_mul, Matrix.mul_one]
    _ = F.invariantForm.transpose * (F.jacobian.transpose * C * F.jacobian) * F.invariantForm := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hM, Matrix.mul_zero, Matrix.zero_mul]
  exact sub_eq_zero.mp (congrFun (congrFun hC0 b) a)

end Ring

section Field

variable {K : Type*} [Field K] [CharZero K] {g : ℕ} (F : CommFormalGroupLaw K g)

/-- The formal logarithm of `F`, defined by radial integration of `Ω i j`. -/
noncomputable def formalLog : Fin g → MvPowerSeries (Fin g) K :=
  fun i α ↦ if α = 0 then 0 else ((α.degree : K)⁻¹) * coeff α (∑ j, F.invariantForm i j * X j)

omit [CharZero K] in
theorem formalLog_constantCoeff (i : Fin g) : constantCoeff (F.formalLog i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [formalLog, coeff_apply]

private theorem coeff_sum_X_mul_pderiv {σ R : Type*} [Fintype σ] [CommSemiring R] (f : MvPowerSeries σ R) (α : σ →₀ ℕ) :
    coeff α (∑ k, X k * pderiv k f) = (α.degree : R) * coeff α f := by
  classical
  rw [map_sum]
  have hterm (k : σ) : coeff α (X k * pderiv k f) = (α k : R) * coeff α f := by
    by_cases hk : α k = 0
    · simp [X, coeff_monomial_mul, hk]
    · obtain ⟨β, rfl⟩ : ∃ β, α = β + Finsupp.single k 1 := ⟨α - Finsupp.single k 1, (Finsupp.sub_add_single_one_cancel hk).symm⟩
      simp [X, add_comm β, coeff_add_monomial_mul, coeff_pderiv]; ring
  have hdeg : α.degree = ∑ k, α k := Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)
  simp_rw [hterm, ← Finset.sum_mul, hdeg, Nat.cast_sum]

theorem pderiv_formalLog (i k : Fin g) : pderiv k (F.formalLog i) = F.invariantForm i k := by
  have heuler : ∑ j, X j * pderiv j (F.formalLog i) = ∑ j, F.invariantForm i j * X j := by
    ext α; rw [coeff_sum_X_mul_pderiv]
    by_cases hα : α = 0
    · subst hα; simp [map_sum, coeff_zero_eq_constantCoeff_apply]
    · obtain ⟨m, hm⟩ := Finsupp.ne_iff.mp hα
      have hdeg : α.degree ≠ 0 := by
        have h : α.degree = ∑ j, α j := Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)
        rw [h]; exact Nat.ne_of_gt (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨m, Finset.mem_univ m, Nat.pos_of_ne_zero hm⟩)
      change (α.degree : K) * (if α = 0 then 0 else ((α.degree : K)⁻¹) * coeff α (∑ j, F.invariantForm i j * X j)) = coeff α (∑ j, F.invariantForm i j * X j)
      simp [hα, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hdeg : (α.degree : K) ≠ 0)]
  have hdiff := congrArg (pderiv k) heuler; simp only [map_sum, Derivation.leibniz, smul_eq_mul, pderiv_X] at hdiff
  let e : Fin g → MvPowerSeries (Fin g) K := Pi.single k 1
  have hL : ∑ j, (X j * pderiv k (pderiv j (F.formalLog i)) + pderiv j (F.formalLog i) * e j) = pderiv k (F.formalLog i) + ∑ j, X j * pderiv j (pderiv k (F.formalLog i)) := by
    simp_rw [e, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, reduceIte, add_comm, pderiv_comm_local]
  have hR : ∑ j, (F.invariantForm i j * e j + X j * pderiv k (F.invariantForm i j)) = F.invariantForm i k + ∑ j, X j * pderiv j (F.invariantForm i k) := by
    simp only [e, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, reduceIte, F.pderiv_invariantForm_comm i k]
  rw [hL, hR] at hdiff
  have hD : (pderiv k (F.formalLog i) - F.invariantForm i k) + ∑ j, X j * pderiv j (pderiv k (F.formalLog i) - F.invariantForm i k) = 0 := by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]; linear_combination hdiff
  apply sub_eq_zero.mp; ext α; have hα := congrArg (coeff α) hD; rw [map_add, coeff_sum_X_mul_pderiv, map_zero] at hα
  exact (mul_eq_zero.mp (show ((α.degree + 1 : ℕ) : K) * coeff α (pderiv k (F.formalLog i) - F.invariantForm i k) = 0 by push_cast; linear_combination hα)).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

theorem formalLog_add (i : Fin g) :
    (F.formalLog i).subst F.toFun = (F.formalLog i).subst (fun r ↦ X (Sum.inl r)) + (F.formalLog i).subst (fun r ↦ X (Sum.inr r)) := by
  let H : MvPowerSeries (Fin g ⊕ Fin g) K := (F.formalLog i).subst F.toFun - ((F.formalLog i).subst (fun r ↦ X (Sum.inl r)) + (F.formalLog i).subst (fun r ↦ X (Sum.inr r)))
  have hpderiv (m : Fin g) : pderiv (Sum.inr m) H = 0 := by
    simp only [H, map_sub, map_add, pderiv_subst F.hasSubst_toFun, pderiv_subst (hasSubst_inl (K := K)), pderiv_subst (hasSubst_inr (K := K)), F.pderiv_formalLog, F.invariantForm_subst_toFun]
    rw [Finset.sum_eq_zero (fun j _ ↦ by simp [pderiv_X_of_ne]), Finset.sum_eq_single m (fun j _ hj ↦ by simp [pderiv_X_of_ne fun e ↦ hj (Sum.inr.inj e)]) (by simp), pderiv_X, Pi.single_eq_same, mul_one, zero_add, sub_self]
  have hH0 : H.subst (Sum.elim X (0 : Fin g → MvPowerSeries (Fin g) K)) = 0 := by
    have hL0 : (fun s ↦ (X (Sum.inl s) : MvPowerSeries (Fin g ⊕ Fin g) K).subst (Sum.elim X (0 : Fin g → MvPowerSeries (Fin g) K))) = X := funext fun _ ↦ by simp [hasSubst_X0]
    have hR0 : (fun s ↦ (X (Sum.inr s) : MvPowerSeries (Fin g ⊕ Fin g) K).subst (Sum.elim X (0 : Fin g → MvPowerSeries (Fin g) K))) = 0 := funext fun _ ↦ by simp [hasSubst_X0]
    rw [← substAlgHom_apply hasSubst_X0]
    simp only [H, map_sub, map_add, substAlgHom_apply, subst_comp_subst_apply F.hasSubst_toFun hasSubst_X0, subst_comp_subst_apply (hasSubst_inl (K := K)) hasSubst_X0,
      subst_comp_subst_apply (hasSubst_inr (K := K)) hasSubst_X0, funext F.zero_right, hL0, hR0, subst_self, id_eq, subst_zero_eq_C_constantCoeff, F.formalLog_constantCoeff, map_zero, add_zero, sub_self]
  apply sub_eq_zero.mp; ext α; rw [map_zero]; change coeff α H = 0
  by_cases hm : ∃ m : Fin g, α (Sum.inr m) ≠ 0
  · obtain ⟨m, hm⟩ := hm; have h1 := congrArg (coeff (α - Finsupp.single (Sum.inr m) 1)) (hpderiv m)
    rw [map_zero, coeff_pderiv, Finsupp.sub_add_single_one_cancel hm, Finsupp.tsub_apply, Finsupp.single_eq_same] at h1
    exact (mul_eq_zero.mp h1).resolve_right (by have : α (Sum.inr m) - 1 + 1 = α (Sum.inr m) := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm); exact_mod_cast (this ▸ hm))
  · push Not at hm; have hαβ := Finsupp.mapDomain_comapDomain Sum.inl Sum.inl_injective α (by rintro (j | j) h; exact ⟨j, rfl⟩; simp_all)
    have hsub := congrArg (coeff (α.comapDomain Sum.inl Sum.inl_injective.injOn)) hH0; rw [coeff_subst_X0, hαβ] at hsub; simpa using hsub

theorem two_le_order_formalLog_sub_X (i : Fin g) : 2 ≤ (F.formalLog i - X i).order := by
  rw [show (2 : ℕ∞) = 1 + 1 from rfl, succ_le_order_iff]
  refine ⟨by simp [F.formalLog_constantCoeff], fun k ↦ one_le_order_iff_constCoeff_eq_zero.mpr ?_⟩
  rw [map_sub, map_sub, pderiv_formalLog, F.constantCoeff_invariantForm, pderiv_X]; by_cases h : i = k <;> simp [h]

/-- The formal exponential of `F`, defined as the unique formal inverse of `formalLog`. -/
noncomputable def formalExp : Fin g → MvPowerSeries (Fin g) K :=
  (existsUnique_subst_eq_of_two_le_order_sub_X F.formalLog F.two_le_order_formalLog_sub_X X constantCoeff_X).choose.val

theorem formalExp_constantCoeff (i : Fin g) : constantCoeff (F.formalExp i) = 0 :=
  (existsUnique_subst_eq_of_two_le_order_sub_X F.formalLog F.two_le_order_formalLog_sub_X X constantCoeff_X).choose.prop i

theorem hasSubst_formalExp : HasSubst F.formalExp := hasSubst_of_constantCoeff_zero F.formalExp_constantCoeff

theorem formalLog_subst_formalExp (i : Fin g) : (F.formalLog i).subst F.formalExp = X i := by
  simpa only [substAlgHom_apply, formalExp] using
    (existsUnique_subst_eq_of_two_le_order_sub_X F.formalLog F.two_le_order_formalLog_sub_X X constantCoeff_X).choose_spec.1 i

theorem formalExp_subst_formalLog (i : Fin g) : (F.formalExp i).subst F.formalLog = X i :=
  subst_eq_X_of_subst_eq_X F.formalLog F.two_le_order_formalLog_sub_X F.formalExp_constantCoeff F.formalLog_subst_formalExp i

theorem formalExp_add (i : Fin g) :
    (F.toFun i).subst (Sum.elim (fun r ↦ (F.formalExp r).subst (fun k ↦ X (Sum.inl k))) (fun r ↦ (F.formalExp r).subst (fun k ↦ X (Sum.inr k)))) =
      (F.formalExp i).subst (fun k ↦ (X (Sum.inl k) + X (Sum.inr k) : MvPowerSeries (Fin g ⊕ Fin g) K)) := by
  let eL := fun r ↦ (F.formalExp r).subst (fun k ↦ (X (Sum.inl k) : MvPowerSeries (Fin g ⊕ Fin g) K))
  let eR := fun r ↦ (F.formalExp r).subst (fun k ↦ (X (Sum.inr k) : MvPowerSeries (Fin g ⊕ Fin g) K))
  have heL0 (r : Fin g) : constantCoeff (eL r) = 0 := constantCoeff_subst_eq_zero hasSubst_inl (fun _ ↦ constantCoeff_X _) (F.formalExp_constantCoeff r)
  have heR0 (r : Fin g) : constantCoeff (eR r) = 0 := constantCoeff_subst_eq_zero hasSubst_inr (fun _ ↦ constantCoeff_X _) (F.formalExp_constantCoeff r)
  have heLR : HasSubst (Sum.elim eL eR) := hasSubst_of_constantCoeff_zero (by rintro (r | r) <;> simp [heL0, heR0])
  let A : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K := fun j ↦ (F.toFun j).subst (Sum.elim eL eR)
  have hA : HasSubst A := hasSubst_of_constantCoeff_zero fun j ↦ constantCoeff_subst_eq_zero heLR (by rintro (r | r) <;> simp [heL0, heR0]) (F.constantCoeff_toFun j)
  have hA_eq (j : Fin g) : (F.formalLog j).subst A = X (Sum.inl j) + X (Sum.inr j) := by
    rw [← subst_comp_subst_apply F.hasSubst_toFun heLR, F.formalLog_add j, subst_add heLR,
      subst_comp_subst_apply hasSubst_inl heLR, subst_comp_subst_apply hasSubst_inr heLR]
    have hl : (fun s ↦ (X (Sum.inl s) : MvPowerSeries (Fin g ⊕ Fin g) K).subst (Sum.elim eL eR)) = eL := funext fun _ ↦ by simp [heLR]
    have hr : (fun s ↦ (X (Sum.inr s) : MvPowerSeries (Fin g ⊕ Fin g) K).subst (Sum.elim eL eR)) = eR := funext fun _ ↦ by simp [heLR]
    rw [hl, hr, ← subst_comp_subst_apply F.hasSubst_formalExp hasSubst_inl, ← subst_comp_subst_apply F.hasSubst_formalExp hasSubst_inr,
      F.formalLog_subst_formalExp, subst_X hasSubst_inl, subst_X hasSubst_inr]
  have hL : HasSubst F.formalLog := hasSubst_of_constantCoeff_zero F.formalLog_constantCoeff
  calc A i = (X i).subst A := (subst_X hA i).symm
    _ = ((F.formalExp i).subst F.formalLog).subst A := by rw [F.formalExp_subst_formalLog]
    _ = (F.formalExp i).subst (fun j ↦ (F.formalLog j).subst A) := subst_comp_subst_apply hL hA _
    _ = (F.formalExp i).subst (fun k ↦ X (Sum.inl k) + X (Sum.inr k)) := by simp_rw [hA_eq]

end Field

end CommFormalGroupLaw

end Lib.AlgebraicGeometry.Degeneration
