module

public import Lib.HilbertGalois.BaseChange.BaseChangeQuatDefs
public import Lib.HilbertGalois.Interface.QuaternionJL
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Auxiliary local and base-change quaternion order lemmas

Auxiliary results for `QuatBaseChangeOrder`:
* `quat_trace_eq_two_re`: `trace (φ_u x) = 2 * x.re` under any local matrix splitting `φ_u`;
* `localOrder_eq_matInt_of_isMaximalCompactAt`: at any place `u` where `K ≤ adelicOrderUnits 𝒪` is
  maximal compact, `D.localOrder 𝒪 u = φ_u⁻¹(M₂(𝓞_u))`;
* `exists_baseChange_suborder`: constructs a global `𝓞_L`-order `𝒪₀` in `baseChangeQuat D L`
  whose local order lies inside `(baseChangeFinSplit D rfl (φ (w.below F)))⁻¹(M₂(𝓞_w))` at every
  finite place `w` of `L`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section BaseChangeOrderAux

variable {F L : Type} [Field F] [NumberField F]

/-- Under any `F_u`-algebra isomorphism `φ_u : D_u ≃ₐ M₂(F_u)`, the matrix trace equals the
reduced trace `2 * x.re`. -/
theorem quat_trace_eq_two_re (D : QuatAlg F) (u : New.FinPlace F)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (x : D.atFinPlace u) : (φ_u x).trace = 2 * x.re := by
  have hch (M : Matrix (Fin 2) (Fin 2) (New.LocField u)) : M * M = M.trace • M - M.det • 1 :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have htr_zero (q : D.atFinPlace u) (hq_im : q ≠ algebraMap (New.LocField u) (D.atFinPlace u) q.re)
      (c : New.LocField u) (hq2 : q * q = algebraMap (New.LocField u) (D.atFinPlace u) c) : (φ_u q).trace = 0 := by
    by_contra hne
    have hM2 : φ_u q * φ_u q = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) := by
      rw [← map_mul, hq2, φ_u.commutes, Algebra.algebraMap_eq_smul_one]
    let s : New.LocField u := (φ_u q).trace⁻¹ * ((φ_u q).det + c)
    have hsmul : (φ_u q).trace • φ_u q = ((φ_u q).det + c) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) := by
      have h1 := hch (φ_u q); rw [hM2] at h1
      calc (φ_u q).trace • φ_u q = (φ_u q).trace • φ_u q - (φ_u q).det • 1 + (φ_u q).det • 1 := by abel
        _ = ((φ_u q).det + c) • 1 := by rw [← h1, add_comm, add_smul]
    have hq_sc : φ_u q = s • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) := by
      rw [← one_smul (New.LocField u) (φ_u q), ← inv_mul_cancel₀ hne, mul_smul, hsmul, smul_smul]
    have hq_alg : q = algebraMap (New.LocField u) (D.atFinPlace u) s :=
      φ_u.injective (by rw [hq_sc, φ_u.commutes, Algebra.algebraMap_eq_smul_one])
    exact hq_im (by rwa [← (by simpa using congrArg QuaternionAlgebra.re hq_alg : q.re = s)] at hq_alg)
  have hI : (φ_u quatUnitI).trace = 0 := htr_zero quatUnitI (fun h ↦ by simpa [quatUnitI] using congrArg QuaternionAlgebra.imI h)
    (algebraMap F (New.LocField u) D.a) (by ext <;> simp [quatUnitI])
  have hJ : (φ_u quatUnitJ).trace = 0 := htr_zero quatUnitJ (fun h ↦ by simpa [quatUnitJ] using congrArg QuaternionAlgebra.imJ h)
    (algebraMap F (New.LocField u) D.b) (by ext <;> simp [quatUnitJ])
  have hK : (φ_u quatUnitK).trace = 0 := htr_zero quatUnitK (fun h ↦ by simpa [quatUnitK] using congrArg QuaternionAlgebra.imK h)
    (-(algebraMap F (New.LocField u) D.a * algebraMap F (New.LocField u) D.b)) (by ext <;> simp [quatUnitK])
  have h1 : (φ_u 1).trace = 2 := by rw [map_one]; simp [Matrix.trace]
  have hdec := congrArg (fun z ↦ (φ_u z).trace) (quat_decomp x)
  simp only [map_add, map_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, h1, hI, hJ, hK, mul_zero, add_zero] at hdec
  rw [hdec]; ring

/-- If `K ≤ D.adelicOrderUnits 𝒪` is maximal compact at `u` under `φ_u`, then `D.localOrder 𝒪 u`
is exactly the preimage of `M₂(𝓞_u)` under `φ_u`. -/
theorem localOrder_eq_matInt_of_isMaximalCompactAt (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (K : Subgroup D.QuatAdelic) (u : New.FinPlace F)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (hK_le : K ≤ D.adelicOrderUnits 𝒪) (hmax : IsMaximalCompactAt D K u φ_u) :
    ∀ y : D.atFinPlace u, y ∈ D.localOrder 𝒪 u ↔
      ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u),
        M.map (algebraMap (New.LocInt u) (New.LocField u)) = φ_u y := by
  classical
  let f : New.LocInt u →+* New.LocField u := algebraMap (New.LocInt u) (New.LocField u)
  have hGL_mem (g : GL (Fin 2) (New.LocInt u)) :
      φ_u.symm ((Matrix.GeneralLinearGroup.map f g : GL (Fin 2) (New.LocField u)) :
        Matrix (Fin 2) (Fin 2) (New.LocField u)) ∈ D.localOrder 𝒪 u := by
    have hk := (hK_le (hmax.1 g) u).1
    have hev : ((D.evalAt u (D.singleQuatUnit u (Units.map φ_u.symm.toMonoidHom
        (Matrix.GeneralLinearGroup.map f g))) : (D.atFinPlace u)ˣ) : D.atFinPlace u) =
        φ_u.symm ((Matrix.GeneralLinearGroup.map f g : GL (Fin 2) (New.LocField u)) :
          Matrix (Fin 2) (Fin 2) (New.LocField u)) :=
      QuaternionAlgebra.ext (by change (1 + New.singleAdele u (_ - 1)) u = _; simp)
        (by change New.singleAdele u _ u = _; simp) (by change New.singleAdele u _ u = _; simp) (by change New.singleAdele u _ u = _; simp)
    rwa [hev] at hk
  have hE_sub (e : GL (Fin 2) (New.LocInt u)) (r c : Fin 2)
      (hd : (Matrix.GeneralLinearGroup.map f e : Matrix (Fin 2) (Fin 2) (New.LocField u)) - 1 = matUnit (New.LocField u) r c) :
      φ_u.symm (matUnit (New.LocField u) r c) ∈ D.localOrder 𝒪 u := by
    have h := Subring.sub_mem _ (hGL_mem e) (Subring.one_mem _); rwa [← map_one φ_u.symm, ← map_sub, hd] at h
  have hE01 := hE_sub ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩ 0 1
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [matUnit])
  have hE10 := hE_sub ⟨!![1, 0; 1, 1], !![1, 0; -1, 1],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩ 1 0
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [matUnit])
  have hE00 : φ_u.symm (matUnit (New.LocField u) 0 0) ∈ D.localOrder 𝒪 u := by
    rw [show matUnit (New.LocField u) 0 0 = matUnit (New.LocField u) 0 1 * matUnit (New.LocField u) 1 0 from
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [matUnit, Matrix.mul_apply], map_mul]
    exact Subring.mul_mem _ hE01 hE10
  have hE11 : φ_u.symm (matUnit (New.LocField u) 1 1) ∈ D.localOrder 𝒪 u := by
    rw [show matUnit (New.LocField u) 1 1 = matUnit (New.LocField u) 1 0 * matUnit (New.LocField u) 0 1 from
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [matUnit, Matrix.mul_apply], map_mul]
    exact Subring.mul_mem _ hE10 hE01
  have hE (r c : Fin 2) : φ_u.symm (matUnit (New.LocField u) r c) ∈ D.localOrder 𝒪 u := by fin_cases r <;> fin_cases c <;> assumption
  intro y; refine ⟨fun hy ↦ ?_, fun ⟨M, hM⟩ ↦ ?_⟩
  · obtain ⟨s, hs_mem, hs_span⟩ := 𝒪.exists_fg
    let q : D.Carrier →+* D.atFinPlace u := quatMap (algebraMap F (New.LocField u))
    let L_c : Set (D.atFinPlace u) := {z | ∃ c : s → New.LocInt u, z = ∑ w : s, (f (c w)) • q w.1}
    have hL_smul (r : New.LocInt u) {z} (hz : z ∈ L_c) : (f r) • z ∈ L_c := by
      obtain ⟨c, rfl⟩ := hz; exact ⟨fun w ↦ r * c w, by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by rw [smul_smul, map_mul]⟩
    have hL_q (x : D.Carrier) (hx : x ∈ 𝒪.carrier) : q x ∈ L_c := by
      obtain ⟨c, hcx⟩ := hs_span x hx
      refine ⟨fun w ↦ ⟨algebraMap (𝓞 F) (New.LocField u) (c w), New.mem_LocInt.mpr (by
        rw [IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField u), New.v_algebraMap_eq_intValuation]; exact u.intValuation_le_one _)⟩, ?_⟩
      have h := congrArg q hcx; rw [map_sum] at h
      exact h.trans (Finset.sum_congr rfl fun w _ ↦ QuaternionAlgebra.ext (map_mul _ _ _) (map_mul _ _ _) (map_mul _ _ _) (map_mul _ _ _))
    have hL_add {a b} (ha : a ∈ L_c) (hb : b ∈ L_c) : a + b ∈ L_c := by
      obtain ⟨ca, rfl⟩ := ha; obtain ⟨cb, rfl⟩ := hb
      exact ⟨ca + cb, by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by simp [map_add, add_smul]⟩
    let L_u : Subring (D.atFinPlace u) :=
      { carrier := L_c, one_mem' := hL_q 1 𝒪.carrier.one_mem, zero_mem' := ⟨0, by simp⟩, add_mem' := hL_add
        neg_mem' := fun ⟨c, hc⟩ ↦ ⟨-c, by rw [hc, ← Finset.sum_neg_distrib]; simp [map_neg, neg_smul]⟩
        mul_mem' := fun ⟨ca, ha⟩ ⟨cb, hb⟩ ↦ by
          rw [ha, hb, Finset.sum_mul]
          refine Finset.sum_induction _ (· ∈ L_c) (fun _ _ ↦ hL_add) ⟨0, by simp⟩ fun w₁ _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_induction _ (· ∈ L_c) (fun _ _ ↦ hL_add) ⟨0, by simp⟩ fun w₂ _ ↦ ?_
          rw [smul_mul_smul_comm, ← map_mul q, ← map_mul f]; exact hL_smul _ (hL_q _ (𝒪.carrier.mul_mem (hs_mem w₁.1 w₁.2) (hs_mem w₂.1 w₂.2))) }
    have h_le_Lu : D.localOrder 𝒪 u ≤ L_u := Subring.closure_le.mpr <| Set.union_subset
      (by rintro _ ⟨r, rfl⟩; change algebraMap (New.LocField u) _ (f r) ∈ L_c; rw [Algebra.algebraMap_eq_smul_one]; exact hL_smul r (hL_q 1 𝒪.carrier.one_mem))
      (by rintro _ ⟨x, hx, rfl⟩; exact hL_q x hx)
    let M₀ : WithZero (Multiplicative ℤ) := 1 ⊔ Finset.univ.sup fun p : s × Fin 2 × Fin 2 ↦ Valued.v ((φ_u (q p.1.1)) p.2.1 p.2.2)
    have h_bound (z : D.atFinPlace u) (hz : z ∈ D.localOrder 𝒪 u) (i j : Fin 2) : Valued.v ((φ_u z) i j) ≤ M₀ := by
      obtain ⟨c, hcz⟩ := h_le_Lu hz
      rw [show (φ_u z) i j = ∑ w : s, f (c w) * (φ_u (q w.1)) i j by
        rw [hcz, map_sum, Matrix.sum_apply]; exact Finset.sum_congr rfl fun w _ ↦ by rw [map_smul, Matrix.smul_apply, smul_eq_mul]]
      refine Finset.sum_induction _ (fun t ↦ Valued.v t ≤ M₀) (fun a b ha hb ↦ (Valuation.map_add _ a b).trans (max_le ha hb)) (by simp) fun w _ ↦ ?_
      rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' (New.mem_LocInt.mp (c w).prop)).trans
        (le_sup_of_le_right (Finset.le_sup (f := fun p : s × Fin 2 × Fin 2 ↦ Valued.v ((φ_u (q p.1.1)) p.2.1 p.2.2)) (Finset.mem_univ (w, i, j))))
    have hentry_le (i j : Fin 2) : Valued.v ((φ_u y) i j) ≤ 1 := by
      by_contra! hlt
      let p := φ_u.symm (matUnit (New.LocField u) 0 i) * y * φ_u.symm (matUnit (New.LocField u) j 0)
      have hφp : φ_u p = (φ_u y i j) • matUnit (New.LocField u) 0 0 := by
        simp only [p, map_mul, φ_u.apply_symm_apply]; exact Matrix.ext fun r c ↦ by fin_cases r <;> fin_cases c <;> simp [matUnit, Matrix.mul_apply]
      have hφpn (n : ℕ) : φ_u (p ^ (n + 1)) = ((φ_u y i j) ^ (n + 1)) • matUnit (New.LocField u) 0 0 := by
        rw [map_pow, hφp]; induction n with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih, pow_succ, smul_mul_smul_comm]; congr 1
          exact Matrix.ext fun r c ↦ by fin_cases r <;> fin_cases c <;> simp [matUnit, Matrix.mul_apply]
      obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (ne_of_gt (zero_lt_one.trans hlt))
      obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (ne_of_gt (zero_lt_one.trans_le (le_sup_left : (1 : WithZero (Multiplicative ℤ)) ≤ M₀)))
      have hk1 : (1 : ℤ) ≤ Multiplicative.toAdd k := by rw [← WithZero.coe_one, ← hk] at hlt; exact WithZero.coe_lt_coe.mp hlt
      let n : ℕ := Int.toNat (Multiplicative.toAdd m)
      have hn_le : (k : WithZero (Multiplicative ℤ)) ^ (n + 1) ≤ (m : WithZero (Multiplicative ℤ)) := by
        rw [hk, hm, ← map_pow, ← show (φ_u (p ^ (n + 1))) 0 0 = (φ_u y i j) ^ (n + 1) by rw [hφpn n]; simp [matUnit]]
        exact h_bound _ (Subring.pow_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (hE 0 i) hy) (hE j 0)) _) 0 0
      rw [← WithZero.coe_pow, WithZero.coe_le_coe] at hn_le
      have h_int : Multiplicative.toAdd (k ^ (n + 1)) ≤ Multiplicative.toAdd m := hn_le
      rw [toAdd_pow, nsmul_eq_mul] at h_int; push_cast at h_int
      have hm_le : Multiplicative.toAdd m ≤ (n : ℤ) := Int.self_le_toNat _; nlinarith
    exact ⟨fun r c ↦ ⟨(φ_u y) r c, New.mem_LocInt.mpr (hentry_le r c)⟩, Matrix.ext fun _ _ ↦ rfl⟩
  · have hy_eq : y = ∑ r : Fin 2, ∑ c : Fin 2, algebraMap (New.LocField u) (D.atFinPlace u) (f (M r c)) * φ_u.symm (matUnit (New.LocField u) r c) := by
      apply φ_u.injective; rw [← hM, map_sum]; conv_lhs => rw [mat_decomp (M.map f)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [map_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_mul, φ_u.commutes, φ_u.apply_symm_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.map_apply]
    rw [hy_eq]; exact Subring.sum_mem _ fun r _ ↦ Subring.sum_mem _ fun c _ ↦ Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨M r c, rfl⟩)) (hE r c)

variable [Field L] [NumberField L] [Algebra F L]

private lemma exists_den_smul_mem_order_aux (D : QuatAlg F) (𝒪 : D.QuatOrder) (z : D.Carrier) :
    ∃ d : (𝓞 F)⁰, ((d : 𝓞 F) : F) • z ∈ 𝒪.carrier := by
  classical
  obtain ⟨c, hc_supp, rfl⟩ := Submodule.mem_span_set.mp (show z ∈ Submodule.span F (𝒪.carrier : Set D.Carrier) by rw [𝒪.span_eq_top]; trivial)
  have hfrac (m : D.Carrier) : ∃ a : 𝓞 F, ∃ b : (𝓞 F)⁰, ((b : 𝓞 F) : F) * c m = (a : F) := by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (c m)
    exact ⟨a, ⟨b, hb⟩, by change (b : F) * c m = (a : F); rw [← hab]; exact mul_div_cancel₀ _ (by exact_mod_cast nonZeroDivisors.ne_zero hb)⟩
  choose a b hab using hfrac; let d : (𝓞 F)⁰ := ∏ m ∈ c.support, b m
  refine ⟨d, ?_⟩; rw [Finsupp.sum, Finset.smul_sum]
  refine 𝒪.carrier.sum_mem fun m hm ↦ ?_; rw [smul_smul]
  let rest : 𝓞 F := ∏ m' ∈ c.support.erase m, (b m' : 𝓞 F)
  have hd_split : (d : 𝓞 F) = (b m : 𝓞 F) * rest := by
    rw [show (d : 𝓞 F) = ∏ m' ∈ c.support, (b m' : 𝓞 F) from map_prod (nonZeroDivisors (𝓞 F)).subtype b c.support]
    exact (Finset.mul_prod_erase c.support (fun m' ↦ (b m' : 𝓞 F)) hm).symm
  rw [show ((d : 𝓞 F) : F) * c m = ((a m * rest : 𝓞 F) : F) by
    rw [hd_split]; push_cast; rw [mul_assoc, mul_comm (rest : F), ← mul_assoc, hab m], Algebra.smul_def]
  exact 𝒪.carrier.mul_mem (𝒪.int_mem _) (hc_supp hm)

private def baseChangeSuborder (D : QuatAlg F) (d : (𝓞 F)⁰) (a_int b_int : 𝓞 F)
    (ha_int : (a_int : F) = ((d : 𝓞 F) : F) * D.a) (hb_int : (b_int : F) = ((d : 𝓞 F) : F) * D.b) :
    (baseChangeQuat D L).QuatOrder := by
  classical
  let dL : 𝓞 L := RingOfIntegers.mapRingHom (algebraMap F L) (d : 𝓞 F)
  let aL : 𝓞 L := RingOfIntegers.mapRingHom (algebraMap F L) a_int
  let bL : 𝓞 L := RingOfIntegers.mapRingHom (algebraMap F L) b_int
  have hdL_ne : (dL : L) ≠ 0 := (map_ne_zero_iff _ (algebraMap F L).injective).mpr (by exact_mod_cast nonZeroDivisors.coe_ne_zero d)
  have haL_eq : algebraMap (𝓞 L) L aL = (dL : L) * (baseChangeQuat D L).a := by
    change algebraMap F L (a_int : F) = algebraMap F L ((d : 𝓞 F) : F) * algebraMap F L D.a; rw [← map_mul, ha_int]
  have hbL_eq : algebraMap (𝓞 L) L bL = (dL : L) * (baseChangeQuat D L).b := by
    change algebraMap F L (b_int : F) = algebraMap F L ((d : 𝓞 F) : F) * algebraMap F L D.b; rw [← map_mul, hb_int]
  let carrier : Subring (baseChangeQuat D L).Carrier :=
    { carrier := { x | ∃ c₀ c₁ c₂ c₃ : 𝓞 L, x.re = c₀ ∧ x.imI = (dL : L) * c₁ ∧ x.imJ = (dL : L) * c₂ ∧ x.imK = (dL : L) * c₃ }
      one_mem' := ⟨1, 0, 0, 0, by simp⟩, zero_mem' := ⟨0, 0, 0, 0, by simp⟩
      add_mem' := fun ⟨a₀, a₁, a₂, a₃, ha0, ha1, ha2, ha3⟩ ⟨b₀, b₁, b₂, b₃, hb0, hb1, hb2, hb3⟩ ↦
        ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, a₃ + b₃, by simp [ha0, hb0], by simp [ha1, hb1, mul_add], by simp [ha2, hb2, mul_add], by simp [ha3, hb3, mul_add]⟩
      neg_mem' := fun ⟨a₀, a₁, a₂, a₃, ha0, ha1, ha2, ha3⟩ ↦ ⟨-a₀, -a₁, -a₂, -a₃, by simp [ha0], by simp [ha1], by simp [ha2], by simp [ha3]⟩
      mul_mem' := fun ⟨a₀, a₁, a₂, a₃, ha0, ha1, ha2, ha3⟩ ⟨b₀, b₁, b₂, b₃, hb0, hb1, hb2, hb3⟩ ↦ by
        refine ⟨a₀ * b₀ + dL * aL * a₁ * b₁ + dL * bL * a₂ * b₂ - aL * bL * a₃ * b₃, a₀ * b₁ + a₁ * b₀ - bL * a₂ * b₃ + bL * a₃ * b₂,
          a₀ * b₂ + aL * a₁ * b₃ + a₂ * b₀ - aL * a₃ * b₁, a₀ * b₃ + dL * a₁ * b₂ - dL * a₂ * b₁ + a₃ * b₀, ?_, ?_, ?_, ?_⟩
        · simp only [QuaternionAlgebra.re_mul, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]; push_cast; simp only [haL_eq, hbL_eq]; ring
        · simp only [QuaternionAlgebra.imI_mul, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]; push_cast; simp only [hbL_eq]; ring
        · simp only [QuaternionAlgebra.imJ_mul, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]; push_cast; simp only [haL_eq]; ring
        · simp only [QuaternionAlgebra.imK_mul, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]; push_cast; ring }
  let e0 : (baseChangeQuat D L).Carrier := 1
  let e1 : (baseChangeQuat D L).Carrier := (dL : L) • quatUnitI
  let e2 : (baseChangeQuat D L).Carrier := (dL : L) • quatUnitJ
  let e3 : (baseChangeQuat D L).Carrier := (dL : L) • quatUnitK
  have he0 : e0 ∈ carrier := carrier.one_mem
  have he1 : e1 ∈ carrier := ⟨0, 1, 0, 0, by simp [e1, quatUnitI, Algebra.smul_def]⟩
  have he2 : e2 ∈ carrier := ⟨0, 0, 1, 0, by simp [e2, quatUnitJ, Algebra.smul_def]⟩
  have he3 : e3 ∈ carrier := ⟨0, 0, 0, 1, by simp [e3, quatUnitK, Algebra.smul_def]⟩
  refine { carrier := carrier, int_mem := fun r ↦ ⟨r, 0, 0, 0, by simp⟩, exists_fg := ?_, span_eq_top := ?_ }
  · let s : Finset (baseChangeQuat D L).Carrier := {e0, e1, e2, e3}
    refine ⟨s, fun y hy ↦ ?_, fun x ⟨c₀, c₁, c₂, c₃, h0, h1, h2, h3⟩ ↦ ?_⟩
    · simp only [s, Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl | rfl <;> assumption
    · have h01 : e0 ≠ e1 := fun h ↦ (one_ne_zero : (1 : L) ≠ 0) (by simpa [e0, e1, quatUnitI] using congrArg QuaternionAlgebra.re h)
      have h02 : e0 ≠ e2 := fun h ↦ (one_ne_zero : (1 : L) ≠ 0) (by simpa [e0, e2, quatUnitJ] using congrArg QuaternionAlgebra.re h)
      have h03 : e0 ≠ e3 := fun h ↦ (one_ne_zero : (1 : L) ≠ 0) (by simpa [e0, e3, quatUnitK] using congrArg QuaternionAlgebra.re h)
      have h12 : e1 ≠ e2 := fun h ↦ hdL_ne (by simpa [e1, e2, quatUnitI, quatUnitJ] using congrArg QuaternionAlgebra.imI h)
      have h13 : e1 ≠ e3 := fun h ↦ hdL_ne (by simpa [e1, e3, quatUnitI, quatUnitK] using congrArg QuaternionAlgebra.imI h)
      have h23 : e2 ≠ e3 := fun h ↦ hdL_ne (by simpa [e2, e3, quatUnitJ, quatUnitK] using congrArg QuaternionAlgebra.imJ h)
      refine ⟨fun y ↦ if y.1 = e0 then c₀ else if y.1 = e1 then c₁ else if y.1 = e2 then c₂ else c₃, ?_⟩
      rw [show (∑ y : s, ((if y.1 = e0 then c₀ else if y.1 = e1 then c₁ else if y.1 = e2 then c₂ else c₃ : 𝓞 L) : L) • (y : (baseChangeQuat D L).Carrier)) =
        ∑ y ∈ s, ((if y = e0 then c₀ else if y = e1 then c₁ else if y = e2 then c₂ else c₃ : 𝓞 L) : L) • y from
          Finset.sum_attach s (fun y ↦ ((if y = e0 then c₀ else if y = e1 then c₁ else if y = e2 then c₂ else c₃ : 𝓞 L) : L) • y)]
      simp only [s, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h03, h12, h13, h23,
        h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte]
      exact QuaternionAlgebra.ext (by simp [e0, e1, e2, e3, quatUnitI, quatUnitJ, quatUnitK, h0, Algebra.smul_def])
        (by simp [e0, e1, e2, e3, quatUnitI, quatUnitJ, quatUnitK, h1, Algebra.smul_def, mul_comm])
        (by simp [e0, e1, e2, e3, quatUnitI, quatUnitJ, quatUnitK, h2, Algebra.smul_def, mul_comm])
        (by simp [e0, e1, e2, e3, quatUnitI, quatUnitJ, quatUnitK, h3, Algebra.smul_def, mul_comm])
  · rw [eq_top_iff]; intro x _
    rw [show x = x.re • e0 + ((dL : L)⁻¹ * x.imI) • e1 + ((dL : L)⁻¹ * x.imJ) • e2 + ((dL : L)⁻¹ * x.imK) • e3 by
      rw [smul_smul, smul_smul, smul_smul, mul_assoc, mul_comm x.imI, ← mul_assoc, inv_mul_cancel₀ hdL_ne, one_mul,
        mul_assoc, mul_comm x.imJ, ← mul_assoc, inv_mul_cancel₀ hdL_ne, one_mul, mul_assoc, mul_comm x.imK, ← mul_assoc, inv_mul_cancel₀ hdL_ne, one_mul]; exact quat_decomp x]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span he0))
      (Submodule.smul_mem _ _ (Submodule.subset_span he1))) (Submodule.smul_mem _ _ (Submodule.subset_span he2)))
      (Submodule.smul_mem _ _ (Submodule.subset_span he3))

private lemma localOrder_baseChangeSuborder_le (D : QuatAlg F)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (d : (𝓞 F)⁰) (a_int b_int : 𝓞 F)
    (ha_int : (a_int : F) = ((d : 𝓞 F) : F) * D.a) (hb_int : (b_int : F) = ((d : 𝓞 F) : F) * D.b)
    (hd_mat : ∀ (u : New.FinPlace F) (i : Fin 3),
      ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u),
        M.map (algebraMap (New.LocInt u) (New.LocField u)) = φ u (quatMap (algebraMap F (New.LocField u))
          (((d : 𝓞 F) : F) • match i with | 0 => quatUnitI | 1 => quatUnitJ | 2 => quatUnitK)))
    (w : New.FinPlace L) (y : (baseChangeQuat D L).atFinPlace w)
    (hy : y ∈ (baseChangeQuat D L).localOrder (baseChangeSuborder (L := L) D d a_int b_int ha_int hb_int) w) :
    ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w),
      M.map (algebraMap (New.LocInt w) (New.LocField w)) =
        baseChangeFinSplit D (rfl : w.below F = w.below F) (φ (w.below F)) y := by
  classical
  let dL : 𝓞 L := RingOfIntegers.mapRingHom (algebraMap F L) (d : 𝓞 F)
  let u : New.FinPlace F := w.below F
  let f : New.LocField u →+* New.LocField w := New.locMap (algebraMap F L) (rfl : w.below F = u)
  let ψ := baseChangeFinSplit D (rfl : w.below F = u) (φ u)
  let mMap_w (A : Matrix (Fin 2) (Fin 2) (New.LocInt w)) := A.map (algebraMap (New.LocInt w) (New.LocField w))
  let S_w : Subring ((baseChangeQuat D L).atFinPlace w) :=
    { carrier := { z | ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w), mMap_w M = ψ z }
      one_mem' := ⟨1, by rw [map_one]; exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [mMap_w]⟩
      zero_mem' := ⟨0, by rw [map_zero]; exact Matrix.ext fun i j ↦ by simp [mMap_w]⟩
      add_mem' := fun ⟨Ma, hMa⟩ ⟨Mb, hMb⟩ ↦ ⟨Ma + Mb, by rw [map_add, ← hMa, ← hMb]; exact Matrix.ext fun i j ↦ by simp [mMap_w]⟩
      neg_mem' := fun ⟨Ma, hMa⟩ ↦ ⟨-Ma, by rw [map_neg, ← hMa]; exact Matrix.ext fun i j ↦ by simp [mMap_w]⟩
      mul_mem' := fun ⟨Ma, hMa⟩ ⟨Mb, hMb⟩ ↦ ⟨Ma * Mb, by rw [map_mul, ← hMa, ← hMb]; exact Matrix.ext fun i j ↦ by simp [mMap_w, Matrix.mul_apply]⟩ }
  let qBasis : Fin 3 → D.Carrier | 0 => quatUnitI | 1 => quatUnitJ | 2 => quatUnitK
  let qBasisL : Fin 3 → (baseChangeQuat D L).Carrier | 0 => quatUnitI | 1 => quatUnitJ | 2 => quatUnitK
  have hq_Sw (idx : Fin 3) : quatMap (algebraMap L (New.LocField w)) ((dL : L) • qBasisL idx) ∈ S_w := by
    obtain ⟨Mu, hMu⟩ := hd_mat u idx
    let fInt : New.LocInt u → New.LocInt w := fun r ↦ ⟨f (r : New.LocField u),
      New.mem_LocInt.mpr ((New.v_locMap_le_one_iff (algebraMap F L) rfl).mpr (New.mem_LocInt.mp r.prop))⟩
    refine ⟨Mu.map fInt, ?_⟩
    have hmap : mMap_w (Mu.map fInt) = (φ u (quatMap (algebraMap F (New.LocField u)) (((d : 𝓞 F) : F) • qBasis idx))).map f := by
      rw [← hMu]; fin_cases idx <;> exact Matrix.ext fun _ _ ↦ rfl
    rw [hmap]
    have hl : quatMap (algebraMap L (New.LocField w)) ((dL : L) • qBasisL idx) =
        algebraMap L (New.LocField w) (dL : L) • quatMap (algebraMap L (New.LocField w)) (qBasisL idx) :=
      QuaternionAlgebra.ext (map_mul _ _ _) (map_mul _ _ _) (map_mul _ _ _) (map_mul _ _ _)
    have hr : quatMap (algebraMap F (New.LocField u)) (((d : 𝓞 F) : F) • qBasis idx) =
        algebraMap F (New.LocField u) ((d : 𝓞 F) : F) • quatMap (algebraMap F (New.LocField u)) (qBasis idx) :=
      QuaternionAlgebra.ext (map_mul _ _ _) (map_mul _ _ _) (map_mul _ _ _) (map_mul _ _ _)
    have hf_d : f (algebraMap F (New.LocField u) ((d : 𝓞 F) : F)) = algebraMap L (New.LocField w) (dL : L) := by
      change f (algebraMap F (New.LocField u) ((d : 𝓞 F) : F)) = algebraMap L (New.LocField w) (algebraMap F L ((d : 𝓞 F) : F))
      rw [New.locMap_algebraMap]
    have hψq : ψ (quatMap (algebraMap L (New.LocField w)) (qBasisL idx)) = (φ u (quatMap (algebraMap F (New.LocField u)) (qBasis idx))).map f := by
      fin_cases idx <;> dsimp [ψ, baseChangeFinSplit, qBasisL, qBasis] <;> simp [quatMap, quatUnitI, quatUnitJ, quatUnitK] <;> rfl
    rw [hl, hr, map_smul, map_smul, hψq, ← hf_d]; exact Matrix.ext fun i j ↦ by simp
  have hint_Sw (r : 𝓞 L) : algebraMap (New.LocField w) ((baseChangeQuat D L).atFinPlace w) (algebraMap L (New.LocField w) (r : L)) ∈ S_w := by
    let rw : New.LocInt w := ⟨algebraMap L (New.LocField w) (r : L), New.mem_LocInt.mpr (by rw [New.v_algebraMap_eq_intValuation]; exact w.intValuation_le_one _)⟩
    refine ⟨Matrix.scalar (Fin 2) rw, ?_⟩; rw [ψ.commutes]; exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [mMap_w, Matrix.algebraMap_eq_diagonal, rw]
  have h_le_Sw : (baseChangeQuat D L).localOrder (baseChangeSuborder (L := L) D d a_int b_int ha_int hb_int) w ≤ S_w :=
    Subring.closure_le.mpr <| Set.union_subset
      (by rintro _ ⟨r, rfl⟩; refine ⟨Matrix.scalar (Fin 2) r, ?_⟩; simp only [Function.comp_apply, ψ.commutes]
          exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [mMap_w, Matrix.algebraMap_eq_diagonal])
      (by rintro _ ⟨x, hx, rfl⟩; dsimp only [baseChangeSuborder] at hx; obtain ⟨c₀, c₁, c₂, c₃, h0, h1, h2, h3⟩ := hx
          have hx_eq : x = (c₀ : L) • (1 : (baseChangeQuat D L).Carrier) + (c₁ : L) • ((dL : L) • qBasisL 0) +
              (c₂ : L) • ((dL : L) • qBasisL 1) + (c₃ : L) • ((dL : L) • qBasisL 2) :=
            QuaternionAlgebra.ext (by simp [qBasisL, quatUnitI, quatUnitJ, quatUnitK, h0, Algebra.smul_def])
              (by simp [dL, qBasisL, quatUnitI, quatUnitJ, quatUnitK, h1, Algebra.smul_def, mul_comm])
              (by simp [dL, qBasisL, quatUnitI, quatUnitJ, quatUnitK, h2, Algebra.smul_def, mul_comm])
              (by simp [dL, qBasisL, quatUnitI, quatUnitJ, quatUnitK, h3, Algebra.smul_def, mul_comm])
          have hqm (c : L) (z : (baseChangeQuat D L).Carrier) : quatMap (algebraMap L (New.LocField w)) (c • z) =
              algebraMap (New.LocField w) ((baseChangeQuat D L).atFinPlace w) (algebraMap L (New.LocField w) c) * quatMap (algebraMap L (New.LocField w)) z :=
            QuaternionAlgebra.ext (by simp [quatMap, Algebra.algebraMap_eq_smul_one, smul_smul])
              (by simp [quatMap, Algebra.algebraMap_eq_smul_one, smul_smul]) (by simp [quatMap, Algebra.algebraMap_eq_smul_one, smul_smul])
              (by simp [quatMap, Algebra.algebraMap_eq_smul_one, smul_smul])
          rw [hx_eq, map_add, map_add, map_add, hqm (c₀ : L) 1, hqm (c₁ : L) ((dL : L) • qBasisL 0),
            hqm (c₂ : L) ((dL : L) • qBasisL 1), hqm (c₃ : L) ((dL : L) • qBasisL 2)]
          exact S_w.add_mem (S_w.add_mem (S_w.add_mem (S_w.mul_mem (hint_Sw c₀) (by simp)) (S_w.mul_mem (hint_Sw c₁) (hq_Sw 0)))
            (S_w.mul_mem (hint_Sw c₂) (hq_Sw 1))) (S_w.mul_mem (hint_Sw c₃) (hq_Sw 2)))
  exact h_le_Sw hy

/-- Given an order `𝒪` in `D` whose completion lies in `(φ u)⁻¹(M₂(𝓞_u))` off a finite set `S`,
there is a global `𝓞_L`-order `𝒪₀` in `baseChangeQuat D L` whose completion lies inside
`(baseChangeFinSplit D rfl (φ (w.below F)))⁻¹(M₂(𝓞_w))` at every finite place `w` of `L`. -/
theorem exists_baseChange_suborder (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (S : Finset (New.FinPlace F))
    (h_off : ∀ u : New.FinPlace F, u ∉ S → ∀ y ∈ D.localOrder 𝒪 u,
      ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u),
        M.map (algebraMap (New.LocInt u) (New.LocField u)) = φ u y) :
    ∃ 𝒪₀ : (baseChangeQuat D L).QuatOrder,
      ∀ (w : New.FinPlace L) (y : (baseChangeQuat D L).atFinPlace w),
        y ∈ (baseChangeQuat D L).localOrder 𝒪₀ w →
          ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w),
            M.map (algebraMap (New.LocInt w) (New.LocField w)) =
              baseChangeFinSplit D (rfl : w.below F = w.below F) (φ (w.below F)) y := by
  classical
  obtain ⟨a_num, a_den, ha_den, ha_frac⟩ := IsFractionRing.div_surjective (A := 𝓞 F) D.a
  obtain ⟨b_num, b_den, hb_den, hb_frac⟩ := IsFractionRing.div_surjective (A := 𝓞 F) D.b
  let qBasis : Fin 3 → D.Carrier | 0 => quatUnitI | 1 => quatUnitJ | 2 => quatUnitK
  choose dQ hdQ using fun i : Fin 3 ↦ exists_den_smul_mem_order_aux D 𝒪 (qBasis i)
  let matQ (u : New.FinPlace F) (i : Fin 3) : Matrix (Fin 2) (Fin 2) (New.LocField u) := φ u (quatMap (algebraMap F (New.LocField u)) (qBasis i))
  obtain ⟨N, hN_ne, hN_mem⟩ := New.exists_forall_mul_mem_Ô (fun p : S × Fin 3 × Fin 2 × Fin 2 ↦ New.singleAdele p.1.1 (matQ p.1.1 p.2.1 p.2.2.1 p.2.2.2))
  let dN : (𝓞 F)⁰ := ⟨(N : 𝓞 F), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hN_ne)⟩
  let d0 : (𝓞 F)⁰ := ⟨a_den, ha_den⟩ * ⟨b_den, hb_den⟩ * dQ 0 * dQ 1 * dQ 2
  let d : (𝓞 F)⁰ := d0 * dN
  have hmul_mem (c₀ c : (𝓞 F)⁰) (z : D.Carrier) (hc : ((c : 𝓞 F) : F) • z ∈ 𝒪.carrier) : (((c₀ * c : (𝓞 F)⁰) : 𝓞 F) : F) • z ∈ 𝒪.carrier := by
    rw [show (((c₀ * c : (𝓞 F)⁰) : 𝓞 F) : F) = ((c₀ : 𝓞 F) : F) * ((c : 𝓞 F) : F) by push_cast; rfl, mul_smul, Algebra.smul_def ((c₀ : 𝓞 F) : F)]
    exact 𝒪.carrier.mul_mem (𝒪.int_mem _) hc
  have hdQ_mem (i : Fin 3) : ((d : 𝓞 F) : F) • qBasis i ∈ 𝒪.carrier := by
    fin_cases i
    · rw [show d = (⟨a_den, ha_den⟩ * ⟨b_den, hb_den⟩ * dQ 1 * dQ 2 * dN) * dQ 0 by dsimp only [d, d0]; ac_rfl]; exact hmul_mem _ _ _ (hdQ 0)
    · rw [show d = (⟨a_den, ha_den⟩ * ⟨b_den, hb_den⟩ * dQ 0 * dQ 2 * dN) * dQ 1 by dsimp only [d, d0]; ac_rfl]; exact hmul_mem _ _ _ (hdQ 1)
    · rw [show d = (⟨a_den, ha_den⟩ * ⟨b_den, hb_den⟩ * dQ 0 * dQ 1 * dN) * dQ 2 by dsimp only [d, d0]; ac_rfl]; exact hmul_mem _ _ _ (hdQ 2)
  let a_int : 𝓞 F := a_num * (b_den * (dQ 0 : 𝓞 F) * (dQ 1 : 𝓞 F) * (dQ 2 : 𝓞 F) * (dN : 𝓞 F))
  let b_int : 𝓞 F := b_num * (a_den * (dQ 0 : 𝓞 F) * (dQ 1 : 𝓞 F) * (dQ 2 : 𝓞 F) * (dN : 𝓞 F))
  have ha_int_eq : (a_int : F) = ((d : 𝓞 F) : F) * D.a := by
    have ha_mul : (a_den : F) * D.a = (a_num : F) := by rw [← ha_frac]; exact mul_div_cancel₀ _ (by exact_mod_cast nonZeroDivisors.ne_zero ha_den)
    rw [show ((d : 𝓞 F) : F) = (a_den : F) * ((b_den * (dQ 0 : 𝓞 F) * (dQ 1 : 𝓞 F) * (dQ 2 : 𝓞 F) * (dN : 𝓞 F) : 𝓞 F) : F) by dsimp only [d, d0]; push_cast; ring,
      mul_assoc, mul_comm _ D.a, ← mul_assoc, ha_mul]; dsimp only [a_int]; push_cast; ring
  have hb_int_eq : (b_int : F) = ((d : 𝓞 F) : F) * D.b := by
    have hb_mul : (b_den : F) * D.b = (b_num : F) := by rw [← hb_frac]; exact mul_div_cancel₀ _ (by exact_mod_cast nonZeroDivisors.ne_zero hb_den)
    rw [show ((d : 𝓞 F) : F) = (b_den : F) * ((a_den * (dQ 0 : 𝓞 F) * (dQ 1 : 𝓞 F) * (dQ 2 : 𝓞 F) * (dN : 𝓞 F) : 𝓞 F) : F) by dsimp only [d, d0]; push_cast; ring,
      mul_assoc, mul_comm _ D.b, ← mul_assoc, hb_mul]; dsimp only [b_int]; push_cast; ring
  refine ⟨baseChangeSuborder (L := L) D d a_int b_int ha_int_eq hb_int_eq, fun w y hy ↦
    localOrder_baseChangeSuborder_le D φ d a_int b_int ha_int_eq hb_int_eq (fun u idx ↦ ?_) w y hy⟩
  by_cases huS : u ∈ S
  · refine ⟨fun r c ↦ ⟨(φ u (quatMap (algebraMap F (New.LocField u)) (((d : 𝓞 F) : F) • qBasis idx))) r c, New.mem_LocInt.mpr ?_⟩, Matrix.ext fun _ _ ↦ rfl⟩
    rw [show quatMap (algebraMap F (New.LocField u)) (((d : 𝓞 F) : F) • qBasis idx) =
      algebraMap F (New.LocField u) ((d : 𝓞 F) : F) • quatMap (algebraMap F (New.LocField u)) (qBasis idx) from
      QuaternionAlgebra.ext (map_mul _ _ _) (map_mul _ _ _) (map_mul _ _ _) (map_mul _ _ _),
      map_smul, Matrix.smul_apply, smul_eq_mul, show algebraMap F (New.LocField u) ((d : 𝓞 F) : F) =
      algebraMap F (New.LocField u) ((d0 : 𝓞 F) : F) * (N : New.LocField u) by dsimp only [d, dN]; push_cast; ring, mul_assoc, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (by rw [New.v_algebraMap_eq_intValuation]; exact u.intValuation_le_one _)).trans
      (by simpa [New.singleAdele_same] using New.mem_Ô.mp (hN_mem (⟨u, huS⟩, idx, r, c)) u)
  · exact h_off u huS _ (Subring.subset_closure (Or.inr ⟨_, hdQ_mem idx, rfl⟩))

end BaseChangeOrderAux

end Lib.HilbertGalois.BaseChange
