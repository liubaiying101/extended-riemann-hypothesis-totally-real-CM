module

public import Lib.HilbertGalois.Quaternion.LocalGlobalMembership
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Strong approximation and open/bounded local-order helpers

Provides `exists_ideal_pow_mem_ne_zero`, `exists_fg_of_smul_le`, `exists_quat_approx`,
`exists_open_localConjOrder`, and `exists_bdd_localConjOrder` for `OrderPatching.lean` and
`MaximalLocalOrders.lean`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

lemma exists_ideal_pow_mem_ne_zero (S : Finset (New.FinPlace F)) (K : ℕ) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ v ∈ S,
      Valued.v (algebraMap F (New.LocField v) (d : F)) ≤ WithZero.exp (-(K : ℤ)) := by
  let J : Ideal (𝓞 F) := ∏ v ∈ S, v.asIdeal ^ K
  have hJ : J ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
    exact fun v _ ↦ pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact v.ne_bot)
  obtain ⟨d, hdJ, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  refine ⟨d, hd0, fun v hv ↦ ?_⟩
  rw [New.v_algebraMap_eq_intValuation]
  exact (v.intValuation_le_pow_iff_mem d K).mpr (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hv) hdJ)

lemma exists_fg_of_smul_le (D : QuatAlg F) (C : Subring D.Carrier)
    (h_int : ∀ r : 𝓞 F, algebraMap F D.Carrier (r : F) ∈ C)
    (𝒪₀ : D.QuatOrder) (d : 𝓞 F) (hd : d ≠ 0)
    (hle : ∀ x ∈ C, (d : F) • x ∈ 𝒪₀.carrier) :
    ∃ s : Finset D.Carrier, (∀ x ∈ s, x ∈ C) ∧
      ∀ x ∈ C, ∃ c : s → 𝓞 F, x = ∑ y : s, (c y : F) • (y : D.Carrier) := by
  classical
  let toSubmod (A : Subring D.Carrier) (hA : ∀ r : 𝓞 F, algebraMap F D.Carrier (r : F) ∈ A) :
      Submodule (𝓞 F) D.Carrier :=
    { carrier := A, zero_mem' := A.zero_mem, add_mem' := A.add_mem,
      smul_mem' := fun r x hx ↦ by
        change (r : F) • x ∈ A
        rw [Algebra.smul_def]; exact A.mul_mem (hA r) hx }
  let M₀ := toSubmod 𝒪₀.carrier 𝒪₀.int_mem
  let M := toSubmod C h_int
  obtain ⟨s₀, hs₀_mem, hs₀_fg⟩ := 𝒪₀.exists_fg
  have hM₀_fg : M₀.FG := ⟨s₀, le_antisymm (Submodule.span_le.mpr hs₀_mem) fun x hx ↦ by
    obtain ⟨c, rfl⟩ := hs₀_fg x hx
    exact Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ (c y) (Submodule.subset_span y.2)⟩
  have hnoeth : IsNoetherian (𝓞 F) M₀ := isNoetherian_of_fg_of_noetherian M₀ hM₀_fg
  let f : D.Carrier →ₗ[𝓞 F] D.Carrier := ((d : F) • (1 : D.Carrier →ₗ[F] D.Carrier)).restrictScalars (𝓞 F)
  let f_inv : D.Carrier →ₗ[𝓞 F] D.Carrier := ((d : F)⁻¹ • (1 : D.Carrier →ₗ[F] D.Carrier)).restrictScalars (𝓞 F)
  have hdF : (d : F) ≠ 0 := by exact_mod_cast hd
  have hinv_f (x : D.Carrier) : f_inv (f x) = x := by
    change (d : F)⁻¹ • ((d : F) • x) = x
    rw [smul_smul, inv_mul_cancel₀ hdF, one_smul]
  let K : Submodule (𝓞 F) M₀ := (M.map f).comap M₀.subtype
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian K
  let s : Finset D.Carrier := t.image (fun u : M₀ ↦ f_inv u.1)
  have hs_mem : ∀ y ∈ s, y ∈ C := fun y hy ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    have huK : u ∈ K := ht ▸ Submodule.subset_span hu
    obtain ⟨x, hx, hfx⟩ := huK
    change f_inv (M₀.subtype u) ∈ C; rw [← hfx, hinv_f]; exact hx
  refine ⟨s, hs_mem, fun x hx ↦ ?_⟩
  have hxK : (⟨f x, hle x hx⟩ : M₀) ∈ Submodule.span (𝓞 F) (t : Set M₀) := by rw [ht]; exact ⟨x, hx, rfl⟩
  have hx_span : x ∈ Submodule.span (𝓞 F) (s : Set D.Carrier) := by
    have h1 := Submodule.apply_mem_span_image_of_mem_span (f_inv.comp M₀.subtype) hxK
    have hseq : (f_inv.comp M₀.subtype) '' (t : Set M₀) = (s : Set D.Carrier) := by
      ext y; simp [s]
    rw [hseq] at h1
    simpa [hinv_f] using h1
  clear hx hxK
  induction hx_span using Submodule.span_induction with
  | mem y hy =>
    refine ⟨fun z ↦ if z.1 = y then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single ⟨y, hy⟩ (fun z _ hz ↦ by simp [Subtype.ext_iff.not.mp hz])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨ca, rfl⟩ := ha; obtain ⟨cb, rfl⟩ := hb
    exact ⟨ca + cb, by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by simp [add_smul]⟩
  | smul r a _ ha =>
    obtain ⟨ca, rfl⟩ := ha
    exact ⟨fun y ↦ r * ca y, by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [show (r : 𝓞 F) • ((ca y : F) • y.1) = (r : F) • ((ca y : F) • y.1) from rfl, smul_smul]
        push_cast; rfl⟩

lemma exists_quat_approx (D : QuatAlg F) {d : 𝓞 F} (hd : d ≠ 0)
    (T : Finset (New.FinPlace F)) (target : ∀ v, D.atFinPlace v) (N : ℕ) :
    ∃ x : D.Carrier,
      (∀ v ∈ T, ∀ i : Fin 4, Valued.v (quatCoord (quatMap (algebraMap F (New.LocField v)) x - target v) i) ≤
        Valued.v (algebraMap F (New.LocField v) (d : F)) * WithZero.exp (-(N : ℤ))) ∧
      (∀ v, v ∉ T → ∀ i : Fin 4, Valued.v (quatCoord (quatMap (algebraMap F (New.LocField v)) x) i) ≤
        Valued.v (algebraMap F (New.LocField v) (d : F))) := by
  classical
  have hdF : (d : F) ≠ 0 := by exact_mod_cast hd
  let u : Fin 4 → New.𝔸f F := fun i ↦
    ∑ v ∈ T, New.singleAdele v (quatCoord (target v) i / algebraMap F (New.LocField v) (d : F))
  have hu_eval (i : Fin 4) (v : New.FinPlace F) :
      u i v = if v ∈ T then quatCoord (target v) i / algebraMap F (New.LocField v) (d : F) else 0 := by
    change New.evalAt v (u i) = _; rw [map_sum]
    split_ifs with hv
    · rw [Finset.sum_eq_single_of_mem v hv fun w _ hw ↦ by
        change (New.singleAdele w _) v = 0; exact New.singleAdele_of_ne hw.symm _]
      exact New.singleAdele_same _ _
    · exact Finset.sum_eq_zero fun w hw ↦ by
        change (New.singleAdele w _) v = 0; exact New.singleAdele_of_ne (ne_of_mem_of_not_mem hw hv).symm _
  choose q hqT hqall using fun i : Fin 4 ↦
    exists_forall_valued_sub_le_and_forall_valued_sub_le_one (u i) T (fun _ ↦ N)
  refine ⟨∑ i : Fin 4, ((d : F) * q i) • quatStdBasis F D.a D.b i, fun v hv i ↦ ?_, fun v hv i ↦ ?_⟩
  · let φ : F →+* New.LocField v := algebraMap F (New.LocField v)
    have hdv : φ (d : F) ≠ 0 := (map_ne_zero φ).mpr hdF
    have hcoord : quatCoord (quatMap φ (∑ j : Fin 4, ((d : F) * q j) • quatStdBasis F D.a D.b j) - target v) i =
        φ (d : F) * (φ (q i) - u i v) := by
      rw [← sub_zero (quatCoord _ i), show quatMap φ (∑ j : Fin 4, ((d : F) * q j) • quatStdBasis F D.a D.b j) =
          ∑ j : Fin 4, (φ (d : F) * φ (q j)) • quatStdBasis (New.LocField v) (φ D.a) (φ D.b) j by
        simp only [map_sum, quatMap_smul_eq, map_mul, quatMap_quatStdBasis]]
      have heq : (∑ j : Fin 4, (φ (d : F) * φ (q j)) • quatStdBasis (New.LocField v) (φ D.a) (φ D.b) j) - target v =
          ∑ j : Fin 4, (φ (d : F) * φ (q j) - quatCoord (target v) j) •
            quatStdBasis (New.LocField v) (φ D.a) (φ D.b) j := by
        conv_lhs => rw [eq_sum_quatStdBasis (target v), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_smul]
      rw [heq, quatCoord_sum, Finset.sum_eq_single i
        (fun j _ hj ↦ by rw [quatCoord_smul]; fin_cases i <;> fin_cases j <;> simp [quatCoord, quatStdBasis] at hj ⊢)
        (fun h ↦ absurd (Finset.mem_univ i) h), quatCoord_smul]
      have h1 : quatCoord (quatStdBasis (New.LocField v) (φ D.a) (φ D.b) i) i = 1 := by
        fin_cases i <;> simp [quatCoord, quatStdBasis]
      rw [h1, mul_one, sub_zero, hu_eval i v, ite_eq_left hv, mul_sub, mul_div_cancel₀ _ hdv]
    rw [hcoord, map_mul]; exact mul_le_mul_of_nonneg_left (hqT i v hv) zero_le
  · let φ : F →+* New.LocField v := algebraMap F (New.LocField v)
    have hcoord : quatCoord (quatMap φ (∑ j : Fin 4, ((d : F) * q j) • quatStdBasis F D.a D.b j)) i =
        φ (d : F) * φ (q i) := by
      rw [map_sum, quatCoord_sum, Finset.sum_eq_single i
        (fun j _ hj ↦ by
          rw [quatMap_smul_eq, quatMap_quatStdBasis, quatCoord_smul]
          fin_cases i <;> fin_cases j <;> simp [quatCoord, quatStdBasis] at hj ⊢)
        (fun h ↦ absurd (Finset.mem_univ i) h), quatMap_smul_eq, map_mul, quatMap_quatStdBasis, quatCoord_smul]
      have h1 : quatCoord (quatStdBasis (New.LocField v) (φ D.a) (φ D.b) i) i = 1 := by
        fin_cases i <;> simp [quatCoord, quatStdBasis]
      rw [h1, mul_one]
    rw [hcoord, map_mul]
    have hqi : Valued.v (φ (q i)) ≤ 1 := by simpa [hu_eval i v, hv] using hqall i v
    exact (mul_le_mul_of_nonneg_left hqi zero_le).trans_eq (mul_one _)

lemma exists_open_localConjOrder (D : QuatAlg F) (v : New.FinPlace F)
    (ψ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (g : GL (Fin 2) (New.LocField v)) :
    ∃ N : ℕ, ∀ u : D.atFinPlace v,
      (∀ i : Fin 4, Valued.v (quatCoord u i) ≤ WithZero.exp (-(N : ℤ))) → u ∈ D.localConjOrder v ψ g := by
  let C (k : Fin 4) := g.inv * ψ (quatStdBasis (New.LocField v) (algebraMap F (New.LocField v) D.a)
    (algebraMap F (New.LocField v) D.b) k) * g.val
  choose Nc hNc using fun (k : Fin 4) (i j : Fin 2) ↦ exists_nat_v_le_exp v (C k i j)
  let N : ℕ := Finset.univ.sup fun k : Fin 4 ↦ Finset.univ.sup fun i : Fin 2 ↦ Finset.univ.sup fun j : Fin 2 ↦ Nc k i j
  refine ⟨N, fun u hu ↦ ?_⟩
  let M : Matrix (Fin 2) (Fin 2) (New.LocField v) := g.inv * ψ u * g.val
  have hM_int (i j : Fin 2) : M i j ∈ New.LocInt v := by
    rw [New.mem_LocInt]
    have hMeq : M = ∑ k : Fin 4, quatCoord u k • C k := by
      dsimp [M]; conv_lhs => rw [eq_sum_quatStdBasis u, map_sum]
      simp only [map_smul, Finset.sum_mul, Finset.mul_sum, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; rfl
    rw [hMeq]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Valuation.map_sum_le (Valued.v : Valuation (New.LocField v) _) fun k _ ↦ ?_
    rw [map_mul]
    have hle : Nc k i j ≤ N := le_trans (Finset.le_sup (Finset.mem_univ j))
      (le_trans (Finset.le_sup (f := fun i ↦ Finset.univ.sup fun j ↦ Nc k i j) (Finset.mem_univ i))
        (Finset.le_sup (f := fun k ↦ Finset.univ.sup fun i ↦ Finset.univ.sup fun j ↦ Nc k i j) (Finset.mem_univ k)))
    calc Valued.v (quatCoord u k) * Valued.v (C k i j)
        ≤ WithZero.exp (-(N : ℤ)) * WithZero.exp (Nc k i j : ℤ) := mul_le_mul' (hu k) (hNc k i j)
      _ ≤ 1 := by rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  refine ⟨Matrix.of (fun i j ↦ ⟨M i j, hM_int i j⟩), ?_⟩
  have hMmap : (Matrix.of fun i j ↦ (⟨M i j, hM_int i j⟩ : New.LocInt v)).map
      (algebraMap (New.LocInt v) (New.LocField v)) = M := by
    ext i j; rfl
  rw [hMmap]; dsimp [M]
  rw [mul_assoc, mul_assoc, g.mul_inv, mul_one, ← mul_assoc, g.mul_inv, one_mul]

lemma exists_bdd_localConjOrder (D : QuatAlg F) (v : New.FinPlace F)
    (ψ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (g : GL (Fin 2) (New.LocField v)) :
    ∃ M : ℕ, ∀ u ∈ D.localConjOrder v ψ g,
      ∀ i : Fin 4, Valued.v (quatCoord u i) ≤ WithZero.exp (M : ℤ) := by
  let E (a b : Fin 2) : D.atFinPlace v :=
    ψ.symm (g.val * (Matrix.of fun i j ↦ if i = a ∧ j = b then (1 : New.LocField v) else 0) * g.inv)
  choose NE hNE using fun (a b : Fin 2) (i : Fin 4) ↦ exists_nat_v_le_exp v (quatCoord (E a b) i)
  let N : ℕ := Finset.univ.sup fun a : Fin 2 ↦ Finset.univ.sup fun b : Fin 2 ↦ Finset.univ.sup fun i : Fin 4 ↦ NE a b i
  refine ⟨N, fun u hu i ↦ ?_⟩
  obtain ⟨M, hM⟩ := hu
  have hMeq : M.map (algebraMap (New.LocInt v) (New.LocField v)) =
      ∑ a : Fin 2, ∑ b : Fin 2, (M a b : New.LocField v) •
        (Matrix.of fun i j ↦ if i = a ∧ j = b then (1 : New.LocField v) else 0) := by
    ext r c; simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ha])
      (fun h ↦ absurd (Finset.mem_univ r) h),
      Finset.sum_eq_single c (fun b _ hb ↦ by simp [Ne.symm hb]) (fun h ↦ absurd (Finset.mem_univ c) h)]
    simp
  have hu_eq : u = ∑ a : Fin 2, ∑ b : Fin 2, (M a b : New.LocField v) • E a b := by
    apply ψ.injective; rw [hM, hMeq]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, E, AlgEquiv.apply_symm_apply]
  rw [hu_eq, quatCoord_sum]
  refine Valuation.map_sum_le (Valued.v : Valuation (New.LocField v) _) fun a _ ↦ ?_
  rw [quatCoord_sum]
  refine Valuation.map_sum_le (Valued.v : Valuation (New.LocField v) _) fun b _ ↦ ?_
  rw [quatCoord_smul, map_mul]
  have hle : NE a b i ≤ N := le_trans (Finset.le_sup (Finset.mem_univ i))
    (le_trans (Finset.le_sup (f := fun b ↦ Finset.univ.sup fun i ↦ NE a b i) (Finset.mem_univ b))
      (Finset.le_sup (f := fun a ↦ Finset.univ.sup fun b ↦ Finset.univ.sup fun i ↦ NE a b i) (Finset.mem_univ a)))
  calc Valued.v (M a b : New.LocField v) * Valued.v (quatCoord (E a b) i)
      ≤ 1 * WithZero.exp (NE a b i : ℤ) := mul_le_mul' (M a b).property (hNE a b i)
    _ ≤ WithZero.exp (N : ℤ) := by rw [one_mul, WithZero.exp_le_exp]; omega

end Lib.HilbertGalois
