module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local-global membership for quaternion orders

Defines `QuatAlg.localConjOrder` and proves `QuatAlg.mem_quatOrder_iff_forall_mem_localOrder`:
`x ∈ 𝒪` iff `x ∈ 𝒪_v` at every finite place `v`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

/-- Local maximal order `φ⁻¹(g M₂(𝓞_v) g⁻¹) ≤ D_v` at a split finite place `v`. -/
def QuatAlg.localConjOrder (D : QuatAlg F) (v : New.FinPlace F)
    (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (g : GL (Fin 2) (New.LocField v)) : Subring (D.atFinPlace v) where
  carrier := {x | ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt v),
    φ x = g.val * M.map (algebraMap (New.LocInt v) (New.LocField v)) * g.inv}
  zero_mem' := ⟨0, by rw [map_zero, Matrix.map_zero _ (map_zero _), mul_zero, zero_mul]⟩
  one_mem' := ⟨1, by rw [map_one, Matrix.map_one _ (map_zero _) (map_one _), mul_one, Units.val_inv]⟩
  add_mem' := by
    rintro _ _ ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
    refine ⟨M₁ + M₂, ?_⟩
    rw [map_add, h₁, h₂, Matrix.map_add _ (map_add _), mul_add, add_mul]
  neg_mem' := by
    rintro _ ⟨M, h⟩
    refine ⟨-M, ?_⟩
    rw [map_neg, h, Matrix.map_neg _ (map_neg _), mul_neg, neg_mul]
  mul_mem' := by
    rintro _ _ ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
    refine ⟨M₁ * M₂, ?_⟩
    rw [map_mul, h₁, h₂, Matrix.map_mul]
    simp only [mul_assoc, ← mul_assoc g.inv g.val, Units.inv_val, one_mul]

def quatStdBasis (R : Type*) [CommRing R] (a b : R) : Fin 4 → ℍ[R, a, b] :=
  ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

def quatCoord {R : Type*} [CommRing R] {a b : R} (x : ℍ[R, a, b]) : Fin 4 → R :=
  ![x.re, x.imI, x.imJ, x.imK]

lemma quatMap_smul_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a b : R} (r : R) (x : ℍ[R, a, b]) : quatMap φ (r • x) = φ r • quatMap φ x := by
  ext <;> simp [quatMap]

lemma eq_sum_quatStdBasis {R : Type*} [CommRing R] {a b : R} (x : ℍ[R, a, b]) :
    x = ∑ i : Fin 4, quatCoord x i • quatStdBasis R a b i := by
  ext <;> simp [quatCoord, quatStdBasis, Fin.sum_univ_four]

lemma quatMap_quatStdBasis {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a b : R} (i : Fin 4) : quatMap φ (quatStdBasis R a b i) = quatStdBasis S (φ a) (φ b) i := by
  fin_cases i <;> simp [quatStdBasis, quatMap]

lemma quatCoord_quatMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a b : R} (x : ℍ[R, a, b]) (i : Fin 4) : quatCoord (quatMap φ x) i = φ (quatCoord x i) := by
  fin_cases i <;> rfl

lemma quatCoord_smul {R : Type*} [CommRing R] {a b : R} (r : R) (x : ℍ[R, a, b])
    (i : Fin 4) : quatCoord (r • x) i = r * quatCoord x i := by fin_cases i <;> rfl

lemma quatCoord_add {R : Type*} [CommRing R] {a b : R} (x y : ℍ[R, a, b])
    (i : Fin 4) : quatCoord (x + y) i = quatCoord x i + quatCoord y i := by fin_cases i <;> rfl

lemma quatCoord_sum {R ι : Type*} [CommRing R] {a b : R} (t : Finset ι)
    (f : ι → ℍ[R, a, b]) (i : Fin 4) : quatCoord (∑ y ∈ t, f y) i = ∑ y ∈ t, quatCoord (f y) i := by
  classical
  induction t using Finset.cons_induction with
  | empty => fin_cases i <;> rfl
  | cons y t _ ih => rw [Finset.sum_cons, Finset.sum_cons, quatCoord_add, ih]

lemma exists_denom_mem_order (D : QuatAlg F) (𝒪 : D.QuatOrder) (q : D.Carrier) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ (d : F) • q ∈ 𝒪.carrier := by
  have hm (r : 𝓞 F) {x : D.Carrier} (hx : x ∈ 𝒪.carrier) : (r : F) • x ∈ 𝒪.carrier := by
    rw [Algebra.smul_def]; exact 𝒪.carrier.mul_mem (𝒪.int_mem r) hx
  have hq : q ∈ Submodule.span F (𝒪.carrier : Set D.Carrier) := 𝒪.span_eq_top ▸ Submodule.mem_top
  induction hq using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hx₁⟩ := hx; obtain ⟨d₂, hd₂, hy₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
    rw [show ((d₁ * d₂ : 𝓞 F) : F) • (x + y) = (d₂ : F) • ((d₁ : F) • x) + (d₁ : F) • ((d₂ : F) • y)
      from by ext <;> simp [Algebra.smul_def] <;> ring]
    exact 𝒪.carrier.add_mem (hm d₂ hx₁) (hm d₁ hy₂)
  | smul c x _ hx =>
    obtain ⟨d₁, hd₁, hx₁⟩ := hx; obtain ⟨a, b, hb, hc⟩ := IsFractionRing.div_surjective (A := 𝓞 F) c
    refine ⟨b * d₁, mul_ne_zero (nonZeroDivisors.ne_zero hb) hd₁, ?_⟩
    have hc' : (b : F) * c = a := by rw [← hc, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)]
    rw [show ((b * d₁ : 𝓞 F) : F) • (c • x) = (a : F) • ((d₁ : F) • x) from by
      rw [smul_smul, show ((b * d₁ : 𝓞 F) : F) * c = (a : F) * (d₁ : F) by push_cast; linear_combination (d₁ : F) * hc', ← smul_smul]]
    exact hm a hx₁

lemma exists_denom_stdBasis_mem (D : QuatAlg F) (𝒪 : D.QuatOrder) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ i : Fin 4, (d : F) • quatStdBasis F D.a D.b i ∈ 𝒪.carrier := by
  choose d hd hmem using fun i : Fin 4 ↦ exists_denom_mem_order D 𝒪 (quatStdBasis F D.a D.b i)
  refine ⟨∏ i : Fin 4, d i, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i, fun i ↦ ?_⟩
  have hmul : ((∏ j : Fin 4, d j : 𝓞 F) : F) • quatStdBasis F D.a D.b i =
      ((∏ j ∈ Finset.univ.erase i, d j : 𝓞 F) : F) • ((d i : F) • quatStdBasis F D.a D.b i) := by
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i), mul_comm]
    push_cast; rw [mul_smul]
  rw [hmul, Algebra.smul_def]
  exact 𝒪.carrier.mul_mem (𝒪.int_mem _) (hmem i)

lemma localOrder_mem_span (D : QuatAlg F) (𝒪 : D.QuatOrder) (v : New.FinPlace F)
    (s : Finset D.Carrier) (hs_mem : ∀ x ∈ s, x ∈ 𝒪.carrier)
    (hs_fg : ∀ x ∈ 𝒪.carrier, ∃ c : s → 𝓞 F, x = ∑ y : s, (c y : F) • (y : D.Carrier))
    {z : D.atFinPlace v} (hz : z ∈ D.localOrder 𝒪 v) :
    ∃ c : s → New.LocInt v, z = ∑ y : s, (c y : New.LocField v) • quatMap (algebraMap F (New.LocField v)) y := by
  let φ : F →+* New.LocField v := algebraMap F (New.LocField v)
  have hcoe (r : 𝓞 F) : φ (r : F) = ((algebraMap (𝓞 F) (New.LocInt v) r : New.LocInt v) : New.LocField v) :=
    (IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField v) r).symm
  let S : Subring (D.atFinPlace v) :=
    { carrier := {w | ∃ c : s → New.LocInt v, w = ∑ y : s, (c y : New.LocField v) • quatMap φ y}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := by
        obtain ⟨c, hc⟩ := hs_fg 1 𝒪.carrier.one_mem
        refine ⟨fun y ↦ algebraMap (𝓞 F) (New.LocInt v) (c y), ?_⟩
        have hc' := congrArg (quatMap φ) hc; rw [map_one, map_sum] at hc'
        exact hc'.trans (Finset.sum_congr rfl fun y _ ↦ by rw [quatMap_smul_eq, hcoe])
      add_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by simp [add_smul]⟩
      neg_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨-c, by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by simp⟩
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        choose d hd using fun y₁ y₂ : s ↦ hs_fg (y₁.1 * y₂.1) (𝒪.carrier.mul_mem (hs_mem y₁.1 y₁.2) (hs_mem y₂.1 y₂.2))
        refine ⟨fun y ↦ ∑ y₁ : s, ∑ y₂ : s, c₁ y₁ * c₂ y₂ * algebraMap (𝓞 F) (New.LocInt v) (d y₁ y₂ y), ?_⟩
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_smul, ← map_mul]
        have hstep (y₁ y₂ : s) : ((c₁ y₁ : New.LocField v) * (c₂ y₂ : New.LocField v)) • quatMap φ (y₁.1 * y₂.1) =
            ∑ y : s, ((c₁ y₁ * c₂ y₂ * algebraMap (𝓞 F) (New.LocInt v) (d y₁ y₂ y) : New.LocInt v) : New.LocField v) • quatMap φ y := by
          rw [hd y₁ y₂, map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [quatMap_smul_eq, hcoe, smul_smul]; push_cast; rw [mul_assoc]
        simp_rw [hstep]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext y₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_; push_cast; simp_rw [Finset.sum_smul]; exact Finset.sum_comm }
  have hsub : D.localOrder 𝒪 v ≤ S := Subring.closure_le.mpr fun w hw ↦ by
    rcases hw with ⟨r, rfl⟩ | ⟨a, ha, rfl⟩
    · obtain ⟨c, hc⟩ := hs_fg 1 𝒪.carrier.one_mem
      refine ⟨fun y ↦ r * algebraMap (𝓞 F) (New.LocInt v) (c y), ?_⟩
      have hc' := congrArg (quatMap φ) hc; rw [map_one, map_sum] at hc'
      rw [show (algebraMap (New.LocField v) (D.atFinPlace v) ∘ algebraMap (New.LocInt v) (New.LocField v)) r =
          (r : New.LocField v) • (1 : D.atFinPlace v) by ext <;> simp, hc', Finset.smul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [quatMap_smul_eq, hcoe, smul_smul]; push_cast; rfl
    · obtain ⟨c, hc⟩ := hs_fg a ha; refine ⟨fun y ↦ algebraMap (𝓞 F) (New.LocInt v) (c y), ?_⟩
      have hc' := congrArg (quatMap φ) hc; rw [map_sum] at hc'
      exact hc'.trans (Finset.sum_congr rfl fun y _ ↦ by rw [quatMap_smul_eq, hcoe])
  exact hsub hz

lemma mem_localOrder_of_v_le (D : QuatAlg F) (𝒪 : D.QuatOrder) (v : New.FinPlace F)
    {d : 𝓞 F} (hd : d ≠ 0) (hdb : ∀ i : Fin 4, (d : F) • quatStdBasis F D.a D.b i ∈ 𝒪.carrier)
    {u : D.atFinPlace v}
    (hu : ∀ i : Fin 4, Valued.v (quatCoord u i) ≤ Valued.v (algebraMap F (New.LocField v) (d : F))) :
    u ∈ D.localOrder 𝒪 v := by
  let φ : F →+* New.LocField v := algebraMap F (New.LocField v)
  have hdv : φ (d : F) ≠ 0 := (map_ne_zero _).mpr (by exact_mod_cast hd)
  let c : Fin 4 → New.LocInt v := fun i ↦ ⟨quatCoord u i / φ (d : F), by
    rw [New.mem_LocInt, map_div₀]; exact div_le_one_of_le₀ (hu i) zero_le⟩
  have hu_eq : u = ∑ i : Fin 4,
      (algebraMap (New.LocField v) (D.atFinPlace v) (c i : New.LocField v)) *
        quatMap φ ((d : F) • quatStdBasis F D.a D.b i) := by
    rw [eq_sum_quatStdBasis u]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [quatMap_smul_eq, quatMap_quatStdBasis, ← Algebra.smul_def, smul_smul, div_mul_cancel₀ _ hdv]
  rw [hu_eq]
  exact Subring.sum_mem _ fun i _ ↦ Subring.mul_mem _
    (Subring.subset_closure (Or.inl ⟨c i, rfl⟩))
    (Subring.subset_closure (Or.inr ⟨_, hdb i, rfl⟩))

lemma exists_nat_v_le_exp (v : New.FinPlace F) (x : New.LocField v) :
    ∃ N : ℕ, Valued.v x ≤ WithZero.exp (N : ℤ) := by
  rcases eq_or_ne (Valued.v x) 0 with h0 | h0
  · exact ⟨0, by simp [h0]⟩
  · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp h0
    refine ⟨(Multiplicative.toAdd k).natAbs, ?_⟩
    rw [← hk, WithZero.exp, WithZero.coe_le_coe]
    exact Multiplicative.ofAdd_le.mpr Int.le_natAbs

lemma exists_nat_exp_neg_le_v (v : New.FinPlace F) {x : New.LocField v} (hx : x ≠ 0) :
    ∃ N : ℕ, WithZero.exp (-(N : ℤ)) ≤ Valued.v x := by
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hx)
  refine ⟨(Multiplicative.toAdd k).natAbs, ?_⟩
  rw [← hk, WithZero.exp, WithZero.coe_le_coe]
  exact Multiplicative.ofAdd_le.mpr (by show -(↑(Multiplicative.toAdd k).natAbs : ℤ) ≤ Multiplicative.toAdd k; omega)

private lemma exists_denom_not_mem_ideal_of_v_le_one (v : New.FinPlace F) {w : F}
    (hw : Valued.v (algebraMap F (New.LocField v) w) ≤ 1) :
    ∃ r : 𝓞 F, r ∉ v.asIdeal ∧ ∃ b : 𝓞 F, (r : F) * w = (b : F) := by
  have hwv : v.valuation F w ≤ 1 := by simpa [New.v_algebraMap_eq_valuation] using hw
  rcases eq_or_ne w 0 with rfl | hw0
  · exact ⟨1, v.isPrime.one_notMem, 0, by simp⟩
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_or_mul_eq w
  rcases hnd with h | h
  · exact ⟨d.1, d.2, n, by rw [mul_comm, h]⟩
  · have hvb : 1 ≤ v.valuation F (n : F) := by
      have hd1 : v.valuation F (d.1 : F) = 1 := by
        rw [v.valuation_of_algebraMap]; exact v.intValuation_eq_one_iff.mpr d.2
      have hn_eq : (n : F) = (d.1 : F) * w⁻¹ := by
        change algebraMap (𝓞 F) F n = algebraMap (𝓞 F) F d.1 * w⁻¹
        rw [← h]; field_simp [hw0]
      rw [hn_eq, map_mul, map_inv₀, hd1, one_mul,
        one_le_inv₀ (pos_iff_ne_zero.mpr ((v.valuation F).ne_zero_iff.mpr hw0))]
      exact hwv
    have hn_not : n ∉ v.asIdeal := fun hmem ↦
      not_lt_of_ge hvb (by simpa [v.valuation_of_algebraMap] using (v.intValuation_lt_one_iff_mem n).mpr hmem)
    exact ⟨n, hn_not, d.1, by rw [mul_comm, h]⟩

/-- Local-global membership: `x ∈ 𝒪` iff `x ∈ 𝒪_v` at every finite place `v`. -/
theorem QuatAlg.mem_quatOrder_iff_forall_mem_localOrder (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (x : D.Carrier) :
    x ∈ 𝒪.carrier ↔ ∀ v : New.FinPlace F, quatMap (algebraMap F (New.LocField v)) x ∈ D.localOrder 𝒪 v := by
  refine ⟨fun hx v ↦ Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩), fun hx ↦ ?_⟩
  let I : Ideal (𝓞 F) :=
    { carrier := {r : 𝓞 F | (r : F) • x ∈ 𝒪.carrier}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change ((a + b : 𝓞 F) : F) • x ∈ 𝒪.carrier
        push_cast; rw [add_smul]; exact 𝒪.carrier.add_mem ha hb
      smul_mem' := fun c {a} ha ↦ by
        change ((c * a : 𝓞 F) : F) • x ∈ 𝒪.carrier
        push_cast; rw [mul_smul, Algebra.smul_def]; exact 𝒪.carrier.mul_mem (𝒪.int_mem c) ha }
  by_contra hx_not
  have hI_top : I ≠ ⊤ := fun htop ↦ hx_not (by
    have h1 : (1 : 𝓞 F) ∈ I := htop ▸ Submodule.mem_top
    simpa [I] using h1)
  obtain ⟨m, hm_max, hIm⟩ := Ideal.exists_le_maximal I hI_top
  obtain ⟨d₀, hd₀, hd₀_mem⟩ := exists_denom_mem_order D 𝒪 x
  have hm_ne : m ≠ ⊥ := fun hbot ↦ hd₀ (by
    have : d₀ ∈ m := hIm hd₀_mem
    rwa [hbot, Ideal.mem_bot] at this)
  let v : New.FinPlace F := ⟨m, hm_max.isPrime, hm_ne⟩
  let φ : F →+* New.LocField v := algebraMap F (New.LocField v)
  obtain ⟨s, hs_mem, hs_fg⟩ := 𝒪.exists_fg
  obtain ⟨c, hc⟩ := localOrder_mem_span D 𝒪 v s hs_mem hs_fg (hx v)
  obtain ⟨d, hd, hdb⟩ := exists_denom_stdBasis_mem D 𝒪
  have hdF : (d : F) ≠ 0 := by exact_mod_cast hd
  obtain ⟨Md, hMd⟩ := exists_nat_exp_neg_le_v v ((map_ne_zero φ).mpr hdF)
  choose My hMy using fun (y : s) (i : Fin 4) ↦ exists_nat_v_le_exp v (φ (quatCoord y.1 i))
  let N : ℕ := Md + (Finset.univ.sup fun y : s ↦ Finset.univ.sup fun i : Fin 4 ↦ My y i)
  have happrox (y : s) : ∃ a : 𝓞 F,
      Valued.v (φ (a : F) - (c y : New.LocField v)) ≤ WithZero.exp (-(N : ℤ)) := by
    obtain ⟨q, hqv, hqall⟩ := exists_forall_valued_sub_le_and_forall_valued_sub_le_one
      (New.singleAdele v (c y : New.LocField v)) {v} (fun _ ↦ N)
    have hq_int : algebraMap F (New.𝔸f F) q ∈ integralAdeles (𝓞 F) F := by
      rw [mem_integralAdeles]; intro u
      change Valued.v (algebraMap F (New.LocField u) q) ≤ 1
      by_cases hu : u = v
      · subst hu
        rw [← sub_add_cancel (algebraMap F (New.LocField v) q) (c y : New.LocField v)]
        exact (Valuation.map_add_le_max' _ _ _).trans (max_le
          (by simpa [New.singleAdele_same] using hqall v) (c y).property)
      · simpa [New.singleAdele_of_ne hu] using hqall u
    obtain ⟨a, ha⟩ := (algebraMap_mem_integralAdeles_iff (R := 𝓞 F) q).mp hq_int
    exact ⟨a, by simpa [← ha, φ, New.singleAdele_same] using hqv v (Finset.mem_singleton_self v)⟩
  choose a ha using happrox
  let x₀ : D.Carrier := ∑ y : s, (a y : F) • y.1
  have hx₀_mem : x₀ ∈ 𝒪.carrier := 𝒪.carrier.sum_mem fun y _ ↦ by
    rw [Algebra.smul_def]; exact 𝒪.carrier.mul_mem (𝒪.int_mem (a y)) (hs_mem y.1 y.2)
  let x' : D.Carrier := x - x₀
  have hcoord_le (i : Fin 4) : Valued.v (φ (quatCoord x' i / (d : F))) ≤ 1 := by
    rw [map_div₀, map_div₀]; refine div_le_one_of_le₀ ?_ zero_le
    have hx'_eq : quatMap φ x' = ∑ y : s, ((c y : New.LocField v) - φ (a y : F)) • quatMap φ y.1 := by
      rw [map_sub, hc, show quatMap φ x₀ = ∑ y : s, φ (a y : F) • quatMap φ y.1 by
        simp only [x₀, map_sum, quatMap_smul_eq], ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [sub_smul]
    rw [← quatCoord_quatMap φ x' i, hx'_eq, quatCoord_sum]
    refine Valuation.map_sum_le (Valued.v : Valuation (New.LocField v) _) fun y _ ↦ ?_
    rw [quatCoord_smul, map_mul, quatCoord_quatMap, Valuation.map_sub_swap]
    have hMy_le : My y i ≤ (Finset.univ.sup fun y : s ↦ Finset.univ.sup fun i : Fin 4 ↦ My y i) :=
      le_trans (Finset.le_sup (Finset.mem_univ i)) (Finset.le_sup (f := fun y : s ↦ Finset.univ.sup fun i : Fin 4 ↦ My y i) (Finset.mem_univ y))
    have hexp : WithZero.exp (-(N : ℤ)) * WithZero.exp (My y i : ℤ) ≤ WithZero.exp (-(Md : ℤ)) := by
      rw [← WithZero.exp_add, WithZero.exp_le_exp]; omega
    exact (mul_le_mul' (ha y) (hMy y i)).trans (hexp.trans hMd)
  choose r hr_not b hb using fun i : Fin 4 ↦ exists_denom_not_mem_ideal_of_v_le_one v (hcoord_le i)
  let R : 𝓞 F := ∏ i : Fin 4, r i
  have hR_not : R ∉ v.asIdeal := fun hmem ↦ by
    obtain ⟨i, _, hi⟩ := (v.isPrime.prod_mem_iff).mp hmem; exact hr_not i hi
  have hR_x' : (R : F) • x' ∈ 𝒪.carrier := by
    have heq : (R : F) • x' = ∑ i : Fin 4, (((∏ j ∈ Finset.univ.erase i, r j) * b i : 𝓞 F) : F) •
        ((d : F) • quatStdBasis F D.a D.b i) := by
      conv_lhs => rw [eq_sum_quatStdBasis x', Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul]; congr 1
      have hRi : (R : F) = (∏ j ∈ Finset.univ.erase i, (r j : F)) * (r i : F) := by
        simp [R, ← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i), mul_comm]
      have hbi : (r i : F) * quatCoord x' i = (b i : F) * (d : F) := by
        have := congrArg (· * (d : F)) (hb i); rwa [mul_assoc, div_mul_cancel₀ _ hdF] at this
      push_cast; rw [hRi, mul_assoc, hbi]; ring
    rw [heq]
    exact 𝒪.carrier.sum_mem fun i _ ↦ by
      rw [show (((∏ j ∈ Finset.univ.erase i, r j) * b i : 𝓞 F) : F) • ((d : F) • quatStdBasis F D.a D.b i) =
          algebraMap F D.Carrier (((∏ j ∈ Finset.univ.erase i, r j) * b i : 𝓞 F) : F) *
            ((d : F) • quatStdBasis F D.a D.b i) from Algebra.smul_def _ _]
      exact 𝒪.carrier.mul_mem (𝒪.int_mem _) (hdb i)
  have hR_I : R ∈ I := by
    change (R : F) • x ∈ 𝒪.carrier
    rw [show x = x' + x₀ from (sub_add_cancel x x₀).symm, smul_add]
    exact 𝒪.carrier.add_mem hR_x' (by rw [Algebra.smul_def]; exact 𝒪.carrier.mul_mem (𝒪.int_mem R) hx₀_mem)
  exact hR_not (hIm hR_I)

end Lib.HilbertGalois
