module

public import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
public import Lib.HilbertGalois.Carayol.CarayolCMOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Commensurability of adelic Carayol lattices `Λ_g` with the integral order `𝒪_B`

Proves `carayolRatLattice_commensurable_order`: for any `𝒪 : D.QuatOrder`, `d ≡ 3 [MOD 4]`,
and `g : D.QuatAdelic`, `carayolRatLattice 𝒪 d g` is commensurable with `carayolOrder 𝒪 d`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule
open scoped Quaternion Matrix NumberField

namespace Lib.HilbertGalois.Carayol

section OrderCommensurable

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma exists_pos_nat_mul_mem_ringOfIntegers {ι : Type*} [Finite ι] (f : ι → F) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, IsIntegral ℤ ((n : F) * f i) := by
  obtain ⟨n, hn, hmem⟩ := New.exists_forall_mul_mem_Ô (fun i : ι ↦ algebraMap F (New.𝔸f F) (f i))
  refine ⟨n, Nat.pos_of_ne_zero hn, fun i ↦ New.algebraMap_mem_Ô.mp ?_⟩
  simpa only [map_mul, map_natCast] using hmem i

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma exists_pos_nat_smul_basis_mem {D : QuatAlg F} (𝒪 : D.QuatOrder) :
    ∃ M₀ : ℕ, 0 < M₀ ∧
      ((M₀ : F) • (⟨1, 0, 0, 0⟩ : D.Carrier)) ∈ 𝒪.carrier ∧
      ((M₀ : F) • (⟨0, 1, 0, 0⟩ : D.Carrier)) ∈ 𝒪.carrier ∧
      ((M₀ : F) • (⟨0, 0, 1, 0⟩ : D.Carrier)) ∈ 𝒪.carrier ∧
      ((M₀ : F) • (⟨0, 0, 0, 1⟩ : D.Carrier)) ∈ 𝒪.carrier := by
  have h_one (x : D.Carrier) : ∃ n : ℕ, 0 < n ∧ (n : F) • x ∈ 𝒪.carrier := by
    have hx : x ∈ Submodule.span F (𝒪.carrier : Set D.Carrier) := 𝒪.span_eq_top ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, one_pos, by simpa using hy⟩
    | zero => exact ⟨1, one_pos, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨n₁, hn₁, hu'⟩ := hu
      obtain ⟨n₂, hn₂, hv'⟩ := hv
      refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
      have h1 : ((n₁ * n₂ : ℕ) : F) • (u + v) =
          algebraMap F D.Carrier ((n₂ : 𝓞 F) : F) * ((n₁ : F) • u) +
            algebraMap F D.Carrier ((n₁ : 𝓞 F) : F) * ((n₂ : F) • v) := by
        rw [smul_add, Nat.cast_mul, ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, smul_smul]
        simp [mul_comm (n₁ : F) (n₂ : F)]
      rw [h1]
      exact 𝒪.carrier.add_mem (𝒪.carrier.mul_mem (𝒪.int_mem _) hu') (𝒪.carrier.mul_mem (𝒪.int_mem _) hv')
    | smul c u _ hu =>
      obtain ⟨n₁, hn₁, hu'⟩ := hu
      obtain ⟨n₂, hn₂, hc⟩ := exists_pos_nat_mul_mem_ringOfIntegers (fun _ : Unit ↦ c)
      let r : 𝓞 F := ⟨(n₂ : F) * c, hc ()⟩
      refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
      have h1 : ((n₁ * n₂ : ℕ) : F) • (c • u) =
          algebraMap F D.Carrier (r : F) * ((n₁ : F) • u) := by
        rw [← Algebra.smul_def, smul_smul, smul_smul, Nat.cast_mul]
        change ((n₁ : F) * (n₂ : F) * c) • u = (((n₂ : F) * c) * (n₁ : F)) • u
        ring_nf
      rw [h1]
      exact 𝒪.carrier.mul_mem (𝒪.int_mem r) hu'
  obtain ⟨n₀, hn₀, h₀⟩ := h_one ⟨1, 0, 0, 0⟩
  obtain ⟨n₁, hn₁, h₁⟩ := h_one ⟨0, 1, 0, 0⟩
  obtain ⟨n₂, hn₂, h₂⟩ := h_one ⟨0, 0, 1, 0⟩
  obtain ⟨n₃, hn₃, h₃⟩ := h_one ⟨0, 0, 0, 1⟩
  have hmul (k : ℕ) {z : D.Carrier} (hz : z ∈ 𝒪.carrier) : (k : F) • z ∈ 𝒪.carrier := by
    rw [show (k : F) • z = algebraMap F D.Carrier ((k : 𝓞 F) : F) * z by
      rw [← Algebra.smul_def]; simp]
    exact 𝒪.carrier.mul_mem (𝒪.int_mem _) hz
  refine ⟨n₀ * n₁ * n₂ * n₃, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [show ((n₀ * n₁ * n₂ * n₃ : ℕ) : F) • (⟨1, 0, 0, 0⟩ : D.Carrier) =
        ((n₁ * n₂ * n₃ : ℕ) : F) • ((n₀ : F) • ⟨1, 0, 0, 0⟩) by
      rw [smul_smul]; push_cast; ring_nf]
    exact hmul _ h₀
  · rw [show ((n₀ * n₁ * n₂ * n₃ : ℕ) : F) • (⟨0, 1, 0, 0⟩ : D.Carrier) =
        ((n₀ * n₂ * n₃ : ℕ) : F) • ((n₁ : F) • ⟨0, 1, 0, 0⟩) by
      rw [smul_smul]; push_cast; ring_nf]
    exact hmul _ h₁
  · rw [show ((n₀ * n₁ * n₂ * n₃ : ℕ) : F) • (⟨0, 0, 1, 0⟩ : D.Carrier) =
        ((n₀ * n₁ * n₃ : ℕ) : F) • ((n₂ : F) • ⟨0, 0, 1, 0⟩) by
      rw [smul_smul]; push_cast; ring_nf]
    exact hmul _ h₂
  · rw [show ((n₀ * n₁ * n₂ * n₃ : ℕ) : F) • (⟨0, 0, 0, 1⟩ : D.Carrier) =
        ((n₀ * n₁ * n₂ : ℕ) : F) • ((n₃ : F) • ⟨0, 0, 0, 1⟩) by
      rw [smul_smul]; push_cast; ring_nf]
    exact hmul _ h₃

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma exists_pos_nat_mul_quatAdelic_mem_localOrder {D : QuatAlg F} (𝒪 : D.QuatOrder)
    (h : D.QuatAdelic) :
    ∃ m : ℕ, 0 < m ∧ ∀ v : New.FinPlace F,
      ((m : New.LocField v) • ((D.evalAt v h : (D.atFinPlace v)ˣ) : D.atFinPlace v)) ∈
        D.localOrder 𝒪 v := by
  obtain ⟨M₀, hM₀, h₀, h₁, h₂, h₃⟩ := exists_pos_nat_smul_basis_mem 𝒪
  let coords : Fin 4 → New.𝔸f F := ![h.val.re, h.val.imI, h.val.imJ, h.val.imK]
  obtain ⟨N, hN, hN_mem⟩ := New.exists_forall_mul_mem_Ô coords
  refine ⟨M₀ * N, Nat.mul_pos hM₀ (Nat.pos_of_ne_zero hN), fun v ↦ ?_⟩
  have hmem (i : Fin 4) : (N : New.LocField v) * (coords i) v ∈ New.LocInt v := by
    have hi := New.mem_Ô.mp (hN_mem i) v
    simpa [New.mem_LocInt] using hi
  let c₀ : New.LocInt v := ⟨(N : New.LocField v) * h.val.re v, hmem 0⟩
  let c₁ : New.LocInt v := ⟨(N : New.LocField v) * h.val.imI v, hmem 1⟩
  let c₂ : New.LocInt v := ⟨(N : New.LocField v) * h.val.imJ v, hmem 2⟩
  let c₃ : New.LocInt v := ⟨(N : New.LocField v) * h.val.imK v, hmem 3⟩
  let algLoc : New.LocInt v → D.atFinPlace v :=
    algebraMap (New.LocField v) (D.atFinPlace v) ∘ algebraMap (New.LocInt v) (New.LocField v)
  have halg (c : New.LocInt v) : algLoc c ∈ D.localOrder 𝒪 v :=
    Subring.subset_closure (Or.inl ⟨c, rfl⟩)
  have hquat {z : D.Carrier} (hz : z ∈ 𝒪.carrier) :
      quatMap (algebraMap F (New.LocField v)) z ∈ D.localOrder 𝒪 v :=
    Subring.subset_closure (Or.inr ⟨z, hz, rfl⟩)
  have heq : ((M₀ * N : ℕ) : New.LocField v) • ((D.evalAt v h : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
      algLoc c₀ * quatMap (algebraMap F (New.LocField v)) ((M₀ : F) • ⟨1, 0, 0, 0⟩) +
      algLoc c₁ * quatMap (algebraMap F (New.LocField v)) ((M₀ : F) • ⟨0, 1, 0, 0⟩) +
      algLoc c₂ * quatMap (algebraMap F (New.LocField v)) ((M₀ : F) • ⟨0, 0, 1, 0⟩) +
      algLoc c₃ * quatMap (algebraMap F (New.LocField v)) ((M₀ : F) • ⟨0, 0, 0, 1⟩) := by
    have h_ev : ((D.evalAt v h : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
        ⟨h.val.re v, h.val.imI v, h.val.imJ v, h.val.imK v⟩ := rfl
    rw [h_ev]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      (simp [c₀, c₁, c₂, c₃, algLoc, quatMap]; ring)
  rw [heq]
  exact (D.localOrder 𝒪 v).add_mem
    ((D.localOrder 𝒪 v).add_mem
      ((D.localOrder 𝒪 v).add_mem
        ((D.localOrder 𝒪 v).mul_mem (halg c₀) (hquat h₀))
        ((D.localOrder 𝒪 v).mul_mem (halg c₁) (hquat h₁)))
      ((D.localOrder 𝒪 v).mul_mem (halg c₂) (hquat h₂)))
    ((D.localOrder 𝒪 v).mul_mem (halg c₃) (hquat h₃))

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma localOrder_subset_span_fg {D : QuatAlg F} (𝒪 : D.QuatOrder)
    {s : Finset D.Carrier} (hs_mem : ∀ y ∈ s, y ∈ 𝒪.carrier)
    (hs_span : ∀ x ∈ 𝒪.carrier, ∃ c : s → 𝓞 F, x = ∑ y : s, (c y : F) • (y : D.Carrier))
    (v : New.FinPlace F) {z : D.atFinPlace v} (hz : z ∈ D.localOrder 𝒪 v) :
    ∃ a : s → New.LocInt v,
      z = ∑ y : s, (a y : New.LocField v) • quatMap (algebraMap F (New.LocField v)) (y : D.Carrier) := by
  let ιv := algebraMap F (New.LocField v)
  let ofInt (c : 𝓞 F) : New.LocInt v :=
    ⟨ιv (c : F), New.mem_Ô.mp (New.coe_mem_Ô c) v⟩
  have hquat_sum (x : D.Carrier) (hx : x ∈ 𝒪.carrier) :
      ∃ a : s → New.LocInt v, quatMap ιv x = ∑ y : s, (a y : New.LocField v) • quatMap ιv (y : D.Carrier) := by
    obtain ⟨c, rfl⟩ := hs_span x hx
    refine ⟨fun y ↦ ofInt (c y), ?_⟩
    simp only [map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rcases (y : D.Carrier) with ⟨_, _, _, _⟩
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatMap, ofInt, Algebra.smul_def]
  let R : Subring (D.atFinPlace v) :=
    { carrier := {w | ∃ a : s → New.LocInt v, w = ∑ y : s, (a y : New.LocField v) • quatMap ιv (y : D.Carrier)}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := by simpa using hquat_sum 1 𝒪.carrier.one_mem
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        refine ⟨a + b, ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← add_smul]; rfl
      neg_mem' := by
        rintro _ ⟨a, rfl⟩
        refine ⟨-a, ?_⟩
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← neg_smul]; rfl
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        choose c hc using fun p : s × s ↦ hquat_sum (p.1 * p.2) (𝒪.carrier.mul_mem (hs_mem _ p.1.2) (hs_mem _ p.2.2))
        refine ⟨fun y ↦ ∑ p : s × s, a p.1 * b p.2 * c p y, ?_⟩
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul]
        have hswap : (∑ y₁ : s, ∑ y₂ : s, (a y₁ : New.LocField v) • ((b y₂ : New.LocField v) •
              quatMap ιv ((y₁ : D.Carrier) * (y₂ : D.Carrier)))) =
            ∑ p : s × s, (a p.1 : New.LocField v) • ((b p.2 : New.LocField v) •
              (∑ y : s, (c p y : New.LocField v) • quatMap ιv (y : D.Carrier))) := by
          rw [← Fintype.sum_prod_type']
          refine Finset.sum_congr rfl fun p _ ↦ by rw [hc p]
        rw [hswap]
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp_rw [← Finset.sum_smul]
        congr 1
        push_cast
        simp only [mul_assoc] }
  have hle : D.localOrder 𝒪 v ≤ R := Subring.closure_le.mpr <| by
    rintro w (⟨r, rfl⟩ | ⟨x, hx, rfl⟩)
    · obtain ⟨c, hc⟩ := hquat_sum 1 𝒪.carrier.one_mem
      refine ⟨fun y ↦ r * c y, ?_⟩
      have h1 : algebraMap (New.LocField v) (D.atFinPlace v) (algebraMap (New.LocInt v) (New.LocField v) r) =
          (r : New.LocField v) • (1 : D.atFinPlace v) := by rw [Algebra.smul_def, mul_one]; rfl
      rw [Function.comp_apply, h1, ← map_one (quatMap ιv), hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [smul_smul]; rfl
    · exact hquat_sum x hx
  exact hle hz

private def coordQuat {R : Type*} [CommRing R] {a b : R} (i : Fin 4) (q : ℍ[R, a, b]) : R :=
  match i with
  | 0 => q.re
  | 1 => q.imI
  | 2 => q.imJ
  | 3 => q.imK

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma coordQuat_sum_smul_quatMap {D : QuatAlg F} {v : New.FinPlace F} {s : Finset D.Carrier}
    (i : Fin 4) (a : s → New.LocField v) :
    coordQuat i (∑ y : s, a y • quatMap (algebraMap F (New.LocField v)) (y : D.Carrier)) =
      ∑ y : s, a y * algebraMap F (New.LocField v) (coordQuat i (y : D.Carrier)) := by
  let proj : D.atFinPlace v →+ New.LocField v :=
    { toFun := coordQuat i
      map_zero' := by fin_cases i <;> rfl
      map_add' x y := by fin_cases i <;> rfl }
  change proj (∑ y : s, a y • quatMap (algebraMap F (New.LocField v)) (y : D.Carrier)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  fin_cases i <;> rfl

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma exists_pos_nat_smul_mem_quatOrder_of_localOrder {D : QuatAlg F} (𝒪 : D.QuatOrder) :
    ∃ M : ℕ, 0 < M ∧ ∀ p : D.Carrier,
      (∀ v : New.FinPlace F, quatMap (algebraMap F (New.LocField v)) p ∈ D.localOrder 𝒪 v) →
      (M : ℤ) • p ∈ 𝒪.carrier := by
  obtain ⟨s, hs_mem, hs_span⟩ := 𝒪.exists_fg
  obtain ⟨M₀, hM₀, h₀, h₁, h₂, h₃⟩ := exists_pos_nat_smul_basis_mem 𝒪
  let coordS : s × Fin 4 → F := fun p ↦ coordQuat p.2 (p.1 : D.Carrier)
  obtain ⟨M₁, hM₁, hM₁_int⟩ := exists_pos_nat_mul_mem_ringOfIntegers coordS
  refine ⟨M₀ * M₁, Nat.mul_pos hM₀ hM₁, fun p hp ↦ ?_⟩
  have hcoord_int (i : Fin 4) : IsIntegral ℤ ((M₁ : F) * coordQuat i p) := by
    refine New.algebraMap_mem_Ô.mp (New.mem_Ô.mpr fun v ↦ ?_)
    obtain ⟨a, ha⟩ := localOrder_subset_span_fg 𝒪 hs_mem hs_span v (hp v)
    have h_eq : algebraMap F (New.LocField v) ((M₁ : F) * coordQuat i p) =
        ∑ y : s, (a y : New.LocField v) *
          algebraMap F (New.LocField v) ((M₁ : F) * coordQuat i (y : D.Carrier)) := by
      have hcoord : coordQuat i (quatMap (algebraMap F (New.LocField v)) p) =
          ∑ y : s, (a y : New.LocField v) *
            algebraMap F (New.LocField v) (coordQuat i (y : D.Carrier)) := by
        rw [ha]; exact coordQuat_sum_smul_quatMap i (fun y ↦ (a y : New.LocField v))
      have hLHS : coordQuat i (quatMap (algebraMap F (New.LocField v)) p) =
          algebraMap F (New.LocField v) (coordQuat i p) := by
        fin_cases i <;> rfl
      rw [map_mul, map_natCast, ← hLHS, hcoord, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_mul, map_natCast]; ring
    have hsum_mem : algebraMap F (New.LocField v) ((M₁ : F) * coordQuat i p) ∈ New.LocInt v := by
      rw [h_eq]
      refine (New.LocInt v).sum_mem fun y _ ↦
        Subring.mul_mem (New.LocInt v).toSubring (a y).2
          (New.mem_Ô.mp (New.algebraMap_mem_Ô.mpr (hM₁_int (y, i))) v)
    rw [← New.mem_LocInt]
    exact hsum_mem
  let r₀ : 𝓞 F := ⟨(M₁ : F) * p.re, hcoord_int 0⟩
  let r₁ : 𝓞 F := ⟨(M₁ : F) * p.imI, hcoord_int 1⟩
  let r₂ : 𝓞 F := ⟨(M₁ : F) * p.imJ, hcoord_int 2⟩
  let r₃ : 𝓞 F := ⟨(M₁ : F) * p.imK, hcoord_int 3⟩
  have hr₀ : (r₀ : F) = (M₁ : F) * p.re := rfl
  have hr₁ : (r₁ : F) = (M₁ : F) * p.imI := rfl
  have hr₂ : (r₂ : F) = (M₁ : F) * p.imJ := rfl
  have hr₃ : (r₃ : F) = (M₁ : F) * p.imK := rfl
  have heq : ((M₀ * M₁ : ℕ) : ℤ) • p =
      algebraMap F D.Carrier (r₀ : F) * ((M₀ : F) • ⟨1, 0, 0, 0⟩) +
      algebraMap F D.Carrier (r₁ : F) * ((M₀ : F) • ⟨0, 1, 0, 0⟩) +
      algebraMap F D.Carrier (r₂ : F) * ((M₀ : F) • ⟨0, 0, 1, 0⟩) +
      algebraMap F D.Carrier (r₃ : F) * ((M₀ : F) • ⟨0, 0, 0, 1⟩) := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      (simp [Algebra.smul_def, hr₀, hr₁, hr₂, hr₃]; ring)
  rw [heq]
  exact 𝒪.carrier.add_mem
    (𝒪.carrier.add_mem
      (𝒪.carrier.add_mem (𝒪.carrier.mul_mem (𝒪.int_mem r₀) h₀) (𝒪.carrier.mul_mem (𝒪.int_mem r₁) h₁))
      (𝒪.carrier.mul_mem (𝒪.int_mem r₂) h₂))
    (𝒪.carrier.mul_mem (𝒪.int_mem r₃) h₃)

/-- `carayolRatLattice 𝒪 d g` is commensurable with `carayolOrder 𝒪 d`: there exist positive
integers `m₁, m₂` such that `m₁ • x ∈ Λ_g` for all `x ∈ 𝒪_B` and `m₂ • y ∈ 𝒪_B` for all
`y ∈ Λ_g`. -/
theorem carayolRatLattice_commensurable_order {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)] (g : D.QuatAdelic) :
    ∃ (m₁ m₂ : ℕ), 0 < m₁ ∧ 0 < m₂ ∧
      (∀ x ∈ carayolOrder 𝒪 d, (m₁ : ℤ) • x ∈ carayolRatLattice 𝒪 d g) ∧
      (∀ y ∈ carayolRatLattice 𝒪 d g, (m₂ : ℤ) • y ∈ carayolOrder 𝒪 d) := by
  let E := cmCompositum F d
  let ι := algebraMap F E
  obtain ⟨m₁, hm₁, hm₁_loc⟩ := exists_pos_nat_mul_quatAdelic_mem_localOrder 𝒪 g
  obtain ⟨m', hm', hm'_loc⟩ := exists_pos_nat_mul_quatAdelic_mem_localOrder 𝒪 g⁻¹
  obtain ⟨M, hM, hM_ord⟩ := exists_pos_nat_smul_mem_quatOrder_of_localOrder 𝒪
  refine ⟨m₁, M * m', hm₁, Nat.mul_pos hM hm', ?_, ?_⟩
  · have h_one_mem : ((m₁ : ℤ) • (1 : carayolAlg D E)) ∈ carayolRatLattice 𝒪 d g := by
      refine Submodule.subset_span fun v ↦ ?_
      have hdecomp : ((m₁ : ℤ) • (1 : carayolAlg D E)) =
          quatMap ι ((m₁ : ℤ) • (1 : D.Carrier)) + sqrtNegDGen F d • quatMap ι (0 : D.Carrier) := by
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatMap]
      have hp0 := (carayolPart_eq_of_decomp (D := D) d ((m₁ : ℤ) • (1 : D.Carrier)) 0).1
      have hp1 := (carayolPart_eq_of_decomp (D := D) d ((m₁ : ℤ) • (1 : D.Carrier)) 0).2
      rw [hdecomp, hp0, hp1]
      refine ⟨?_, ?_⟩
      · have heq : quatMap (algebraMap F (New.LocField v)) ((m₁ : ℤ) • (1 : D.Carrier)) *
            ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
            (m₁ : New.LocField v) • ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v) := by
          rw [map_zsmul, map_one, zsmul_one, Algebra.smul_def]; simp
        rw [heq]; exact hm₁_loc v
      · simp
    let S : Subring (carayolAlg D E) :=
      { carrier := {x | ∀ y ∈ carayolRatLattice 𝒪 d g, x * y ∈ carayolRatLattice 𝒪 d g}
        zero_mem' := fun _ _ ↦ by simp
        one_mem' := fun y hy ↦ by simpa using hy
        add_mem' := fun {a b} ha hb y hy ↦ by
          rw [add_mul]; exact (carayolRatLattice 𝒪 d g).add_mem (ha y hy) (hb y hy)
        neg_mem' := fun {a} ha y hy ↦ by
          rw [neg_mul]; exact (carayolRatLattice 𝒪 d g).neg_mem (ha y hy)
        mul_mem' := fun {a b} ha hb y hy ↦ by
          rw [mul_assoc]; exact ha (b * y) (hb y hy) }
    have hle : carayolOrder 𝒪 d ≤ S := Subring.closure_le.mpr <| by
      rintro _ (⟨r, rfl⟩ | ⟨a, ha, rfl⟩) y hy
      · have heq : (⟨(r : E), 0, 0, 0⟩ : carayolAlg D E) * y = (r : E) • y := by
          rcases y with ⟨_, _, _, _⟩
          refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [Algebra.smul_def]
        rw [heq]
        exact (carayolRatLattice_left_stable 𝒪 d g).1 r y hy
      · exact (carayolRatLattice_left_stable 𝒪 d g).2 a ha y hy
    intro x hx
    have hmul : x * ((m₁ : ℤ) • (1 : carayolAlg D E)) = (m₁ : ℤ) • x := by
      rw [mul_smul_comm, mul_one]
    rw [← hmul]
    exact hle hx _ h_one_mem
  · have hpart_mem (q : D.Carrier)
        (hq : ∀ v : New.FinPlace F,
          quatMap (algebraMap F (New.LocField v)) q *
            ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v) ∈ D.localOrder 𝒪 v) :
        ((M * m' : ℕ) : ℤ) • q ∈ 𝒪.carrier := by
      have hp_loc (v : New.FinPlace F) :
          quatMap (algebraMap F (New.LocField v)) ((m' : ℤ) • q) ∈ D.localOrder 𝒪 v := by
        have hinv : ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v) *
            ((D.evalAt v g⁻¹ : (D.atFinPlace v)ˣ) : D.atFinPlace v) = 1 := by
          rw [map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        have heq : quatMap (algebraMap F (New.LocField v)) ((m' : ℤ) • q) =
            (quatMap (algebraMap F (New.LocField v)) q *
              ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v)) *
            ((m' : New.LocField v) • ((D.evalAt v g⁻¹ : (D.atFinPlace v)ˣ) : D.atFinPlace v)) := by
          rw [mul_smul_comm, mul_assoc, hinv, mul_one, map_zsmul, natCast_zsmul, Nat.cast_smul_eq_nsmul]
        rw [heq]
        exact (D.localOrder 𝒪 v).mul_mem (hq v) (hm'_loc v)
      have hres := hM_ord ((m' : ℤ) • q) hp_loc
      rw [Nat.cast_mul, mul_smul]
      exact hres
    have hbase (x : carayolAlg D E) (hx : x ∈ carayolBaseLattice 𝒪 d g) :
        ((M * m' : ℕ) : ℤ) • x ∈ carayolOrder 𝒪 d := by
      have hq0 := hpart_mem (carayolPart0 d x) fun v ↦ (hx v).1
      have hq1 := hpart_mem (carayolPart1 d x) fun v ↦ (hx v).2
      have h0 : quatMap ι (((M * m' : ℕ) : ℤ) • carayolPart0 d x) ∈ carayolOrder 𝒪 d :=
        Subring.subset_closure (Or.inr ⟨_, hq0, rfl⟩)
      have h1 : quatMap ι (((M * m' : ℕ) : ℤ) • carayolPart1 d x) ∈ carayolOrder 𝒪 d :=
        Subring.subset_closure (Or.inr ⟨_, hq1, rfl⟩)
      let sInt : 𝓞 E := 2 * carayolHalfInt F d - 1
      have hsInt : (sInt : E) = sqrtNegDGen F d := by
        show ((2 * carayolHalfInt F d - 1 : 𝓞 E) : E) = sqrtNegDGen F d
        push_cast
        exact carayolHalfInt_two_mul_sub_one (F := F) d
      have hs_mem : (⟨sqrtNegDGen F d, 0, 0, 0⟩ : carayolAlg D E) ∈ carayolOrder 𝒪 d := by
        rw [← hsInt]; exact Subring.subset_closure (Or.inl ⟨sInt, rfl⟩)
      have hmul_s (z : carayolAlg D E) :
          sqrtNegDGen F d • z = (⟨sqrtNegDGen F d, 0, 0, 0⟩ : carayolAlg D E) * z :=
        Algebra.smul_def _ z
      have hdecomp : ((M * m' : ℕ) : ℤ) • x =
          quatMap ι (((M * m' : ℕ) : ℤ) • carayolPart0 d x) +
            ⟨sqrtNegDGen F d, 0, 0, 0⟩ * quatMap ι (((M * m' : ℕ) : ℤ) • carayolPart1 d x) := by
        conv_lhs => rw [carayolPart_decomp d x]
        rw [smul_add, map_zsmul, smul_comm ((M * m' : ℕ) : ℤ) (sqrtNegDGen F d), hmul_s, map_zsmul]
      rw [hdecomp]
      exact (carayolOrder 𝒪 d).add_mem h0 ((carayolOrder 𝒪 d).mul_mem hs_mem h1)
    intro y hy
    change y ∈ Submodule.span (𝓞 E) (carayolBaseLattice 𝒪 d g) at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hbase x hx
    | zero => simp
    | add a b _ _ ha hb =>
      rw [smul_add]; exact (carayolOrder 𝒪 d).add_mem ha hb
    | smul r a _ ha =>
      have hsmul : ((M * m' : ℕ) : ℤ) • (r • a) =
          (⟨(r : E), 0, 0, 0⟩ : carayolAlg D E) * (((M * m' : ℕ) : ℤ) • a) := by
        rw [smul_comm]
        exact Algebra.smul_def r _
      rw [hsmul]
      exact (carayolOrder 𝒪 d).mul_mem (Subring.subset_closure (Or.inl ⟨r, rfl⟩)) ha

end OrderCommensurable

end Lib.HilbertGalois.Carayol
