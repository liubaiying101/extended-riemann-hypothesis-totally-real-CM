module

public import Lib.HilbertGalois.Carayol.CarayolQuatUHPCompact
import Lib.Adelic.Adeles.AdditiveCharacter
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Finite index of the level stabilizer in the norm-one stabilizer of a conjugate order

For an open level `K ≤ D.adelicOrderUnits 𝒪` and `g ∈ Dˣ(𝔸_F^f)`, take `L_g = D ∩ g 𝒪̂ g⁻¹`. It is
a quaternion lattice (an order). Its norm-one stabilizer consists of the `γ` with `nrd γ = 1` and
`g⁻¹ γ g ∈ D.adelicOrderUnits 𝒪`. Since `K` is open in that compact group, `K` contains a principal
congruence subgroup, so the stabilizer is covered by finitely many right translates of
`{γ | g⁻¹ γ g ∈ K}`.

* `exists_quatLattice_gammaStab_finiteIndex`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section Helpers

variable {F : Type} [Field F] [NumberField F]

private def coordQuat {R : Type*} {c₁ c₂ c₃ : R} (i : Fin 4) (q : QuaternionAlgebra R c₁ c₂ c₃) : R :=
  match i with | 0 => q.re | 1 => q.imI | 2 => q.imJ | 3 => q.imK

private def quatBasis (D : QuatAlg F) : Fin 4 → D.Carrier :=
  ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

private lemma exists_pos_nat_mul_mem_ringOfIntegers {ι : Type*} [Finite ι] (f : ι → F) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, IsIntegral ℤ ((n : F) * f i) := by
  obtain ⟨n, hn, hmem⟩ := New.exists_forall_mul_mem_Ô (fun i : ι ↦ algebraMap F (New.𝔸f F) (f i))
  exact ⟨n, Nat.pos_of_ne_zero hn, fun i ↦ New.algebraMap_mem_Ô.mp (by simpa [map_mul, map_natCast] using hmem i)⟩

private lemma exists_pos_nat_smul_mem_order {D : QuatAlg F} (𝒪 : D.QuatOrder) (x : D.Carrier) :
    ∃ n : ℕ, 0 < n ∧ (n : F) • x ∈ 𝒪.carrier := by
  obtain ⟨c, hc, hsum⟩ := Submodule.mem_span_set.mp (𝒪.span_eq_top ▸ Submodule.mem_top : x ∈ _)
  obtain ⟨n, hn, h_int⟩ := exists_pos_nat_mul_mem_ringOfIntegers (fun y : c.support ↦ c y.1)
  refine ⟨n, hn, ?_⟩; rw [← hsum, Finsupp.sum, Finset.smul_sum, ← Finset.sum_attach c.support]
  refine 𝒪.carrier.sum_mem fun y _ ↦ ?_; let r : 𝓞 F := ⟨(n : F) * c y.1, h_int y⟩
  rw [show (n : F) • (c y.1 • y.1) = algebraMap F D.Carrier (r : F) * y.1 by rw [← Algebra.smul_def, smul_smul]; rfl]
  exact 𝒪.carrier.mul_mem (𝒪.int_mem r) (hc y.2)

private lemma exists_pos_nat_smul_basis_mem {D : QuatAlg F} (𝒪 : D.QuatOrder) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ i : Fin 4, (M₀ : F) • quatBasis D i ∈ 𝒪.carrier := by
  choose n hn_pos hn_mem using fun i : Fin 4 ↦ exists_pos_nat_smul_mem_order 𝒪 (quatBasis D i)
  refine ⟨∏ i : Fin 4, n i, Finset.prod_pos fun i _ ↦ hn_pos i, fun i ↦ ?_⟩
  let m : ℕ := ∏ j ∈ Finset.univ.erase i, n j
  have hm : (∏ j : Fin 4, n j) = m * n i := by rw [← Finset.mul_prod_erase Finset.univ n (Finset.mem_univ i), mul_comm]
  rw [show ((∏ j : Fin 4, n j : ℕ) : F) • quatBasis D i = algebraMap F D.Carrier ((m : 𝓞 F) : F) * ((n i : F) • quatBasis D i) by
    rw [hm, Nat.cast_mul, ← Algebra.smul_def, smul_smul]; simp]
  exact 𝒪.carrier.mul_mem (𝒪.int_mem _) (hn_mem i)

private lemma exists_pos_nat_mul_quatAdelic_mem_localOrder {D : QuatAlg F} (𝒪 : D.QuatOrder) (h : D.QuatAdelic) :
    ∃ m : ℕ, 0 < m ∧ ∀ v : New.FinPlace F,
      ((m : New.LocField v) • ((D.evalAt v h : (D.atFinPlace v)ˣ) : D.atFinPlace v)) ∈ D.localOrder 𝒪 v := by
  obtain ⟨M₀, hM₀, hbasis⟩ := exists_pos_nat_smul_basis_mem 𝒪
  let coords : Fin 4 → New.𝔸f F := ![h.val.re, h.val.imI, h.val.imJ, h.val.imK]
  obtain ⟨N, hN, hN_mem⟩ := New.exists_forall_mul_mem_Ô coords
  refine ⟨M₀ * N, Nat.mul_pos hM₀ (Nat.pos_of_ne_zero hN), fun v ↦ ?_⟩
  let c : Fin 4 → New.LocInt v := fun i ↦ ⟨(N : New.LocField v) * (coords i) v, by simpa [New.mem_LocInt] using New.mem_Ô.mp (hN_mem i) v⟩
  let algLoc : New.LocInt v → D.atFinPlace v := algebraMap (New.LocField v) (D.atFinPlace v) ∘ algebraMap (New.LocInt v) (New.LocField v)
  rw [show ((M₀ * N : ℕ) : New.LocField v) • ((D.evalAt v h : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
      ∑ i : Fin 4, algLoc (c i) * quatMap (algebraMap F (New.LocField v)) ((M₀ : F) • quatBasis D i) by
    have h_ev : ((D.evalAt v h : (D.atFinPlace v)ˣ) : D.atFinPlace v) = ⟨h.val.re v, h.val.imI v, h.val.imJ v, h.val.imK v⟩ := rfl
    rw [h_ev, Fin.sum_univ_four]; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> (simp [c, coords, quatBasis, algLoc, quatMap]; ring)]
  exact (D.localOrder 𝒪 v).sum_mem fun i _ ↦
    (D.localOrder 𝒪 v).mul_mem (Subring.subset_closure (Or.inl ⟨c i, rfl⟩)) (Subring.subset_closure (Or.inr ⟨_, hbasis i, rfl⟩))

private lemma localOrder_iff_span_fg {D : QuatAlg F} (𝒪 : D.QuatOrder)
    {s : Finset D.Carrier} (hs_mem : ∀ y ∈ s, y ∈ 𝒪.carrier)
    (hs_span : ∀ x ∈ 𝒪.carrier, ∃ c : s → 𝓞 F, x = ∑ y : s, (c y : F) • (y : D.Carrier))
    (v : New.FinPlace F) (z : D.atFinPlace v) :
    z ∈ D.localOrder 𝒪 v ↔ ∃ a : s → New.LocInt v,
      z = ∑ y : s, (a y : New.LocField v) • quatMap (algebraMap F (New.LocField v)) (y : D.Carrier) := by
  let ιv := algebraMap F (New.LocField v)
  have hquat_sum (x : D.Carrier) (hx : x ∈ 𝒪.carrier) :
      ∃ a : s → New.LocInt v, quatMap ιv x = ∑ y : s, (a y : New.LocField v) • quatMap ιv (y : D.Carrier) := by
    obtain ⟨c, rfl⟩ := hs_span x hx; refine ⟨fun y ↦ ⟨ιv (c y : F), New.mem_Ô.mp (New.coe_mem_Ô (c y)) v⟩, ?_⟩
    simp only [map_sum]; exact Finset.sum_congr rfl fun y _ ↦ by
      rcases (y : D.Carrier) with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatMap, Algebra.smul_def]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · let R : Subring (D.atFinPlace v) :=
      { carrier := {w | ∃ a : s → New.LocInt v, w = ∑ y : s, (a y : New.LocField v) • quatMap ιv (y : D.Carrier)}
        zero_mem' := ⟨0, by simp⟩, one_mem' := by simpa using hquat_sum 1 𝒪.carrier.one_mem
        add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ ↦ (add_smul _ _ _).symm⟩
        neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun y _ ↦ (neg_smul _ _).symm⟩
        mul_mem' := by
          rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
          choose c hc using fun p : s × s ↦ hquat_sum (p.1.1 * p.2.1) (𝒪.carrier.mul_mem (hs_mem _ p.1.2) (hs_mem _ p.2.2))
          refine ⟨fun y ↦ ∑ p : s × s, a p.1 * b p.2 * c p y, ?_⟩
          rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul]
          rw [show (∑ y₁ : s, ∑ y₂ : s, (a y₁ : New.LocField v) • ((b y₂ : New.LocField v) • quatMap ιv (y₁.1 * y₂.1))) =
              ∑ p : s × s, (a p.1 : New.LocField v) • ((b p.2 : New.LocField v) • ∑ y : s, (c p y : New.LocField v) • quatMap ιv y.1) by
            rw [← Fintype.sum_prod_type']; exact Finset.sum_congr rfl fun p _ ↦ by rw [hc p]]
          simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ by simp_rw [← Finset.sum_smul]; congr 1; push_cast; simp [mul_assoc] }
    exact (Subring.closure_le.mpr (by
      rintro w (⟨r, rfl⟩ | ⟨x, hx, rfl⟩)
      · obtain ⟨c, hc⟩ := hquat_sum 1 𝒪.carrier.one_mem; refine ⟨fun y ↦ r * c y, ?_⟩
        rw [Function.comp_apply, show algebraMap (New.LocField v) (D.atFinPlace v) (algebraMap (New.LocInt v) (New.LocField v) r) =
            (r : New.LocField v) • (1 : D.atFinPlace v) by rw [Algebra.smul_def, mul_one]; rfl, ← map_one (quatMap ιv), hc, Finset.smul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_smul]; rfl
      · exact hquat_sum x hx) : D.localOrder 𝒪 v ≤ R) hz
  · rintro ⟨a, rfl⟩; refine (D.localOrder 𝒪 v).sum_mem fun y _ ↦ ?_
    rw [show (a y : New.LocField v) • quatMap ιv (y : D.Carrier) =
        algebraMap (New.LocField v) (D.atFinPlace v) (algebraMap (New.LocInt v) (New.LocField v) (a y)) * quatMap ιv y.1 by rw [Algebra.smul_def]; rfl]
    exact (D.localOrder 𝒪 v).mul_mem (Subring.subset_closure (Or.inl ⟨a y, rfl⟩)) (Subring.subset_closure (Or.inr ⟨y.1, hs_mem y.1 y.2, rfl⟩))

private lemma coordQuat_sum_smul_quatMap {D : QuatAlg F} {v : New.FinPlace F} {s : Finset D.Carrier}
    (i : Fin 4) (a : s → New.LocField v) :
    coordQuat i (∑ y : s, a y • quatMap (algebraMap F (New.LocField v)) (y : D.Carrier)) =
      ∑ y : s, a y * algebraMap F (New.LocField v) (coordQuat i (y : D.Carrier)) := by
  let proj : D.atFinPlace v →+ New.LocField v :=
    { toFun := coordQuat i, map_zero' := by fin_cases i <;> rfl, map_add' _ _ := by fin_cases i <;> rfl }
  change proj (∑ y : s, a y • quatMap (algebraMap F (New.LocField v)) (y : D.Carrier)) = _
  rw [map_sum]; exact Finset.sum_congr rfl fun y _ ↦ by fin_cases i <;> rfl

private lemma exists_pos_nat_mul_coord_mem_Ô {D : QuatAlg F} (𝒪 : D.QuatOrder) :
    ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ x : D.AdelicRing, (∀ v : New.FinPlace F, quatMap (New.evalAt v) x ∈ D.localOrder 𝒪 v) →
      ∀ i : Fin 4, (M₁ : New.𝔸f F) * coordQuat i x ∈ New.Ô F := by
  obtain ⟨s, hs_mem, hs_span⟩ := 𝒪.exists_fg
  obtain ⟨M₁, hM₁, hM₁_int⟩ := exists_pos_nat_mul_mem_ringOfIntegers (fun p : s × Fin 4 ↦ coordQuat p.2 p.1.1)
  refine ⟨M₁, hM₁, fun x hx i ↦ New.mem_Ô.mpr fun v ↦ ?_⟩
  obtain ⟨a, ha⟩ := (localOrder_iff_span_fg 𝒪 hs_mem hs_span v _).mp (hx v)
  have hRHS : (coordQuat i x) v = ∑ y : s, (a y : New.LocField v) * algebraMap F (New.LocField v) (coordQuat i y.1) := by
    rw [← coordQuat_sum_smul_quatMap i (fun y ↦ (a y : New.LocField v))]
    fin_cases i <;> first | exact congrArg QuaternionAlgebra.re ha | exact congrArg QuaternionAlgebra.imI ha |
      exact congrArg QuaternionAlgebra.imJ ha | exact congrArg QuaternionAlgebra.imK ha
  have h_eq : ((M₁ : New.𝔸f F) * coordQuat i x) v =
      ∑ y : s, (a y : New.LocField v) * algebraMap F (New.LocField v) ((M₁ : F) * coordQuat i y.1) := by
    rw [show ((M₁ : New.𝔸f F) * coordQuat i x) v = (M₁ : New.LocField v) * (coordQuat i x) v by simp, hRHS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [map_mul, map_natCast]; ring
  exact New.mem_LocInt.mp <| h_eq ▸ (New.LocInt v).sum_mem fun y _ ↦
    Subring.mul_mem (New.LocInt v).toSubring (a y).2 (New.mem_Ô.mp (New.algebraMap_mem_Ô.mpr (hM₁_int (y, i))) v)

private lemma exists_pos_nat_smul_mem_quatOrder_of_localOrder {D : QuatAlg F} (𝒪 : D.QuatOrder) :
    ∃ M : ℕ, 0 < M ∧ ∀ p : D.Carrier, (∀ v : New.FinPlace F, quatMap (algebraMap F (New.LocField v)) p ∈ D.localOrder 𝒪 v) →
      (M : ℤ) • p ∈ 𝒪.carrier := by
  obtain ⟨M₀, hM₀, hbasis⟩ := exists_pos_nat_smul_basis_mem 𝒪; obtain ⟨M₁, hM₁, hÔ⟩ := exists_pos_nat_mul_coord_mem_Ô 𝒪
  refine ⟨M₀ * M₁, Nat.mul_pos hM₀ hM₁, fun p hp ↦ ?_⟩
  have hcoord_int (i : Fin 4) : IsIntegral ℤ ((M₁ : F) * coordQuat i p) := New.algebraMap_mem_Ô.mp <| by
    rw [show algebraMap F (New.𝔸f F) ((M₁ : F) * coordQuat i p) = (M₁ : New.𝔸f F) * coordQuat i (quatMap (algebraMap F (New.𝔸f F)) p) by
      rw [map_mul, map_natCast]; congr 1; fin_cases i <;> rfl]
    exact hÔ _ (fun v ↦ hp v) i
  let r : Fin 4 → 𝓞 F := fun i ↦ ⟨(M₁ : F) * coordQuat i p, hcoord_int i⟩
  rw [show ((M₀ * M₁ : ℕ) : ℤ) • p = ∑ i : Fin 4, algebraMap F D.Carrier ((r i : 𝓞 F) : F) * ((M₀ : F) • quatBasis D i) by
    rw [Fin.sum_univ_four]; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> (simp [r, quatBasis, coordQuat, Algebra.smul_def]; ring)]
  exact 𝒪.carrier.sum_mem fun i _ ↦ 𝒪.carrier.mul_mem (𝒪.int_mem (r i)) (hbasis i)

private def conjLattice (D : QuatAlg F) (𝒪 : D.QuatOrder) (g : D.QuatAdelic) : AddSubgroup D.Carrier where
  carrier := {x : D.Carrier | ∀ v : New.FinPlace F, ((D.evalAt v g⁻¹ : (D.atFinPlace v)ˣ) : D.atFinPlace v) *
    quatMap (algebraMap F (New.LocField v)) x * ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v) ∈ D.localOrder 𝒪 v}
  zero_mem' v := by simp
  add_mem' hx hy v := by simp only [map_add, mul_add, add_mul]; exact (D.localOrder 𝒪 v).add_mem (hx v) (hy v)
  neg_mem' hx v := by simp only [map_neg, mul_neg, neg_mul]; exact (D.localOrder 𝒪 v).neg_mem (hx v)

private lemma isQuatLattice_conjLattice (D : QuatAlg F) (𝒪 : D.QuatOrder) (g : D.QuatAdelic) :
    IsQuatLattice (conjLattice D 𝒪 g) := by
  classical
  obtain ⟨m₁, hm₁, hm₁_loc⟩ := exists_pos_nat_mul_quatAdelic_mem_localOrder 𝒪 g⁻¹
  obtain ⟨m₂, hm₂, hm₂_loc⟩ := exists_pos_nat_mul_quatAdelic_mem_localOrder 𝒪 g
  obtain ⟨M, hM, hM_ord⟩ := exists_pos_nat_smul_mem_quatOrder_of_localOrder 𝒪
  have h_to_L (x : D.Carrier) (hx : x ∈ 𝒪.carrier) : (m₁ * m₂) • x ∈ conjLattice D 𝒪 g := fun v ↦ by
    rw [show ((D.evalAt v g⁻¹ : (D.atFinPlace v)ˣ) : D.atFinPlace v) * quatMap (algebraMap F (New.LocField v)) ((m₁ * m₂) • x) *
        ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
        ((m₁ : New.LocField v) • ((D.evalAt v g⁻¹ : (D.atFinPlace v)ˣ) : D.atFinPlace v)) * quatMap (algebraMap F (New.LocField v)) x *
          ((m₂ : New.LocField v) • ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v)) by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (New.LocField v), mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, ← Nat.cast_mul, mul_comm m₂ m₁]]
    exact (D.localOrder 𝒪 v).mul_mem ((D.localOrder 𝒪 v).mul_mem (hm₁_loc v) (Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩))) (hm₂_loc v)
  have h_to_O (y : D.Carrier) (hy : y ∈ conjLattice D 𝒪 g) : (M * (m₂ * m₁)) • y ∈ 𝒪.carrier := by
    have hloc : ∀ v : New.FinPlace F, quatMap (algebraMap F (New.LocField v)) ((m₂ * m₁) • y) ∈ D.localOrder 𝒪 v := fun v ↦ by
      have h_id : ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v) * ((D.evalAt v g⁻¹ : (D.atFinPlace v)ˣ) : D.atFinPlace v) = 1 := by
        rw [map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h_conj : ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v) * (((D.evalAt v g⁻¹ : (D.atFinPlace v)ˣ) : D.atFinPlace v) *
            quatMap (algebraMap F (New.LocField v)) y * ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v)) *
          ((D.evalAt v g⁻¹ : (D.atFinPlace v)ˣ) : D.atFinPlace v) = quatMap (algebraMap F (New.LocField v)) y := by
        simp only [mul_assoc, h_id, mul_one]; rw [← mul_assoc, h_id, one_mul]
      rw [show quatMap (algebraMap F (New.LocField v)) ((m₂ * m₁) • y) = ((m₂ : New.LocField v) • ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v)) *
            (((D.evalAt v g⁻¹ : (D.atFinPlace v)ˣ) : D.atFinPlace v) * quatMap (algebraMap F (New.LocField v)) y *
              ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v)) * ((m₁ : New.LocField v) • ((D.evalAt v g⁻¹ : (D.atFinPlace v)ˣ) : D.atFinPlace v)) by
        rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm m₂ m₁, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul, h_conj, map_nsmul]]
      exact (D.localOrder 𝒪 v).mul_mem ((D.localOrder 𝒪 v).mul_mem (hm₂_loc v) (hy v)) (hm₁_loc v)
    simpa [smul_smul, mul_assoc] using hM_ord ((m₂ * m₁) • y) hloc
  refine ⟨?_, fun x ↦ ?_⟩
  · obtain ⟨s, _, hs_span⟩ := 𝒪.exists_fg; let bF := RingOfIntegers.basis F
    let T : Finset D.Carrier := (Finset.univ : Finset (Module.Free.ChooseBasisIndex ℤ (𝓞 F))).biUnion fun i ↦ s.image fun y ↦ ((bF i : F) • y)
    let O_sub : Submodule ℤ D.Carrier := 𝒪.carrier.toAddSubgroup.toIntSubmodule
    have hO_le : O_sub ≤ Submodule.span ℤ (T : Set D.Carrier) := fun x hx ↦ by
      obtain ⟨c, rfl⟩ := hs_span x hx; refine Submodule.sum_mem _ fun y _ ↦ ?_
      rw [← bF.sum_repr (c y)]; push_cast; rw [Finset.sum_smul]; exact Submodule.sum_mem _ fun i _ ↦ by
        rw [smul_assoc]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨y.1, y.2, rfl⟩⟩)))
    have _ : Module.Finite ℤ O_sub := Module.Finite.of_injective (Submodule.inclusion hO_le) (Submodule.inclusion_injective hO_le)
    let L_sub : Submodule ℤ D.Carrier := (conjLattice D 𝒪 g).toIntSubmodule
    let φ : L_sub →ₗ[ℤ] O_sub := ⟨⟨fun y ↦ ⟨(M * (m₂ * m₁)) • y.1, h_to_O y.1 y.2⟩,
      fun _ _ ↦ Subtype.ext (smul_add _ _ _)⟩, fun r y ↦ Subtype.ext (smul_comm (M * (m₂ * m₁)) r y.1)⟩
    have _ : Module.Finite ℤ L_sub := Module.Finite.of_injective φ fun y₁ y₂ h ↦ by
      have h0 : (M * (m₂ * m₁)) • y₁.1 = (M * (m₂ * m₁)) • y₂.1 := congrArg Subtype.val h
      have h1 : ((M * (m₂ * m₁) : ℕ) : ℚ) • y₁.1 = ((M * (m₂ * m₁) : ℕ) : ℚ) • y₂.1 := by simpa only [Nat.cast_smul_eq_nsmul] using h0
      exact Subtype.ext (smul_right_injective D.Carrier (Nat.cast_ne_zero.mpr (by positivity)) h1)
    have hmap : (Submodule.map L_sub.subtype ⊤).FG := (Module.Finite.fg_top (R := ℤ) (M := L_sub)).map L_sub.subtype
    rw [Submodule.map_subtype_top] at hmap; exact (Submodule.fg_iff_addSubgroup_fg L_sub).mp hmap
  · obtain ⟨n₀, hn₀, hx₀⟩ := exists_pos_nat_smul_mem_order 𝒪 x
    have hx₀' : n₀ • x ∈ 𝒪.carrier := by rwa [← Nat.cast_smul_eq_nsmul F n₀ x]
    have hmul : (m₁ * m₂ * n₀) • x = (m₁ * m₂) • (n₀ • x) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_mul, mul_smul]
    exact ⟨(m₁ * m₂) * n₀, Nat.mul_pos (Nat.mul_pos hm₁ hm₂) hn₀, by rw [hmul]; exact h_to_L _ hx₀'⟩

private lemma continuous_quat_coord {T : Type*} [TopologicalSpace T] {c₁ c₂ c₃ : T} (i : Fin 4) :
    Continuous (coordQuat i : QuaternionAlgebra T c₁ c₂ c₃ → T) := by
  rw [show (coordQuat i : QuaternionAlgebra T c₁ c₂ c₃ → T) = fun q ↦ QuaternionAlgebra.equivTuple c₁ c₂ c₃ q i by ext q; fin_cases i <;> rfl]
  exact (continuous_apply i).comp continuous_induced_dom

private lemma continuous_quat_of_coords {X T : Type*} [TopologicalSpace X] [TopologicalSpace T] {c₁ c₂ c₃ : T}
    {f : X → QuaternionAlgebra T c₁ c₂ c₃} (h : ∀ i : Fin 4, Continuous fun x ↦ coordQuat i (f x)) : Continuous f :=
  continuous_induced_rng.mpr (continuous_pi fun i ↦ by
    dsimp only [Function.comp_def]
    rw [show (fun x ↦ (QuaternionAlgebra.equivTuple c₁ c₂ c₃ (f x)) i) = fun x ↦ coordQuat i (f x) by ext x; fin_cases i <;> rfl]
    exact h i)

private lemma t2Space_quat {T : Type*} [TopologicalSpace T] [T2Space T] {c₁ c₂ c₃ : T} : T2Space (QuaternionAlgebra T c₁ c₂ c₃) :=
  (Topology.IsEmbedding.mk ⟨rfl⟩ (QuaternionAlgebra.equivTuple c₁ c₂ c₃).injective).t2Space

private lemma continuous_quat_mul {T : Type*} [CommRing T] [TopologicalSpace T] [IsTopologicalRing T] {c₁ c₂ c₃ : T} :
    Continuous (fun p : QuaternionAlgebra T c₁ c₂ c₃ × QuaternionAlgebra T c₁ c₂ c₃ ↦ p.1 * p.2) := by
  have c1 (i : Fin 4) : Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × QuaternionAlgebra T c₁ c₂ c₃ ↦ coordQuat i p.1 :=
    (continuous_quat_coord (T := T) i).comp continuous_fst
  have c2 (i : Fin 4) : Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × QuaternionAlgebra T c₁ c₂ c₃ ↦ coordQuat i p.2 :=
    (continuous_quat_coord (T := T) i).comp continuous_snd
  have h0 : Continuous (fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ p.1.re) := c1 0; have h1 : Continuous (fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ p.1.imI) := c1 1; have h2 : Continuous (fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ p.1.imJ) := c1 2; have h3 : Continuous (fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ p.1.imK) := c1 3
  have k0 : Continuous (fun p : _ × QuaternionAlgebra T c₁ c₂ c₃ ↦ p.2.re) := c2 0; have k1 : Continuous (fun p : _ × QuaternionAlgebra T c₁ c₂ c₃ ↦ p.2.imI) := c2 1; have k2 : Continuous (fun p : _ × QuaternionAlgebra T c₁ c₂ c₃ ↦ p.2.imJ) := c2 2; have k3 : Continuous (fun p : _ × QuaternionAlgebra T c₁ c₂ c₃ ↦ p.2.imK) := c2 3
  refine continuous_quat_of_coords fun i ↦ by
    fin_cases i <;> simp only [coordQuat, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> fun_prop

private lemma continuous_quatMap {R S : Type*} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S]
    {a b : R} (φ : R →+* S) (hφ : Continuous φ) : Continuous (quatMap φ : ℍ[R, a, b] → ℍ[S, φ a, φ b]) :=
  continuous_quat_of_coords (c₁ := φ a) (c₂ := 0) (c₃ := φ b) fun i ↦ by
    rw [show (fun x : ℍ[R, a, b] ↦ coordQuat i (quatMap φ x)) = fun x ↦ φ (coordQuat i x) by ext x; fin_cases i <;> rfl]
    exact hφ.comp (continuous_quat_coord i)

private lemma isCompact_localOrder {D : QuatAlg F} (𝒪 : D.QuatOrder) (v : New.FinPlace F) :
    IsCompact (D.localOrder 𝒪 v : Set (D.atFinPlace v)) := by
  classical
  obtain ⟨s, hs_mem, hs_span⟩ := 𝒪.exists_fg
  let φ : (s → New.LocInt v) → D.atFinPlace v := fun a ↦ ∑ y : s, (a y : New.LocField v) • quatMap (algebraMap F (New.LocField v)) y.1
  have h_img : (D.localOrder 𝒪 v : Set (D.atFinPlace v)) = Set.range φ := by
    ext z; simp only [SetLike.mem_coe, Set.mem_range, eq_comm]; exact localOrder_iff_span_fg 𝒪 hs_mem hs_span v z
  have h_cont : Continuous φ := continuous_quat_of_coords fun i ↦ by
    rw [show (fun a : s → New.LocInt v ↦ coordQuat i (φ a)) =
        fun a ↦ ∑ y : s, (a y : New.LocField v) * algebraMap F (New.LocField v) (coordQuat i y.1) from
      funext fun a ↦ coordQuat_sum_smul_quatMap i (fun y ↦ (a y : New.LocField v))]
    exact Finset.univ.induction (by simp [continuous_const]) fun y S hy ih ↦ by
      simp only [Finset.sum_insert hy]; exact ((continuous_subtypeVal.comp (continuous_apply y)).mul continuous_const).add ih
  exact h_img ▸ isCompact_range h_cont

private lemma isCompact_adelicOrderUnits {D : QuatAlg F} (𝒪 : D.QuatOrder) : IsCompact (D.adelicOrderUnits 𝒪 : Set D.QuatAdelic) := by
  obtain ⟨M₁, hM₁, hÔ⟩ := exists_pos_nat_mul_coord_mem_Ô 𝒪
  let uM : (New.𝔸f F)ˣ := (New.isUnit_natCast_finAdele hM₁.ne').unit
  let C₀ : Set (New.𝔸f F) := (fun x : New.𝔸f F ↦ uM⁻¹.val * x) '' (New.Ô F : Set (New.𝔸f F))
  have hC₀ : IsCompact C₀ := New.isCompact_Ô.image (continuous_const.mul continuous_id)
  let eqv := QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)
  have h_inv : Continuous eqv.symm := continuous_induced_rng.mpr (by rw [show ⇑eqv ∘ ⇑eqv.symm = id from funext eqv.apply_symm_apply]; exact continuous_id)
  let e : D.AdelicRing ≃ₜ (Fin 4 → New.𝔸f F) := ⟨eqv, continuous_induced_dom, h_inv⟩
  let B : Set D.AdelicRing := e ⁻¹' (Set.univ.pi fun _ : Fin 4 ↦ C₀)
  have hB : IsCompact B := e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ hC₀)
  have h_mem_B (x : D.AdelicRing) (hx : ∀ v : New.FinPlace F, quatMap (New.evalAt v) x ∈ D.localOrder 𝒪 v) : x ∈ B := by
    refine Set.mem_preimage.mpr fun i _ ↦ ?_; rw [show e x i = coordQuat i x by fin_cases i <;> rfl]
    exact ⟨(M₁ : New.𝔸f F) * coordQuat i x, hÔ x hx i, by
      change uM⁻¹.val * (uM.val * coordQuat i x) = coordQuat i x; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]⟩
  let S : Set (D.AdelicRing × D.AdelicRingᵐᵒᵖ) := {p | p.1 * p.2.unop = 1} ∩ {p | p.2.unop * p.1 = 1} ∩
    ⋂ v : New.FinPlace F, ({p | quatMap (New.evalAt v) p.1 ∈ D.localOrder 𝒪 v} ∩ {p | quatMap (New.evalAt v) p.2.unop ∈ D.localOrder 𝒪 v})
  have hS_img : Units.embedProduct D.AdelicRing '' (D.adelicOrderUnits 𝒪 : Set D.QuatAdelic) = S := by
    ext p; exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨⟨u.val_inv, u.inv_val⟩, Set.mem_iInter.mpr fun v ↦ ⟨(hu v).1, (hu v).2⟩⟩,
      by rintro ⟨⟨h1, h2⟩, hv⟩; have hv' := Set.mem_iInter.mp hv; exact ⟨⟨p.1, p.2.unop, h1, h2⟩, fun v ↦ ⟨(hv' v).1, (hv' v).2⟩, Prod.ext rfl rfl⟩⟩
  have _ : T2Space D.AdelicRing := t2Space_quat
  have hS_closed : IsClosed S := by
    refine ((isClosed_eq (continuous_quat_mul.comp (continuous_fst.prodMk (MulOpposite.continuous_unop.comp continuous_snd))) continuous_const).inter
      (isClosed_eq (continuous_quat_mul.comp ((MulOpposite.continuous_unop.comp continuous_snd).prodMk continuous_fst)) continuous_const)).inter
      (isClosed_iInter fun v ↦ ?_)
    have _ : T2Space (D.atFinPlace v) := t2Space_quat
    have hc : IsClosed (D.localOrder 𝒪 v : Set (D.atFinPlace v)) := (isCompact_localOrder 𝒪 v).isClosed
    have hev : Continuous (quatMap (New.evalAt v) : D.AdelicRing → D.atFinPlace v) := continuous_quatMap (New.evalAt v) (New.continuous_evalAt v)
    exact (hc.preimage (hev.comp continuous_fst)).inter (hc.preimage (hev.comp (MulOpposite.continuous_unop.comp continuous_snd)))
  have hB_opp : IsCompact (MulOpposite.unop ⁻¹' B : Set D.AdelicRingᵐᵒᵖ) :=
    (show (MulOpposite.unop ⁻¹' B : Set D.AdelicRingᵐᵒᵖ) = MulOpposite.op '' B by
      ext x; exact ⟨fun hx ↦ ⟨x.unop, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩) ▸ hB.image MulOpposite.continuous_op
  have hS_comp : IsCompact S := (hB.prod hB_opp).of_isClosed_subset hS_closed fun p ⟨_, hv⟩ ↦
    have hv' := Set.mem_iInter.mp hv; ⟨h_mem_B p.1 fun v ↦ (hv' v).1, h_mem_B p.2.unop fun v ↦ (hv' v).2⟩
  exact (Topology.IsEmbedding.mk Units.isInducing_embedProduct (Units.embedProduct_injective (α := D.AdelicRing))).isCompact_iff.mpr (hS_img ▸ hS_comp)

end Helpers

section QuatCongruenceStab

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Finite index of the level stabilizer.** For an open `K ≤ D.adelicOrderUnits 𝒪` and an adelic
`g`, there is a quaternion lattice `L` and a finite set `s` in its norm-one stabilizer such that
every `γ` in the stabilizer has `γ * δ` in the level stabilizer `g K g⁻¹` for some `δ ∈ s`. -/
theorem exists_quatLattice_gammaStab_finiteIndex {D : QuatAlg F} (𝒪 : D.QuatOrder)
    {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic) :
    ∃ L : AddSubgroup D.Carrier, IsQuatLattice L ∧
      ∃ s : Finset D.Carrier, (∀ δ ∈ s, δ ∈ quatLatticeStab D L) ∧
        ∀ γ ∈ quatLatticeStab D L, ∃ δ ∈ s, ∃ hγδ : γ * δ ∈ quatLatticeStab D L,
          g⁻¹ * D.diagEmb (quatUnitOfNrdOne D (γ * δ) hγδ.1) * g ∈ K := by
  classical
  let L := conjLattice D 𝒪 g; refine ⟨L, isQuatLattice_conjLattice D 𝒪 g, ?_⟩
  have h_one : (1 : D.Carrier) ∈ L := fun v ↦ by
    have h1 : ((D.evalAt v g⁻¹ : (D.atFinPlace v)ˣ) : D.atFinPlace v) * ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v) = 1 := by
      rw [map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    change ((D.evalAt v g⁻¹ : (D.atFinPlace v)ˣ) : D.atFinPlace v) * quatMap (algebraMap F (New.LocField v)) 1 *
        ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v) ∈ _
    rw [map_one, mul_one, h1]; exact (D.localOrder 𝒪 v).one_mem
  have h_mul_stab {γ δ : D.Carrier} (hγ : γ ∈ quatLatticeStab D L) (hδ : δ ∈ quatLatticeStab D L) : γ * δ ∈ quatLatticeStab D L :=
    ⟨by rw [map_mul, hγ.1, hδ.1, mul_one], fun x ↦ by rw [mul_assoc]; exact (hδ.2 x).trans (hγ.2 _)⟩
  have h_star_stab {δ : D.Carrier} (hδ : δ ∈ quatLatticeStab D L) : star δ ∈ quatLatticeStab D L :=
    ⟨calc D.nrd (star δ) = D.nrd (star δ) * D.nrd δ := by rw [hδ.1, mul_one]
        _ = D.nrd (star δ * δ) := (map_mul D.nrd _ _).symm
        _ = 1 := by rw [star_mul_eq_one_of_nrd_eq_one hδ.1, map_one],
      fun x ↦ by rw [hδ.2 (star δ * x), ← mul_assoc, mul_star_eq_one_of_nrd_eq_one hδ.1, one_mul]⟩
  have h_mem_adelic {γ : D.Carrier} (hγ : γ ∈ quatLatticeStab D L) :
      g⁻¹ * D.diagEmb (quatUnitOfNrdOne D γ hγ.1) * g ∈ D.adelicOrderUnits 𝒪 := by
    have hγL : γ ∈ L := by simpa only [mul_one] using (hγ.2 1).mp h_one
    have hγ_invL : star γ ∈ L := (hγ.2 (star γ)).mpr (by rw [mul_star_eq_one_of_nrd_eq_one hγ.1]; exact h_one)
    intro v
    have hev (q : D.Carrierˣ) : ((D.evalAt v (g⁻¹ * D.diagEmb q * g) : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
        ((D.evalAt v g⁻¹ : (D.atFinPlace v)ˣ) : D.atFinPlace v) * quatMap (algebraMap F (New.LocField v)) q.val *
          ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v) := by
      have hq : ((D.evalAt v (D.diagEmb q) : (D.atFinPlace v)ˣ) : D.atFinPlace v) = quatMap (algebraMap F (New.LocField v)) q.val :=
        QuaternionAlgebra.ext rfl rfl rfl rfl
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hq]
    have h_inv_eq : (g⁻¹ * D.diagEmb (quatUnitOfNrdOne D γ hγ.1) * g)⁻¹ =
        g⁻¹ * D.diagEmb (quatUnitOfNrdOne D γ hγ.1)⁻¹ * g := by simp only [mul_inv_rev, inv_inv, map_inv, mul_assoc]
    exact ⟨by rw [hev]; exact hγL v, by rw [h_inv_eq, hev]; exact hγ_invL v⟩
  have _ : ContinuousMul D.AdelicRing := ⟨continuous_quat_mul⟩
  have h_cont_right (u : D.QuatAdelic) : Continuous fun x : D.QuatAdelic ↦ x * u⁻¹ := by
    rw [Units.isInducing_embedProduct.continuous_iff]
    have heq : (fun x : D.QuatAdelic ↦ Units.embedProduct D.AdelicRing (x * u⁻¹)) =
        fun x ↦ (x.val * u⁻¹.val, MulOpposite.op (u.val * x⁻¹.val)) :=
      funext fun x ↦ Prod.ext rfl (congrArg MulOpposite.op (by rw [mul_inv_rev, inv_inv, Units.val_mul]))
    change Continuous fun x : D.QuatAdelic ↦ Units.embedProduct D.AdelicRing (x * u⁻¹); rw [heq]
    exact ((continuous_fst.comp Units.isInducing_embedProduct.continuous).mul continuous_const).prodMk
      (MulOpposite.continuous_op.comp (continuous_const.mul (MulOpposite.continuous_unop.comp (continuous_snd.comp Units.isInducing_embedProduct.continuous))))
  let S (u : D.QuatAdelic) : Set D.QuatAdelic := (fun x ↦ x * u⁻¹) ⁻¹' (K : Set D.QuatAdelic)
  obtain ⟨t, _, ht_fin, ht_cov⟩ := (isCompact_adelicOrderUnits 𝒪).elim_finite_subcover_image
    (fun u _ ↦ hKo.preimage (h_cont_right u)) (fun u hu ↦ Set.mem_biUnion hu (by show u * u⁻¹ ∈ K; rw [mul_inv_cancel]; exact K.one_mem))
  let _ := hK
  let P (u : D.QuatAdelic) : Prop := ∃ δ : D.Carrier, ∃ hδ : δ ∈ quatLatticeStab D L, g⁻¹ * D.diagEmb (quatUnitOfNrdOne D δ hδ.1) * g ∈ S u
  let pick (u : D.QuatAdelic) : D.Carrier := if h : P u then star h.choose else 1
  refine ⟨(ht_fin.toFinset.filter P).image pick, ?_, ?_⟩
  · intro δ hδs; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hδs
    have hPu : P u := (Finset.mem_filter.mp hu).2; dsimp [pick]; split_ifs; exact h_star_stab hPu.choose_spec.choose
  · intro γ hγ
    obtain ⟨u, hu_mem, hx_Su⟩ := Set.mem_iUnion₂.mp (ht_cov (h_mem_adelic hγ))
    have hPu : P u := ⟨γ, hγ, hx_Su⟩; let δ₀ := hPu.choose; have hδ₀ : δ₀ ∈ quatLatticeStab D L := hPu.choose_spec.choose
    have hpick : pick u = star δ₀ := by dsimp [pick]; split_ifs; rfl
    refine ⟨pick u, Finset.mem_image_of_mem pick (Finset.mem_filter.mpr ⟨ht_fin.mem_toFinset.mpr hu_mem, hPu⟩), h_mul_stab hγ (hpick ▸ h_star_stab hδ₀), ?_⟩
    have h_unit_eq : quatUnitOfNrdOne D (γ * pick u) (h_mul_stab hγ (hpick ▸ h_star_stab hδ₀)).1 =
        quatUnitOfNrdOne D γ hγ.1 * (quatUnitOfNrdOne D δ₀ hδ₀.1)⁻¹ := Units.ext (by change γ * pick u = γ * star δ₀; rw [hpick])
    have h_prod : g⁻¹ * (D.diagEmb (quatUnitOfNrdOne D γ hγ.1) * (D.diagEmb (quatUnitOfNrdOne D δ₀ hδ₀.1))⁻¹) * g =
        ((g⁻¹ * D.diagEmb (quatUnitOfNrdOne D γ hγ.1) * g) * u⁻¹) *
          ((g⁻¹ * D.diagEmb (quatUnitOfNrdOne D δ₀ hδ₀.1) * g) * u⁻¹)⁻¹ := by
      simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
    rw [h_unit_eq, map_mul, map_inv, h_prod]; exact K.mul_mem hx_Su (K.inv_mem hPu.choose_spec.choose_spec)

end QuatCongruenceStab

end Lib.HilbertGalois.Carayol
