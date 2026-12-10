module

public import Lib.HilbertGalois.Carayol.CarayolQuatLattice
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Elements of reduced norm one carrying one quaternion lattice into another

For quaternion lattices `M, L ⊆ D`, the set of `u` with `nrd u = 1` and `u M ⊆ L` is a finite union
of cosets `γ u₀` with `γ` in the norm-one stabilizer of `L`.

Proof: pick `N > 0` with `N L ⊆ M`. Then `u L ⊆ N⁻¹ L`, and `u⁻¹ = star u` satisfies
`u⁻¹ L ⊆ K⁻¹ L` with `K = N ^ (4 [F : ℚ])` (index count: `u` has determinant `1` over `ℚ`). If
`u, u'` are congruent modulo `{d | d L ⊆ K L}`, then `u' u⁻¹` and `u u'⁻¹` preserve `L`. The quotient
of `{d | d L ⊆ K⁻¹ L}` by `{d | d L ⊆ K L}` is finite.

* `quatLatticeStab`: `{γ | nrd γ = 1 ∧ γ L = L}`.
* `mul_star_eq_one_of_nrd_eq_one`, `star_mem_quatLatticeStab`, `mul_mem_quatLatticeStab`.
* `exists_finset_quatLatticeStab_cosets`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section QuatCosetFinite

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The norm-one stabilizer of an additive subgroup `L` of `D` under left multiplication. -/
def quatLatticeStab (D : QuatAlg F) (L : AddSubgroup D.Carrier) : Set D.Carrier :=
  {γ | D.nrd γ = 1 ∧ ∀ x : D.Carrier, x ∈ L ↔ γ * x ∈ L}

/-- For `nrd γ = 1`, `γ * star γ = 1`. -/
theorem mul_star_eq_one_of_nrd_eq_one {D : QuatAlg F} {γ : D.Carrier} (hγ : D.nrd γ = 1) :
    γ * star γ = 1 := by
  let _ := ‹NumberField F›; let _ := ‹NumberField.IsTotallyReal F›
  rw [QuaternionAlgebra.mul_star_eq_coe]
  change ((D.nrd γ : F) : D.Carrier) = 1
  rw [hγ, QuaternionAlgebra.coe_one]

/-- For `nrd γ = 1`, `star γ * γ = 1`. -/
theorem star_mul_eq_one_of_nrd_eq_one {D : QuatAlg F} {γ : D.Carrier} (hγ : D.nrd γ = 1) :
    star γ * γ = 1 := by
  let _ := ‹NumberField F›; let _ := ‹NumberField.IsTotallyReal F›
  have hcomm : star γ * γ = γ * star γ := by ext <;> simp <;> ring
  rw [hcomm, mul_star_eq_one_of_nrd_eq_one hγ]

/-- The stabilizer contains `1`. -/
theorem one_mem_quatLatticeStab (D : QuatAlg F) (L : AddSubgroup D.Carrier) :
    (1 : D.Carrier) ∈ quatLatticeStab D L := by
  let _ := ‹NumberField F›; let _ := ‹NumberField.IsTotallyReal F›
  exact ⟨map_one D.nrd, fun x ↦ by simp⟩

/-- The stabilizer is closed under products. -/
theorem mul_mem_quatLatticeStab {D : QuatAlg F} {L : AddSubgroup D.Carrier} {γ γ' : D.Carrier}
    (hγ : γ ∈ quatLatticeStab D L) (hγ' : γ' ∈ quatLatticeStab D L) :
    γ * γ' ∈ quatLatticeStab D L := by
  let _ := ‹NumberField F›; let _ := ‹NumberField.IsTotallyReal F›
  refine ⟨by rw [map_mul, hγ.1, hγ'.1, mul_one], fun x ↦ ?_⟩
  rw [mul_assoc]
  exact (hγ'.2 x).trans (hγ.2 (γ' * x))

/-- The stabilizer is closed under conjugation, which is the inverse there. -/
theorem star_mem_quatLatticeStab {D : QuatAlg F} {L : AddSubgroup D.Carrier} {γ : D.Carrier}
    (hγ : γ ∈ quatLatticeStab D L) : star γ ∈ quatLatticeStab D L := by
  let _ := ‹NumberField F›; let _ := ‹NumberField.IsTotallyReal F›
  have hnrd : D.nrd (star γ) = 1 := by
    have h1 := star_mul_eq_one_of_nrd_eq_one hγ.1
    change (star γ * star (star γ)).re = 1
    rw [star_star, h1, QuaternionAlgebra.re_one]
  refine ⟨hnrd, fun x ↦ ?_⟩
  have hleft : γ * (star γ * x) = x := by
    rw [← mul_assoc, mul_star_eq_one_of_nrd_eq_one hγ.1, one_mul]
  exact ⟨fun hx ↦ (hγ.2 _).mpr (by rwa [hleft]), fun hx ↦ by rw [← hleft]; exact (hγ.2 _).mp hx⟩

private lemma det_mulLeft_eq_nrd_sq (D : QuatAlg F) (u : D.Carrier) :
    LinearMap.det (LinearMap.mulLeft F u) = (D.nrd u) ^ 2 := by
  let _ := ‹NumberField F›; let _ := ‹NumberField.IsTotallyReal F›
  let b := QuaternionAlgebra.basisOneIJK (R := F) D.a 0 D.b
  have hb0 : b 0 = (1 : D.Carrier) := by ext <;> simp [b, QuaternionAlgebra.basisOneIJK, QuaternionAlgebra.coe_linearEquivTuple_symm]
  have hb1 : b 1 = ⟨0, 1, 0, 0⟩ := by ext <;> simp [b, QuaternionAlgebra.basisOneIJK, QuaternionAlgebra.coe_linearEquivTuple_symm]
  have hb2 : b 2 = ⟨0, 0, 1, 0⟩ := by ext <;> simp [b, QuaternionAlgebra.basisOneIJK, QuaternionAlgebra.coe_linearEquivTuple_symm]
  have hb3 : b 3 = ⟨0, 0, 0, 1⟩ := by ext <;> simp [b, QuaternionAlgebra.basisOneIJK, QuaternionAlgebra.coe_linearEquivTuple_symm]
  have hM : LinearMap.toMatrix b b (LinearMap.mulLeft F u) =
      !![u.re, D.a * u.imI, D.b * u.imJ, -D.a * D.b * u.imK;
         u.imI, u.re, D.b * u.imK, -D.b * u.imJ;
         u.imJ, -D.a * u.imK, u.re, D.a * u.imI;
         u.imK, -u.imJ, u.imI, u.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, hb0, hb1, hb2, hb3, b,
        QuaternionAlgebra.coe_basisOneIJK_repr]
  have hs0 : ∀ k, Fin.succAbove (0 : Fin 4) k = ![1, 2, 3] k := fun k ↦ by fin_cases k <;> rfl
  have hs1 : ∀ k, Fin.succAbove (1 : Fin 4) k = ![0, 2, 3] k := fun k ↦ by fin_cases k <;> rfl
  have hs2 : ∀ k, Fin.succAbove (2 : Fin 4) k = ![0, 1, 3] k := fun k ↦ by fin_cases k <;> rfl
  have hs3 : ∀ k, Fin.succAbove (3 : Fin 4) k = ![0, 1, 2] k := fun k ↦ by fin_cases k <;> rfl
  rw [← LinearMap.det_toMatrix b, hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, hs0, hs1, hs2, hs3, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, one_mul]
  dsimp [QuatAlg.nrd, quatNrd]; simp; ring

private lemma exists_nat_smul_subset {D : QuatAlg F} {M L : AddSubgroup D.Carrier}
    (hM : IsQuatLattice M) (hL : IsQuatLattice L) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ L, N • x ∈ M := by
  classical
  let _ := ‹NumberField F›; let _ := ‹NumberField.IsTotallyReal F›
  obtain ⟨S, hS⟩ := hL.1
  let n : D.Carrier → ℕ := fun x ↦ (hM.2 x).choose
  let N := ∏ y ∈ S, n (y : D.Carrier)
  refine ⟨N, Finset.prod_pos fun y _ ↦ (hM.2 _).choose_spec.1, fun x hx ↦ ?_⟩
  let Ksub : AddSubsemigroup L :=
    { carrier := {y : L | N • (y : D.Carrier) ∈ M}
      add_mem' := fun {a b} ha hb ↦ by
        change N • ((a : D.Carrier) + (b : D.Carrier)) ∈ M
        rw [smul_add]; exact M.add_mem ha hb }
  have hle : (⊤ : AddSubsemigroup L) ≤ Ksub := by
    rw [← hS, AddSubsemigroup.closure_le]
    intro y hy
    change N • (y : D.Carrier) ∈ M
    dsimp [N]
    rw [← Finset.mul_prod_erase S (fun z : L ↦ n (z : D.Carrier)) hy, mul_comm, mul_smul]
    exact M.nsmul_mem (hM.2 (y : D.Carrier)).choose_spec.2 _
  exact hle (AddSubsemigroup.mem_top ⟨x, hx⟩)

/-- **Coset finiteness.** For quaternion lattices `M` and `L`, the elements `u` of reduced norm
`1` with `u M ⊆ L` lie in finitely many cosets `γ u₀`, `γ` in the norm-one stabilizer of `L`. -/
theorem exists_finset_quatLatticeStab_cosets {D : QuatAlg F} {M L : AddSubgroup D.Carrier}
    (hM : IsQuatLattice M) (hL : IsQuatLattice L) :
    ∃ s : Finset D.Carrier, ∀ u : D.Carrier, D.nrd u = 1 → (∀ m ∈ M, u * m ∈ L) →
      ∃ u₀ ∈ s, ∃ γ ∈ quatLatticeStab D L, u = γ * u₀ := by
  classical
  let Lz : Submodule ℤ D.Carrier := L.toIntSubmodule
  have hLz_fg : Lz.FG := by
    obtain ⟨S, hS⟩ := hL.1
    refine ⟨S.image Subtype.val, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.2
    · intro x hx
      let Ksub : AddSubsemigroup L :=
        { carrier := {y : L | (y : D.Carrier) ∈ Submodule.span ℤ (S.image Subtype.val : Set D.Carrier)}
          add_mem' := fun {a b} ha hb ↦ by
            change (a : D.Carrier) + (b : D.Carrier) ∈
              Submodule.span ℤ (S.image Subtype.val : Set D.Carrier)
            exact Submodule.add_mem _ ha hb }
      have hle : (⊤ : AddSubsemigroup L) ≤ Ksub := by
        rw [← hS, AddSubsemigroup.closure_le]
        intro y hy
        change (y : D.Carrier) ∈ Submodule.span ℤ (S.image Subtype.val : Set D.Carrier)
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      exact hle (AddSubsemigroup.mem_top ⟨x, hx⟩)
  have : Module.Finite ℤ Lz := Module.Finite.iff_fg.mpr hLz_fg
  have : HasUniqueDiv D.Carrier := .of_module_rat _
  have : Module.Free ℤ Lz := inferInstance
  let ι := Module.Free.ChooseBasisIndex ℤ Lz
  let _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ Lz
  let b : Module.Basis ι ℤ Lz := Module.Free.chooseBasis ℤ Lz
  let b_val : ι → D.Carrier := fun i ↦ (b i : D.Carrier)
  have hb_linZ : LinearIndependent ℤ b_val :=
    b.linearIndependent.map' Lz.subtype (Submodule.ker_subtype _)
  have hb_linQ : LinearIndependent ℚ b_val :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp hb_linZ
  have hb_spanZ : Submodule.span ℤ (Set.range b_val) = Lz := by
    have h := congrArg (Submodule.map Lz.subtype) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
    exact h
  have hb_spanQ : ⊤ ≤ Submodule.span ℚ (Set.range b_val) := by
    intro x _
    obtain ⟨n, hn_pos, hnx⟩ := hL.2 x
    have hnx_Z : ((n : ℤ) • x) ∈ Submodule.span ℤ (Set.range b_val) := by
      rw [hb_spanZ]
      change (n : ℤ) • x ∈ L
      rwa [natCast_zsmul]
    have hnx_Q : ((n : ℤ) : ℚ) • x ∈ Submodule.span ℚ (Set.range b_val) := by
      rw [Int.cast_smul_eq_zsmul ℚ]
      exact Submodule.span_subset_span ℤ ℚ _ hnx_Z
    have hnq : ((n : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hn_pos.ne')
    exact (Submodule.smul_mem_iff _ hnq).mp hnx_Q
  let bQ : Module.Basis ι ℚ D.Carrier := Module.Basis.mk hb_linQ hb_spanQ
  have hbQ_apply : ∀ i, bQ i = (b i : D.Carrier) := fun i ↦ Module.Basis.mk_apply hb_linQ hb_spanQ i
  have hcard_pos : 0 < Fintype.card ι := by
    by_contra h0
    have hEmpty : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    have h1 : (1 : D.Carrier) = 0 :=
      (bQ.sum_repr (1 : D.Carrier)).symm.trans (Finset.sum_eq_zero fun i _ ↦ (hEmpty.false i).elim)
    exact one_ne_zero h1
  obtain ⟨N, hN_pos, hNM⟩ := exists_nat_smul_subset hM hL
  let d : ℕ := Fintype.card ι
  let K : ℕ := N ^ d
  have hK_pos : 0 < K := pow_pos hN_pos d
  have hNK : N ∣ K := dvd_pow_self N hcard_pos.ne'
  let _ : NeZero (K * K) := ⟨Nat.mul_ne_zero hK_pos.ne' hK_pos.ne'⟩
  let S : Set D.Carrier := {u | D.nrd u = 1 ∧ ∀ m ∈ M, u * m ∈ L}
  have hN_mul : ∀ u ∈ S, ∀ x ∈ L, (N : ℤ) • (u * x) ∈ L := by
    intro u hu x hx
    have h1 : u * (N • x) ∈ L := hu.2 (N • x) (hNM x hx)
    have heq : (N : ℤ) • (u * x) = u * (N • x) := by
      rw [natCast_zsmul, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, (Nat.cast_commute N u).eq,
        mul_assoc]
    rwa [heq]
  have hK_mul : ∀ u ∈ S, ∀ x ∈ L, (K : ℤ) • (u * x) ∈ L := by
    intro u hu x hx
    obtain ⟨q, hq⟩ := hNK
    have : (K : ℤ) • (u * x) = (q : ℤ) • ((N : ℤ) • (u * x)) := by
      rw [← mul_smul, ← Int.natCast_mul, mul_comm, ← hq]
    rw [this]
    exact L.zsmul_mem (hN_mul u hu x hx) _
  have hK_star : ∀ u ∈ S, ∀ x ∈ L, (K : ℤ) • (star u * x) ∈ L := by
    intro u hu x hx
    let T : D.Carrier →ₗ[ℚ] D.Carrier := (LinearMap.mulLeft F u).restrictScalars ℚ
    let Tinv : D.Carrier →ₗ[ℚ] D.Carrier := (LinearMap.mulLeft F (star u)).restrictScalars ℚ
    have hT_det : LinearMap.det T = 1 := by
      rw [LinearMap.det_restrictScalars, det_mulLeft_eq_nrd_sq, hu.1, one_pow, map_one]
    have hTTinv : LinearMap.toMatrix bQ bQ T * LinearMap.toMatrix bQ bQ Tinv = 1 := by
      rw [← LinearMap.toMatrix_comp]
      have hcomp : T.comp Tinv = LinearMap.id := LinearMap.ext fun y ↦ by
        simp [T, Tinv, ← mul_assoc, mul_star_eq_one_of_nrd_eq_one hu.1]
      rw [hcomp, LinearMap.toMatrix_id]
    let A : Matrix ι ι ℤ :=
      Matrix.of fun i j ↦ b.repr ⟨(N : ℤ) • (u * b_val j), hN_mul u hu (b_val j) (b j).2⟩ i
    have hA_eq : A.map (Int.castRingHom ℚ) = (N : ℚ) • LinearMap.toMatrix bQ bQ T := by
      ext i j
      have hsum : (N : ℚ) • T (bQ j) = ∑ k, (A k j : ℚ) • bQ k := by
        have hval := congrArg Subtype.val
          (b.sum_repr ⟨(N : ℤ) • (u * b_val j), hN_mul u hu (b_val j) (b j).2⟩).symm
        rw [Submodule.coe_sum] at hval; simp only [SetLike.val_smul] at hval
        simp_rw [hbQ_apply]
        change ((N : ℤ) : ℚ) • (u * b_val j) = ∑ k, (A k j : ℚ) • b_val k
        simp_rw [Int.cast_smul_eq_zsmul ℚ]; exact hval
      have hrep := congrArg (bQ.coord i) hsum
      rw [map_smul, map_sum, smul_eq_mul] at hrep
      simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hrep
      simpa [A, LinearMap.toMatrix_apply, Matrix.map_apply] using hrep.symm
    have hA_det : A.det = (N : ℤ) ^ d := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_det A, show (A.map fun x : ℤ ↦ (x : ℚ)) = A.map (Int.castRingHom ℚ) from rfl,
        hA_eq, Matrix.det_smul, LinearMap.det_toMatrix bQ T, hT_det, mul_one]
      simp [d]
    let B : Matrix ι ι ℤ := (N : ℤ) • A.adjugate
    have hB_eq : B.map (Int.castRingHom ℚ) = (K : ℚ) • LinearMap.toMatrix bQ bQ Tinv := by
      have h1 : (A.adjugate.map (Int.castRingHom ℚ)) * (A.map (Int.castRingHom ℚ)) =
          ((K : ℤ) : ℚ) • (1 : Matrix ι ι ℚ) := by
        rw [← Matrix.map_mul (f := Int.castRingHom ℚ), Matrix.adjugate_mul, hA_det]
        ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp [K]
      have h2 := congrArg (· * LinearMap.toMatrix bQ bQ Tinv) h1
      rw [Matrix.mul_assoc, hA_eq, Matrix.smul_mul, hTTinv, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.one_mul] at h2
      have h3 : B.map (Int.castRingHom ℚ) = (N : ℚ) • (A.adjugate.map (Int.castRingHom ℚ)) := by
        ext i j
        change (Int.castRingHom ℚ) ((N : ℤ) • A.adjugate i j) =
          (N : ℚ) * (Int.castRingHom ℚ) (A.adjugate i j)
        rw [zsmul_eq_mul, map_mul, map_intCast, Int.cast_natCast]
      rw [h3]; simpa [K] using h2
    have hK_basis : ∀ j : ι, (K : ℤ) • (star u * b_val j) ∈ L := fun j ↦ by
      have hsum : (K : ℚ) • Tinv (bQ j) = ∑ i, (B i j : ℚ) • bQ i := by
        have hcol := bQ.sum_repr ((K : ℚ) • Tinv (bQ j))
        rw [← hcol]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hij := congrFun (congrFun hB_eq i) j
        simp only [Matrix.map_apply, Matrix.smul_apply, LinearMap.toMatrix_apply] at hij
        change (B i j : ℚ) = (K : ℚ) * (bQ.repr (Tinv (bQ j))) i at hij
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← hij]
      have hval : (K : ℤ) • (star u * b_val j) = ∑ i, B i j • b_val i := by
        simp_rw [hbQ_apply] at hsum
        change ((K : ℤ) : ℚ) • (star u * b_val j) = ∑ i, (B i j : ℚ) • b_val i at hsum
        simp_rw [Int.cast_smul_eq_zsmul ℚ] at hsum
        exact hsum
      rw [hval]
      exact L.sum_mem fun i _ ↦ L.zsmul_mem (b i).2 _
    have hx_Z : (⟨x, hx⟩ : Lz) = ∑ j, b.repr ⟨x, hx⟩ j • b j := (b.sum_repr _).symm
    have hx_val := congrArg Subtype.val hx_Z
    rw [Submodule.coe_sum] at hx_val
    simp only [SetLike.val_smul] at hx_val
    change x = ∑ j, b.repr ⟨x, hx⟩ j • b_val j at hx_val
    rw [hx_val, Finset.mul_sum, Finset.smul_sum]
    refine L.sum_mem fun j _ ↦ ?_
    rw [mul_smul_comm, smul_comm]
    exact L.zsmul_mem (hK_basis j) _
  let φ : S → ι → ι → ZMod (K * K) := fun u i j ↦
    (b.repr ⟨(K : ℤ) • (u.1 * b_val j), hK_mul u.1 u.2 (b_val j) (b j).2⟩ i : ZMod (K * K))
  have : Finite (ι → ι → ZMod (K * K)) := inferInstance
  let R : Set (ι → ι → ZMod (K * K)) := Set.range φ
  have hR_fin : R.Finite := Set.toFinite R
  let f : (ι → ι → ZMod (K * K)) → D.Carrier :=
    fun y ↦ if hy : y ∈ R then (Classical.choose hy).1 else 0
  refine ⟨hR_fin.toFinset.image f, fun u hu_nrd hu_map ↦ ?_⟩
  let uS : S := ⟨u, hu_nrd, hu_map⟩
  have hmemR : φ uS ∈ R := Set.mem_range_self uS
  let u₀S : S := Classical.choose hmemR
  have hu₀_eq : φ u₀S = φ uS := Classical.choose_spec hmemR
  have hu₀_img : u₀S.1 ∈ hR_fin.toFinset.image f :=
    Finset.mem_image.mpr ⟨φ uS, hR_fin.mem_toFinset.mpr hmemR, by simp [f, hmemR, u₀S]⟩
  refine ⟨u₀S.1, hu₀_img, u * star u₀S.1, ?_,
    by rw [mul_assoc, star_mul_eq_one_of_nrd_eq_one u₀S.2.1, mul_one]⟩
  have hdiff_basis : ∀ j : ι, ∃ z ∈ L, (u - u₀S.1) * b_val j = (K : ℤ) • z := by
    intro j
    let v : Lz :=
      ⟨(K : ℤ) • (u * b_val j), hK_mul u uS.2 (b_val j) (b j).2⟩ -
      ⟨(K : ℤ) • (u₀S.1 * b_val j), hK_mul u₀S.1 u₀S.2 (b_val j) (b j).2⟩
    have hdvd : ∀ i : ι, ((K * K : ℕ) : ℤ) ∣ b.repr v i := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hi := congrFun (congrFun hu₀_eq i) j
      simp only [φ] at hi
      rw [map_sub, Finsupp.sub_apply, Int.cast_sub, sub_eq_zero]
      exact hi.symm
    choose c hc using hdvd
    refine ⟨∑ i, c i • b_val i, L.sum_mem fun i _ ↦ L.zsmul_mem (b i).2 _, ?_⟩
    have hv_val : (v : D.Carrier) = (K : ℤ) • ((u - u₀S.1) * b_val j) := by
      simp [v, sub_mul, smul_sub]
    have hv_sum : (v : D.Carrier) = (K : ℤ) • ((K : ℤ) • ∑ i, c i • b_val i) := by
      have hrep := congrArg Subtype.val (b.sum_repr v).symm
      rw [Submodule.coe_sum] at hrep
      simp only [SetLike.val_smul] at hrep
      rw [hrep]
      simp_rw [hc, Int.natCast_mul, mul_smul, ← Finset.smul_sum]
      rfl
    have hK_ne : ((K : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hK_pos.ne')
    apply smul_right_injective D.Carrier hK_ne
    dsimp only
    rw [Int.cast_smul_eq_zsmul ℚ, Int.cast_smul_eq_zsmul ℚ]
    exact hv_val.symm.trans hv_sum
  have hdiff_mem : ∀ y ∈ L, ∃ z ∈ L, (u - u₀S.1) * y = (K : ℤ) • z := by
    intro y hy
    choose z hz_mem hz_eq using hdiff_basis
    have hy_val : y = ∑ j, b.repr ⟨y, hy⟩ j • b_val j := by
      have h := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩).symm
      rw [Submodule.coe_sum] at h
      simpa [SetLike.val_smul] using h
    refine ⟨∑ j, b.repr ⟨y, hy⟩ j • z j, L.sum_mem fun j _ ↦ L.zsmul_mem (hz_mem j) _, ?_⟩
    conv_lhs => rw [hy_val]
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, hz_eq j, smul_comm]
  have hmul_pres : ∀ {a b' : D.Carrier}, a ∈ S → b' ∈ S →
      (∀ y ∈ L, ∃ z ∈ L, (a - b') * y = (K : ℤ) • z) →
      ∀ x ∈ L, (a * star b') * x ∈ L := by
    intro a b' ha hb' hsub x hx
    obtain ⟨w, hw, hweq⟩ := hsub ((K : ℤ) • (star b' * x)) (hK_star b' hb' x hx)
    have hK_ne : ((K : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hK_pos.ne')
    have h1 : (a - b') * (star b' * x) = w := by
      apply smul_right_injective D.Carrier hK_ne
      dsimp only; rw [Int.cast_smul_eq_zsmul ℚ, Int.cast_smul_eq_zsmul ℚ, ← mul_smul_comm]; exact hweq
    have h2 : (a * star b') * x = (a - b') * (star b' * x) + x := by
      rw [mul_assoc a (star b') x, sub_mul, ← mul_assoc b' (star b') x,
        mul_star_eq_one_of_nrd_eq_one hb'.1, one_mul, sub_add_cancel]
    rw [h2, h1]
    exact L.add_mem hw hx
  have hγ_nrd : D.nrd (u * star u₀S.1) = 1 := by
    have hstar : D.nrd (star u₀S.1) = 1 := by
      change (star u₀S.1 * star (star u₀S.1)).re = 1
      rw [star_star, star_mul_eq_one_of_nrd_eq_one u₀S.2.1, QuaternionAlgebra.re_one]
    rw [map_mul, hu_nrd, hstar, mul_one]
  refine ⟨hγ_nrd, fun x ↦ ⟨fun hx ↦ hmul_pres uS.2 u₀S.2 hdiff_mem x hx, fun hx ↦ ?_⟩⟩
  have hdiff_symm : ∀ y ∈ L, ∃ z ∈ L, (u₀S.1 - u) * y = (K : ℤ) • z := by
    intro y hy
    obtain ⟨z, hz, hzeq⟩ := hdiff_mem y hy
    exact ⟨-z, L.neg_mem hz, by rw [← neg_sub, neg_mul, hzeq, smul_neg]⟩
  have hback := hmul_pres u₀S.2 uS.2 hdiff_symm ((u * star u₀S.1) * x) hx
  have hid : (u₀S.1 * star u) * ((u * star u₀S.1) * x) = x := by
    rw [← mul_assoc (u₀S.1 * star u), mul_assoc u₀S.1 (star u) (u * star u₀S.1),
      ← mul_assoc (star u) u (star u₀S.1), star_mul_eq_one_of_nrd_eq_one hu_nrd, one_mul,
      mul_star_eq_one_of_nrd_eq_one u₀S.2.1, one_mul]
  rwa [hid] at hback

end QuatCosetFinite

end Lib.HilbertGalois.Carayol
