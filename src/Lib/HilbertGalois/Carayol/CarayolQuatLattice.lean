module

public import Lib.HilbertGalois.Carayol.CarayolQuatRealCoords
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Lattices in a quaternion algebra and their real images

A quaternion lattice `L ⊆ D` is a finitely generated additive subgroup that spans `D` rationally
(every element has a nonzero integer multiple in `L`). Its weighted real image
`quatRealLattice D L ⊆ ℝ^{4g}` is a discrete full-rank `ℤ`-lattice.

* `IsQuatLattice`, `quatRealLattice`.
* `isQuatLattice_order`: an `𝓞_F`-order is a quaternion lattice.
* `mem_quatRealLattice_iff`: the span is exactly the image.
* `quatRealLattice_discrete`, `quatRealLattice_isZLattice`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section QuatLattice

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- A quaternion lattice: a finitely generated additive subgroup of `D` containing a nonzero integer
multiple of every element of `D`. -/
def IsQuatLattice {D : QuatAlg F} (L : AddSubgroup D.Carrier) : Prop :=
  L.FG ∧ ∀ x : D.Carrier, ∃ n : ℕ, 0 < n ∧ n • x ∈ L

/-- The weighted real image of an additive subgroup of `D`, as a `ℤ`-submodule of `ℝ^{4g}`. -/
def quatRealLattice (D : QuatAlg F) (L : AddSubgroup D.Carrier) : Submodule ℤ (quatRealSpace F) :=
  Submodule.span ℤ (quatRealCoords D '' (L : Set D.Carrier))

omit [NumberField.IsTotallyReal F] in
private lemma exists_pos_nat_mul_mem_ringOfIntegers (c : F) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : 𝓞 F, (n : F) * c = (z : F) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) c
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hmem : ((Ideal.span {b}).absNorm : 𝓞 F) ∈ Ideal.span {b} := Ideal.absNorm_mem _
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  have hpos : 0 < (Ideal.span {b}).absNorm := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hb0
  refine ⟨(Ideal.span {b}).absNorm, hpos, q * a, ?_⟩
  have hq' : ((Ideal.span {b}).absNorm : F) = (b : F) * (q : F) := by exact_mod_cast hq
  have hbF : (b : F) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr hb0
  change ((Ideal.span {b}).absNorm : F) * ((a : F) / (b : F)) = ((q * a : 𝓞 F) : F)
  rw [hq']; field_simp [hbF]; push_cast; ring

omit [NumberField.IsTotallyReal F] in
private lemma exists_pos_nat_mul_mem_ringOfIntegers_finset (s : Finset F) :
    ∃ n : ℕ, 0 < n ∧ ∀ c ∈ s, ∃ z : 𝓞 F, (n : F) * c = (z : F) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_pos, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert c s _ ih =>
    obtain ⟨n₁, hn₁, z₁, hz₁⟩ := exists_pos_nat_mul_mem_ringOfIntegers c
    obtain ⟨n₂, hn₂, hz₂⟩ := ih
    refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · refine ⟨(n₂ : 𝓞 F) * z₁, ?_⟩
      push_cast
      calc (n₁ : F) * (n₂ : F) * x = (n₂ : F) * ((n₁ : F) * x) := by ring
        _ = (n₂ : F) * (z₁ : F) := by rw [hz₁]
    · obtain ⟨z₂, hz₂'⟩ := hz₂ x hxs
      refine ⟨(n₁ : 𝓞 F) * z₂, ?_⟩
      push_cast; rw [mul_assoc, hz₂']

private def quatRealCoordsHom (D : QuatAlg F) : D.Carrier →+ quatRealSpace F where
  toFun := quatRealCoords D
  map_zero' := quatRealCoords_zero D
  map_add' := quatRealCoords_add D

private def quatRealEncodeEquiv (D : QuatAlg F) :
    (∀ τ : InfinitePlace F, D.atInfPlace τ) ≃ₗ[ℝ] quatRealSpace F where
  toFun := quatRealEncode D
  invFun := quatRealDecode D
  map_add' := quatRealEncode_add D
  map_smul' := quatRealEncode_smul D
  left_inv := quatRealDecode_encode D
  right_inv := quatRealEncode_decode D

/-- An `𝓞_F`-order of `D` is a quaternion lattice. -/
theorem isQuatLattice_order {D : QuatAlg F} (𝒪 : D.QuatOrder) :
    IsQuatLattice 𝒪.carrier.toAddSubgroup := by
  classical
  have _ := ‹NumberField.IsTotallyReal F›
  refine ⟨?_, ?_⟩
  · rw [AddSubgroup.fg_iff]
    obtain ⟨s, hs, hgen⟩ := 𝒪.exists_fg
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 F)
    let T : Finset D.Carrier := (t ×ˢ s).image fun p ↦ (p.1 : F) • p.2
    refine ⟨(T : Set D.Carrier), le_antisymm ((AddSubgroup.closure_le _).mpr ?_) ?_, T.finite_toSet⟩
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz
      rcases hz with ⟨p, hp, rfl⟩
      obtain ⟨_, hps⟩ := Finset.mem_product.mp hp
      rw [Algebra.smul_def]
      exact 𝒪.carrier.mul_mem (𝒪.int_mem p.1) (hs p.2 hps)
    · intro x hx
      obtain ⟨c, rfl⟩ := hgen x hx
      refine AddSubgroup.sum_mem _ fun y _ ↦ ?_
      have h_mem : ∀ r ∈ Submodule.span ℤ (t : Set (𝓞 F)),
          (r : F) • (y : D.Carrier) ∈ AddSubgroup.closure (T : Set D.Carrier) := by
        intro r hr
        induction hr using Submodule.span_induction with
        | mem r hr =>
          exact AddSubgroup.subset_closure
            (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(r, y.1), Finset.mem_product.mpr ⟨hr, y.2⟩, rfl⟩))
        | zero => simp
        | add a b _ _ ha hb => simpa [add_smul] using AddSubgroup.add_mem _ ha hb
        | smul k a _ ha =>
          have h_eq : ((k • a : 𝓞 F) : F) • (y : D.Carrier) = k • ((a : F) • (y : D.Carrier)) := by
            rw [zsmul_eq_mul]
            push_cast
            simp [mul_smul, Int.cast_smul_eq_zsmul]
          rw [h_eq]
          exact zsmul_mem ha k
      exact h_mem (c y) (ht ▸ trivial)
  · intro x
    have hx : x ∈ Submodule.span F (𝒪.carrier : Set D.Carrier) := 𝒪.span_eq_top ▸ trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, one_pos, by simpa using hy⟩
    | zero => exact ⟨1, one_pos, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n₁, hn₁, hnx⟩ := hx
      obtain ⟨n₂, hn₂, hny⟩ := hy
      refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
      have h_eq : (n₁ * n₂) • (x + y) = n₂ • (n₁ • x) + n₁ • (n₂ • y) := by
        calc (n₁ * n₂) • (x + y) = ((n₁ * n₂ : ℕ) : F) • (x + y) :=
              (Nat.cast_smul_eq_nsmul F _ _).symm
          _ = ((n₂ : F) * (n₁ : F)) • x + ((n₁ : F) * (n₂ : F)) • y := by
              rw [smul_add, Nat.cast_mul]; congr 1; rw [mul_comm]
          _ = n₂ • (n₁ • x) + n₁ • (n₂ • y) := by
              rw [← Nat.cast_smul_eq_nsmul F n₂, ← Nat.cast_smul_eq_nsmul F n₁,
                ← Nat.cast_smul_eq_nsmul F n₁, ← Nat.cast_smul_eq_nsmul F n₂,
                smul_smul, smul_smul]
      rw [h_eq]
      exact 𝒪.carrier.add_mem (nsmul_mem hnx n₂) (nsmul_mem hny n₁)
    | smul c x _ hx =>
      obtain ⟨n, hn, hnx⟩ := hx
      obtain ⟨m, hm, z, hz⟩ := exists_pos_nat_mul_mem_ringOfIntegers c
      refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
      have h_eq : (m * n) • (c • x) = algebraMap F D.Carrier (z : F) * (n • x) := by
        rw [← Algebra.smul_def, ← Nat.cast_smul_eq_nsmul F, ← Nat.cast_smul_eq_nsmul F,
          smul_smul, smul_smul]
        congr 1
        push_cast
        calc ((m : F) * (n : F)) * c = (n : F) * ((m : F) * c) := by ring
          _ = (z : F) * (n : F) := by rw [hz, mul_comm]
      rw [h_eq]
      exact 𝒪.carrier.mul_mem (𝒪.int_mem z) hnx

/-- The real image of a subgroup is exactly the set of coordinates of its elements. -/
theorem mem_quatRealLattice_iff (D : QuatAlg F) (L : AddSubgroup D.Carrier) (y : quatRealSpace F) :
    y ∈ quatRealLattice D L ↔ ∃ x ∈ L, quatRealCoords D x = y := by
  have h_eq : quatRealLattice D L = (L.map (quatRealCoordsHom D)).toIntSubmodule := by
    rw [quatRealLattice]
    convert Submodule.span_eq (L.map (quatRealCoordsHom D)).toIntSubmodule
    ext z
    simp [quatRealCoordsHom]
  rw [h_eq]
  rfl

/-- The real image of a quaternion lattice spans `ℝ^{4g}` over `ℝ`. -/
theorem span_quatRealLattice_eq_top {D : QuatAlg F} {L : AddSubgroup D.Carrier}
    (hL : IsQuatLattice L) :
    Submodule.span ℝ (quatRealLattice D L : Set (quatRealSpace F)) = ⊤ := by
  have h_range : Set.range (quatRealCoords D) ⊆
      (Submodule.span ℝ (quatRealLattice D L : Set (quatRealSpace F)) : Set (quatRealSpace F)) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn, hnx⟩ := hL.2 x
    have hmem : (n : ℝ) • quatRealCoords D x ∈ quatRealLattice D L := by
      rw [mem_quatRealLattice_iff]
      refine ⟨n • x, hnx, ?_⟩
      change (quatRealCoordsHom D) (n • x) = _
      rw [map_nsmul, Nat.cast_smul_eq_nsmul]
      rfl
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr hn.ne')).mp (Submodule.subset_span hmem)
  refine top_unique (le_trans ?_ (Submodule.span_le.mpr h_range))
  let χ : InfinitePlace F → (F →* ℝ) := fun τ ↦ (realEmb τ).toMonoidHom
  have hχ_inj : Function.Injective χ := by
    intro τ₁ τ₂ h
    ext x
    have hx : realEmb τ₁ x = realEmb τ₂ x := DFunLike.congr_fun h x
    have h1 := InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal τ₁) x
    have h2 := InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal τ₂) x
    rw [← h1, ← h2]
    exact congrArg norm hx
  have hF_span : Submodule.span ℝ (Set.range fun (c : F) (τ : InfinitePlace F) ↦ realEmb τ c) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.mpr ((linearIndependent_monoidHom F ℝ).comp χ hχ_inj)
  have h_toReal_span : Submodule.span ℝ (Set.range (quatToReal D)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro q
    let ι (i : Fin 4) : (InfinitePlace F → ℝ) →ₗ[ℝ] (∀ τ : InfinitePlace F, D.atInfPlace τ) :=
      { toFun := fun f τ ↦ match i with
          | 0 => ⟨f τ, 0, 0, 0⟩ | 1 => ⟨0, f τ, 0, 0⟩
          | 2 => ⟨0, 0, f τ, 0⟩ | 3 => ⟨0, 0, 0, f τ⟩
        map_add' := fun _ _ ↦ funext fun _ ↦ by fin_cases i <;> ext <;> simp
        map_smul' := fun _ _ ↦ funext fun _ ↦ by fin_cases i <;> ext <;> simp }
    have hq_eq : q = ι 0 (fun τ ↦ (q τ).re) + ι 1 (fun τ ↦ (q τ).imI) +
        ι 2 (fun τ ↦ (q τ).imJ) + ι 3 (fun τ ↦ (q τ).imK) := by
      ext τ <;> simp [ι]
    have h_in (i : Fin 4) (hι : ∀ c : F, ι i (fun τ ↦ realEmb τ c) ∈ Set.range (quatToReal D))
        (f : InfinitePlace F → ℝ) : ι i f ∈ Submodule.span ℝ (Set.range (quatToReal D)) := by
      have hf : f ∈ Submodule.span ℝ (Set.range fun (c : F) (τ : InfinitePlace F) ↦ realEmb τ c) :=
        hF_span ▸ trivial
      rw [← Submodule.mem_comap]
      refine (Submodule.span_le.mpr ?_) hf
      rintro _ ⟨c, rfl⟩
      exact Submodule.mem_comap.mpr (Submodule.subset_span (hι c))
    rw [hq_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact h_in 0 (fun c ↦ ⟨⟨c, 0, 0, 0⟩, funext fun τ ↦ by ext <;> simp [ι, quatToReal, quatMap]⟩) _
    · exact h_in 1 (fun c ↦ ⟨⟨0, c, 0, 0⟩, funext fun τ ↦ by ext <;> simp [ι, quatToReal, quatMap]⟩) _
    · exact h_in 2 (fun c ↦ ⟨⟨0, 0, c, 0⟩, funext fun τ ↦ by ext <;> simp [ι, quatToReal, quatMap]⟩) _
    · exact h_in 3 (fun c ↦ ⟨⟨0, 0, 0, c⟩, funext fun τ ↦ by ext <;> simp [ι, quatToReal, quatMap]⟩) _
  have h_coords : Set.range (quatRealCoords D) =
      (quatRealEncodeEquiv D : _ →ₗ[ℝ] _) '' Set.range (quatToReal D) := by
    ext y; simp [quatRealCoords, quatRealEncodeEquiv]
  rw [h_coords, ← Submodule.map_span, h_toReal_span, Submodule.map_top, LinearEquiv.range]

/-- The real image of a quaternion lattice is discrete. -/
theorem quatRealLattice_discrete {D : QuatAlg F} {L : AddSubgroup D.Carrier}
    (hL : IsQuatLattice L) : DiscreteTopology (quatRealLattice D L) := by
  classical
  have hfg := hL.1
  rw [AddSubgroup.fg_iff] at hfg
  obtain ⟨S, hS_cl, hS_fin⟩ := hfg
  let s : Finset D.Carrier := hS_fin.toFinset
  have hs : AddSubgroup.closure (s : Set D.Carrier) = L := by simpa [s] using hS_cl
  let SF : Finset F :=
    s.image QuaternionAlgebra.re ∪ s.image QuaternionAlgebra.imI ∪
    s.image QuaternionAlgebra.imJ ∪ s.image QuaternionAlgebra.imK
  obtain ⟨N, hN_pos, hN⟩ := exists_pos_nat_mul_mem_ringOfIntegers_finset SF
  let L₀ : AddSubgroup D.Carrier :=
    { carrier := {x | ∀ i : Fin 4, ∃ z : 𝓞 F, (N : F) * quatCoordVec x i = (z : F)}
      zero_mem' := fun i ↦ ⟨0, by fin_cases i <;> simp [quatCoordVec]⟩
      add_mem' := fun {a b} ha hb i ↦ by
        obtain ⟨za, hza⟩ := ha i
        obtain ⟨zb, hzb⟩ := hb i
        refine ⟨za + zb, ?_⟩
        have hadd : quatCoordVec (a + b) i = quatCoordVec a i + quatCoordVec b i := by
          fin_cases i <;> simp [quatCoordVec]
        rw [hadd, mul_add, hza, hzb]
        push_cast; rfl
      neg_mem' := fun {a} ha i ↦ by
        obtain ⟨za, hza⟩ := ha i
        refine ⟨-za, ?_⟩
        have hneg : quatCoordVec (-a) i = -quatCoordVec a i := by
          fin_cases i <;> simp [quatCoordVec]
        rw [hneg, mul_neg, hza]
        push_cast; rfl }
  have hL_le : L ≤ L₀ := by
    rw [← hs, AddSubgroup.closure_le]
    intro x hx i
    fin_cases i <;> exact hN _ (by
      simp only [SF, Finset.mem_union, Finset.mem_image]
      first
      | exact Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))
      | exact Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))
      | exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
      | exact Or.inr ⟨x, hx, rfl⟩)
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun p : InfinitePlace F × Fin 4 ↦ Real.sqrt |quatFormCoeff D p.1 p.2|
  have hc₀_pos : 0 < c₀ := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact Real.sqrt_pos.mpr (abs_pos.mpr (quatFormCoeff_ne_zero D p.1 p.2))
  let r : ℝ := c₀ / N
  have hr_pos : 0 < r := div_pos hc₀_pos (Nat.cast_pos.mpr hN_pos)
  have h_ball : ∀ y ∈ quatRealLattice D L, ‖y‖ < r → y = 0 := by
    intro y hy hyr
    rw [mem_quatRealLattice_iff] at hy
    obtain ⟨x, hxL, rfl⟩ := hy
    by_contra hy0
    have hx0 : x ≠ 0 := fun h ↦ hy0 (by rw [h, quatRealCoords_zero])
    have hex_i : ∃ i : Fin 4, quatCoordVec x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0 (QuaternionAlgebra.ext (h 0) (h 1) (h 2) (h 3))
    obtain ⟨i, hi⟩ := hex_i
    obtain ⟨z, hz⟩ := hL_le hxL i
    have hz0 : z ≠ 0 := by
      intro h
      have h0 : (N : F) * quatCoordVec x i = 0 := by simpa [h] using hz
      rcases mul_eq_zero.mp h0 with hN0 | hxi0
      · exact (Nat.cast_ne_zero.mpr hN_pos.ne') hN0
      · exact hi hxi0
    have hprod_ge : (1 : ℝ) ≤ ∏ τ : InfinitePlace F, |realEmb τ (z : F)| := by
      have hprod := InfinitePlace.prod_eq_abs_norm (z : F)
      have hnorm_z : Algebra.norm ℤ z ≠ 0 := Algebra.norm_eq_zero_iff.not.mpr hz0
      have hnorm_eq : (Algebra.norm ℚ (z : F) : ℝ) = (Algebra.norm ℤ z : ℝ) := by
        rw [← Algebra.coe_norm_int z, Rat.cast_intCast]
      have h_int_ge : (1 : ℝ) ≤ |(Algebra.norm ℚ (z : F) : ℝ)| := by
        rw [hnorm_eq, ← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hnorm_z
      refine h_int_ge.trans_eq ?_
      rw [← Rat.cast_abs, ← hprod]
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [NumberField.IsTotallyReal.mult_eq τ, pow_one, ← Real.norm_eq_abs]
      exact (InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal τ) (z : F)).symm
    have h_ex_τ : ∃ τ : InfinitePlace F, 1 ≤ |realEmb τ (z : F)| := by
      by_contra hlt
      push Not at hlt
      let τ₀ : InfinitePlace F := Classical.arbitrary _
      have h_rest : ∀ t : Finset (InfinitePlace F), ∏ τ ∈ t, |realEmb τ (z : F)| ≤ 1 := fun t ↦ by
        induction t using Finset.induction with
        | empty => simp
        | @insert τ t hτ ih =>
          rw [Finset.prod_insert hτ]
          have h1 : |realEmb τ (z : F)| ≤ 1 := (hlt τ).le
          have h2 : 0 ≤ ∏ τ' ∈ t, |realEmb τ' (z : F)| := Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
          exact (mul_le_mul h1 ih h2 zero_le_one).trans_eq (one_mul 1)
      have hprod_lt : ∏ τ : InfinitePlace F, |realEmb τ (z : F)| < 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (h_rest _)).trans_lt (hlt τ₀)
      linarith
    obtain ⟨τ, hτ⟩ := h_ex_τ
    have hτ' : (1 : ℝ) ≤ (N : ℝ) * |realEmb τ (quatCoordVec x i)| := by
      have hmap := congrArg (realEmb τ) hz
      rw [map_mul, map_natCast] at hmap
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), ← abs_mul, hmap]; exact hτ
    have hcoord_ge : r ≤ |quatRealCoords D x (τ, i)| := by
      have hsqrt_ge : c₀ ≤ Real.sqrt |quatFormCoeff D τ i| := Finset.inf'_le _ (Finset.mem_univ (τ, i))
      have hle1 : (1 : ℝ) / N ≤ |realEmb τ (quatCoordVec x i)| := (div_le_iff₀' (Nat.cast_pos.mpr hN_pos)).mpr hτ'
      calc r = c₀ * (1 / N) := by ring
        _ ≤ Real.sqrt |quatFormCoeff D τ i| * |realEmb τ (quatCoordVec x i)| :=
          mul_le_mul hsqrt_ge hle1 (by positivity) (Real.sqrt_nonneg _)
        _ = |Real.sqrt |quatFormCoeff D τ i| * realEmb τ (quatCoordVec x i)| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ = |quatRealCoords D x (τ, i)| := by
          change |Real.sqrt |quatFormCoeff D τ i| * realEmb τ (quatCoordVec x i)| =
            |Real.sqrt |quatFormCoeff D τ i| * quatCoordVec (quatToReal D x τ) i|
          fin_cases i <;> rfl
    have hnorm_ge : |quatRealCoords D x (τ, i)| ≤ ‖quatRealCoords D x‖ := PiLp.norm_apply_le (quatRealCoords D x) (τ, i)
    linarith
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
  refine ⟨r, hr_pos, fun y hy ↦ Subtype.ext (h_ball y.1 y.2 ?_)⟩
  simpa [dist_zero_right] using hy

/-- The real image of a quaternion lattice is a full-rank `ℤ`-lattice. -/
theorem quatRealLattice_isZLattice {D : QuatAlg F} {L : AddSubgroup D.Carrier}
    (hL : IsQuatLattice L) :
    haveI := quatRealLattice_discrete hL
    IsZLattice ℝ (quatRealLattice D L) := by
  have := quatRealLattice_discrete hL
  exact ⟨span_quatRealLattice_eq_top hL⟩

/-- Every bounded subset of a quaternion lattice is finite. -/
theorem finite_quatLattice_of_norm_le {D : QuatAlg F} {L : AddSubgroup D.Carrier}
    (hL : IsQuatLattice L) (R : ℝ) :
    {x : D.Carrier | x ∈ L ∧ ‖quatRealCoords D x‖ ≤ R}.Finite := by
  have := quatRealLattice_discrete hL
  have hclosed : IsClosed (quatRealLattice D L : Set (quatRealSpace F)) :=
    (quatRealLattice D L).toAddSubgroup.isClosed_of_discreteTopology
  have hcompact : IsCompact
      (Metric.closedBall (0 : quatRealSpace F) R ∩ (quatRealLattice D L : Set (quatRealSpace F))) :=
    (isCompact_closedBall 0 R).inter_right hclosed
  have hdisc : IsDiscrete
      (Metric.closedBall (0 : quatRealSpace F) R ∩ (quatRealLattice D L : Set (quatRealSpace F))) :=
    (⟨‹DiscreteTopology (quatRealLattice D L)›⟩ :
      IsDiscrete (quatRealLattice D L : Set (quatRealSpace F))).mono Set.inter_subset_right
  have hfin : (Metric.closedBall (0 : quatRealSpace F) R ∩
      (quatRealLattice D L : Set (quatRealSpace F))).Finite := hcompact.finite hdisc
  refine (hfin.preimage (quatRealCoords_injective D).injOn).subset ?_
  intro x ⟨hxL, hxR⟩
  exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hxR, (mem_quatRealLattice_iff D L _).mpr ⟨x, hxL, rfl⟩⟩

end QuatLattice

end Lib.HilbertGalois.Carayol
