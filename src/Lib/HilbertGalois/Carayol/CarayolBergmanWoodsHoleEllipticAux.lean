module

public import Lib.HilbertGalois.Carayol.CarayolOrbitalTerm
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helpers for Bergman–Woods Hole Elliptic Trace Matching

1. `IsHeckeRightBalanced` and closure under `quatHeckeOp`, central scalar twists, composition
   (`indefHeckeSum_comp`), and finite linear combinations (`indefHeckeSum_sigma`).
2. Scale-invariant central-disjointness (`IsLocalIwahoriMat`, `IsUtScaledMat`, `IsUtInvScaledMat`)
   for products containing `≥ 1` factor from `U_t` or `U_t⁻` up to arbitrary local scalars.
-/

@[expose] public section

noncomputable section

open Complex NumberField Matrix Finset DoubleCoset
open scoped Quaternion Matrix NumberField Pointwise

namespace Lib.HilbertGalois.Carayol

section BalanceAndComposition

variable {F : Type} [Field F] [NumberField F]

/-- Right-`K`-balancing predicate on an adelic Hecke kernel `(I, a, h)` ensuring `heckeWeight` is
right-`K`-invariant and stable under composition, central twists, and linear combinations. -/
def IsHeckeRightBalanced {D : QuatAlg F} (K : Subgroup D.QuatAdelic) {ι : Type*}
    (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic) : Prop :=
  ∀ u ∈ K, ∃ π : Equiv.Perm ι, ∀ i ∈ I,
    π i ∈ I ∧ a (π i) = a i ∧ ∃ k' ∈ K, u * h i = h (π i) * k'

private lemma isHeckeRightBalanced_perm_mem {ι : Type*} [DecidableEq ι] {I : Finset ι}
    (π : Equiv.Perm ι) (hmap : ∀ i ∈ I, π i ∈ I) {j : ι} (hj : j ∈ I) : π.symm j ∈ I := by
  have himg : I.image π = I := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmap) ?_
    rw [Finset.card_image_of_injective I π.injective]
  obtain ⟨y, hy, hyj⟩ := Finset.mem_image.mp (himg.symm ▸ hj)
  simpa [← hyj] using hy

lemma IsHeckeRightBalanced.right_mul {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {ι : Type*} {I : Finset ι} {a : ι → ℂ} {h : ι → D.QuatAdelic}
    (hb : IsHeckeRightBalanced K I a h) {u : D.QuatAdelic} (hu : u ∈ K) (x : D.QuatAdelic) :
    heckeWeight D K I a h (x * u) = heckeWeight D K I a h x := by
  classical
  obtain ⟨π, hπ⟩ := hb u hu
  unfold heckeWeight
  refine Finset.sum_bij (fun i _ ↦ π i) (fun i hi ↦ (hπ i hi).1)
    (fun _ _ _ _ h12 ↦ π.injective h12)
    (fun j hj ↦ ⟨π.symm j, isHeckeRightBalanced_perm_mem π (fun i hi ↦ (hπ i hi).1) hj,
      π.apply_symm_apply j⟩)
    fun i hi ↦ ?_
  obtain ⟨_, ha_eq, k', hk', hmul⟩ := hπ i hi
  have hiff : (x * u) * h i ∈ K ↔ x * h (π i) ∈ K := by
    rw [mul_assoc, hmul, ← mul_assoc]
    exact K.mul_mem_cancel_right hk'
  simp only [hiff, ha_eq]

theorem isHeckeRightBalanced_heckeOp (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) [Fintype (DecompQuotient K K g)] :
    IsHeckeRightBalanced K Finset.univ (fun _ : DecompQuotient K K g ↦ (1 : ℂ))
      (fun v ↦ (v.out : D.QuatAdelic) * g) := by
  intro u hu
  let S := (ConjAct.toConjAct g • K).subgroupOf K
  let uk : K := ⟨u, hu⟩
  refine ⟨MulAction.toPerm uk, fun v _ ↦ ⟨Finset.mem_univ _, rfl, ?_⟩⟩
  let w : K ⧸ S := uk • v
  have hrel : w.out⁻¹ * (uk * v.out) ∈ S := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    change w = uk • (v.out : K ⧸ S)
    rw [QuotientGroup.out_eq']
  have hK : g⁻¹ * ((w.out : D.QuatAdelic)⁻¹ * u * (v.out : D.QuatAdelic)) * g ∈ K := by
    have hs := hrel
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← ConjAct.toConjAct_inv, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv] at hs
    simpa [uk, mul_assoc] using hs
  refine ⟨_, hK, ?_⟩
  change u * ((v.out : D.QuatAdelic) * g) = ((w.out : D.QuatAdelic) * g) * _
  group

theorem isHeckeRightBalanced_central {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {ι : Type*} {I : Finset ι} {a : ι → ℂ} {h : ι → D.QuatAdelic}
    (hb : IsHeckeRightBalanced K I a h) (r : (New.𝔸f F)ˣ) :
    IsHeckeRightBalanced K I a
      (fun i ↦ Units.map (algebraMap (New.𝔸f F) D.AdelicRing).toMonoidHom r * h i) := by
  intro u hu
  obtain ⟨π, hπ⟩ := hb u hu
  refine ⟨π, fun i hi ↦ ?_⟩
  obtain ⟨hmem, ha, k', hk', heq⟩ := hπ i hi
  refine ⟨hmem, ha, k', hk', ?_⟩
  have hcomm : Commute u (Units.map (algebraMap (New.𝔸f F) D.AdelicRing).toMonoidHom r) := by
    refine Units.ext ?_
    change u.val * algebraMap (New.𝔸f F) D.AdelicRing r.val =
      algebraMap (New.𝔸f F) D.AdelicRing r.val * u.val
    exact (Algebra.commutes r.val u.val).symm
  rw [← mul_assoc, hcomm.eq, mul_assoc, heq, mul_assoc]

theorem isHeckeRightBalanced_comp {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {ι₁ ι₂ : Type*} {I₁ : Finset ι₁} {I₂ : Finset ι₂} {a₁ : ι₁ → ℂ} {a₂ : ι₂ → ℂ}
    {h₁ : ι₁ → D.QuatAdelic} {h₂ : ι₂ → D.QuatAdelic}
    (hb₁ : IsHeckeRightBalanced K I₁ a₁ h₁) (hb₂ : IsHeckeRightBalanced K I₂ a₂ h₂) :
    IsHeckeRightBalanced K (I₁ ×ˢ I₂) (fun p ↦ a₁ p.1 * a₂ p.2) (fun p ↦ h₁ p.1 * h₂ p.2) := by
  classical
  intro u hu
  obtain ⟨π₁, hπ₁⟩ := hb₁ u hu
  let k₁ : ι₁ → D.QuatAdelic := fun i₁ ↦
    if hi₁ : i₁ ∈ I₁ then (hπ₁ i₁ hi₁).2.2.choose else 1
  have hk₁_mem (i₁ : ι₁) (hi₁ : i₁ ∈ I₁) : k₁ i₁ ∈ K := by
    simpa [k₁, hi₁] using (hπ₁ i₁ hi₁).2.2.choose_spec.1
  have hk₁_eq (i₁ : ι₁) (hi₁ : i₁ ∈ I₁) : u * h₁ i₁ = h₁ (π₁ i₁) * k₁ i₁ := by
    simpa [k₁, hi₁] using (hπ₁ i₁ hi₁).2.2.choose_spec.2
  let π₂ : ι₁ → Equiv.Perm ι₂ := fun i₁ ↦
    if hi₁ : i₁ ∈ I₁ then (hb₂ (k₁ i₁) (hk₁_mem i₁ hi₁)).choose else 1
  let π : Equiv.Perm (ι₁ × ι₂) :=
    { toFun := fun p ↦ (π₁ p.1, π₂ p.1 p.2)
      invFun := fun q ↦ (π₁.symm q.1, (π₂ (π₁.symm q.1)).symm q.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  refine ⟨π, fun ⟨i₁, i₂⟩ hi ↦ ?_⟩
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp hi
  have hπ₂_eq : π₂ i₁ = (hb₂ (k₁ i₁) (hk₁_mem i₁ hi₁)).choose := by simp [π₂, hi₁]
  obtain ⟨hi₂', ha₂', k', hk', heq₂⟩ := (hb₂ (k₁ i₁) (hk₁_mem i₁ hi₁)).choose_spec i₂ hi₂
  change (π₁ i₁, π₂ i₁ i₂) ∈ I₁ ×ˢ I₂ ∧ a₁ (π₁ i₁) * a₂ (π₂ i₁ i₂) = a₁ i₁ * a₂ i₂ ∧
    ∃ k' ∈ K, u * (h₁ i₁ * h₂ i₂) = h₁ (π₁ i₁) * h₂ (π₂ i₁ i₂) * k'
  rw [hπ₂_eq]
  refine ⟨Finset.mem_product.mpr ⟨(hπ₁ i₁ hi₁).1, hi₂'⟩, by rw [(hπ₁ i₁ hi₁).2.1, ha₂'],
    k', hk', ?_⟩
  calc u * (h₁ i₁ * h₂ i₂) = (u * h₁ i₁) * h₂ i₂ := by rw [mul_assoc]
    _ = (h₁ (π₁ i₁) * k₁ i₁) * h₂ i₂ := by rw [hk₁_eq i₁ hi₁]
    _ = h₁ (π₁ i₁) * (k₁ i₁ * h₂ i₂) := by rw [mul_assoc]
    _ = (h₁ (π₁ i₁) * h₂ ((hb₂ (k₁ i₁) (hk₁_mem i₁ hi₁)).choose i₂)) * k' := by
      rw [heq₂, mul_assoc]

theorem isHeckeRightBalanced_sigma {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {J : Type*} (S : Finset J) (c : J → ℂ) {ι : J → Type*}
    (I : ∀ j, Finset (ι j)) (a : ∀ j, ι j → ℂ) (h : ∀ j, ι j → D.QuatAdelic)
    (hb : ∀ j ∈ S, IsHeckeRightBalanced K (I j) (a j) (h j)) :
    IsHeckeRightBalanced K (S.sigma I) (fun p : Σ j, ι j ↦ c p.1 * a p.1 p.2)
      (fun p : Σ j, ι j ↦ h p.1 p.2) := by
  classical
  intro u hu
  let πj : ∀ j : J, Equiv.Perm (ι j) := fun j ↦
    if hj : j ∈ S then (hb j hj u hu).choose else 1
  let π : Equiv.Perm (Σ j, ι j) :=
    { toFun := fun p ↦ ⟨p.1, πj p.1 p.2⟩
      invFun := fun q ↦ ⟨q.1, (πj q.1).symm q.2⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  refine ⟨π, fun ⟨j, i⟩ hij ↦ ?_⟩
  obtain ⟨hj, hi⟩ := Finset.mem_sigma.mp hij
  have hπj_eq : πj j = (hb j hj u hu).choose := by simp [πj, hj]
  obtain ⟨hi', ha', k', hk', heq⟩ := (hb j hj u hu).choose_spec i hi
  change ⟨j, πj j i⟩ ∈ S.sigma I ∧ c j * a j (πj j i) = c j * a j i ∧
    ∃ k' ∈ K, u * h j i = h j (πj j i) * k'
  rw [hπj_eq]
  exact ⟨Finset.mem_sigma.mpr ⟨hj, hi'⟩, by rw [ha'], k', hk', heq⟩

section IndefSumAlgebra

theorem indefHeckeSum_comp (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    {ι₁ ι₂ : Type*} (I₁ : Finset ι₁) (I₂ : Finset ι₂) (a₁ : ι₁ → ℂ) (a₂ : ι₂ → ℂ)
    (h₁ : ι₁ → D.QuatAdelic) (h₂ : ι₂ → D.QuatAdelic) :
    (indefHeckeSum D τ₀ w I₁ a₁ h₁).comp (indefHeckeSum D τ₀ w I₂ a₂ h₂) =
      indefHeckeSum D τ₀ w (I₁ ×ˢ I₂) (fun p ↦ a₁ p.1 * a₂ p.2) (fun p ↦ h₁ p.1 * h₂ p.2) := by
  ext f z g τ'
  simp only [LinearMap.comp_apply, indefHeckeSum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]

theorem indefHeckeSum_sigma (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    {J : Type*} (S : Finset J) (c : J → ℂ) {ι : J → Type*}
    (I : ∀ j, Finset (ι j)) (a : ∀ j, ι j → ℂ) (h : ∀ j, ι j → D.QuatAdelic) :
    (∑ j ∈ S, c j • indefHeckeSum D τ₀ w (I j) (a j) (h j)) =
      indefHeckeSum D τ₀ w (S.sigma I) (fun p : Σ j, ι j ↦ c p.1 * a p.1 p.2)
        (fun p : Σ j, ι j ↦ h p.1 p.2) := by
  ext f z g τ'
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    indefHeckeSum_apply, smul_eq_mul, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem indefHeckeSum_heckeOp (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (g : D.QuatAdelic) (K : Subgroup D.QuatAdelic) [Fintype (DecompQuotient K K g)]
    (f : IndefQuatFn D τ₀ w) :
    indefHeckeSum D τ₀ w Finset.univ (fun _ : DecompQuotient K K g ↦ (1 : ℂ))
      (fun v ↦ (v.out : D.QuatAdelic) * g) f = fun z ↦ quatHeckeOp g K (f z) := by
  ext z x τ'
  simp only [indefHeckeSum_apply, one_smul, Finset.sum_apply, quatHeckeOp,
    finsum_eq_sum_of_fintype, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.sum_apply]

end IndefSumAlgebra

end BalanceAndComposition

section NoCentralIwahori

variable {F : Type} [Field F] [NumberField F]

/-- Upper-triangular integral matrix predicate at `v`: integral entries, unit determinant, and
strictly sub-unit `(1, 0)` entry. -/
def IsLocalIwahoriMat (v : New.FinPlace F) (M : Matrix (Fin 2) (Fin 2) (New.LocField v)) : Prop :=
  (∀ i j, Valued.v (M i j) ≤ 1) ∧ Valued.v M.det = 1 ∧ Valued.v (M 1 0) < 1

/-- Scaled `U_t`-word matrix predicate (`ϖ^m • M`): integral, `v(N_{11}) = 1`, `v(N_{10}) < 1`,
and `v(det N) < 1`. -/
def IsUtScaledMat (v : New.FinPlace F) (N : Matrix (Fin 2) (Fin 2) (New.LocField v)) : Prop :=
  (∀ i j, Valued.v (N i j) ≤ 1) ∧ Valued.v (N 1 1) = 1 ∧ Valued.v (N 1 0) < 1 ∧ Valued.v N.det < 1

/-- Scaled `U_t⁻`-word matrix predicate (`ϖ^m • M`): integral, `v(N_{00}) = 1`, `v(N_{10}) < 1`,
and `v(det N) < 1`. -/
def IsUtInvScaledMat (v : New.FinPlace F) (N : Matrix (Fin 2) (Fin 2) (New.LocField v)) : Prop :=
  (∀ i j, Valued.v (N i j) ≤ 1) ∧ Valued.v (N 0 0) = 1 ∧ Valued.v (N 1 0) < 1 ∧ Valued.v N.det < 1

private lemma v_mul_lt_one_left {v : New.FinPlace F} {x y : New.LocField v}
    (hx : Valued.v x < 1) (hy : Valued.v y ≤ 1) : Valued.v (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy zero_le) (by simpa using hx)

private lemma v_mul_lt_one_right {v : New.FinPlace F} {x y : New.LocField v}
    (hx : Valued.v x ≤ 1) (hy : Valued.v y < 1) : Valued.v (x * y) < 1 := by
  rw [mul_comm]; exact v_mul_lt_one_left hy hx

private lemma v_mul_le_one {v : New.FinPlace F} {x y : New.LocField v}
    (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) : Valued.v (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

private lemma mat_mul_entry_le_one {v : New.FinPlace F}
    {A B : Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hA : ∀ i j, Valued.v (A i j) ≤ 1) (hB : ∀ i j, Valued.v (B i j) ≤ 1) (i j : Fin 2) :
    Valued.v ((A * B) i j) ≤ 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact le_trans (Valuation.map_add Valued.v _ _)
    (max_le (v_mul_le_one (hA i 0) (hB 0 j)) (v_mul_le_one (hA i 1) (hB 1 j)))

private lemma mat_mul_10_lt_one {v : New.FinPlace F}
    {A B : Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hA10 : Valued.v (A 1 0) < 1) (hA11 : Valued.v (A 1 1) ≤ 1)
    (hB00 : Valued.v (B 0 0) ≤ 1) (hB10 : Valued.v (B 1 0) < 1) :
    Valued.v ((A * B) 1 0) < 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact lt_of_le_of_lt (Valuation.map_add Valued.v _ _)
    (max_lt (v_mul_lt_one_left hA10 hB00) (v_mul_lt_one_right hA11 hB10))

private lemma v_add_eq_one_left {v : New.FinPlace F} {x y : New.LocField v}
    (hx : Valued.v x = 1) (hy : Valued.v y < 1) : Valued.v (x + y) = 1 := by
  refine le_antisymm (le_trans (Valuation.map_add Valued.v x y) (max_le hx.le hy.le)) ?_
  have hle : Valued.v x ≤ max (Valued.v (x + y)) (Valued.v (-y)) := by
    simpa [add_neg_cancel_right] using Valuation.map_add Valued.v (x + y) (-y)
  rw [Valuation.map_neg] at hle
  rcases le_max_iff.mp hle with h | h
  · exact hx ▸ h
  · exact absurd (hx ▸ h) hy.not_ge

private lemma v_add_eq_one_right {v : New.FinPlace F} {x y : New.LocField v}
    (hx : Valued.v x < 1) (hy : Valued.v y = 1) : Valued.v (x + y) = 1 := by
  rw [add_comm]; exact v_add_eq_one_left hy hx

lemma isLocalIwahoriMat_mul {v : New.FinPlace F} {A B : Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hA : IsLocalIwahoriMat v A) (hB : IsLocalIwahoriMat v B) : IsLocalIwahoriMat v (A * B) :=
  ⟨mat_mul_entry_le_one hA.1 hB.1, by rw [Matrix.det_mul, map_mul, hA.2.1, hB.2.1, mul_one],
    mat_mul_10_lt_one hA.2.2 (hA.1 1 1) (hB.1 0 0) hB.2.2⟩

lemma isLocalIwahoriMat_diag_units {v : New.FinPlace F} {M : Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hM : IsLocalIwahoriMat v M) : Valued.v (M 0 0) = 1 ∧ Valued.v (M 1 1) = 1 := by
  have h10 : Valued.v (M 0 1 * M 1 0) < 1 := v_mul_lt_one_right (hM.1 0 1) hM.2.2
  have h01 : Valued.v (M 0 0 * M 1 1) = 1 := by
    have hadd : M 0 0 * M 1 1 = M.det + M 0 1 * M 1 0 := by rw [Matrix.det_fin_two]; ring
    rw [hadd]; exact v_add_eq_one_left hM.2.1 h10
  refine ⟨le_antisymm (hM.1 0 0) (by_contra fun hlt ↦ (v_mul_lt_one_left (lt_of_not_ge hlt) (hM.1 1 1)).ne h01),
    le_antisymm (hM.1 1 1) (by_contra fun hlt ↦ (v_mul_lt_one_right (hM.1 0 0) (lt_of_not_ge hlt)).ne h01)⟩

lemma isUtScaledMat_mul {v : New.FinPlace F} {A B : Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hA : IsUtScaledMat v A) (hB : IsUtScaledMat v B) : IsUtScaledMat v (A * B) := by
  refine ⟨mat_mul_entry_le_one hA.1 hB.1, ?_,
    mat_mul_10_lt_one hA.2.2.1 (hA.1 1 1) (hB.1 0 0) hB.2.2.1, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact v_add_eq_one_right (v_mul_lt_one_left hA.2.2.1 (hB.1 0 1))
      (by rw [map_mul, hA.2.1, hB.2.1, mul_one])
  · rw [Matrix.det_mul]; exact v_mul_lt_one_left hA.2.2.2 hB.2.2.2.le

lemma isUtInvScaledMat_mul {v : New.FinPlace F} {A B : Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hA : IsUtInvScaledMat v A) (hB : IsUtInvScaledMat v B) : IsUtInvScaledMat v (A * B) := by
  refine ⟨mat_mul_entry_le_one hA.1 hB.1, ?_,
    mat_mul_10_lt_one hA.2.2.1 (hA.1 1 1) (hB.1 0 0) hB.2.2.1, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact v_add_eq_one_left (by rw [map_mul, hA.2.1, hB.2.1, mul_one])
      (v_mul_lt_one_right (hA.1 0 1) hB.2.2.1)
  · rw [Matrix.det_mul]; exact v_mul_lt_one_left hA.2.2.2 hB.2.2.2.le

lemma isUtScaledMat_iwahori_mul_left {v : New.FinPlace F}
    {K N : Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hK : IsLocalIwahoriMat v K) (hN : IsUtScaledMat v N) : IsUtScaledMat v (K * N) := by
  refine ⟨mat_mul_entry_le_one hK.1 hN.1, ?_,
    mat_mul_10_lt_one hK.2.2 (hK.1 1 1) (hN.1 0 0) hN.2.2.1, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact v_add_eq_one_right (v_mul_lt_one_left hK.2.2 (hN.1 0 1))
      (by rw [map_mul, (isLocalIwahoriMat_diag_units hK).2, hN.2.1, mul_one])
  · rw [Matrix.det_mul, map_mul, hK.2.1, one_mul]; exact hN.2.2.2

lemma isUtScaledMat_iwahori_mul_right {v : New.FinPlace F}
    {N K : Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hN : IsUtScaledMat v N) (hK : IsLocalIwahoriMat v K) : IsUtScaledMat v (N * K) := by
  refine ⟨mat_mul_entry_le_one hN.1 hK.1, ?_,
    mat_mul_10_lt_one hN.2.2.1 (hN.1 1 1) (hK.1 0 0) hK.2.2, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact v_add_eq_one_right (v_mul_lt_one_left hN.2.2.1 (hK.1 0 1))
      (by rw [map_mul, hN.2.1, (isLocalIwahoriMat_diag_units hK).2, mul_one])
  · rw [Matrix.det_mul, map_mul, hK.2.1, mul_one]; exact hN.2.2.2

lemma isUtInvScaledMat_iwahori_mul_left {v : New.FinPlace F}
    {K N : Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hK : IsLocalIwahoriMat v K) (hN : IsUtInvScaledMat v N) : IsUtInvScaledMat v (K * N) := by
  refine ⟨mat_mul_entry_le_one hK.1 hN.1, ?_,
    mat_mul_10_lt_one hK.2.2 (hK.1 1 1) (hN.1 0 0) hN.2.2.1, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact v_add_eq_one_left (by rw [map_mul, (isLocalIwahoriMat_diag_units hK).1, hN.2.1, mul_one])
      (v_mul_lt_one_right (hK.1 0 1) hN.2.2.1)
  · rw [Matrix.det_mul, map_mul, hK.2.1, one_mul]; exact hN.2.2.2

lemma isUtInvScaledMat_iwahori_mul_right {v : New.FinPlace F}
    {N K : Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hN : IsUtInvScaledMat v N) (hK : IsLocalIwahoriMat v K) : IsUtInvScaledMat v (N * K) := by
  refine ⟨mat_mul_entry_le_one hN.1 hK.1, ?_,
    mat_mul_10_lt_one hN.2.2.1 (hN.1 1 1) (hK.1 0 0) hK.2.2, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact v_add_eq_one_left (by rw [map_mul, hN.2.1, (isLocalIwahoriMat_diag_units hK).1, mul_one])
      (v_mul_lt_one_right (hN.1 0 1) hK.2.2)
  · rw [Matrix.det_mul, map_mul, hK.2.1, mul_one]; exact hN.2.2.2

private lemma v_uniformizer_lt_one (v : New.FinPlace F) :
    Valued.v (New.uniformizer v : New.LocField v) < 1 := by
  rw [New.v_uniformizer v]; decide

lemma isUtScaledMat_diag_sq (v : New.FinPlace F) :
    IsUtScaledMat v (Matrix.diagonal ![(New.uniformizer v : New.LocField v) ^ 2, 1]) := by
  have hpi2 : Valued.v ((New.uniformizer v : New.LocField v) ^ 2) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le (v_uniformizer_lt_one v) two_ne_zero
  refine ⟨fun i j ↦ ?_, by simp, by simp, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.det_diagonal]

lemma isUtInvScaledMat_diag_sq (v : New.FinPlace F) :
    IsUtInvScaledMat v (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v) ^ 2]) := by
  have hpi2 : Valued.v ((New.uniformizer v : New.LocField v) ^ 2) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le (v_uniformizer_lt_one v) two_ne_zero
  refine ⟨fun i j ↦ ?_, by simp, by simp, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.det_diagonal]

theorem not_isLocalIwahoriMat_smul_utScaled {v : New.FinPlace F} (c : New.LocField v)
    {N : Matrix (Fin 2) (Fin 2) (New.LocField v)} (hN : IsUtScaledMat v N) :
    ¬ IsLocalIwahoriMat v (c • N) := by
  intro hI
  have hc11 : Valued.v c ≤ 1 := by
    simpa [Matrix.smul_apply, smul_eq_mul, map_mul, hN.2.1, mul_one] using hI.1 1 1
  have hdet : Valued.v (c • N).det < 1 := by
    simp only [Matrix.det_smul, Fintype.card_fin]
    exact v_mul_lt_one_right (by rw [map_pow]; exact pow_le_one₀ zero_le hc11) hN.2.2.2
  exact hdet.ne hI.2.1

theorem not_isLocalIwahoriMat_smul_utInvScaled {v : New.FinPlace F} (c : New.LocField v)
    {N : Matrix (Fin 2) (Fin 2) (New.LocField v)} (hN : IsUtInvScaledMat v N) :
    ¬ IsLocalIwahoriMat v (c • N) := by
  intro hI
  have hc00 : Valued.v c ≤ 1 := by
    simpa [Matrix.smul_apply, smul_eq_mul, map_mul, hN.2.1, mul_one] using hI.1 0 0
  have hdet : Valued.v (c • N).det < 1 := by
    simp only [Matrix.det_smul, Fintype.card_fin]
    exact v_mul_lt_one_right (by rw [map_pow]; exact pow_le_one₀ zero_le hc00) hN.2.2.2
  exact hdet.ne hI.2.1

end NoCentralIwahori

end Lib.HilbertGalois.Carayol
