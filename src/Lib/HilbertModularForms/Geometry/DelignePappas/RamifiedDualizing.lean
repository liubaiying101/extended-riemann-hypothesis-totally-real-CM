module

public import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelDef
public import Mathlib.LinearAlgebra.Dual.BaseChange
import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelPoints

/-!
# Dualizing Form and Frobenius Identification for `AdjoinRoot E`

For any monic polynomial `E : Polynomial R` of degree `e`, constructs the power basis
`adjoinRootBasis hE hdeg`, the Frobenius functional `dualizingForm hE hdeg` (extracting the
`π^{e-1}`-coefficient), the Frobenius isomorphism `dualEquiv : AdjoinRoot E ≃ₗ[R] Dual R (AdjoinRoot E)`,
the base-changed product equivalence `prodDualBaseChangeEquiv`, and the characterization
`dpPointIdeal_eq_bot_iff_prod` of `DPPoint`s inside `(B ⊗ AdjoinRoot E) × (B ⊗ AdjoinRoot E)`.
-/

@[expose] public section

noncomputable section

open TensorProduct Polynomial

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

/-- The power basis `{1, π, …, π^{e-1}}` of `AdjoinRoot E` indexed by `Fin e`. -/
def adjoinRootBasis {R : Type u} [CommRing R] {E : Polynomial R} {e : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = e) :
    Module.Basis (Fin e) R (AdjoinRoot E) :=
  (AdjoinRoot.powerBasis' hE).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, hdeg]))

/-- The standard Frobenius functional on `AdjoinRoot E`, extracting the coefficient of `π^{e-1}`
in the power basis (or `0` when `e = 0`). -/
def dualizingForm {R : Type u} [CommRing R] {E : Polynomial R} {e : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = e) :
    Module.Dual R (AdjoinRoot E) :=
  if he : 0 < e then (adjoinRootBasis hE hdeg).coord ⟨e - 1, by omega⟩ else 0

/-- The `R`-linear map `AdjoinRoot E →ₗ[R] Module.Dual R (AdjoinRoot E)` sending `a` to
`b ↦ dualizingForm (a * b)`. -/
def dualizingFormB {R : Type u} [CommRing R] {E : Polynomial R} {e : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = e) :
    AdjoinRoot E →ₗ[R] Module.Dual R (AdjoinRoot E) where
  toFun a :=
    { toFun b := dualizingForm hE hdeg (a * b)
      map_add' x y := by rw [mul_add, map_add]
      map_smul' r x := by rw [mul_smul_comm, map_smul]; rfl }
  map_add' x y := LinearMap.ext fun b ↦ by simp [add_mul]
  map_smul' r x := LinearMap.ext fun b ↦ by simp

private theorem adjoinRootBasis_apply {R : Type u} [CommRing R] {E : Polynomial R} {e : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = e) (i : Fin e) :
    adjoinRootBasis hE hdeg i = AdjoinRoot.root E ^ (i : ℕ) := by
  rw [adjoinRootBasis, Module.Basis.coe_reindex, Function.comp_apply,
    (AdjoinRoot.powerBasis' hE).basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rfl

private theorem dualizingForm_basis_mul_of_lt {R : Type u} [CommRing R] {E : Polynomial R} {e : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = e) (he : 0 < e) {i j : Fin e}
    (hij : i.val + j.val < e) :
    dualizingForm hE hdeg (adjoinRootBasis hE hdeg i * adjoinRootBasis hE hdeg j) =
      if i.val + j.val = e - 1 then 1 else 0 := by
  have hmul : adjoinRootBasis hE hdeg i * adjoinRootBasis hE hdeg j =
      adjoinRootBasis hE hdeg ⟨i.val + j.val, hij⟩ := by
    simp only [adjoinRootBasis_apply, ← pow_add]
  rw [hmul, dualizingForm]
  simp only [he, ↓reduceDIte, Module.Basis.coord_apply, Module.Basis.repr_self]
  by_cases h : i.val + j.val = e - 1
  · have hfin : (⟨i.val + j.val, hij⟩ : Fin e) = ⟨e - 1, by omega⟩ := Fin.ext h
    simp [h]
  · have hfin : (⟨i.val + j.val, hij⟩ : Fin e) ≠ ⟨e - 1, by omega⟩ :=
      fun hc ↦ h (congrArg Fin.val hc)
    simp [h, hfin]

/-- Nondegeneracy of the Frobenius pairing `(a, b) ↦ dualizingForm (a * b)` on `AdjoinRoot E`. -/
theorem eq_zero_of_forall_dualizingFormB_mul_eq_zero {R : Type u} [CommRing R]
    {E : Polynomial R} {e : ℕ} (hE : E.Monic) (hdeg : E.natDegree = e)
    {a : AdjoinRoot E} (ha : ∀ b : AdjoinRoot E, dualizingForm hE hdeg (a * b) = 0) :
    a = 0 := by
  let b := adjoinRootBasis hE hdeg
  suffices h : ∀ (m : ℕ) (k : Fin e), e - 1 - k.val = m → b.repr a k = 0 by
    exact b.ext_elem fun k ↦ by simpa using h (e - 1 - k.val) k rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hk
    have he : 0 < e := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    let j : Fin e := ⟨e - 1 - k.val, by omega⟩
    have ha_j : dualizingForm hE hdeg (a * b j) = 0 := ha (b j)
    have ha_expand : a = ∑ i : Fin e, b.repr a i • b i := (b.sum_repr a).symm
    rw [ha_expand, Finset.sum_mul] at ha_j
    simp only [smul_mul_assoc, map_sum, map_smul, smul_eq_mul] at ha_j
    rw [Finset.sum_eq_single k] at ha_j
    · have hk' : k.val + j.val = e - 1 := by simp [j]; omega
      rw [dualizingForm_basis_mul_of_lt hE hdeg he (by omega)] at ha_j
      simpa [hk'] using ha_j
    · intro i _ hik
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with hi_lt | hi_gt
      · have hij : i.val + j.val ≠ e - 1 := by dsimp only [j]; omega
        rw [dualizingForm_basis_mul_of_lt hE hdeg he (by dsimp only [j]; omega)]
        simp [hij]
      · have hi_eq : b.repr a i = 0 := ih (e - 1 - i.val) (by omega) i rfl
        rw [hi_eq, zero_mul]
    · intro hk_mem
      exact (hk_mem (Finset.mem_univ k)).elim

/-- `dualizingFormB hE hdeg` is bijective over any commutative ring `R`. -/
theorem bijective_dualizingFormB {R : Type u} [CommRing R] {E : Polynomial R} {e : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = e) :
    Function.Bijective (dualizingFormB hE hdeg) := by
  refine ⟨(LinearMap.ker_eq_bot.mp ?_), ?_⟩
  · rw [LinearMap.ker_eq_bot']
    exact fun a ha ↦
      eq_zero_of_forall_dualizingFormB_mul_eq_zero hE hdeg fun c ↦ LinearMap.congr_fun ha c
  · intro φ
    let b := adjoinRootBasis hE hdeg
    have hstep : ∀ m ≤ e, ∃ a : AdjoinRoot E,
        ∀ j : Fin e, j.val < m → dualizingForm hE hdeg (a * b j) = φ (b j) := by
      intro m hm
      induction m with
      | zero => exact ⟨0, fun j hj ↦ (Nat.not_lt_zero _ hj).elim⟩
      | succ m ih =>
        obtain ⟨a₀, ha₀⟩ := ih (Nat.le_of_succ_le hm)
        have he : 0 < e := by omega
        let j₀ : Fin e := ⟨m, hm⟩
        let k : Fin e := ⟨e - 1 - m, by omega⟩
        refine ⟨a₀ + (φ (b j₀) - dualizingForm hE hdeg (a₀ * b j₀)) • b k, fun j hj ↦ ?_⟩
        rw [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
        · have hkj : k.val + j.val ≠ e - 1 := by dsimp only [k]; omega
          rw [dualizingForm_basis_mul_of_lt hE hdeg he (by dsimp only [k]; omega)]
          simp [hkj, ha₀ j hj_lt]
        · have hj_fin : j = j₀ := Fin.ext hj_eq
          have hkj : k.val + j.val = e - 1 := by dsimp only [k]; omega
          rw [dualizingForm_basis_mul_of_lt hE hdeg he (by dsimp only [k]; omega)]
          simp [hkj]
          rw [hj_fin, add_sub_cancel]
    obtain ⟨a, ha⟩ := hstep e le_rfl
    exact ⟨a, b.ext fun j ↦ ha j j.isLt⟩

/-- The Frobenius `R`-linear isomorphism `AdjoinRoot E ≃ₗ[R] Module.Dual R (AdjoinRoot E)`. -/
def dualEquiv {R : Type u} [CommRing R] {E : Polynomial R} {e : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = e) :
    AdjoinRoot E ≃ₗ[R] Module.Dual R (AdjoinRoot E) :=
  LinearEquiv.ofBijective (dualizingFormB hE hdeg) (bijective_dualizingFormB hE hdeg)

/-- Base-changed `B`-linear isomorphism identifying
`B ⊗[R] (AdjoinRoot E × Dual R (AdjoinRoot E))` with
`(B ⊗[R] AdjoinRoot E) × (B ⊗[R] AdjoinRoot E)`. -/
def prodDualBaseChangeEquiv {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {E : Polynomial R} {e : ℕ} (hE : E.Monic) (hdeg : E.natDegree = e) :
    (B ⊗[R] (AdjoinRoot E × Module.Dual R (AdjoinRoot E))) ≃ₗ[B]
      (B ⊗[R] AdjoinRoot E) × (B ⊗[R] AdjoinRoot E) :=
  (((LinearEquiv.refl R (AdjoinRoot E)).prodCongr (dualEquiv hE hdeg).symm).baseChange
      R B _ _).trans
    (TensorProduct.prodRight R B B (AdjoinRoot E) (AdjoinRoot E))

private theorem prodDualBaseChangeEquiv_tmul {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {E : Polynomial R} {e : ℕ} (hE : E.Monic) (hdeg : E.natDegree = e)
    (b : B) (x : AdjoinRoot E) (f : Module.Dual R (AdjoinRoot E)) :
    prodDualBaseChangeEquiv (B := B) hE hdeg (b ⊗ₜ[R] (x, f)) =
      (b ⊗ₜ[R] x, b ⊗ₜ[R] (dualEquiv hE hdeg).symm f) := by
  simp [prodDualBaseChangeEquiv]

private theorem prodDualBaseChangeEquiv_symp {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {E : Polynomial R} {e : ℕ} (hE : E.Monic) (hdeg : E.natDegree = e)
    (p q : B ⊗[R] (AdjoinRoot E × Module.Dual R (AdjoinRoot E))) :
    ((canonicalSymplecticForm R (AdjoinRoot E)).baseChange B) p q =
      (dualizingForm hE hdeg).baseChange B
        ((prodDualBaseChangeEquiv (B := B) hE hdeg p).1 *
          (prodDualBaseChangeEquiv (B := B) hE hdeg q).2 -
         (prodDualBaseChangeEquiv (B := B) hE hdeg q).1 *
          (prodDualBaseChangeEquiv (B := B) hE hdeg p).2) := by
  induction p using TensorProduct.inductionOn with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, add_mul, mul_add,
      add_sub_add_comm, ih₁, ih₂]
  | tmul b₁ xf₁ =>
    induction q using TensorProduct.inductionOn with
    | add q₁ q₂ ih₁ ih₂ =>
      simp only [map_add, Prod.fst_add, Prod.snd_add, add_mul, mul_add,
        add_sub_add_comm, ih₁, ih₂]
    | tmul b₂ xf₂ =>
      rcases xf₁ with ⟨x₁, f₁⟩
      rcases xf₂ with ⟨x₂, f₂⟩
      simp only [prodDualBaseChangeEquiv_tmul, LinearMap.BilinForm.baseChange_tmul,
        canonicalSymplecticForm, LinearMap.mk₂_apply, Algebra.TensorProduct.tmul_mul_tmul]
      rw [mul_comm b₂ b₁, ← TensorProduct.tmul_sub, Module.Dual.baseChange_apply_tmul]
      have h1 : dualizingForm hE hdeg (x₁ * (dualEquiv hE hdeg).symm f₂) = f₂ x₁ := by
        rw [mul_comm]
        exact LinearMap.congr_fun ((dualEquiv hE hdeg).apply_symm_apply f₂) x₁
      have h2 : dualizingForm hE hdeg (x₂ * (dualEquiv hE hdeg).symm f₁) = f₁ x₂ := by
        rw [mul_comm]
        exact LinearMap.congr_fun ((dualEquiv hE hdeg).apply_symm_apply f₁) x₂
      rw [map_sub, h1, h2]

private theorem dualEquiv_symm_comp_lmul {R : Type u} [CommRing R] {E : Polynomial R} {e : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = e)
    (a : AdjoinRoot E) (f : Module.Dual R (AdjoinRoot E)) :
    (dualEquiv hE hdeg).symm (f.comp (Algebra.lmul R (AdjoinRoot E) a)) =
      a * (dualEquiv hE hdeg).symm f := by
  apply (dualEquiv hE hdeg).injective
  rw [(dualEquiv hE hdeg).apply_symm_apply]
  ext z
  change f (a * z) = dualizingForm hE hdeg ((a * (dualEquiv hE hdeg).symm f) * z)
  have h := LinearMap.congr_fun ((dualEquiv hE hdeg).apply_symm_apply f) (a * z)
  change dualizingForm hE hdeg ((dualEquiv hE hdeg).symm f * (a * z)) = f (a * z) at h
  rw [mul_comm a ((dualEquiv hE hdeg).symm f), mul_assoc, h]

private theorem prodDualBaseChangeEquiv_algAction {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] {E : Polynomial R} {e : ℕ} (hE : E.Monic) (hdeg : E.natDegree = e)
    (a : AdjoinRoot E) (p : B ⊗[R] (AdjoinRoot E × Module.Dual R (AdjoinRoot E))) :
    prodDualBaseChangeEquiv (B := B) hE hdeg
        (((algActionEnd R (AdjoinRoot E) a).baseChange B) p) =
      ((1 : B) ⊗ₜ[R] a * (prodDualBaseChangeEquiv (B := B) hE hdeg p).1,
       (1 : B) ⊗ₜ[R] a * (prodDualBaseChangeEquiv (B := B) hE hdeg p).2) := by
  induction p using TensorProduct.inductionOn with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, Prod.fst_add, Prod.snd_add, mul_add, Prod.mk_add_mk, ih₁, ih₂]
  | tmul b xf =>
    rcases xf with ⟨x, f⟩
    simp only [LinearMap.baseChange_tmul, algActionEnd, LinearMap.coe_mk, AddHom.coe_mk,
      prodDualBaseChangeEquiv_tmul, dualEquiv_symm_comp_lmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Characterization of `dpPointIdeal N = ⊥` under `prodDualBaseChangeEquiv`: the transported
submodule `N' ≤ (B ⊗ AdjoinRoot E)²` is `π`-stable and isotropic for the alternating pairing
`((x₁, y₁), (x₂, y₂)) ↦ (dualizingForm.baseChange B) (x₁ * y₂ - x₂ * y₁)`. -/
theorem dpPointIdeal_eq_bot_iff_prod {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {E : Polynomial R} {e : ℕ} (hE : E.Monic) (hdeg : E.natDegree = e)
    (N : Module.Grassmannian B (B ⊗[R] (AdjoinRoot E × Module.Dual R (AdjoinRoot E))) e) :
    dpPointIdeal N = ⊥ ↔
      let N' := N.toSubmodule.map (prodDualBaseChangeEquiv (B := B) hE hdeg).toLinearMap
      (∀ u ∈ N', ∀ v ∈ N',
        (dualizingForm hE hdeg).baseChange B (u.1 * v.2 - v.1 * u.2) = 0) ∧
      (∀ u ∈ N', ((1 : B) ⊗ₜ[R] AdjoinRoot.root E * u.1,
        (1 : B) ⊗ₜ[R] AdjoinRoot.root E * u.2) ∈ N') := by
  rw [dpPointIdeal_eq_bot_iff]
  dsimp only
  set e' := prodDualBaseChangeEquiv (B := B) hE hdeg
  let N' := N.toSubmodule.map e'.toLinearMap
  have hmem : ∀ {u}, u ∈ N' ↔ ∃ p ∈ N.toSubmodule, e' p = u := by
    intro u
    simp only [N', Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  have hiso :
      (N.toSubmodule ≤ ((canonicalSymplecticForm R (AdjoinRoot E)).baseChange B).orthogonal
        N.toSubmodule) ↔
        ∀ u ∈ N', ∀ v ∈ N', (dualizingForm hE hdeg).baseChange B (u.1 * v.2 - v.1 * u.2) = 0 := by
    constructor
    · intro h u hu v hv
      obtain ⟨p, hp, rfl⟩ := hmem.mp hu
      obtain ⟨q, hq, rfl⟩ := hmem.mp hv
      rw [← prodDualBaseChangeEquiv_symp]
      exact (LinearMap.BilinForm.mem_orthogonal_iff.mp (h hq)) p hp
    · intro h q hq
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro p hp
      rw [prodDualBaseChangeEquiv_symp]
      exact h (e' p) (hmem.mpr ⟨p, hp, rfl⟩) (e' q) (hmem.mpr ⟨q, hq, rfl⟩)
  have hstab :
      (∀ a : AdjoinRoot E,
        N.toSubmodule ∈ Module.End.invtSubmodule ((algActionEnd R (AdjoinRoot E) a).baseChange B)) ↔
        ∀ u ∈ N', ((1 : B) ⊗ₜ[R] AdjoinRoot.root E * u.1,
          (1 : B) ⊗ₜ[R] AdjoinRoot.root E * u.2) ∈ N' := by
    have hact : ∀ a : AdjoinRoot E,
        (N.toSubmodule ∈
          Module.End.invtSubmodule ((algActionEnd R (AdjoinRoot E) a).baseChange B)) ↔
          ∀ u ∈ N', ((1 : B) ⊗ₜ[R] a * u.1, (1 : B) ⊗ₜ[R] a * u.2) ∈ N' := by
      intro a
      rw [Module.End.mem_invtSubmodule]
      constructor
      · intro h u hu
        obtain ⟨p, hp, rfl⟩ := hmem.mp hu
        rw [← prodDualBaseChangeEquiv_algAction]
        exact hmem.mpr ⟨_, h hp, rfl⟩
      · intro h p hp
        obtain ⟨q, hq, hqe⟩ := hmem.mp (h (e' p) (hmem.mpr ⟨p, hp, rfl⟩))
        rw [← prodDualBaseChangeEquiv_algAction] at hqe
        rw [Submodule.mem_comap, ← e'.injective hqe]
        exact hq
    simp_rw [hact]
    refine ⟨fun h ↦ h (AdjoinRoot.root E), fun hπ a ↦ ?_⟩
    let S : Subalgebra R (AdjoinRoot E) :=
      { carrier := {x | ∀ u ∈ N', ((1 : B) ⊗ₜ[R] x * u.1, (1 : B) ⊗ₜ[R] x * u.2) ∈ N'}
        mul_mem' := fun {x y} hx hy u hu ↦ by
          have hxy : (1 : B) ⊗ₜ[R] (x * y) = (1 : B) ⊗ₜ[R] x * ((1 : B) ⊗ₜ[R] y) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rw [hxy, mul_assoc, mul_assoc]
          exact hx _ (hy u hu)
        one_mem' := fun u hu ↦ by
          have h1 : (1 : B) ⊗ₜ[R] (1 : AdjoinRoot E) = 1 := rfl
          rw [h1, one_mul, one_mul]
          exact hu
        add_mem' := fun {x y} hx hy u hu ↦ by
          rw [TensorProduct.tmul_add, add_mul, add_mul]
          exact N'.add_mem (hx u hu) (hy u hu)
        zero_mem' := fun u _ ↦ by
          simp only [TensorProduct.tmul_zero, zero_mul]
          exact N'.zero_mem
        algebraMap_mem' := fun r u hu ↦ by
          have hr : (1 : B) ⊗ₜ[R] algebraMap R (AdjoinRoot E) r =
              algebraMap R B r • (1 : B ⊗[R] AdjoinRoot E) := by
            rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, algebraMap_smul]
            rfl
          rw [hr, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]
          exact N'.smul_mem (algebraMap R B r) hu }
    have htop : ⊤ ≤ S := by
      rw [← AdjoinRoot.adjoinRoot_eq_top]
      exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hπ)
    exact htop trivial
  exact and_congr hiso hstab

end Lib.HilbertModularForms.Geometry.DelignePappas
