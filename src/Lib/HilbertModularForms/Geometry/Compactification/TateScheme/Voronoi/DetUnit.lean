module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.TypeStar

/-!
# Extracting a `p`-Unit Determinant Tuple from a Spanning Set and Perfect Pairings

Abstract linear-algebra lemmas for **P5d**:

* `exists_det_not_dvd_of_span_eq_top`: if `Λ'` is a free `ℤ`-module with finite basis `b`,
  `S ⊆ Λ'` spans `Λ'` over `ℤ`, and `p` is prime, then there exists `c : ι → Λ'` with `c i ∈ S`
  and `¬ (p : ℤ) ∣ (b.toMatrix c).det`.
* `exists_det_not_dvd_of_span_eq_submodule`: submodule variant for `Submodule.span ℤ S = Λ'`
  (combining directly with `span_voronoiSet`).
* `pairingMatrix`, `pairingMatrix_eq_transpose_mul_gram`, `det_pairingMatrix_eq_mul`: for a
  `ℤ`-bilinear pairing `P : Λ' →ₗ[ℤ] Λ'' →ₗ[ℤ] ℤ` with bases `b`, `b''` and any tuple `c`,
  `det (P (c i) (b'' k)) = (b.toMatrix c).det * det (P (b j) (b'' k))`.
* `not_dvd_det_pairingMatrix_of_isUnit_gram`, `exists_pairingMatrix_det_not_dvd_of_span_eq_top`,
  `exists_pairingMatrix_det_not_dvd_of_span_eq_submodule`: when the Gram matrix has unit
  determinant (`±1`), `p` does not divide `det (P (c i) (b'' k))`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section SpanBasisModP

/-- **P5d (basis-matrix `p`-unit extraction).** If `b` is a finite `ℤ`-basis of `Λ'`, `p` is prime,
and `S ⊆ Λ'` spans `Λ'` over `ℤ`, then there exists a tuple `c : ι → Λ'` of elements of `S`
whose coordinate matrix `b.toMatrix c` has determinant indivisible by `p`. -/
theorem exists_det_not_dvd_of_span_eq_top {Λ' ι : Type*} [AddCommGroup Λ'] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℤ Λ') {p : ℕ} (hp : p.Prime)
    {S : Set Λ'} (hS : Submodule.span ℤ S = ⊤) :
    ∃ c : ι → Λ', (∀ i, c i ∈ S) ∧ ¬ (p : ℤ) ∣ (b.toMatrix c).det := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let π : Λ' →+ (ι → ZMod p) :=
    { toFun := fun x i ↦ ((b.repr x i : ℤ) : ZMod p)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  have hπ_smul : ∀ (a : ℤ) (x : Λ'), π (a • x) = (a : ZMod p) • π x := fun a x ↦ by
    ext i
    simp [π]
  have hπ_surj : Function.Surjective π := fun v ↦ by
    choose a ha using fun i ↦ ZMod.intCast_surjective (v i)
    refine ⟨∑ i, a i • b i, ?_⟩
    ext i
    simp [π, map_sum, map_smul, Finsupp.single_apply, ha]
  have hspan_mod : Submodule.span (ZMod p) (π '' S) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨x, rfl⟩ := hπ_surj v
    have hx : x ∈ Submodule.span ℤ S := hS.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun s hs ↦ Submodule.subset_span ⟨s, hs, rfl⟩)
      (by rw [map_zero]; exact zero_mem _)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun a x _ hx ↦ by rw [hπ_smul]; exact Submodule.smul_mem _ (a : ZMod p) hx) hx
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent (ZMod p) (π '' S)
  rw [hspan_mod] at ht_span
  let bt : Module.Basis t (ZMod p) (ι → ZMod p) :=
    Module.Basis.mk ht_li (by rw [Subtype.range_coe_subtype]; exact ht_span.ge)
  let : Fintype t := Fintype.ofFinite t
  have hcard : Fintype.card ι = Fintype.card t := by
    rw [← Module.finrank_fintype_fun_eq_card (R := ZMod p) (η := ι),
      Module.finrank_eq_card_basis bt]
  let e : ι ≃ t := Fintype.equivOfCardEq hcard
  let b' : Module.Basis ι (ZMod p) (ι → ZMod p) := bt.reindex e.symm
  have hb'_mem : ∀ i : ι, b' i ∈ π '' S := fun i ↦ ht_sub (by
    simp only [b', bt, Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.coe_mk]
    exact (e i).2)
  choose c hcS hcπ using hb'_mem
  refine ⟨c, hcS, ?_⟩
  let M_p : Matrix ι ι (ZMod p) := (Pi.basisFun (ZMod p) ι).toMatrix b'
  have hmap : (b.toMatrix c).map (Int.castRingHom (ZMod p)) = M_p := by
    ext i j
    simp only [Matrix.map_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr, M_p]
    exact congrFun (hcπ j) i
  have hdet_ne : M_p.det ≠ 0 := by
    let : Invertible M_p := Module.Basis.invertibleToMatrix (Pi.basisFun (ZMod p) ι) b'
    exact (Matrix.isUnit_det_of_invertible M_p).ne_zero
  intro hdvd
  have h0 : ((b.toMatrix c).det : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (b.toMatrix c).det p).mpr hdvd
  have hdet_eq : ((b.toMatrix c).det : ZMod p) = M_p.det := by
    rw [← hmap]
    exact RingHom.map_det (Int.castRingHom (ZMod p)) (b.toMatrix c)
  exact hdet_ne (hdet_eq.symm.trans h0)

/-- Submodule variant of `exists_det_not_dvd_of_span_eq_top`: for `Λ' : Submodule ℤ V` with basis
`b` and `S : Set V` satisfying `Submodule.span ℤ S = Λ'` (e.g. `S = voronoiSet Λ Λ' B N`), there
exists `c : ι → Λ'` with `(c i : V) ∈ S` and `¬ (p : ℤ) ∣ (b.toMatrix c).det`. -/
theorem exists_det_not_dvd_of_span_eq_submodule {V ι : Type*} [AddCommGroup V] [Fintype ι]
    [DecidableEq ι] {Λ' : Submodule ℤ V} (b : Module.Basis ι ℤ Λ') {p : ℕ} (hp : p.Prime)
    {S : Set V} (hS : Submodule.span ℤ S = Λ') :
    ∃ c : ι → Λ', (∀ i, (c i : V) ∈ S) ∧ ¬ (p : ℤ) ∣ (b.toMatrix c).det := by
  let S' : Set Λ' := {x : Λ' | (x : V) ∈ S}
  have hS'_span : Submodule.span ℤ S' = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (x : V) ∈ Submodule.span ℤ S := hS.symm ▸ x.2
    have hmap : Submodule.map Λ'.subtype (Submodule.span ℤ S') = Submodule.span ℤ S := by
      rw [Submodule.map_span]
      congr 1
      ext v
      simp only [Set.mem_image, Submodule.coe_subtype, Set.mem_ofPred_eq, S']
      exact ⟨fun ⟨y, hy, hyeq⟩ ↦ hyeq ▸ hy, fun hv ↦ ⟨⟨v, hS ▸ Submodule.subset_span hv⟩, hv, rfl⟩⟩
    obtain ⟨y, hy, hyx⟩ := (Submodule.mem_map.mp (hmap.symm ▸ hx))
    exact Subtype.ext hyx ▸ hy
  exact exists_det_not_dvd_of_span_eq_top b hp hS'_span

end SpanBasisModP

section PairingDet

variable {Λ' Λ'' ι : Type*} [AddCommGroup Λ'] [AddCommGroup Λ'']

/-- The pairing matrix `(i, k) ↦ P (v i) (w k)` of a `ℤ`-bilinear map `P : Λ' →ₗ[ℤ] Λ'' →ₗ[ℤ] ℤ`
on two tuples `v : ι → Λ'` and `w : ι → Λ''`. -/
abbrev pairingMatrix (P : Λ' →ₗ[ℤ] Λ'' →ₗ[ℤ] ℤ) (v : ι → Λ') (w : ι → Λ'') : Matrix ι ι ℤ :=
  Matrix.of fun i k ↦ P (v i) (w k)

/-- Matrix factorisation: `pairingMatrix P c b'' = (b.toMatrix c)ᵀ * pairingMatrix P b b''`. -/
theorem pairingMatrix_eq_transpose_mul_gram [Fintype ι] (P : Λ' →ₗ[ℤ] Λ'' →ₗ[ℤ] ℤ)
    (b : Module.Basis ι ℤ Λ') (b'' : ι → Λ'') (c : ι → Λ') :
    pairingMatrix P c b'' = (b.toMatrix c)ᵀ * pairingMatrix P b b'' := by
  ext i k
  simp only [pairingMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Module.Basis.toMatrix_apply]
  conv_lhs => rw [← b.sum_repr (c i)]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Determinant factorisation:
`det (P (c i) (b'' k)) = (b.toMatrix c).det * det (P (b j) (b'' k))`. -/
theorem det_pairingMatrix_eq_mul [Fintype ι] [DecidableEq ι] (P : Λ' →ₗ[ℤ] Λ'' →ₗ[ℤ] ℤ)
    (b : Module.Basis ι ℤ Λ') (b'' : ι → Λ'') (c : ι → Λ') :
    (pairingMatrix P c b'').det = (b.toMatrix c).det * (pairingMatrix P b b'').det := by
  rw [pairingMatrix_eq_transpose_mul_gram P b b'' c, Matrix.det_mul, Matrix.det_transpose]

/-- If the Gram matrix `pairingMatrix P b b''` has unit determinant (i.e. `±1`), then
`p ∤ (b.toMatrix c).det` implies `p ∤ det (P (c i) (b'' k))`. -/
theorem not_dvd_det_pairingMatrix_of_isUnit_gram [Fintype ι] [DecidableEq ι]
    (P : Λ' →ₗ[ℤ] Λ'' →ₗ[ℤ] ℤ) (b : Module.Basis ι ℤ Λ') (b'' : ι → Λ'') (c : ι → Λ')
    (hG : IsUnit (pairingMatrix P b b'').det) {p : ℕ}
    (hdet : ¬ (p : ℤ) ∣ (b.toMatrix c).det) :
    ¬ (p : ℤ) ∣ (pairingMatrix P c b'').det := by
  rw [det_pairingMatrix_eq_mul P b b'' c, hG.dvd_mul_right]
  exact hdet

/-- Equivalent form with explicit `det(Gram) = 1 ∨ det(Gram) = -1` hypothesis. -/
theorem not_dvd_det_pairingMatrix_of_gram_det_eq_pm_one [Fintype ι] [DecidableEq ι]
    (P : Λ' →ₗ[ℤ] Λ'' →ₗ[ℤ] ℤ) (b : Module.Basis ι ℤ Λ') (b'' : ι → Λ'') (c : ι → Λ')
    (hG : (pairingMatrix P b b'').det = 1 ∨ (pairingMatrix P b b'').det = -1) {p : ℕ}
    (hdet : ¬ (p : ℤ) ∣ (b.toMatrix c).det) :
    ¬ (p : ℤ) ∣ (pairingMatrix P c b'').det :=
  not_dvd_det_pairingMatrix_of_isUnit_gram P b b'' c (Int.isUnit_iff.mpr hG) hdet

/-- **P5d combined (abstract module):** from a spanning set `S ⊆ Λ'` and a `ℤ`-bilinear pairing
`P : Λ' →ₗ[ℤ] Λ'' →ₗ[ℤ] ℤ` with unit Gram determinant on `(b, b'')`, extract `c : ι → Λ'` in `S`
with `¬ (p : ℤ) ∣ (pairingMatrix P c b'').det`. -/
theorem exists_pairingMatrix_det_not_dvd_of_span_eq_top [Fintype ι] [DecidableEq ι]
    (P : Λ' →ₗ[ℤ] Λ'' →ₗ[ℤ] ℤ) (b : Module.Basis ι ℤ Λ') (b'' : ι → Λ'')
    (hG : IsUnit (pairingMatrix P b b'').det) {p : ℕ} (hp : p.Prime)
    {S : Set Λ'} (hS : Submodule.span ℤ S = ⊤) :
    ∃ c : ι → Λ', (∀ i, c i ∈ S) ∧ ¬ (p : ℤ) ∣ (pairingMatrix P c b'').det := by
  obtain ⟨c, hcS, hdet⟩ := exists_det_not_dvd_of_span_eq_top b hp hS
  exact ⟨c, hcS, not_dvd_det_pairingMatrix_of_isUnit_gram P b b'' c hG hdet⟩

/-- **P5d combined (submodule version):** for `Λ' : Submodule ℤ V`, `S : Set V` with
`Submodule.span ℤ S = Λ'`, and a `ℤ`-bilinear pairing `P : Λ' →ₗ[ℤ] Λ'' →ₗ[ℤ] ℤ` with unit Gram
determinant on `(b, b'')`, extract `c : ι → Λ'` with `(c i : V) ∈ S` and
`¬ (p : ℤ) ∣ (pairingMatrix P c b'').det`. -/
theorem exists_pairingMatrix_det_not_dvd_of_span_eq_submodule {V : Type*} [AddCommGroup V]
    [Fintype ι] [DecidableEq ι] {Λ' : Submodule ℤ V} (P : Λ' →ₗ[ℤ] Λ'' →ₗ[ℤ] ℤ)
    (b : Module.Basis ι ℤ Λ') (b'' : ι → Λ'')
    (hG : IsUnit (pairingMatrix P b b'').det) {p : ℕ} (hp : p.Prime)
    {S : Set V} (hS : Submodule.span ℤ S = Λ') :
    ∃ c : ι → Λ', (∀ i, (c i : V) ∈ S) ∧ ¬ (p : ℤ) ∣ (pairingMatrix P c b'').det := by
  obtain ⟨c, hcS, hdet⟩ := exists_det_not_dvd_of_span_eq_submodule b hp hS
  exact ⟨c, hcS, not_dvd_det_pairingMatrix_of_isUnit_gram P b b'' c hG hdet⟩

end PairingDet

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
