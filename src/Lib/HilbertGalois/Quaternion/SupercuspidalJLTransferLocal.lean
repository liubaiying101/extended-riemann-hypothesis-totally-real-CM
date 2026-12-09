module

public import Lib.Adelic.Unitary.Defs
public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Local `GL₂` compactness, Skolem–Noether, and continuity helpers for `SupercuspidalJLTransfer`

Provides:
- `continuous_evalAt_quat`, `continuous_singleQuatUnit`, `continuous_algEquiv_mat`,
- `exists_conj_localIntGL_of_isCompact`: any compact subgroup of `GL₂(F_w)` conjugates into `GL₂(𝓞_w)`,
- `skolem_noether_mat2` and `skolem_noether_int_of_conj_localIntGL`: explicit inner-automorphism
  witnesses for `M₂(K)` and integral `GL₂(𝓞_w)`-normalizers.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

lemma continuous_evalAt_quat (D : QuatAlg F) (v : New.FinPlace F) :
    Continuous (D.evalAt v) := by
  let _ := isTopologicalRing_adelicRing D
  let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
  refine Continuous.units_map _ ?_
  rw [continuous_induced_rng]
  have ⟨h0, h1, h2, h3⟩ := continuous_iff_quat.mp (continuous_id : Continuous (id : D.AdelicRing → _))
  have hev : Continuous (New.evalAt v : New.𝔸f F → New.LocField v) := New.continuous_evalAt v
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact hev.comp h0
  · exact hev.comp h1
  · exact hev.comp h2
  · exact hev.comp h3

lemma continuous_singleQuatUnit (D : QuatAlg F) (v : New.FinPlace F) :
    Continuous (D.singleQuatUnit v) := by
  let _ := isTopologicalRing_adelicRing D
  let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
  refine Continuous.units_map _ ?_
  have hp : Continuous (QuaternionAlgebra.equivTuple (algebraMap F (New.LocField v) D.a) 0
      (algebraMap F (New.LocField v) D.b) : D.atFinPlace v → Fin 4 → New.LocField v) :=
    continuous_induced_dom
  have h0 : Continuous fun x : D.atFinPlace v ↦ x.re := (continuous_apply 0).comp hp
  have h1 : Continuous fun x : D.atFinPlace v ↦ x.imI := (continuous_apply 1).comp hp
  have h2 : Continuous fun x : D.atFinPlace v ↦ x.imJ := (continuous_apply 2).comp hp
  have h3 : Continuous fun x : D.atFinPlace v ↦ x.imK := (continuous_apply 3).comp hp
  have hs : Continuous (New.singleAdele v : New.LocField v → New.𝔸f F) :=
    New.continuous_singleAdele v
  refine continuous_iff_quat.mpr ⟨?_, hs.comp h1, hs.comp h2, hs.comp h3⟩
  change Continuous fun x : D.atFinPlace v ↦ 1 + New.singleAdele v (x.re - 1)
  fun_prop

lemma continuous_algEquiv_mat (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    Continuous φ_v ∧ Continuous φ_v.symm := by
  let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
  have hp : Continuous (QuaternionAlgebra.equivTuple (algebraMap F (New.LocField v) D.a) 0
      (algebraMap F (New.LocField v) D.b) : D.atFinPlace v → Fin 4 → New.LocField v) :=
    continuous_induced_dom
  have h0 : Continuous fun x : D.atFinPlace v ↦ x.re := (continuous_apply 0).comp hp
  have h1 : Continuous fun x : D.atFinPlace v ↦ x.imI := (continuous_apply 1).comp hp
  have h2 : Continuous fun x : D.atFinPlace v ↦ x.imJ := (continuous_apply 2).comp hp
  have h3 : Continuous fun x : D.atFinPlace v ↦ x.imK := (continuous_apply 3).comp hp
  let b : Fin 4 → D.atFinPlace v := ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  have hdecomp (x : D.atFinPlace v) :
      x = x.re • b 0 + x.imI • b 1 + x.imJ • b 2 + x.imK • b 3 := by
    ext <;> simp [b, Algebra.smul_def]
  constructor
  · refine continuous_matrix fun i j ↦ ?_
    have heq : (fun x : D.atFinPlace v ↦ φ_v x i j) = fun x ↦
        x.re * φ_v (b 0) i j + x.imI * φ_v (b 1) i j +
        x.imJ * φ_v (b 2) i j + x.imK * φ_v (b 3) i j := by
      ext1 x
      conv_lhs => rw [hdecomp x]
      simp [map_add, map_smul]
    rw [heq]; fun_prop
  · rw [continuous_induced_rng]
    refine continuous_pi fun k ↦ ?_
    have hm (M : Matrix (Fin 2) (Fin 2) (New.LocField v)) :
        M = ∑ i : Fin 2, ∑ j : Fin 2, M i j • Matrix.single i j (1 : New.LocField v) := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.sum_apply, Fin.sum_univ_two, Matrix.single_apply]
    have heq : ∀ M : Matrix (Fin 2) (Fin 2) (New.LocField v),
        QuaternionAlgebra.equivTuple _ _ _ (φ_v.symm M) k =
        ∑ i : Fin 2, ∑ j : Fin 2, M i j *
          QuaternionAlgebra.equivTuple _ _ _ (φ_v.symm (Matrix.single i j 1)) k := fun M ↦ by
      conv_lhs => rw [hm M]
      simp only [Fin.sum_univ_two, map_add, map_smul, QuaternionAlgebra.equivTuple_apply]
      fin_cases k <;> simp [smul_eq_mul]
    have heq' : (fun M : Matrix (Fin 2) (Fin 2) (New.LocField v) ↦
        QuaternionAlgebra.equivTuple _ _ _ (φ_v.symm M) k) =
        fun M ↦ ∑ i : Fin 2, ∑ j : Fin 2, M i j *
          QuaternionAlgebra.equivTuple _ _ _ (φ_v.symm (Matrix.single i j 1)) k := funext heq
    change Continuous (fun M ↦ QuaternionAlgebra.equivTuple _ _ _ (φ_v.symm M) k)
    rw [heq']; fun_prop

private lemma exists_bound_of_isCompact_locField (w : New.FinPlace F)
    {S : Set (New.LocField w)} (hS : IsCompact S) :
    ∃ N : ℕ, ∀ x ∈ S, Valued.v x ≤ WithZero.exp (N : ℤ) := by
  let U (N : ℕ) : Set (New.LocField w) :=
    {x | Valued.v x ≤ WithZero.exp (N : ℤ)}
  have hU_open (N : ℕ) : IsOpen (U N) := by
    have heq : U N = (fun x : New.LocField w ↦ (New.uniformizer w : New.LocField w) ^ N * x) ⁻¹'
        (New.LocInt w : Set (New.LocField w)) := by
      ext x
      simp only [U, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, New.mem_LocInt, map_mul,
        map_pow, New.v_uniformizer, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one]
      by_cases hx : x = 0
      · simp [hx]
      · have hlog := (WithZero.exp_log (Valued.v.ne_zero_iff.mpr hx)).symm
        rw [hlog, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, WithZero.exp_le_exp]
        omega
    rw [heq]
    exact (Valued.isOpen_integer _).preimage (continuous_const.mul continuous_id)
  have hcov : S ⊆ ⋃ N : ℕ, U N := fun x _ ↦ by
    by_cases hx : x = 0
    · exact Set.mem_iUnion.mpr ⟨0, by simp [U, hx]⟩
    · refine Set.mem_iUnion.mpr ⟨(WithZero.log (Valued.v x)).toNat, ?_⟩
      dsimp [U]
      rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr hx), WithZero.exp_le_exp]
      have hlog : (WithZero.log (Valued.v x) : ℤ) ≤ ↑(WithZero.log (Valued.v x)).toNat := by omega
      exact hlog
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U hU_open hcov
  refine ⟨t.sup id, fun x hx ↦ ?_⟩
  obtain ⟨N, hNt, hxN⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact hxN.trans (WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr (Finset.le_sup (f := id) hNt)))

/-- Every compact subgroup `H ≤ GL₂(F_w)` is conjugate into `GL₂(𝓞_w) = New.localIntGL (Fin 2) w`. -/
theorem exists_conj_localIntGL_of_isCompact (w : New.FinPlace F)
    (H : Subgroup (GL (Fin 2) (New.LocField w))) (hH : IsCompact (H : Set (GL (Fin 2) (New.LocField w)))) :
    ∃ g : GL (Fin 2) (New.LocField w), ∀ h ∈ H, g⁻¹ * h * g ∈ New.localIntGL (Fin 2) w := by
  classical
  have hbound_ij (i j : Fin 2) :
      ∃ N : ℕ, ∀ h ∈ H, Valued.v (h.1 i j) ≤ WithZero.exp (N : ℤ) := by
    have himg : IsCompact ((fun h : GL (Fin 2) (New.LocField w) ↦ h.1 i j) '' (H : Set _)) :=
      hH.image ((continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_val : Continuous (Units.val : GL (Fin 2) (New.LocField w) → _))))
    obtain ⟨N, hN⟩ := exists_bound_of_isCompact_locField w himg
    exact ⟨N, fun h hh ↦ hN _ ⟨h, hh, rfl⟩⟩
  choose Nij hNij using hbound_ij
  let N : ℕ := Finset.univ.sup fun p : Fin 2 × Fin 2 ↦ Nij p.1 p.2
  have hN (h : GL (Fin 2) (New.LocField w)) (hh : h ∈ H) (i j : Fin 2) :
      Valued.v (h.1 i j) ≤ WithZero.exp (N : ℤ) :=
    (hNij i j h hh).trans (WithZero.exp_le_exp.mpr
      (Int.ofNat_le.mpr (Finset.le_sup (f := fun p : Fin 2 × Fin 2 ↦ Nij p.1 p.2) (Finset.mem_univ (i, j)))))
  let gen : Set (Fin 2 → New.LocField w) :=
    {x | ∃ h ∈ H, ∃ i : Fin 2, x = fun r ↦ h.1 r i}
  let L : Submodule (New.LocInt w) (Fin 2 → New.LocField w) := Submodule.span (New.LocInt w) gen
  have hL_bd : ∀ x ∈ L, ∀ r : Fin 2, Valued.v (x r) ≤ WithZero.exp (N : ℤ) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨h, hh, i, rfl⟩ := hx
      exact fun r ↦ hN h hh r i
    | zero => intro r; simp
    | add x y _ _ hx hy =>
      intro r
      exact (Valuation.map_add_le_max' _ _ _).trans (max_le (hx r) (hy r))
    | smul c x _ hx =>
      intro r
      rw [Pi.smul_apply, Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left zero_le (New.mem_LocInt.mp c.property)).trans (hx r)
  have he_mem (i : Fin 2) : Pi.single i (1 : New.LocField w) ∈ L :=
    Submodule.subset_span ⟨1, H.one_mem, i, funext fun r ↦ by
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]⟩
  have hL_mulVec (h : GL (Fin 2) (New.LocField w)) (hh : h ∈ H) {x : Fin 2 → New.LocField w}
      (hx : x ∈ L) : h.1 *ᵥ x ∈ L := by
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨h₀, hh₀, i, rfl⟩ := hy
      refine Submodule.subset_span ⟨h * h₀, H.mul_mem hh hh₀, i, funext fun r ↦ ?_⟩
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact L.add_mem hx hy
    | smul c x _ hx =>
      have heq : h.1 *ᵥ (c • x) = c • (h.1 *ᵥ x) := by
        ext r; simp [Matrix.mulVec, dotProduct, Algebra.smul_def]; ring
      rw [heq]; exact L.smul_mem c hx
  let S₂ : Set ℤ := {k | ∃ x ∈ L, x 1 ≠ 0 ∧ Valued.v (x 1) = WithZero.exp k}
  have hS₂_ne : S₂.Nonempty := ⟨0, Pi.single 1 1, he_mem 1, by simp, by simp⟩
  have hS₂_bdd : BddAbove S₂ := ⟨N, fun k ⟨x, hxL, hx1, hk⟩ ↦ by
    have := hL_bd x hxL 1
    rwa [hk, WithZero.exp_le_exp] at this⟩
  obtain ⟨k₂, hk₂_mem, hk₂_max⟩ := Int.exists_greatest_of_bdd hS₂_bdd hS₂_ne
  obtain ⟨v₂, hv₂_mem, hv₂_ne, hv₂_val⟩ := hk₂_mem
  have hv₂_max (x : Fin 2 → New.LocField w) (hx : x ∈ L) : Valued.v (x 1) ≤ Valued.v (v₂ 1) := by
    by_cases hx1 : x 1 = 0
    · simp [hx1]
    · rw [hv₂_val, ← WithZero.exp_log (Valued.v.ne_zero_iff.mpr hx1), WithZero.exp_le_exp]
      exact hk₂_max _ ⟨x, hx, hx1, (WithZero.exp_log (Valued.v.ne_zero_iff.mpr hx1)).symm⟩
  let S₁ : Set ℤ := {k | ∃ x ∈ L, x 1 = 0 ∧ x 0 ≠ 0 ∧ Valued.v (x 0) = WithZero.exp k}
  have hS₁_ne : S₁.Nonempty := ⟨0, Pi.single 0 1, he_mem 0, by simp, by simp, by simp⟩
  have hS₁_bdd : BddAbove S₁ := ⟨N, fun k ⟨x, hxL, _, hx0, hk⟩ ↦ by
    have := hL_bd x hxL 0
    rwa [hk, WithZero.exp_le_exp] at this⟩
  obtain ⟨k₁, hk₁_mem, hk₁_max⟩ := Int.exists_greatest_of_bdd hS₁_bdd hS₁_ne
  obtain ⟨v₁, hv₁_mem, hv₁_zero, hv₁_ne, hv₁_val⟩ := hk₁_mem
  have hv₁_max (x : Fin 2 → New.LocField w) (hx : x ∈ L) (hx1 : x 1 = 0) :
      Valued.v (x 0) ≤ Valued.v (v₁ 0) := by
    by_cases hx0 : x 0 = 0
    · simp [hx0]
    · rw [hv₁_val, ← WithZero.exp_log (Valued.v.ne_zero_iff.mpr hx0), WithZero.exp_le_exp]
      exact hk₁_max _ ⟨x, hx, hx1, hx0, (WithZero.exp_log (Valued.v.ne_zero_iff.mpr hx0)).symm⟩
  have hL_basis (x : Fin 2 → New.LocField w) (hx : x ∈ L) :
      ∃ c₁ c₂ : New.LocInt w, x = c₁ • v₁ + c₂ • v₂ := by
    let c₂F := x 1 / v₂ 1
    have hc₂ : Valued.v c₂F ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ (hv₂_max x hx) zero_le
    let c₂ : New.LocInt w := ⟨c₂F, New.mem_LocInt.mpr hc₂⟩
    let y := x - c₂ • v₂
    have hyL : y ∈ L := L.sub_mem hx (L.smul_mem c₂ hv₂_mem)
    have hy1 : y 1 = 0 := by
      simp [y, c₂, c₂F, Algebra.smul_def, div_mul_cancel₀ _ hv₂_ne]
    let c₁F := y 0 / v₁ 0
    have hc₁ : Valued.v c₁F ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ (hv₁_max y hyL hy1) zero_le
    let c₁ : New.LocInt w := ⟨c₁F, New.mem_LocInt.mpr hc₁⟩
    refine ⟨c₁, c₂, funext fun r ↦ ?_⟩
    fin_cases r
    · simp [c₁, c₁F, y, Algebra.smul_def, div_mul_cancel₀ _ hv₁_ne]
    · simp [Algebra.smul_def, hv₁_zero, c₂, c₂F, div_mul_cancel₀ _ hv₂_ne]
  let gMat : Matrix (Fin 2) (Fin 2) (New.LocField w) := !![v₁ 0, v₂ 0; v₁ 1, v₂ 1]
  have hgDet : gMat.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [gMat, hv₁_zero, hv₁_ne, hv₂_ne]
  let g : GL (Fin 2) (New.LocField w) := Matrix.GeneralLinearGroup.mk'' gMat (isUnit_iff_ne_zero.mpr hgDet)
  have hg_col (j : Fin 2) : (fun r ↦ g.1 r j) = if j = 0 then v₁ else v₂ := by
    ext r; fin_cases j <;> fin_cases r <;> rfl
  refine ⟨g, fun h hh ↦ ?_⟩
  have hcol_int (k : GL (Fin 2) (New.LocField w)) (hk : k ∈ H) (i j : Fin 2) :
      (g⁻¹ * k * g).1 i j ∈ New.LocInt w := by
    let x := k.1 *ᵥ (if j = 0 then v₁ else v₂)
    have hxL : x ∈ L := hL_mulVec k hk (by split_ifs <;> assumption)
    obtain ⟨c₁, c₂, hxc⟩ := hL_basis x hxL
    let cVec : Fin 2 → New.LocField w := ![(c₁ : New.LocField w), (c₂ : New.LocField w)]
    have hgx : g.1 *ᵥ cVec = x := by
      rw [hxc]; ext r; fin_cases r <;>
        · simp [g, gMat, Matrix.mulVec, dotProduct, cVec, Algebra.smul_def]; ring
    have hmulVec : (g⁻¹ * k * g).1 *ᵥ Pi.single j 1 = cVec := by
      have hge : g.1 *ᵥ Pi.single j 1 = if j = 0 then v₁ else v₂ := by
        rw [Matrix.mulVec_single_one]
        exact hg_col j
      rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hge]
      change g.inv *ᵥ x = cVec
      rw [← hgx, Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec]
    have hcoord := congrFun hmulVec i
    rw [Matrix.mulVec_single_one] at hcoord
    change (g⁻¹ * k * g).1 i j = cVec i at hcoord
    rw [hcoord]
    fin_cases i
    · exact c₁.property
    · exact c₂.property
  exact New.mem_intGL.mpr ⟨fun i j ↦ hcol_int h hh i j, fun i j ↦ by
    change ((g⁻¹ * h * g)⁻¹).1 i j ∈ New.LocInt w
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
    exact hcol_int h⁻¹ (H.inv_mem hh) i j⟩

end Lib.HilbertGalois.SJL
