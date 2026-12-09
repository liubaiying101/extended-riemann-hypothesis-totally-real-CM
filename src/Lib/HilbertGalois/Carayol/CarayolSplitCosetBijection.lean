module

public import Lib.HilbertGalois.Carayol.CarayolSplitCosetAux
public import Lib.HilbertGalois.Carayol.ExistsCarayolHeckeRelation
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower

/-!
# Local `GL₂(F_v)` Coset Bijection for Opposite Split Places (`w₂ = star w₁`)

Proves `carayolSplit_transpose_doubleCoset_bijection`: letting `A_L L = (basicCosetRep L)ᵀ` and
`S_M M = (det (A_L M))⁻¹ • (A_L M)`, there exists a bijection
`σ : CarayolDim1Subspace v × CarayolDim1Subspace v ≃ CarayolDim1Subspace v × CarayolDim1Subspace v`
such that `(S_M (σ p).2 * A_L (σ p).1)⁻¹ * (A_L p.1 * S_M p.2) ∈ New.localIntGL (Fin 2) v`
for all `p`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Submodule WithZero
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

section SplitCosetBijection

variable {F : Type} [Field F] [NumberField F]

/-- Pure `GL₂(LocField v)` coset bijection between `{A_L L * S_M M}` and `{S_M M' * A_L L'}`
modulo `New.localIntGL (Fin 2) v` on the right. -/
theorem carayolSplit_transpose_doubleCoset_bijection {v : New.FinPlace F}
    [Fintype (CarayolDim1Subspace v)] :
    let A_L : CarayolDim1Subspace v → GL (Fin 2) (New.LocField v) :=
      fun L ↦ New.transposeGL (New.basicCosetRep L.1)
    let S_M : CarayolDim1Subspace v → GL (Fin 2) (New.LocField v) :=
      fun M ↦ carayolScaleDetInv (A_L M)
    ∃ σ : CarayolDim1Subspace v × CarayolDim1Subspace v ≃
        CarayolDim1Subspace v × CarayolDim1Subspace v,
      ∀ p : CarayolDim1Subspace v × CarayolDim1Subspace v,
        (S_M (σ p).2 * A_L (σ p).1)⁻¹ * (A_L p.1 * S_M p.2) ∈ New.localIntGL (Fin 2) v := by
  classical
  let Dim1 := CarayolDim1Subspace v; let K_M := New.localIntGL (Fin 2) v
  let R_L : Dim1 → GL (Fin 2) (New.LocField v) := fun L ↦ New.basicCosetRep L.1
  let A_L : Dim1 → GL (Fin 2) (New.LocField v) := fun L ↦ New.transposeGL (R_L L)
  let S_M : Dim1 → GL (Fin 2) (New.LocField v) := fun M ↦ carayolScaleDetInv (A_L M)
  have hR_mem (L : Dim1) : R_L L ∈ New.basicDoubleCoset (Fin 2) v 1 :=
    Eq.mp (congrArg (fun j ↦ New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) v j) L.2) (New.basicCosetRep_mem_basicDoubleCoset L.1)
  have hA_mem (L : Dim1) : A_L L ∈ New.basicDoubleCoset (Fin 2) v 1 := New.transposeGL_mem_basicDoubleCoset.mpr (hR_mem L)
  have hS_inv_mem (M : Dim1) : (S_M M)⁻¹ ∈ New.basicDoubleCoset (Fin 2) v 1 := carayolScaleDetInv_inv_mem_basicDoubleCoset (hA_mem M)
  have hA_left (g : GL (Fin 2) (New.LocField v)) (hg : g ∈ New.basicDoubleCoset (Fin 2) v 1) : ∃! L : Dim1, (A_L L)⁻¹ * g ∈ K_M := by
    have ht_inv (X Y : GL (Fin 2) (New.LocField v)) :
        New.transposeGL (X⁻¹ * Y) = New.transposeGL Y * (New.transposeGL X)⁻¹ := Units.ext <| by simp [New.transposeGL, Matrix.transpose_mul]
    have ht_mem (Z : GL (Fin 2) (New.LocField v)) : New.transposeGL Z ∈ K_M ↔ Z ∈ K_M := by
      simp only [K_M, New.localIntGL, New.mem_intGL, New.val_transposeGL, Matrix.transpose_apply,
        show (New.transposeGL Z)⁻¹ = New.transposeGL Z⁻¹ from Units.ext rfl]; exact and_congr forall_comm forall_comm
    have hiff (L : Dim1) : (A_L L)⁻¹ * g ∈ K_M ↔ New.residueKer (New.transposeGL g).val = L.1 := by
      rw [← ht_mem ((A_L L)⁻¹ * g), ht_inv, show New.transposeGL (A_L L) = R_L L from Units.ext (Matrix.transpose_transpose _),
        New.mul_inv_mem_localIntGL_iff (New.transposeGL_mem_basicDoubleCoset.mpr hg) (hR_mem L), New.residueKer_basicCosetRep]
    let L₀ : Dim1 := ⟨New.residueKer (New.transposeGL g).val, New.finrank_residueKer (New.transposeGL_mem_basicDoubleCoset.mpr hg)⟩
    exact ⟨L₀, (hiff L₀).mpr rfl, fun L hL ↦ Subtype.ext ((hiff L).mp hL).symm⟩
  have hA_inj : ∀ L₁ L₂, (A_L L₁)⁻¹ * A_L L₂ ∈ K_M → L₁ = L₂ := fun L₁ L₂ h ↦
    (hA_left (A_L L₂) (hA_mem L₂)).unique h (by rw [inv_mul_cancel]; exact K_M.one_mem)
  have hS_bij : Function.Bijective (fun M : Dim1 ↦ (⟨New.residueKer (S_M M)⁻¹.val, New.finrank_residueKer (hS_inv_mem M)⟩ : Dim1)) := by
    refine Finite.injective_iff_bijective.mp fun M₁ M₂ h ↦ ?_
    have hk := (New.mul_inv_mem_localIntGL_iff (hS_inv_mem M₁) (hS_inv_mem M₂)).mpr (congrArg Subtype.val h)
    rw [inv_inv, carayolScaleDetInv_inv_mul_mem_iff (hA_mem M₁) (hA_mem M₂)] at hk; exact hA_inj M₁ M₂ hk
  have hS_surj : ∀ U : Dim1, ∃ M : Dim1, New.residueKer (S_M M)⁻¹.val = U.1 := fun U ↦ let ⟨M, hM⟩ := hS_bij.2 U; ⟨M, congrArg Subtype.val hM⟩
  have hbad₁ : ∀ L : Dim1, ∃! M : Dim1, A_L L * S_M M ∈ K_M := fun L ↦ by
    let U_L : Dim1 := ⟨New.residueKer (A_L L).val, New.finrank_residueKer (hA_mem L)⟩
    have hiff (M : Dim1) : A_L L * S_M M ∈ K_M ↔ New.residueKer (S_M M)⁻¹.val = U_L.1 := by
      rw [← K_M.inv_mem_iff, _root_.mul_inv_rev, ← New.mul_inv_mem_localIntGL_iff (hS_inv_mem M) (hA_mem L)]
    obtain ⟨M, hM⟩ := hS_bij.2 U_L
    exact ⟨M, (hiff M).mpr (congrArg Subtype.val hM), fun M' hM' ↦ hS_bij.1 (Subtype.ext (((hiff M').mp hM').trans (congrArg Subtype.val hM).symm))⟩
  have hbad₂ : ∀ M : Dim1, ∃! L : Dim1, S_M M * A_L L ∈ K_M := fun M ↦ by
    have hiff (L : Dim1) : S_M M * A_L L ∈ K_M ↔ (A_L L)⁻¹ * (S_M M)⁻¹ ∈ K_M := by rw [← K_M.inv_mem_iff, _root_.mul_inv_rev]
    obtain ⟨L, hL, hLu⟩ := hA_left (S_M M)⁻¹ (hS_inv_mem M)
    exact ⟨L, (hiff L).mpr hL, fun L' hL' ↦ hLu L' ((hiff L').mp hL')⟩
  let Bad₁ := {p : Dim1 × Dim1 // A_L p.1 * S_M p.2 ∈ K_M}; let Bad₂ := {p : Dim1 × Dim1 // S_M p.2 * A_L p.1 ∈ K_M}
  let Good₁ := {p : Dim1 × Dim1 // A_L p.1 * S_M p.2 ∉ K_M}; let Good₂ := {p : Dim1 × Dim1 // S_M p.2 * A_L p.1 ∉ K_M}
  let eB₁ : Bad₁ ≃ Dim1 :=
    ⟨fun p ↦ p.1.1, fun L ↦ ⟨(L, (hbad₁ L).choose), (hbad₁ L).choose_spec.1⟩,
      fun ⟨⟨L, _⟩, h⟩ ↦ Subtype.ext <| Prod.ext rfl ((hbad₁ L).unique h (hbad₁ L).choose_spec.1).symm, fun _ ↦ rfl⟩
  let eB₂ : Bad₂ ≃ Dim1 :=
    ⟨fun p ↦ p.1.2, fun M ↦ ⟨((hbad₂ M).choose, M), (hbad₂ M).choose_spec.1⟩,
      fun ⟨⟨_, M⟩, h⟩ ↦ Subtype.ext <| Prod.ext ((hbad₂ M).unique h (hbad₂ M).choose_spec.1).symm rfl, fun _ ↦ rfl⟩
  have hinj_G₁ : Function.Injective (fun p : Good₁ ↦ ((A_L p.1.1 * S_M p.1.2 : GL (Fin 2) (New.LocField v)) :
      GL (Fin 2) (New.LocField v) ⧸ K_M)) := by
    intro ⟨⟨L₁, M₁⟩, h₁⟩ ⟨⟨L₂, M₂⟩, h₂⟩ hq
    have hcos : (A_L L₁ * S_M M₁)⁻¹ * (A_L L₂ * S_M M₂) ∈ K_M := QuotientGroup.eq.mp hq
    let lat (X : GL (Fin 2) (New.LocField v)) : Set (Fin 2 → New.LocField v) :=
      {x | (∀ i, Valued.v (x i) ≤ 1) ∧ ∀ i, Valued.v ((X⁻¹.val *ᵥ x) i) ≤ 1}
    have hlat_cos : lat (A_L L₁ * S_M M₁) = lat (A_L L₂ * S_M M₂) := by
      have hk_vec {k : GL (Fin 2) (New.LocField v)} (hk : k ∈ K_M) {u : Fin 2 → New.LocField v}
          (hu : ∀ i, Valued.v (u i) ≤ 1) : ∀ i, Valued.v ((k.val *ᵥ u) i) ≤ 1 :=
        carayolMulVec_localInt (fun i j ↦ New.mem_LocInt.mp (hk.isIntMatrix i j)) hu
      ext x; refine and_congr Iff.rfl ⟨fun hx i ↦ ?_, fun hx i ↦ ?_⟩
      · have hg : (A_L L₂ * S_M M₂)⁻¹ = ((A_L L₁ * S_M M₁)⁻¹ * (A_L L₂ * S_M M₂))⁻¹ * (A_L L₁ * S_M M₁)⁻¹ := by
          have hs : (A_L L₁ * S_M M₁) * ((A_L L₁ * S_M M₁)⁻¹ * (A_L L₂ * S_M M₂)) = A_L L₂ * S_M M₂ :=
            mul_inv_cancel_left _ _
          exact congrArg Inv.inv hs.symm |>.trans (_root_.mul_inv_rev _ _)
        rw [hg, Units.val_mul, ← Matrix.mulVec_mulVec]; exact hk_vec (K_M.inv_mem hcos) hx i
      · have hg : (A_L L₁ * S_M M₁)⁻¹ = ((A_L L₁ * S_M M₁)⁻¹ * (A_L L₂ * S_M M₂)) * (A_L L₂ * S_M M₂)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel, mul_one]
        rw [hg, Units.val_mul, ← Matrix.mulVec_mulVec]; exact hk_vec hcos hx i
    have hlat_eq (L M : Dim1) (hLM : A_L L * S_M M ∉ K_M) :
        lat (A_L L * S_M M) = {x | ∃ w : Fin 2 → New.LocField v, (∀ i, Valued.v (w i) ≤ 1) ∧ (A_L L).val *ᵥ w = x} := by
      ext x; constructor
      · rintro ⟨hx, hXx⟩; let u : Fin 2 → New.LocField v := (A_L L)⁻¹.val *ᵥ x
        refine ⟨u, fun i₀ ↦ ?_, by rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]⟩
        by_contra hu_gt; let w : Fin 2 → New.LocField v := (New.uniformizer v).val • u
        have hw_int (i : Fin 2) : Valued.v (w i) ≤ 1 := by
          have h1 : w = ((New.uniformizer v).val • (A_L L)⁻¹.val) *ᵥ x := (Matrix.smul_mulVec _ _ _).symm
          rw [h1]; refine carayolMulVec_localInt (fun a b ↦ ?_) hx i
          rw [Matrix.smul_apply, smul_eq_mul, map_mul, New.v_uniformizer,
            show (1 : ℤᵐ⁰) = exp (-1 : ℤ) * exp (1 : ℤ) from (by rw [← exp_add, neg_add_cancel]; rfl)]
          exact mul_le_mul_right ((hA_mem L).2.1 a b) _
        have hw_ne0 : New.residueOrZero ∘ w ≠ 0 := fun h0 ↦ by
          have hi₀ : Valued.v (w i₀) < 1 := (New.residueOrZero_eq_zero_iff_lt (hw_int i₀)).mp (congrFun h0 i₀)
          have hle := New.v_uniformizer_inv_mul_le_one_iff.mpr hi₀
          have hu_eq : (New.uniformizer v).val⁻¹ * w i₀ = u i₀ := by
            change (New.uniformizer v).val⁻¹ * ((New.uniformizer v).val * u i₀) = u i₀
            rw [← mul_assoc, inv_mul_cancel₀ (New.uniformizer v).ne_zero, one_mul]
          exact hu_gt (hu_eq ▸ hle)
        have hAw : (A_L L).val *ᵥ w = (New.uniformizer v).val • x := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
        have hSw : (S_M M)⁻¹.val *ᵥ w = (New.uniformizer v).val • ((A_L L * S_M M)⁻¹.val *ᵥ x) := by
          rw [Matrix.mulVec_smul]; congr 1
          change (S_M M)⁻¹.val *ᵥ ((A_L L)⁻¹.val *ᵥ x) = _
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← _root_.mul_inv_rev]
        have hker_A : New.residueOrZero ∘ w ∈ New.residueKer (A_L L).val := by
          change ((A_L L).val.map New.residueOrZero) *ᵥ (New.residueOrZero ∘ w) = 0
          rw [← carayolMap_residueOrZero_mulVec (hA_mem L).1 hw_int, hAw]; ext i
          rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul, New.residueOrZero_eq_zero.mpr (by
            rw [map_mul, New.v_uniformizer]; exact (mul_lt_one_of_lt_of_le (by simp) (hx i)).ne)]; rfl
        have hker_S : New.residueOrZero ∘ w ∈ New.residueKer (S_M M)⁻¹.val := by
          change ((S_M M)⁻¹.val.map New.residueOrZero) *ᵥ (New.residueOrZero ∘ w) = 0
          rw [← carayolMap_residueOrZero_mulVec (hS_inv_mem M).1 hw_int, hSw]; ext i
          rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul, New.residueOrZero_eq_zero.mpr (by
            rw [map_mul, New.v_uniformizer]; exact (mul_lt_one_of_lt_of_le (by simp) (hXx i)).ne)]; rfl
        let W_span := Submodule.span (New.ResField v) {New.residueOrZero ∘ w}
        have hW_ne : W_span ≠ ⊥ := fun hb ↦ hw_ne0 (Submodule.span_singleton_eq_bot.mp hb)
        have hfinW : Module.finrank (New.ResField v) W_span = 1 :=
          le_antisymm (finrank_span_singleton hw_ne0).le (Nat.pos_of_ne_zero fun h0 ↦ hW_ne (Submodule.finrank_eq_zero.mp h0))
        have heq_ker : New.residueKer (S_M M)⁻¹.val = New.residueKer (A_L L).val :=
          (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hker_S))
            (hfinW.trans (New.finrank_residueKer (hS_inv_mem M)).symm)).symm.trans
            (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hker_A))
              (hfinW.trans (New.finrank_residueKer (hA_mem L)).symm))
        rw [eq_comm, ← New.mul_inv_mem_localIntGL_iff (hA_mem L) (hS_inv_mem M), inv_inv] at heq_ker
        exact hLM heq_ker
      · rintro ⟨w, hw, rfl⟩; refine ⟨carayolMulVec_localInt (hA_mem L).1 hw, fun i ↦ ?_⟩
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact carayolMulVec_localInt (hS_inv_mem M).1 hw i
    rw [hlat_eq L₁ M₁ h₁, hlat_eq L₂ M₂ h₂] at hlat_cos
    have hA_int (i j : Fin 2) : Valued.v (((A_L L₂)⁻¹ * A_L L₁).val i j) ≤ 1 := by
      have hcol : (A_L L₁).val *ᵥ Pi.single j (1 : New.LocField v) ∈
          {x | ∃ w, (∀ a, Valued.v (w a) ≤ 1) ∧ (A_L L₂).val *ᵥ w = x} := by
        rw [← hlat_cos]; exact ⟨Pi.single j 1, fun a ↦ by by_cases ha : a = j <;> simp [ha], rfl⟩
      obtain ⟨w, hw, hweq⟩ := hcol
      have hw_eq : ((A_L L₂)⁻¹ * A_L L₁).val *ᵥ Pi.single j (1 : New.LocField v) = w := by
        rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← hweq, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      have hi := congrFun hw_eq i
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at hi; rw [hi]; exact hw i
    have hinv_det (g : GL (Fin 2) (New.LocField v)) : g⁻¹.val.det = g.val.det⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one])
    have hA_det1 : Valued.v (((A_L L₂)⁻¹ * A_L L₁).val.det) = 1 := by
      rw [Units.val_mul, Matrix.det_mul, hinv_det, map_mul, map_inv₀, (hA_mem L₂).2.2, (hA_mem L₁).2.2,
        inv_mul_cancel₀ exp_ne_zero]
    have hL_eq : L₂ = L₁ := hA_inj L₂ L₁ ((carayolLocalIntGL_iff_det _).mpr ⟨hA_int, hA_det1⟩)
    rw [← hL_eq] at hcos
    have hS_eq : (S_M M₁)⁻¹ * S_M M₂ ∈ K_M := by
      have heq : (A_L L₂ * S_M M₁)⁻¹ * (A_L L₂ * S_M M₂) = (S_M M₁)⁻¹ * S_M M₂ := by
        rw [_root_.mul_inv_rev, mul_assoc, ← mul_assoc (A_L L₂)⁻¹ (A_L L₂), inv_mul_cancel, one_mul]
      exact heq ▸ hcos
    rw [carayolScaleDetInv_inv_mul_mem_iff (hA_mem M₁) (hA_mem M₂)] at hS_eq
    exact Subtype.ext (Prod.ext hL_eq.symm (hA_inj M₁ M₂ hS_eq))
  have hcov : ∀ p : Good₁, ∃ q : Good₂,
      ((S_M q.1.2 * A_L q.1.1 : GL (Fin 2) (New.LocField v)) : GL (Fin 2) (New.LocField v) ⧸ K_M) =
        (A_L p.1.1 * S_M p.1.2 : GL (Fin 2) (New.LocField v)) := by
    rintro ⟨⟨L, M⟩, hLM⟩; let X := A_L L * S_M M
    let W₀ : Matrix (Fin 2) (Fin 2) (New.LocField v) := (New.uniformizer v).val • X.val
    have hW₀_int (i j : Fin 2) : Valued.v (W₀ i j) ≤ 1 := by
      have hc : Valued.v ((New.uniformizer v).val * (A_L M).val.det⁻¹) = 1 := by
        rw [map_mul, New.v_uniformizer, map_inv₀, (hA_mem M).2.2]; exact mul_inv_cancel₀ exp_ne_zero
      have heq : W₀ = (A_L L).val * (((New.uniformizer v).val * (A_L M).val.det⁻¹) • (A_L M).val) := by
        dsimp only [W₀, X, S_M, carayolScaleDetInv]
        rw [Units.val_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul]
      rw [heq]; refine carayolMat_mul_localInt (hA_mem L).1 (fun a b ↦ ?_) i j
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, hc, one_mul]; exact (hA_mem M).1 a b
    have hX_det1 : Valued.v X.val.det = 1 := by
      dsimp only [X, S_M]; rw [Units.val_mul, Matrix.det_mul, carayolScaleDetInv_det, map_mul, map_inv₀,
        (hA_mem L).2.2, (hA_mem M).2.2, mul_inv_cancel₀ exp_ne_zero]
    have hW₀_ne0 : W₀.map New.residueOrZero ≠ 0 := fun h0 ↦ hLM <| (carayolLocalIntGL_iff_det _).mpr ⟨fun i j ↦ by
      have h1 := New.v_uniformizer_inv_mul_le_one_iff.mpr
        ((New.residueOrZero_eq_zero_iff_lt (hW₀_int i j)).mp (congrFun (congrFun h0 i) j))
      rwa [show W₀ i j = (New.uniformizer v).val * X.val i j from rfl, ← mul_assoc,
        inv_mul_cancel₀ (New.uniformizer v).ne_zero, one_mul] at h1, hX_det1⟩
    have hW₀_det0 : (W₀.map New.residueOrZero).det = 0 := by
      have hd : Valued.v W₀.det < 1 := by
        change Valued.v (((New.uniformizer v).val • X.val).det) < 1
        rw [Matrix.det_smul, Fintype.card_fin, sq, map_mul, map_mul, New.v_uniformizer, hX_det1, mul_one]
        exact mul_lt_one_of_lt_of_le (by simp) (by simp)
      let w : Fin 2 → Fin 2 → New.LocInt v := fun i j ↦ ⟨W₀ i j, hW₀_int i j⟩
      have hdet_v : W₀.det = (w 0 0 * w 1 1 - w 0 1 * w 1 0).val := (Matrix.det_fin_two W₀).symm ▸ rfl
      have hc (i j : Fin 2) : New.residueOrZero (W₀ i j) = IsLocalRing.residue _ (w i j) :=
        New.residueOrZero_coe (w i j)
      rw [Matrix.det_fin_two]; simp only [Matrix.map_apply]
      rw [hc, hc, hc, hc, ← map_mul, ← map_mul, ← map_sub, ← New.residueOrZero_coe, ← hdet_v]
      exact New.residueOrZero_eq_zero.mpr hd.ne
    let R_sub : Submodule (New.ResField v) (Fin 2 → New.ResField v) := LinearMap.range (W₀.map New.residueOrZero).mulVecLin
    have hR_pos : 0 < Module.finrank (New.ResField v) R_sub := Nat.pos_of_ne_zero fun h0 ↦ by
      obtain ⟨i₀, j₀, hij⟩ : ∃ i j, (W₀.map New.residueOrZero) i j ≠ 0 := by by_contra h; push Not at h; exact hW₀_ne0 (Matrix.ext h)
      have hmem : (W₀.map New.residueOrZero).mulVecLin (Pi.single j₀ 1) ∈ R_sub := LinearMap.mem_range_self _ _
      rw [Submodule.finrank_eq_zero.mp h0] at hmem
      have h0' := congrFun ((Submodule.mem_bot _).mp hmem) i₀
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
        Matrix.col_apply] at h0'
      exact hij h0'
    have hR_lt2 : Module.finrank (New.ResField v) R_sub < 2 :=
      lt_of_le_of_ne (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le R_sub) fun h2 ↦ by
        have hsurj : Function.Surjective (W₀.map New.residueOrZero).mulVecLin :=
          LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using h2))
        have hinj := (LinearMap.injective_iff_surjective (f := (W₀.map New.residueOrZero).mulVecLin)).mpr hsurj
        obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hW₀_det0
        exact hy0 (hinj (by change _ = (W₀.map New.residueOrZero).mulVecLin 0; rw [map_zero]; exact hy))
    obtain ⟨M', hM'⟩ := hS_surj ⟨R_sub, by omega⟩
    let N := (S_M M')⁻¹ * X
    have hNW_zero : ((S_M M')⁻¹.val * W₀).map New.residueOrZero = 0 := by
      rw [New.map_residueOrZero_mul (hS_inv_mem M').1 hW₀_int]
      refine Matrix.ext fun i j ↦ ?_
      have hv : ((S_M M')⁻¹.val.map New.residueOrZero * W₀.map New.residueOrZero) *ᵥ Pi.single j 1 = 0 := by
        rw [← Matrix.mulVec_mulVec]
        have hmem : (W₀.map New.residueOrZero).mulVecLin (Pi.single j 1) ∈ R_sub := LinearMap.mem_range_self _ _
        dsimp only at hM'; rw [← hM'] at hmem; exact hmem
      have h0 := congrFun hv i; simpa [Matrix.mulVec_single] using h0
    have hN_int (i j : Fin 2) : Valued.v (N.val i j) ≤ 1 := by
      have h1 := New.v_uniformizer_inv_mul_le_one_iff.mpr
        ((New.residueOrZero_eq_zero_iff_lt (carayolMat_mul_localInt (hS_inv_mem M').1 hW₀_int i j)).mp
          (congrFun (congrFun hNW_zero i) j))
      have heq : (New.uniformizer v).val * N.val i j = ((S_M M')⁻¹.val * W₀) i j := by
        dsimp only [N, W₀]; rw [Units.val_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      rwa [← heq, ← mul_assoc, inv_mul_cancel₀ (New.uniformizer v).ne_zero, one_mul] at h1
    have hN_mem : N ∈ New.basicDoubleCoset (Fin 2) v 1 := carayolBasicDoubleCoset_of_det_val N hN_int <| by
      dsimp only [N]; rw [Units.val_mul, Matrix.det_mul, map_mul, hX_det1, mul_one]; exact (hS_inv_mem M').2.2
    obtain ⟨L', hL', -⟩ := hA_left N hN_mem
    have h_cos : (S_M M' * A_L L')⁻¹ * X ∈ K_M := by
      rw [_root_.mul_inv_rev, mul_assoc]; exact hL'
    refine ⟨⟨(L', M'), fun hmem ↦ hLM ?_⟩, QuotientGroup.eq.mpr h_cos⟩
    change X ∈ K_M
    rw [show X = (S_M M' * A_L L') * ((S_M M' * A_L L')⁻¹ * X) from by rw [← mul_assoc, mul_inv_cancel, one_mul]]
    exact K_M.mul_mem hmem h_cos
  let f₁ : Good₁ → GL (Fin 2) (New.LocField v) ⧸ K_M := fun p ↦ (A_L p.1.1 * S_M p.1.2 : _)
  let f₂ : Good₂ → GL (Fin 2) (New.LocField v) ⧸ K_M := fun q ↦ (S_M q.1.2 * A_L q.1.1 : _)
  let s₁ := Finset.univ.image f₁; let s₂ := Finset.univ.image f₂
  have hs₁_sub : s₁ ⊆ s₂ := fun x hx ↦ by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨q, hq⟩ := hcov p
    exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq⟩
  have hcard_G : Fintype.card Good₂ = Fintype.card Good₁ := by
    let a := Fintype.card Good₁; let b := Fintype.card Bad₁
    let c := Fintype.card Good₂; let d := Fintype.card Bad₂
    have h1 := Fintype.card_subtype_compl (fun p : Dim1 × Dim1 ↦ A_L p.1 * S_M p.2 ∈ K_M)
    have h2 := Fintype.card_subtype_compl (fun p : Dim1 × Dim1 ↦ S_M p.2 * A_L p.1 ∈ K_M)
    have h1le : b ≤ Fintype.card (Dim1 × Dim1) := Fintype.card_subtype_le _
    have h2le : d ≤ Fintype.card (Dim1 × Dim1) := Fintype.card_subtype_le _
    have hbd : b = d := (Fintype.card_congr eB₁).trans (Fintype.card_congr eB₂).symm
    change c = a; change a = Fintype.card (Dim1 × Dim1) - b at h1; change c = Fintype.card (Dim1 × Dim1) - d at h2; omega
  have hs₁_card : s₁.card = Fintype.card Good₁ := Finset.card_image_of_injective _ hinj_G₁
  have hs_eq : s₁ = s₂ := Finset.eq_of_subset_of_card_le hs₁_sub
    (Finset.card_image_le.trans_eq (by rw [Finset.card_univ, hcard_G, hs₁_card]))
  have hinj_G₂ : Function.Injective f₂ := fun a b h ↦
    Finset.card_image_iff.mp (by change s₂.card = Fintype.card Good₂; rw [← hs_eq, hs₁_card, ← hcard_G])
      (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b)) h
  let g : Good₁ → Good₂ := fun p ↦ (hcov p).choose
  have hg_inj : Function.Injective g := fun p₁ p₂ h ↦
    hinj_G₁ (((hcov p₁).choose_spec).symm.trans ((congrArg f₂ h).trans (hcov p₂).choose_spec))
  let eG : Good₁ ≃ Good₂ := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_G.symm⟩)
  let σ : Dim1 × Dim1 ≃ Dim1 × Dim1 :=
    (Equiv.sumCompl (fun p : Dim1 × Dim1 ↦ A_L p.1 * S_M p.2 ∈ K_M)).symm.trans
      ((Equiv.sumCongr (eB₁.trans eB₂.symm) eG).trans (Equiv.sumCompl (fun p : Dim1 × Dim1 ↦ S_M p.2 * A_L p.1 ∈ K_M)))
  refine ⟨σ, fun p ↦ ?_⟩
  by_cases hp : A_L p.1 * S_M p.2 ∈ K_M
  · have hσ : σ p = ((eB₁.trans eB₂.symm) ⟨p, hp⟩).1 := by
      change (Equiv.sumCompl _ (Equiv.sumCongr _ _ (if h : _ then _ else _))) = _
      simp [hp]
    exact K_M.mul_mem (K_M.inv_mem (hσ ▸ ((eB₁.trans eB₂.symm) ⟨p, hp⟩).2)) hp
  · have hσ : σ p = (eG ⟨p, hp⟩).1 := by
      change (Equiv.sumCompl _ (Equiv.sumCongr _ _ (if h : _ then _ else _))) = _
      simp [hp]
    exact hσ ▸ QuotientGroup.eq.mp (hcov ⟨p, hp⟩).choose_spec

end SplitCosetBijection

end Lib.HilbertGalois.Carayol
