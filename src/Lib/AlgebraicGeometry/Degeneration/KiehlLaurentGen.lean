module

public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.LaurentCover.Basic
import Lib.AlgebraicGeometry.Degeneration.CartanLaurentGlue
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Group.Quotient

/-!
# Glued Module Definition and Generating Glued Sections on a Two-Piece Laurent Cover

Defines `LaurentGluedModule f M₁ M₂ φ` for finite modules `M₁` over `L(f) = A⟨f⟩` and `M₂` over
`G(f) = A⟨f⁻¹⟩` glued by `φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂)` over
`O(f) = A⟨f, f⁻¹⟩`, together with the canonical base-change homomorphisms
`laurentGluedModuleBaseChangeLeHom`, `laurentGluedModuleBaseChangeGeHom`, and Bosch §6.1 Prop. 5
(`exists_generating_glued_sections`).
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open TensorProduct TauCeti TauCeti.LaurentCover

local notation "L(" f ")" => LaurentFraction (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → _)
local notation "G(" f ")" => LaurentFraction (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 ↦ f)
local notation "O(" f ")" => LaurentFraction (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f)

section GluedDef

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A]

/-- Algebra structure on the Laurent overlap `A⟨f, f⁻¹⟩` over `A⟨f⟩` via `leToOverlap f`. -/
instance laurentLeAlgebra (f : A) : Algebra (L(f)) (O(f)) := (leToOverlap f).toRingHom.toAlgebra

/-- Algebra structure on the Laurent overlap `A⟨f, f⁻¹⟩` over `A⟨f⁻¹⟩` via `geToOverlap f`. -/
instance laurentGeAlgebra (f : A) : Algebra (G(f)) (O(f)) := (geToOverlap f).toRingHom.toAlgebra

instance laurentLeScalarTower (f : A) : IsScalarTower A (L(f)) (O(f)) :=
  IsScalarTower.of_algebraMap_eq fun a ↦ ((leToOverlap f).commutes a).symm

instance laurentGeScalarTower (f : A) : IsScalarTower A (G(f)) (O(f)) :=
  IsScalarTower.of_algebraMap_eq fun a ↦ ((geToOverlap f).commutes a).symm

/-- **The glued `A`-module** attached to finite modules `M₁` over `A⟨f⟩`, `M₂` over `A⟨f⁻¹⟩`, and
an overlap isomorphism `φ : (A⟨f, f⁻¹⟩ ⊗[A⟨f⟩] M₁) ≃ₗ[A⟨f, f⁻¹⟩] (A⟨f, f⁻¹⟩ ⊗[A⟨f⁻¹⟩] M₂)`. -/
def LaurentGluedModule (f : A)
    (M₁ : Type*) [AddCommGroup M₁] [Module A M₁] [Module (L(f)) M₁] [IsScalarTower A (L(f)) M₁]
    (M₂ : Type*) [AddCommGroup M₂] [Module A M₂] [Module (G(f)) M₂] [IsScalarTower A (G(f)) M₂]
    (φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂)) : Submodule A (M₁ × M₂) where
  carrier := {p : M₁ × M₂ | φ (1 ⊗ₜ[L(f)] p.1) = 1 ⊗ₜ[G(f)] p.2}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    rw [Set.mem_ofPred_eq] at hp hq ⊢
    simp only [Prod.fst_add, Prod.snd_add, tmul_add, map_add, hp, hq]
  smul_mem' a {p} hp := by
    rw [Set.mem_ofPred_eq] at hp ⊢
    simp only [Prod.smul_fst, Prod.smul_snd]
    rw [← algebraMap_smul (L(f)) a p.1, ← algebraMap_smul (G(f)) a p.2,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      ← algebraMap_smul (O(f)) (algebraMap A (L(f)) a),
      ← algebraMap_smul (O(f)) (algebraMap A (G(f)) a),
      ← IsScalarTower.algebraMap_apply A (L(f)) (O(f)),
      ← IsScalarTower.algebraMap_apply A (G(f)) (O(f)), map_smul, hp]

/-- Canonical `L(f)`-linear comparison map `L(f) ⊗[A] M →ₗ[L(f)] M₁` sending `l ⊗ₜ m ↦ l • m.1.1`. -/
def laurentGluedModuleBaseChangeLeHom (f : A)
    {M₁ : Type*} [AddCommGroup M₁] [Module A M₁] [Module (L(f)) M₁] [IsScalarTower A (L(f)) M₁]
    {M₂ : Type*} [AddCommGroup M₂] [Module A M₂] [Module (G(f)) M₂] [IsScalarTower A (G(f)) M₂]
    (φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂)) :
    (L(f) ⊗[A] LaurentGluedModule f M₁ M₂ φ) →ₗ[L(f)] M₁ :=
  AlgebraTensorModule.lift
    { toFun := fun l ↦
        { toFun := fun m ↦ l • m.1.1
          map_add' := fun _ _ ↦ smul_add _ _ _
          map_smul' := fun a m ↦ by
            simp only [RingHom.id_apply, SetLike.val_smul, Prod.smul_fst]
            rw [← algebraMap_smul (L(f)) a, smul_comm, algebraMap_smul] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_smul _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ mul_smul _ _ _ }

/-- Canonical `G(f)`-linear comparison map `G(f) ⊗[A] M →ₗ[G(f)] M₂` sending `g ⊗ₜ m ↦ g • m.1.2`. -/
def laurentGluedModuleBaseChangeGeHom (f : A)
    {M₁ : Type*} [AddCommGroup M₁] [Module A M₁] [Module (L(f)) M₁] [IsScalarTower A (L(f)) M₁]
    {M₂ : Type*} [AddCommGroup M₂] [Module A M₂] [Module (G(f)) M₂] [IsScalarTower A (G(f)) M₂]
    (φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂)) :
    (G(f) ⊗[A] LaurentGluedModule f M₁ M₂ φ) →ₗ[G(f)] M₂ :=
  AlgebraTensorModule.lift
    { toFun := fun g ↦
        { toFun := fun m ↦ g • m.1.2
          map_add' := fun _ _ ↦ smul_add _ _ _
          map_smul' := fun a m ↦ by
            simp only [RingHom.id_apply, SetLike.val_smul, Prod.smul_snd]
            rw [← algebraMap_smul (G(f)) a, smul_comm, algebraMap_smul] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_smul _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ mul_smul _ _ _ }

@[simp]
theorem laurentGluedModuleBaseChangeLeHom_tmul (f : A)
    {M₁ : Type*} [AddCommGroup M₁] [Module A M₁] [Module (L(f)) M₁] [IsScalarTower A (L(f)) M₁]
    {M₂ : Type*} [AddCommGroup M₂] [Module A M₂] [Module (G(f)) M₂] [IsScalarTower A (G(f)) M₂]
    (φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂)) (l : L(f)) (m : LaurentGluedModule f M₁ M₂ φ) :
    laurentGluedModuleBaseChangeLeHom f φ (l ⊗ₜ[A] m) = l • m.1.1 := rfl

@[simp]
theorem laurentGluedModuleBaseChangeGeHom_tmul (f : A)
    {M₁ : Type*} [AddCommGroup M₁] [Module A M₁] [Module (L(f)) M₁] [IsScalarTower A (L(f)) M₁]
    {M₂ : Type*} [AddCommGroup M₂] [Module A M₂] [Module (G(f)) M₂] [IsScalarTower A (G(f)) M₂]
    (φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂)) (g : G(f)) (m : LaurentGluedModule f M₁ M₂ φ) :
    laurentGluedModuleBaseChangeGeHom f φ (g ⊗ₜ[A] m) = g • m.1.2 := rfl

end GluedDef

section GeneratingSections

variable {K A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]

private lemma exists_tmul_linearCombination {R S N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module R N] {k : ℕ} {g : Fin k → N}
    (hg : Submodule.span R (Set.range g) = ⊤) (z : S ⊗[R] N) :
    ∃ c : Fin k → S, z = ∑ j : Fin k, c j • (1 ⊗ₜ[R] g j) := by
  induction z using TensorProduct.inductionOn with
  | tmul s n =>
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (hg ▸ Submodule.mem_top (x := n))
    refine ⟨fun j ↦ s * algebraMap R S (r j), ?_⟩
    rw [← hr, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_smul, ← algebraMap_smul S (r j), TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨c₁, rfl⟩ := h₁; obtain ⟨c₂, rfl⟩ := h₂
    exact ⟨c₁ + c₂, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩

/-- **Generating glued sections** (Bosch, *Lectures on Formal and Rigid Geometry*, §6.1 Prop. 5):
there exist finitely many glued sections whose first projections generate `M₁` over `A⟨f⟩` and
whose second projections generate `M₂` over `A⟨f⁻¹⟩`. -/
theorem exists_generating_glued_sections (hA : IsAffinoidAlgebra K A) (f : A)
    {M₁ : Type*} [AddCommGroup M₁] [Module A M₁] [Module (L(f)) M₁] [IsScalarTower A (L(f)) M₁]
    [Module.Finite (L(f)) M₁]
    {M₂ : Type*} [AddCommGroup M₂] [Module A M₂] [Module (G(f)) M₂] [IsScalarTower A (G(f)) M₂]
    [Module.Finite (G(f)) M₂]
    (φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂)) :
    ∃ (n : ℕ) (m : Fin n → LaurentGluedModule f M₁ M₂ φ),
      Submodule.span (L(f)) (Set.range fun k ↦ (m k).1.1) = ⊤ ∧
      Submodule.span (G(f)) (Set.range fun k ↦ (m k).1.2) = ⊤ := by
  classical
  have := hA.isRestricted_subring.isClosed_ideal (laurentFractionIdeal (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f))
  obtain ⟨r, x, hx_span⟩ := Module.Finite.exists_fin (R := L(f)) (M := M₁)
  obtain ⟨s, y, hy_span⟩ := Module.Finite.exists_fin (R := G(f)) (M := M₂)
  choose Amat hAmat using fun i : Fin r ↦ exists_tmul_linearCombination (S := O(f)) hy_span (φ (1 ⊗ₜ[L(f)] x i))
  choose Bmat hBmat using fun j : Fin s ↦ exists_tmul_linearCombination (S := O(f)) hx_span (φ.symm (1 ⊗ₜ[G(f)] y j))
  obtain ⟨ε, hε_pos, hcartan⟩ := exists_cartan_factorization_le_ge hA f (r + s)
  let MA : ℝ := 1 + ∑ i : Fin r, ∑ j : Fin s, ‖Amat i j‖
  have hMA_pos : 0 < MA := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hA_le_MA (i : Fin r) (k : Fin s) : ‖Amat i k‖ ≤ MA :=
    ((Finset.single_le_sum (f := fun j ↦ ‖Amat i j‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin s, ‖Amat i' j‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))).trans
      (le_add_of_nonneg_left zero_le_one)
  let fO : O(f) := algebraMap A (O(f)) f; let fiO : O(f) := Ring.inverse fO
  let fG : G(f) := algebraMap A (G(f)) f; let fiG : G(f) := Ring.inverse fG
  have hinvO (k : ℕ) : fiO ^ k * fO ^ k = 1 := by
    rw [← mul_pow, LaurentFraction.inverse_algebraMap_mul_algebraMap (f := fun _ : Fin 1 ↦ f) (g := fun _ : Fin 1 ↦ f) 0, one_pow]
  have hinvG (k : ℕ) : fiG ^ k * fG ^ k = 1 := by
    rw [← mul_pow, LaurentFraction.inverse_algebraMap_mul_algebraMap (f := (Fin.elim0 : Fin 0 → A)) (g := fun _ : Fin 1 ↦ f) 0, one_pow]
  choose Nji aji hB_approx using fun (j : Fin s) (i : Fin r) ↦
    exists_laurentOverlap_approx_pow_le f (Bmat j i) (div_pos hε_pos hMA_pos)
  let N : ℕ := ∑ j : Fin s, ∑ i : Fin r, Nji j i
  have hN_ge (j : Fin s) (i : Fin r) : Nji j i ≤ N :=
    (Finset.single_le_sum (f := fun i' ↦ Nji j i') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun j' ↦ ∑ i' : Fin r, Nji j' i') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  let U₀ (j : Fin s) (i : Fin r) : L(f) := algebraMap A (L(f)) (aji j i * f ^ (N - Nji j i))
  have hU₀_eq (j : Fin s) (i : Fin r) :
      fiO ^ N * leToOverlap f (U₀ j i) = fiO ^ (Nji j i) * algebraMap A (O(f)) (aji j i) := by
    have hsplit : fiO ^ N = fiO ^ (Nji j i) * fiO ^ (N - Nji j i) := by rw [← pow_add, Nat.add_sub_of_le (hN_ge j i)]
    rw [AlgHom.commutes, map_mul, map_pow, hsplit]
    calc fiO ^ Nji j i * fiO ^ (N - Nji j i) * (algebraMap A (O(f)) (aji j i) * fO ^ (N - Nji j i))
        = fiO ^ Nji j i * algebraMap A (O(f)) (aji j i) * (fiO ^ (N - Nji j i) * fO ^ (N - Nji j i)) := by ring
      _ = fiO ^ Nji j i * algebraMap A (O(f)) (aji j i) := by rw [hinvO, mul_one]
  let ΔB (j : Fin s) (i : Fin r) : O(f) := Bmat j i - fiO ^ N * leToOverlap f (U₀ j i)
  have hΔB_le (j : Fin s) (i : Fin r) : ‖ΔB j i‖ ≤ ε / MA := by
    dsimp only [ΔB]; rw [hU₀_eq]; exact (hB_approx j i).le
  have hδ2_pos : 0 < ε / (1 + ‖fiO ^ N‖) := div_pos hε_pos (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _))
  choose V₀ hA_approx using fun (i : Fin r) (k : Fin s) ↦ exists_laurentOverlap_approx_ge f (Amat i k) hδ2_pos
  let ΔA (i : Fin r) (k : Fin s) : O(f) := Amat i k - geToOverlap f (V₀ i k)
  let e := finSumFinEquiv (m := r) (n := s)
  let X : Fin (r + s) → M₁ := fun a ↦ match e.symm a with
    | Sum.inl i => x i
    | Sum.inr j => ∑ i : Fin r, U₀ j i • x i
  let Y : Fin (r + s) → M₂ := fun b ↦ match e.symm b with
    | Sum.inl i => ∑ k : Fin s, V₀ i k • y k
    | Sum.inr j => fG ^ N • y j
  let E : Matrix (Fin (r + s)) (Fin (r + s)) (O(f)) := Matrix.of fun a b ↦
    match e.symm a, e.symm b with
    | Sum.inl i, Sum.inr k => ΔA i k * fiO ^ N
    | Sum.inr j, Sum.inr k => -∑ i : Fin r, ΔB j i * Amat i k
    | _, Sum.inl _ => 0
  have hE_le (a b : Fin (r + s)) : ‖E a b‖ ≤ ε := by
    dsimp only [E, Matrix.of_apply]
    cases ha : e.symm a with
    | inl i => cases hb : e.symm b with
      | inl _ => simp [hε_pos.le]
      | inr k =>
        exact (norm_mul_le _ _).trans <| (mul_le_mul (hA_approx i k).le (le_add_of_nonneg_left zero_le_one)
          (norm_nonneg _) hδ2_pos.le).trans_eq (div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)).ne')
    | inr j => cases hb : e.symm b with
      | inl _ => simp [hε_pos.le]
      | inr k =>
        rw [norm_neg]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε_pos.le fun i _ ↦ ?_
        exact (norm_mul_le _ _).trans <| (mul_le_mul (hΔB_le j i) (hA_le_MA i k) (norm_nonneg _)
          (div_nonneg hε_pos.le hMA_pos.le)).trans_eq (div_mul_cancel₀ _ hMA_pos.ne')
  have htmul_L (l : L(f)) (m : M₁) :
      (1 : O(f)) ⊗ₜ[L(f)] (l • m) = leToOverlap f l • ((1 : O(f)) ⊗ₜ[L(f)] m) := by
    rw [TensorProduct.tmul_smul, ← algebraMap_smul (O(f))]; rfl
  have htmul_G (g' : G(f)) (m : M₂) :
      (1 : O(f)) ⊗ₜ[G(f)] (g' • m) = geToOverlap f g' • ((1 : O(f)) ⊗ₜ[G(f)] m) := by
    rw [TensorProduct.tmul_smul, ← algebraMap_smul (O(f))]; rfl
  have hφ_eq (a : Fin (r + s)) : φ (1 ⊗ₜ[L(f)] X a) = ∑ b : Fin (r + s), ((1 + E) a b) • ((1 : O(f)) ⊗ₜ[G(f)] Y b) := by
    have hsplit_sum : ∑ b : Fin (r + s), ((1 + E) a b) • ((1 : O(f)) ⊗ₜ[G(f)] Y b) =
        ((1 : O(f)) ⊗ₜ[G(f)] Y a) + ∑ b : Fin (r + s), E a b • ((1 : O(f)) ⊗ₜ[G(f)] Y b) := by
      simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsplit_sum, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hY_inl (i : Fin r) : (1 : O(f)) ⊗ₜ[G(f)] Y (e (Sum.inl i)) =
        ∑ k : Fin s, geToOverlap f (V₀ i k) • ((1 : O(f)) ⊗ₜ[G(f)] y k) := by
      simp only [Y, Equiv.symm_apply_apply, TensorProduct.tmul_sum, htmul_G]
    have hY_inr (k : Fin s) : (1 : O(f)) ⊗ₜ[G(f)] Y (e (Sum.inr k)) = fO ^ N • ((1 : O(f)) ⊗ₜ[G(f)] y k) := by
      simp only [Y, Equiv.symm_apply_apply, htmul_G, map_pow, fG, fO, AlgHom.commutes]
    obtain ⟨sa, rfl⟩ := e.surjective a
    cases sa with
    | inl i =>
      have h0 : ∑ i' : Fin r, E (e (Sum.inl i)) (e (Sum.inl i')) • ((1 : O(f)) ⊗ₜ[G(f)] Y (e (Sum.inl i'))) = 0 :=
        Finset.sum_eq_zero fun i' _ ↦ by simp [E]
      rw [h0, zero_add (M := O(f) ⊗[G(f)] M₂), hY_inl]
      simp only [X, E, Matrix.of_apply, Equiv.symm_apply_apply, hY_inr, smul_smul, ← Finset.sum_add_distrib, ← add_smul, hAmat]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • _) ?_
      rw [mul_assoc, hinvO, mul_one]; dsimp only [ΔA]; ring
    | inr j =>
      have h0 : ∑ i' : Fin r, E (e (Sum.inr j)) (e (Sum.inl i')) • ((1 : O(f)) ⊗ₜ[G(f)] Y (e (Sum.inl i'))) = 0 :=
        Finset.sum_eq_zero fun i' _ ↦ by simp [E]
      rw [h0, zero_add (M := O(f) ⊗[G(f)] M₂), hY_inr]
      simp only [X, E, Matrix.of_apply, Equiv.symm_apply_apply, hY_inr, TensorProduct.tmul_sum, map_sum,
        htmul_L, map_smul]
      have hU_mul (i : Fin r) : leToOverlap f (U₀ j i) = fO ^ N * (Bmat j i - ΔB j i) := by
        dsimp only [ΔB]
        rw [sub_sub_cancel, ← mul_assoc, mul_comm (fO ^ N), hinvO, one_mul]
      have hB_img : ∑ i : Fin r, Bmat j i • φ (1 ⊗ₜ[L(f)] x i) = 1 ⊗ₜ[G(f)] y j := by
        have h := congrArg φ (hBmat j).symm; simpa [map_sum, map_smul] using h
      simp_rw [hU_mul, mul_sub, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hB_img, hAmat]
      simp_rw [Finset.smul_sum, smul_smul, neg_mul, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg,
        Finset.sum_mul, Finset.sum_smul]
      rw [Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ congrArg (· • _) (by ring)
  obtain ⟨U, V, hUV⟩ := hcartan E hE_le
  let z (a : Fin (r + s)) : M₁ := ∑ c, (U⁻¹).1 a c • X c
  let w (a : Fin (r + s)) : M₂ := ∑ b, V.1 a b • Y b
  have hglue (a : Fin (r + s)) : φ (1 ⊗ₜ[L(f)] z a) = 1 ⊗ₜ[G(f)] w a := by
    simp only [z, w, TensorProduct.tmul_sum, map_sum, htmul_L, htmul_G, map_smul, hφ_eq, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    have hmul : (leToOverlap f).mapMatrix (U⁻¹).1 * (1 + E) = (geToOverlap f).mapMatrix V.1 := by
      rw [hUV, ← Matrix.mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    simpa [Matrix.mul_apply] using congrFun (congrFun hmul a) b
  refine ⟨r + s, fun a ↦ ⟨(z a, w a), hglue a⟩, eq_top_iff.mpr ?_, eq_top_iff.mpr ?_⟩
  · rw [← hx_span, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    have hX : X (e (Sum.inl i)) = ∑ a, U.1 (e (Sum.inl i)) a • z a := by
      simp_rw [z, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      have h1 : ∀ c, (∑ a, U.1 (e (Sum.inl i)) a * (U⁻¹).1 a c) = (1 : Matrix _ _ (L(f))) (e (Sum.inl i)) c := fun c ↦ by
        simpa [Matrix.mul_apply] using congrFun (congrFun U.mul_inv (e (Sum.inl i))) c
      simp only [← Finset.sum_smul, h1, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change x i ∈ _; rw [show x i = X (e (Sum.inl i)) by simp [X], hX]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · rw [← hy_span, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    have hY : Y (e (Sum.inr j)) = ∑ a, (V⁻¹).1 (e (Sum.inr j)) a • w a := by
      simp_rw [w, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      have h1 : ∀ b, (∑ a, (V⁻¹).1 (e (Sum.inr j)) a * V.1 a b) = (1 : Matrix _ _ (G(f))) (e (Sum.inr j)) b := fun b ↦ by
        simpa [Matrix.mul_apply] using congrFun (congrFun V.inv_mul (e (Sum.inr j))) b
      simp only [← Finset.sum_smul, h1, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hyj : y j = fiG ^ N • Y (e (Sum.inr j)) := by simp [Y, smul_smul, hinvG]
    rw [hyj, hY]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

end GeneratingSections

end Lib.AlgebraicGeometry.Degeneration
