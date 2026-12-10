module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP02
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.FunLike.Fintype
import Lib.HilbertModularForms.Analytic.Forms
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section GL2DepthMTestFn

def psiGL2 (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ)
    (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀)} (hB : B.trace = 1) :
    H_GL2 v₀ m →* ℂˣ where
  toFun g :=
    let h := (mem_H_GL2_iff v₀ m g.1).mp g.2
    ω h.choose * (u (B * resMatOfCongr v₀ m hm h.choose_spec.choose).trace).toMul
  map_one' := by
    have h1 := (mem_H_GL2_iff v₀ m 1).mp (H_GL2 v₀ m).one_mem
    dsimp only
    rw [psiGL2_wellDef v₀ m hm ω u hu hB (z₂ := 1) (k₂ := 1) (by simpa using h1.choose_spec.choose_spec.symm)]
    simp [resMatOfCongr_one]
  map_mul' g₁ g₂ := by
    have h1 := (mem_H_GL2_iff v₀ m g₁.1).mp g₁.2
    have h2 := (mem_H_GL2_iff v₀ m g₂.1).mp g₂.2
    have h12 := (mem_H_GL2_iff v₀ m (g₁ * g₂).1).mp (g₁ * g₂).2
    let z₁ := h1.choose; let k₁ := h1.choose_spec.choose
    let z₂ := h2.choose; let k₂ := h2.choose_spec.choose
    have heq12 : scalarIntGL v₀ h12.choose * h12.choose_spec.choose.1 =
        scalarIntGL v₀ (z₁ * z₂) * (k₁ * k₂).1 := by
      calc scalarIntGL v₀ h12.choose * h12.choose_spec.choose.1
          = (g₁ * g₂).1 := h12.choose_spec.choose_spec.symm
        _ = g₁.1 * g₂.1 := rfl
        _ = (scalarIntGL v₀ z₁ * k₁.1) * (scalarIntGL v₀ z₂ * k₂.1) := by
            rw [h1.choose_spec.choose_spec, h2.choose_spec.choose_spec]
        _ = scalarIntGL v₀ z₁ * (k₁.1 * scalarIntGL v₀ z₂) * k₂.1 := by simp only [mul_assoc]
        _ = scalarIntGL v₀ z₁ * (scalarIntGL v₀ z₂ * k₁.1) * k₂.1 := by
            rw [(scalarIntGL_mem_center v₀ z₂ k₁.1).symm]
        _ = scalarIntGL v₀ (z₁ * z₂) * (k₁ * k₂).1 := by
            rw [map_mul, Subgroup.coe_mul]; simp only [mul_assoc]
    dsimp only
    rw [psiGL2_wellDef v₀ m hm ω u hu hB heq12, map_mul, resMatOfCongr_mul, Matrix.mul_add,
      Matrix.trace_add, map_add, toMul_add]
    change ω z₁ * ω z₂ * ((u (B * resMatOfCongr v₀ m hm k₁).trace).toMul *
        (u (B * resMatOfCongr v₀ m hm k₂).trace).toMul) =
      ω h1.choose * (u (B * resMatOfCongr v₀ m hm h1.choose_spec.choose).trace).toMul *
        (ω h2.choose * (u (B * resMatOfCongr v₀ m hm h2.choose_spec.choose).trace).toMul)
    ac_rfl

omit [IsTotallyReal F] in
lemma psiGL2_apply (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ)
    (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀)} (hB : B.trace = 1)
    {g : H_GL2 v₀ m} {z : (New.LocInt v₀)ˣ} {k : New.localCongruence (Fin 2) v₀ (m - 1)}
    (hg : g.1 = scalarIntGL v₀ z * k.1) :
    psiGL2 v₀ m hm ω u hu hB g =
      ω z * (u (B * resMatOfCongr v₀ m hm k).trace).toMul := by
  have h := (mem_H_GL2_iff v₀ m g.1).mp g.2
  exact psiGL2_wellDef v₀ m hm ω u hu hB (h.choose_spec.choose_spec.symm.trans hg)

omit [IsTotallyReal F] in
lemma psiGL2_triv_succ (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ)
    (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀)} (hB : B.trace = 1)
    {k : GL (Fin 2) (New.LocField v₀)} (hk : k ∈ New.localCongruence (Fin 2) v₀ m) :
    ∃ hkH : k ∈ H_GL2 v₀ m, psiGL2 v₀ m hm ω u hu hB ⟨k, hkH⟩ = 1 := by
  have hk' : k ∈ New.localCongruence (Fin 2) v₀ (m - 1) :=
    localCongruence_antitone v₀ (by omega : m - 1 ≤ m) hk
  refine ⟨Subgroup.mem_sup_right hk', ?_⟩
  rw [psiGL2_apply v₀ m hm ω u hu hB (z := 1) (k := ⟨k, hk'⟩) (by simp)]
  rw [resMatOfCongr_eq_zero_of_succ v₀ m hm ⟨k, hk⟩]
  simp

omit [IsTotallyReal F] in
lemma psiGL2_conj (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ)
    (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀)} (hB : B.trace = 1)
    {h : GL (Fin 2) (New.LocField v₀)} (hh : h ∈ New.localIntGL (Fin 2) v₀)
    (g : H_GL2 v₀ m) :
    psiGL2 v₀ m hm ω u hu hB ⟨h⁻¹ * g.1 * h, H_GL2_conj_mem v₀ m hh g.2⟩ =
      psiGL2 v₀ m hm ω u hu (B := (localIntGLRes v₀ hh).val * B * (localIntGLRes v₀ hh).inv) (by
        have htr : ((localIntGLRes v₀ hh).val * B * (localIntGLRes v₀ hh).inv).trace = B.trace := by
          rw [Matrix.trace_mul_comm ((localIntGLRes v₀ hh).val * B), ← mul_assoc,
            (localIntGLRes v₀ hh).inv_val, one_mul]
        exact htr.trans hB) g := by
  obtain ⟨z, k, hgk⟩ := (mem_H_GL2_iff v₀ m g.1).mp g.2
  have hconj : h⁻¹ * g.1 * h = scalarIntGL v₀ z * (h⁻¹ * k.1 * h) := by
    rw [hgk]
    calc h⁻¹ * (scalarIntGL v₀ z * k.1) * h
        = h⁻¹ * (k.1 * scalarIntGL v₀ z) * h := by rw [scalarIntGL_mem_center]
      _ = h⁻¹ * (k.1 * (scalarIntGL v₀ z * h)) := by simp only [mul_assoc]
      _ = h⁻¹ * (k.1 * (h * scalarIntGL v₀ z)) := by rw [scalarIntGL_mem_center]
      _ = (h⁻¹ * k.1 * h) * scalarIntGL v₀ z := by simp only [mul_assoc]
      _ = scalarIntGL v₀ z * (h⁻¹ * k.1 * h) := by rw [(scalarIntGL_mem_center v₀ z _).symm]
  rw [psiGL2_apply v₀ m hm ω u hu hB hconj (k := ⟨h⁻¹ * k.1 * h, localCongruence_conj_mem v₀ (m - 1) hh k.2⟩),
    psiGL2_apply v₀ m hm ω u hu _ hgk]
  rw [resMatOfCongr_conj v₀ m hm hh k]
  have htr : (B * ((localIntGLRes v₀ hh)⁻¹.val * resMatOfCongr v₀ m hm k * (localIntGLRes v₀ hh).val)).trace =
      (((localIntGLRes v₀ hh).val * B * (localIntGLRes v₀ hh).inv) * resMatOfCongr v₀ m hm k).trace := by
    have heq1 : B * ((localIntGLRes v₀ hh)⁻¹.val * resMatOfCongr v₀ m hm k * (localIntGLRes v₀ hh).val) =
        (B * (localIntGLRes v₀ hh).inv * resMatOfCongr v₀ m hm k) * (localIntGLRes v₀ hh).val := by
      simp only [mul_assoc, Units.inv_eq_val_inv]
    rw [heq1, Matrix.trace_mul_comm]
    simp only [mul_assoc]
  rw [htr]

omit [IsTotallyReal F] in
lemma psiGL2_inj (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ)
    (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (hu_ne : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    {B₁ B₂ : Matrix (Fin 2) (Fin 2) (New.ResField v₀)} (hB₁ : B₁.trace = 1) (hB₂ : B₂.trace = 1)
    (heq : psiGL2 v₀ m hm ω u hu hB₁ = psiGL2 v₀ m hm ω u hu hB₂) : B₁ = B₂ := by
  by_contra hne
  have hij : ∃ i j : Fin 2, B₁ i j ≠ B₂ i j := by
    by_contra! h0; exact hne (Matrix.ext h0)
  obtain ⟨i, j, hij⟩ := hij
  obtain ⟨a₀, ha₀⟩ := hu_ne
  let X : Matrix (Fin 2) (Fin 2) (New.ResField v₀) :=
    Matrix.single j i (a₀ / (B₁ i j - B₂ i j))
  obtain ⟨k, hk⟩ := resMatOfCongr_surj v₀ m hm X
  have h1 := congrArg (fun f : H_GL2 v₀ m →* ℂˣ ↦ f ⟨k.1, Subgroup.mem_sup_right k.2⟩) heq
  rw [psiGL2_apply v₀ m hm ω u hu hB₁ (z := 1) (k := k) (by simp),
    psiGL2_apply v₀ m hm ω u hu hB₂ (z := 1) (k := k) (by simp), map_one, one_mul, one_mul, hk] at h1
  have hsub : (B₁ * X).trace - (B₂ * X).trace = a₀ := by
    rw [← Matrix.trace_sub, ← Matrix.sub_mul]
    simp only [X, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
      Fin.sum_univ_two, Fin.isValue]
    fin_cases i <;> fin_cases j <;> simp
    · exact mul_div_cancel₀ a₀ (sub_ne_zero.mpr hij)
    · exact mul_div_cancel₀ a₀ (sub_ne_zero.mpr hij)
    · exact mul_div_cancel₀ a₀ (sub_ne_zero.mpr hij)
    · exact mul_div_cancel₀ a₀ (sub_ne_zero.mpr hij)
  have hu1 : u (B₁ * X).trace = u (B₂ * X).trace := Additive.toMul.injective h1
  have ha0 : u a₀ = 0 := by rw [← hsub, map_sub, hu1, sub_self]
  exact ha₀ ha0

def ObGL2 (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (c₀ : New.ResField v₀) :
    Finset (Matrix (Fin 2) (Fin 2) (New.ResField v₀)) :=
  Finset.univ.filter fun B ↦ B.trace = 1 ∧ B.det = c₀

omit [IsTotallyReal F] in
lemma ObGL2_trace {v₀ : New.FinPlace F} [Fintype (New.ResField v₀)] {c₀ : New.ResField v₀}
    {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀)} (hB : B ∈ ObGL2 v₀ c₀) :
    B.trace = 1 :=
  (Finset.mem_filter.mp hB).2.1

omit [IsTotallyReal F] in
lemma ObGL2_conj (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (c₀ : New.ResField v₀)
    (h : GL (Fin 2) (New.ResField v₀)) {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀)}
    (hB : B ∈ ObGL2 v₀ c₀) : h.val * B * h.inv ∈ ObGL2 v₀ c₀ := by
  simp only [ObGL2, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_mul_comm (h.val * B), ← mul_assoc, h.inv_val, one_mul, hB.1]
  · rw [Matrix.det_mul, Matrix.det_mul, mul_comm (h.val.det * B.det), ← mul_assoc,
      ← Matrix.det_mul, h.inv_val, Matrix.det_one, one_mul, hB.2]

omit [IsTotallyReal F] in
lemma ObGL2_card (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (c₀ : New.ResField v₀)
    (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0) :
    (ObGL2 v₀ c₀).card = v₀.q * (v₀.q - 1) := by
  let k := New.ResField v₀
  let e : k × kˣ ≃ {B : Matrix (Fin 2) (Fin 2) k // B ∈ ObGL2 v₀ c₀} :=
    { toFun p := ⟨!![p.1, p.2.1; (p.1 - p.1 ^ 2 - c₀) / p.2.1, 1 - p.1], by
        simp only [ObGL2, Finset.mem_filter, Finset.mem_univ, true_and,
          Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        refine ⟨by ring, ?_⟩
        rw [mul_div_cancel₀ _ p.2.ne_zero]; ring⟩
      invFun B :=
        let hB := B.2
        have hy : B.1 0 1 ≠ 0 := by
          simp only [ObGL2, Finset.mem_filter, Finset.mem_univ, true_and,
            Matrix.trace_fin_two, Matrix.det_fin_two] at hB
          intro hy0
          apply hc₀ (B.1 0 0)
          have h11 : B.1 1 1 = 1 - B.1 0 0 := by linear_combination hB.1
          rw [hy0, zero_mul, sub_zero, h11] at hB
          linear_combination -hB.2
        ⟨B.1 0 0, Units.mk0 (B.1 0 1) hy⟩
      left_inv p := by ext <;> simp
      right_inv B := by
        apply Subtype.ext; ext i j
        have hB := B.2
        simp only [ObGL2, Finset.mem_filter, Finset.mem_univ, true_and,
          Matrix.trace_fin_two, Matrix.det_fin_two] at hB
        fin_cases i <;> fin_cases j <;> simp
        · have hy : B.1 0 1 ≠ 0 := by
            intro hy0; apply hc₀ (B.1 0 0)
            have h11 : B.1 1 1 = 1 - B.1 0 0 := by linear_combination hB.1
            rw [hy0, zero_mul, sub_zero, h11] at hB; linear_combination -hB.2
          have h11 : B.1 1 1 = 1 - B.1 0 0 := by linear_combination hB.1
          rw [h11] at hB
          field_simp [hy]; linear_combination hB.2
        · linear_combination -hB.1 }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_units,
    ← Nat.card_eq_fintype_card, New.card_ResField]

def fGL2 (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ)
    (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (c₀ : New.ResField v₀) (g : GL (Fin 2) (New.LocField v₀)) : ℂ :=
  if hg : g ∈ H_GL2 v₀ m then
    ((ObGL2 v₀ c₀).card : ℂ)⁻¹ *
      ∑ B : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀},
        ((psiGL2 v₀ m hm ω u hu (ObGL2_trace B.2) ⟨g, hg⟩)⁻¹ : ℂ)
  else 0

omit [IsTotallyReal F] in
lemma fGL2_eval_one (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (c₀ : New.ResField v₀) (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0) :
    fGL2 v₀ m hm ω u hu c₀ 1 = 1 := by
  rw [fGL2, dite_eq_left (H_GL2 v₀ m).one_mem]
  have h1 : ∀ B : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀},
      ((psiGL2 v₀ m hm ω u hu (ObGL2_trace B.2) ⟨1, (H_GL2 v₀ m).one_mem⟩)⁻¹ : ℂ) = 1 := by
    intro B
    change ((psiGL2 v₀ m hm ω u hu (ObGL2_trace B.2) 1)⁻¹ : ℂ) = 1
    simp
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
  have hcard : ((ObGL2 v₀ c₀).card : ℂ) ≠ 0 := by
    rw [ObGL2_card v₀ c₀ hc₀]
    exact_mod_cast mul_ne_zero v₀.q_ne_zero v₀.q_sub_one_pos.ne'
  exact inv_mul_cancel₀ hcard

omit [IsTotallyReal F] in
lemma fGL2_biinv (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (c₀ : New.ResField v₀)
    {k : GL (Fin 2) (New.LocField v₀)} (hk : k ∈ New.localCongruence (Fin 2) v₀ m)
    (g : GL (Fin 2) (New.LocField v₀)) :
    fGL2 v₀ m hm ω u hu c₀ (k * g) = fGL2 v₀ m hm ω u hu c₀ g ∧
      fGL2 v₀ m hm ω u hu c₀ (g * k) = fGL2 v₀ m hm ω u hu c₀ g := by
  have hkH : k ∈ H_GL2 v₀ m :=
    Subgroup.mem_sup_right (localCongruence_antitone v₀ (by omega : m - 1 ≤ m) hk)
  refine ⟨?_, ?_⟩
  · by_cases hg : g ∈ H_GL2 v₀ m
    · have hkg : k * g ∈ H_GL2 v₀ m := (H_GL2 v₀ m).mul_mem hkH hg
      rw [fGL2, dite_eq_left hkg, fGL2, dite_eq_left hg]
      congr 1; refine Finset.sum_congr rfl fun B _ ↦ ?_
      obtain ⟨_, htriv⟩ := psiGL2_triv_succ v₀ m hm ω u hu (ObGL2_trace B.2) hk
      have hmul : (⟨k * g, hkg⟩ : H_GL2 v₀ m) = ⟨k, hkH⟩ * ⟨g, hg⟩ := rfl
      rw [hmul, map_mul, htriv, one_mul]
    · have hkg : k * g ∉ H_GL2 v₀ m := fun h ↦ hg (by simpa using (H_GL2 v₀ m).mul_mem ((H_GL2 v₀ m).inv_mem hkH) h)
      rw [fGL2, dite_eq_right hkg, fGL2, dite_eq_right hg]
  · by_cases hg : g ∈ H_GL2 v₀ m
    · have hgk : g * k ∈ H_GL2 v₀ m := (H_GL2 v₀ m).mul_mem hg hkH
      rw [fGL2, dite_eq_left hgk, fGL2, dite_eq_left hg]
      congr 1; refine Finset.sum_congr rfl fun B _ ↦ ?_
      obtain ⟨_, htriv⟩ := psiGL2_triv_succ v₀ m hm ω u hu (ObGL2_trace B.2) hk
      have hmul : (⟨g * k, hgk⟩ : H_GL2 v₀ m) = ⟨g, hg⟩ * ⟨k, hkH⟩ := rfl
      rw [hmul, map_mul, htriv, mul_one]
    · have hgk : g * k ∉ H_GL2 v₀ m := fun h ↦ hg (by simpa using (H_GL2 v₀ m).mul_mem h ((H_GL2 v₀ m).inv_mem hkH))
      rw [fGL2, dite_eq_right hgk, fGL2, dite_eq_right hg]

omit [IsTotallyReal F] in
lemma fGL2_conj (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (c₀ : New.ResField v₀)
    {h : GL (Fin 2) (New.LocField v₀)} (hh : h ∈ New.localIntGL (Fin 2) v₀)
    (g : GL (Fin 2) (New.LocField v₀)) :
    fGL2 v₀ m hm ω u hu c₀ (h⁻¹ * g * h) = fGL2 v₀ m hm ω u hu c₀ g := by
  by_cases hg : g ∈ H_GL2 v₀ m
  · have hconj : h⁻¹ * g * h ∈ H_GL2 v₀ m := H_GL2_conj_mem v₀ m hh hg
    rw [fGL2, dite_eq_left hconj, fGL2, dite_eq_left hg]
    congr 1
    let hbar := localIntGLRes v₀ hh
    let e : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀} ≃
        {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀} :=
      { toFun B := ⟨hbar.val * B.1 * hbar.inv, ObGL2_conj v₀ c₀ hbar B.2⟩
        invFun B := ⟨hbar.inv * B.1 * hbar.val, by
          simpa [Units.inv_eq_val_inv, mul_assoc] using ObGL2_conj v₀ c₀ hbar⁻¹ B.2⟩
        left_inv B := Subtype.ext (by
          simp only [← mul_assoc (hbar.inv), hbar.inv_val, one_mul, mul_assoc, mul_one])
        right_inv B := Subtype.ext (by
          simp only [← mul_assoc (hbar.val), hbar.val_inv, one_mul, mul_assoc, mul_one]) }
    refine Fintype.sum_equiv e _ _ fun B ↦ ?_
    have hpsi := psiGL2_conj v₀ m hm ω u hu (ObGL2_trace B.2) hh ⟨g, hg⟩
    exact congrArg (fun x : ℂˣ ↦ ((x : ℂ)⁻¹)) hpsi
  · have hconj : h⁻¹ * g * h ∉ H_GL2 v₀ m := fun hc ↦ hg (by
      have hc' := H_GL2_conj_mem v₀ m ((New.localIntGL (Fin 2) v₀).inv_mem hh) hc
      simpa [mul_assoc] using hc')
    rw [fGL2, dite_eq_right hconj, fGL2, dite_eq_right hg]

omit [IsTotallyReal F] in
lemma fGL2_cent (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (c₀ : New.ResField v₀)
    (z : (New.LocInt v₀)ˣ) (g : GL (Fin 2) (New.LocField v₀)) :
    fGL2 v₀ m hm ω u hu c₀ (scalarIntGL v₀ z * g) = ((ω z)⁻¹ : ℂ) * fGL2 v₀ m hm ω u hu c₀ g := by
  have hzH : scalarIntGL v₀ z ∈ H_GL2 v₀ m := Subgroup.mem_sup_left ⟨z, rfl⟩
  by_cases hg : g ∈ H_GL2 v₀ m
  · have hzg : scalarIntGL v₀ z * g ∈ H_GL2 v₀ m := (H_GL2 v₀ m).mul_mem hzH hg
    rw [fGL2, dite_eq_left hzg, fGL2, dite_eq_left hg,
      mul_left_comm ((ω z)⁻¹ : ℂ)]
    conv_rhs => rw [Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun B _ ↦ ?_
    obtain ⟨z', k', hgk'⟩ := (mem_H_GL2_iff v₀ m g).mp hg
    have h1 : scalarIntGL v₀ z * g = scalarIntGL v₀ (z * z') * k'.1 := by
      rw [hgk', map_mul, mul_assoc]
    have hB := ObGL2_trace B.2
    rw [psiGL2_apply v₀ m hm ω u hu hB h1, psiGL2_apply v₀ m hm ω u hu hB hgk', map_mul]
    simp only [Units.val_mul, _root_.mul_inv]
    ring
  · have hzg : scalarIntGL v₀ z * g ∉ H_GL2 v₀ m := fun h ↦
      hg (by simpa using (H_GL2 v₀ m).mul_mem ((H_GL2 v₀ m).inv_mem hzH) h)
    rw [fGL2, dite_eq_right hzg, fGL2, dite_eq_right hg, mul_zero]

omit [IsTotallyReal F] in
lemma char_ortho_finite {G : Type*} [Group G] [Fintype G]
    (χ₁ χ₂ : G →* ℂˣ) :
    ∑ q : G, ((χ₁ q)⁻¹ : ℂ) * (χ₂ q : ℂ) = if χ₁ = χ₂ then (Fintype.card G : ℂ) else 0 := by
  by_cases h : χ₁ = χ₂
  · subst h; simp
  · rw [ite_eq_right (fun h' ↦ absurd h' h)]
    have hne : ∃ q₀ : G, (χ₁ q₀)⁻¹ * χ₂ q₀ ≠ 1 := by
      by_contra! h1
      apply h (MonoidHom.ext fun q ↦ inv_mul_eq_one.mp (h1 q))
    obtain ⟨q₀, hq₀⟩ := hne
    let φ : G →* ℂˣ :=
      { toFun q := (χ₁ q)⁻¹ * χ₂ q
        map_one' := by simp
        map_mul' a b := by simp only [map_mul, _root_.mul_inv]; ac_rfl }
    have hφ0 : (φ q₀ : ℂ) ≠ 1 := fun h' ↦ hq₀ (Units.ext h')
    have hshift : (φ q₀ : ℂ) * ∑ q : G, (φ q : ℂ) = ∑ q : G, (φ q : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft q₀) _ _ fun q ↦ ?_
      simp [Equiv.mulLeft, map_mul]
    have hzero : ∑ q : G, (φ q : ℂ) = 0 :=
      mul_left_cancel₀ (sub_ne_zero.mpr hφ0) (by linear_combination hshift)
    simpa [φ] using hzero

end GL2DepthMTestFn

end Lib.HilbertGalois.LDM
