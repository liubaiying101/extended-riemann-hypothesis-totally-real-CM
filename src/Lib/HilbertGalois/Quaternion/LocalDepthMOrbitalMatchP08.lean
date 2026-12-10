module

public import Lib.HilbertGalois.Interface.QuaternionDefs
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP06
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP07
import Lib.HilbertGalois.Quaternion.Existence
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP05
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

omit [IsTotallyReal F] in
lemma obSum_ell (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (u : New.ResField v₀ →+ Additive ℂˣ) (hu : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    (c₀ : New.ResField v₀) (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0)
    {t_X d_X : New.ResField v₀}
    (hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C t_X * Polynomial.X + Polynomial.C d_X :
      Polynomial (New.ResField v₀))) :
    ∃ T₁ T₂ : New.ResField v₀,
      T₁ + T₂ = t_X ∧ T₁ * T₂ = c₀ * t_X ^ 2 + (1 - 4 * c₀) * d_X ∧
      obSum v₀ u c₀ !![0, -d_X; 1, t_X] =
        -(v₀.q : ℂ) * (((u T₁).toMul : ℂ)⁻¹ + ((u T₂).toMul : ℂ)⁻¹) := by
  let k := New.ResField v₀
  have hirr' : ∀ x : k, x ^ 2 - t_X * x + d_X ≠ 0 := not_isRoot_of_irreducible_quad hirr
  have hdisc : t_X ^ 2 - 4 * d_X ≠ 0 := by
    intro h0
    by_cases h2 : (2 : k) = 0
    · have ht0 : t_X = 0 := sq_eq_zero_iff.mp (by
        have h4 : (4 : k) = 0 := by rw [show (4 : k) = 2 * 2 by norm_num, h2, mul_zero]
        simpa [h4] using h0)
      obtain ⟨r, hr⟩ := char_two_sq_surjective h2 (-d_X)
      apply hirr' r
      have hr' : r ^ 2 = -d_X := hr
      rw [ht0, zero_mul, sub_zero, hr']; ring
    · apply hirr' (t_X / 2)
      field_simp [h2]; linear_combination -h0
  let D := t_X ^ 2 - 4 * d_X
  have hD : D ≠ 0 := hdisc
  let Φ : (k × k) × (k × k) → Matrix (Fin 2) (Fin 2) k := fun p ↦
    !![p.1.1 + p.2.1, -d_X * p.1.2 + t_X * p.2.1 + d_X * p.2.2;
       p.1.2 + p.2.2, p.1.1 + t_X * p.1.2 - p.2.1]
  let Ψ : Matrix (Fin 2) (Fin 2) k → (k × k) × (k × k) := fun A ↦
    let x₁ := (t_X * (t_X * A 0 0 + d_X * A 1 0 - A 0 1) - 2 * d_X * (A 0 0 + A 1 1)) / D
    let y₁ := (t_X * (A 0 0 + A 1 1) - 2 * (t_X * A 0 0 + d_X * A 1 0 - A 0 1)) / D
    ((x₁, y₁), (A 0 0 - x₁, A 1 0 - y₁))
  let eM : (k × k) × (k × k) ≃ Matrix (Fin 2) (Fin 2) k :=
    { toFun := Φ
      invFun := Ψ
      left_inv p := by
        rcases p with ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
        have hx : (t_X * (t_X * (x₁ + x₂) + d_X * (y₁ + y₂) - (-d_X * y₁ + t_X * x₂ + d_X * y₂)) -
            2 * d_X * ((x₁ + x₂) + (x₁ + t_X * y₁ - x₂))) / D = x₁ := by
          field_simp [hD]; ring
        have hy : (t_X * ((x₁ + x₂) + (x₁ + t_X * y₁ - x₂)) -
            2 * (t_X * (x₁ + x₂) + d_X * (y₁ + y₂) - (-d_X * y₁ + t_X * x₂ + d_X * y₂))) / D =
            y₁ := by
          field_simp [hD]; ring
        ext <;> dsimp [Φ, Ψ]
        · exact hx
        · exact hy
        · rw [hx]; ring
        · rw [hy]; ring
      right_inv A := by
        ext i j; fin_cases i <;> fin_cases j <;> dsimp [Φ, Ψ]
        · ring
        · field_simp [hD]; ring
        · ring
        · field_simp [hD]; ring }
  have hmem_Φ (p₁ p₂ : k × k) :
      Φ (p₁, p₂) ∈ ObGL2 v₀ c₀ ↔
        (2 * p₁.1 + t_X * p₁.2 = 1 ∧ quadNorm t_X d_X p₂.1 p₂.2 = quadNorm t_X d_X p₁.1 p₁.2 - c₀) := by
    simp only [ObGL2, Finset.mem_filter, Finset.mem_univ, true_and,
      Matrix.trace_fin_two, Matrix.det_fin_two, Φ, quadNorm,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> rintro ⟨h1, h2⟩
    · refine ⟨by linear_combination h1, by linear_combination -h2⟩
    · refine ⟨by linear_combination h1, by linear_combination -h2⟩
  have htr_Φ (p₁ p₂ : k × k) :
      (Φ (p₁, p₂) * !![0, -d_X; 1, t_X]).trace = t_X * p₁.1 + (t_X ^ 2 - 2 * d_X) * p₁.2 := by
    simp only [Φ, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  let L₁ : Finset (k × k) := Finset.univ.filter fun p₁ : k × k ↦ 2 * p₁.1 + t_X * p₁.2 = 1
  have hsum_Ob : obSum v₀ u c₀ !![0, -d_X; 1, t_X] =
      ∑ p₁ ∈ L₁,
        ((if quadNorm t_X d_X p₁.1 p₁.2 = c₀ then (1 : ℂ) else ((v₀.q : ℂ) + 1)) *
          ((u (t_X * p₁.1 + (t_X ^ 2 - 2 * d_X) * p₁.2)).toMul : ℂ)⁻¹) := by
    let S : Finset ((k × k) × (k × k)) :=
      Finset.univ.filter fun p ↦ p.1 ∈ L₁ ∧ quadNorm t_X d_X p.2.1 p.2.2 =
        quadNorm t_X d_X p.1.1 p.1.2 - c₀
    have hbij : obSum v₀ u c₀ !![0, -d_X; 1, t_X] =
        ∑ p ∈ S, ((u (t_X * p.1.1 + (t_X ^ 2 - 2 * d_X) * p.1.2)).toMul : ℂ)⁻¹ := by
      rw [obSum]
      refine Finset.sum_bij'
        (fun B _ ↦ eM.symm B.1)
        (fun p hp ↦ ⟨eM p, (hmem_Φ p.1 p.2).mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.1).2,
          (Finset.mem_filter.mp hp).2.2⟩⟩)
        (fun B _ ↦ by
          have hm := (hmem_Φ (eM.symm B.1).1 (eM.symm B.1).2).mp
            (by rw [show Φ (eM.symm B.1) = eM (eM.symm B.1) from rfl, eM.apply_symm_apply]; exact B.2)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, hm.2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun B _ ↦ Subtype.ext (eM.apply_symm_apply B.1))
        (fun p _ ↦ eM.symm_apply_apply p)
        (fun B _ ↦ by
          have hB := eM.apply_symm_apply B.1
          change ((u (B.1 * !![0, -d_X; 1, t_X]).trace).toMul : ℂ)⁻¹ = _
          conv_lhs => rw [← hB]
          change ((u (Φ (eM.symm B.1) * !![0, -d_X; 1, t_X]).trace).toMul : ℂ)⁻¹ = _
          rw [htr_Φ (eM.symm B.1).1 (eM.symm B.1).2])
    rw [hbij]
    have hfiber : (∑ p ∈ S, ((u (t_X * p.1.1 + (t_X ^ 2 - 2 * d_X) * p.1.2)).toMul : ℂ)⁻¹) =
        ∑ p₁ ∈ L₁, ∑ _p₂ ∈ Finset.univ.filter (fun p₂ : k × k ↦
            quadNorm t_X d_X p₂.1 p₂.2 = quadNorm t_X d_X p₁.1 p₁.2 - c₀),
          ((u (t_X * p₁.1 + (t_X ^ 2 - 2 * d_X) * p₁.2)).toMul : ℂ)⁻¹ := by
      have hsig := (Finset.sum_sigma L₁
        (fun p₁ ↦ Finset.univ.filter (fun p₂ : k × k ↦
          quadNorm t_X d_X p₂.1 p₂.2 = quadNorm t_X d_X p₁.1 p₁.2 - c₀))
        (fun q ↦ ((u (t_X * q.1.1 + (t_X ^ 2 - 2 * d_X) * q.1.2)).toMul : ℂ)⁻¹))
      refine (Finset.sum_bij'
        (fun (p : (k × k) × (k × k)) _ ↦ (⟨p.1, p.2⟩ : Σ _p₁ : k × k, k × k))
        (fun (q : Σ _p₁ : k × k, k × k) _ ↦ (q.1, q.2))
        (fun p hp ↦ Finset.mem_sigma.mpr ⟨(Finset.mem_filter.mp hp).2.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, (Finset.mem_filter.mp hp).2.2⟩⟩)
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_sigma.mp hq).1, (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2⟩)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).trans hsig
    rw [hfiber]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, quadNorm_fiber_card hirr]
    rw [← Nat.card_eq_fintype_card, New.card_ResField]
    by_cases hq : quadNorm t_X d_X p₁.1 p₁.2 = c₀
    · simp [hq]
    · simp [hq, sub_eq_zero]
  have hsum_L1 : (∑ p₁ ∈ L₁, ((u (t_X * p₁.1 + (t_X ^ 2 - 2 * d_X) * p₁.2)).toMul : ℂ)⁻¹) = 0 := by
    let eL : k ≃ {p₁ : k × k // p₁ ∈ L₁} :=
      { toFun r := ⟨(((t_X ^ 2 - 2 * d_X) - t_X * r) / D, (2 * r - t_X) / D),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            calc 2 * (((t_X ^ 2 - 2 * d_X) - t_X * r) / D) + t_X * ((2 * r - t_X) / D)
                = (t_X ^ 2 - 4 * d_X) / D := by ring
              _ = D / D := rfl
              _ = 1 := div_self hD⟩⟩
        invFun p₁ := t_X * p₁.1.1 + (t_X ^ 2 - 2 * d_X) * p₁.1.2
        left_inv r := by
          calc t_X * (((t_X ^ 2 - 2 * d_X) - t_X * r) / D) +
                (t_X ^ 2 - 2 * d_X) * ((2 * r - t_X) / D)
              = (r * (t_X ^ 2 - 4 * d_X)) / D := by ring
            _ = (r * D) / D := rfl
            _ = r := by rw [mul_div_cancel_right₀ _ hD]
        right_inv p₁ := by
          apply Subtype.ext; have hp := (Finset.mem_filter.mp p₁.2).2
          have h1 : ((t_X ^ 2 - 2 * d_X) - t_X * (t_X * p₁.1.1 + (t_X ^ 2 - 2 * d_X) * p₁.1.2)) =
              p₁.1.1 * (t_X ^ 2 - 4 * d_X) - (t_X ^ 2 - 2 * d_X) * (2 * p₁.1.1 + t_X * p₁.1.2 - 1) := by ring
          have h2 : (2 * (t_X * p₁.1.1 + (t_X ^ 2 - 2 * d_X) * p₁.1.2) - t_X) =
              p₁.1.2 * (t_X ^ 2 - 4 * d_X) + t_X * (2 * p₁.1.1 + t_X * p₁.1.2 - 1) := by ring
          ext
          · change ((t_X ^ 2 - 2 * d_X) - t_X * (t_X * p₁.1.1 + (t_X ^ 2 - 2 * d_X) * p₁.1.2)) / D = p₁.1.1
            rw [h1, hp, sub_self, mul_zero, sub_zero]
            exact mul_div_cancel_right₀ _ hD
          · change (2 * (t_X * p₁.1.1 + (t_X ^ 2 - 2 * d_X) * p₁.1.2) - t_X) / D = p₁.1.2
            rw [h2, hp, sub_self, mul_zero, add_zero]
            exact mul_div_cancel_right₀ _ hD }
    rw [← Finset.sum_coe_sort L₁, ← Fintype.sum_equiv eL (fun r : k ↦ ((u r).toMul : ℂ)⁻¹) _ fun r ↦ by
      have hr : t_X * (eL r).1.1 + (t_X ^ 2 - 2 * d_X) * (eL r).1.2 = r := eL.left_inv r
      change ((u r).toMul : ℂ)⁻¹ = ((u (t_X * (eL r).1.1 + (t_X ^ 2 - 2 * d_X) * (eL r).1.2)).toMul : ℂ)⁻¹
      rw [hr]]
    have heq : (∑ r : k, ((u r).toMul : ℂ)⁻¹) = ∑ r : k, ((u ((-1 : k) * r)).toMul : ℂ) := by
      refine Finset.sum_congr rfl fun r _ ↦ by simp [map_neg, toMul_neg]
    rw [heq]
    exact sum_addChar_mul_eq_zero v₀ u hu (neg_ne_zero.mpr one_ne_zero)
  let E := QuadPair t_X d_X
  let : Field E := quadPairField t_X d_X hirr'
  let : Fintype E := Fintype.ofEquiv (k × k) (quadPairEquivProd t_X d_X).symm
  let : Algebra k E := (quadPairEmbed t_X d_X).toAlgebra
  have hEcard : Fintype.card E = Fintype.card k ^ 2 := by
    rw [Fintype.card_congr (quadPairEquivProd t_X d_X), Fintype.card_prod, sq]
  obtain ⟨b₁, hb₁⟩ := obGL2_exists_root_in_quad hEcard hc₀
  let b₂ : E := 1 - b₁
  have hb₂ : b₂ ^ 2 - b₂ + algebraMap k E c₀ = 0 := by
    dsimp [b₂]; linear_combination hb₁
  have hb_ne : b₁ ≠ b₂ := by
    intro heq
    have h2b : (2 : E) * b₁ = 1 := by linear_combination heq
    by_cases h2k : (2 : k) = 0
    · have h2E : (2 : E) = 0 := by
        calc (2 : E) = algebraMap k E 2 := rfl
          _ = 0 := by rw [h2k, map_zero]
      rw [h2E, zero_mul] at h2b
      exact zero_ne_one h2b
    · have hb_in : b₁ = algebraMap k E (1 / 2) := by
        have h2E : (2 : E) ≠ 0 := fun h ↦ h2k <| RingHom.injective (algebraMap k E) <| by
          calc algebraMap k E 2 = (2 : E) := rfl
            _ = 0 := h
            _ = algebraMap k E 0 := (map_zero _).symm
        apply mul_left_cancel₀ h2E
        rw [h2b, show (2 : E) * algebraMap k E (1 / 2) = algebraMap k E (2 * (1 / 2)) from
          by rw [map_mul]; rfl, mul_div_cancel₀ _ h2k, map_one]
      rw [hb_in, ← map_pow, ← map_sub, ← map_add, ← map_zero (algebraMap k E)] at hb₁
      exact hc₀ (1 / 2) (RingHom.injective (algebraMap k E) hb₁)
  have halg (c : k) : algebraMap k E c = ⟨c, 0⟩ := rfl
  have hroot_mem (b : E) (hb : b ^ 2 - b + algebraMap k E c₀ = 0) :
      (b.fst, b.snd) ∈ L₁ ∧ quadNorm t_X d_X b.fst b.snd = c₀ := by
    have hfst : b.fst ^ 2 - d_X * b.snd ^ 2 - b.fst + c₀ = 0 := by
      have h := congrArg QuadPair.fst hb
      rw [halg, sq] at h
      change (b.fst * b.fst - d_X * b.snd * b.snd) - b.fst + c₀ = 0 at h
      linear_combination h
    have hsnd : b.snd * (2 * b.fst + t_X * b.snd - 1) = 0 := by
      have h := congrArg QuadPair.snd hb
      rw [halg, sq] at h
      change (b.fst * b.snd + b.snd * b.fst + t_X * b.snd * b.snd) - b.snd + 0 = 0 at h
      linear_combination h
    have hsnd_ne : b.snd ≠ 0 := fun h0 ↦ hc₀ b.fst (by rw [h0] at hfst; simpa using hfst)
    have hlin : 2 * b.fst + t_X * b.snd = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hsnd).resolve_left hsnd_ne)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlin⟩, ?_⟩
    dsimp [quadNorm]
    linear_combination -hfst + b.fst * hlin
  have hmem_root {p₁ : k × k} (hp₁ : p₁ ∈ L₁) (hnp : quadNorm t_X d_X p₁.1 p₁.2 = c₀) :
      (⟨p₁.1, p₁.2⟩ : E) ^ 2 - ⟨p₁.1, p₁.2⟩ + algebraMap k E c₀ = 0 := by
    have hlin := (Finset.mem_filter.mp hp₁).2
    dsimp [quadNorm] at hnp
    rw [halg, sq]
    ext
    · change (p₁.1 * p₁.1 - d_X * p₁.2 * p₁.2) - p₁.1 + c₀ = 0
      linear_combination -hnp + p₁.1 * hlin
    · change (p₁.1 * p₁.2 + p₁.2 * p₁.1 + t_X * p₁.2 * p₁.2) - p₁.2 + 0 = 0
      linear_combination p₁.2 * hlin
  let L_roots : Finset (k × k) := L₁.filter fun p₁ ↦ quadNorm t_X d_X p₁.1 p₁.2 = c₀
  have hL_roots_eq : L_roots = {(b₁.fst, b₁.snd), (b₂.fst, b₂.snd)} := by
    ext p₁
    simp only [L_roots, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp₁, hnp⟩
      have hr := hmem_root hp₁ hnp
      have hsub1 : (⟨p₁.1, p₁.2⟩ : E) = b₁ ∨ (⟨p₁.1, p₁.2⟩ : E) = b₂ := by
        have hfac : (⟨p₁.1, p₁.2⟩ - b₁) * (⟨p₁.1, p₁.2⟩ - b₂) = 0 := by
          dsimp [b₂]; linear_combination hr - hb₁
        rcases mul_eq_zero.mp hfac with h | h
        · left; exact sub_eq_zero.mp h
        · right; exact sub_eq_zero.mp h
      rcases hsub1 with h | h
      · left; exact Prod.ext (congrArg QuadPair.fst h) (congrArg QuadPair.snd h)
      · right; exact Prod.ext (congrArg QuadPair.fst h) (congrArg QuadPair.snd h)
    · rintro (rfl | rfl)
      · exact hroot_mem b₁ hb₁
      · exact hroot_mem b₂ hb₂
  have hp_ne : (b₁.fst, b₁.snd) ≠ (b₂.fst, b₂.snd) := fun h ↦ hb_ne (by
    ext; exact congrArg Prod.fst h; exact congrArg Prod.snd h)
  let T₁ : k := t_X * b₁.fst + (t_X ^ 2 - 2 * d_X) * b₁.snd
  let T₂ : k := t_X * b₂.fst + (t_X ^ 2 - 2 * d_X) * b₂.snd
  have hlin1 := (Finset.mem_filter.mp (hroot_mem b₁ hb₁).1).2
  have hnorm1 := (hroot_mem b₁ hb₁).2
  have hb2_eq : b₂.fst = 1 - b₁.fst ∧ b₂.snd = -b₁.snd :=
    ⟨rfl, by change (0 : k) - b₁.snd = -b₁.snd; ring⟩
  have hT_sum : T₁ + T₂ = t_X := by
    dsimp [T₁, T₂]; rw [hb2_eq.1, hb2_eq.2]; ring
  have hT_prod : T₁ * T₂ = c₀ * t_X ^ 2 + (1 - 4 * c₀) * d_X := by
    dsimp [T₁, T₂, quadNorm] at hnorm1 ⊢
    rw [hb2_eq.1, hb2_eq.2]
    linear_combination (t_X ^ 2 - 4 * d_X) * hnorm1 +
      (-t_X ^ 2 * b₁.fst - t_X ^ 3 * b₁.snd + 2 * d_X * b₁.fst + 3 * d_X * t_X * b₁.snd + d_X) *
        hlin1
  have hsplit_sum : obSum v₀ u c₀ !![0, -d_X; 1, t_X] =
      ((v₀.q : ℂ) + 1) * ∑ p₁ ∈ L₁, ((u (t_X * p₁.1 + (t_X ^ 2 - 2 * d_X) * p₁.2)).toMul : ℂ)⁻¹ -
      (v₀.q : ℂ) * ∑ p₁ ∈ L_roots, ((u (t_X * p₁.1 + (t_X ^ 2 - 2 * d_X) * p₁.2)).toMul : ℂ)⁻¹ := by
    rw [hsum_Ob]
    have hsplit_term : ∀ p₁ ∈ L₁,
        (if quadNorm t_X d_X p₁.1 p₁.2 = c₀ then (1 : ℂ) else ((v₀.q : ℂ) + 1)) *
          ((u (t_X * p₁.1 + (t_X ^ 2 - 2 * d_X) * p₁.2)).toMul : ℂ)⁻¹ =
        ((v₀.q : ℂ) + 1) * ((u (t_X * p₁.1 + (t_X ^ 2 - 2 * d_X) * p₁.2)).toMul : ℂ)⁻¹ -
          if quadNorm t_X d_X p₁.1 p₁.2 = c₀ then
            (v₀.q : ℂ) * ((u (t_X * p₁.1 + (t_X ^ 2 - 2 * d_X) * p₁.2)).toMul : ℂ)⁻¹
          else 0 := fun p₁ _ ↦ by by_cases h : quadNorm t_X d_X p₁.1 p₁.2 = c₀ <;> simp [h]; ring
    rw [Finset.sum_congr rfl hsplit_term, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_filter (p := fun p₁ : k × k ↦ quadNorm t_X d_X p₁.1 p₁.2 = c₀), ← Finset.mul_sum]
  rw [hsplit_sum, hsum_L1, mul_zero, zero_sub, hL_roots_eq, Finset.sum_pair hp_ne]
  exact ⟨T₁, T₂, hT_sum, hT_prod, (neg_mul _ _).symm⟩

omit [IsTotallyReal F] in
lemma quad_trace_pair_roots {k E : Type*} [Field k] [CommRing E] [IsDomain E] [Algebra k E]
    (h_inj : Function.Injective (algebraMap k E))
    {c₀ t_X d_X : k} {b y : E}
    (hb : b ^ 2 - b + algebraMap k E c₀ = 0)
    (hy : y ^ 2 - algebraMap k E t_X * y + algebraMap k E d_X = 0)
    {S₁ S₂ : k}
    (hS₁ : b * y + (1 - b) * (algebraMap k E t_X - y) = algebraMap k E S₁)
    (hS₂ : (1 - b) * y + b * (algebraMap k E t_X - y) = algebraMap k E S₂)
    {T₁ T₂ : k} (hTs : T₁ + T₂ = t_X) (hTp : T₁ * T₂ = c₀ * t_X ^ 2 + (1 - 4 * c₀) * d_X) :
    (T₁ = S₁ ∧ T₂ = S₂) ∨ (T₁ = S₂ ∧ T₂ = S₁) := by
  have hS_sum : S₁ + S₂ = t_X := h_inj <| by
    rw [map_add, ← hS₁, ← hS₂]; ring
  have hS_prod : S₁ * S₂ = c₀ * t_X ^ 2 + (1 - 4 * c₀) * d_X := h_inj <| by
    rw [map_mul, ← hS₁, ← hS₂]
    simp only [map_add, map_mul, map_sub, map_one, map_ofNat, map_pow]
    linear_combination (4 * algebraMap k E d_X - algebraMap k E t_X ^ 2) * hb +
      (2 * b - 1) ^ 2 * (-hy)
  have hfac : (T₁ - S₁) * (T₁ - S₂) = 0 := by
    calc (T₁ - S₁) * (T₁ - S₂) = T₁ ^ 2 - (S₁ + S₂) * T₁ + S₁ * S₂ := by ring
      _ = T₁ ^ 2 - (T₁ + T₂) * T₁ + T₁ * T₂ := by rw [hS_sum, hS_prod, ← hTp, ← hTs]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have ht1 : T₁ = S₁ := sub_eq_zero.mp h1
    left; exact ⟨ht1, by linear_combination hTs - hS_sum - ht1⟩
  · have ht2 : T₁ = S₂ := sub_eq_zero.mp h2
    right; exact ⟨ht2, by linear_combination hTs - hS_sum - ht2⟩

end GL2DepthMTestFn

section DivAlgLocalOrder

omit [IsTotallyReal F] in
lemma quatNrd_ne_zero_of_ne_zero (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) {q : D.atFinPlace v₀} (hq : q ≠ 0) :
    quatNrd q ≠ 0 := by
  intro hn
  let a := algebraMap F (New.LocField v₀) D.a
  let b := algebraMap F (New.LocField v₀) D.b
  have ha : a ≠ 0 := (map_ne_zero _).mpr D.ha
  have hb : b ≠ 0 := (map_ne_zero _).mpr D.hb
  rcases q with ⟨q₀, q₁, q₂, q₃⟩
  have hn' : q₀ ^ 2 - a * q₁ ^ 2 = b * (q₂ ^ 2 - a * q₃ ^ 2) := by
    simp [quatNrd] at hn; linear_combination hn
  have hconic : ∃ x y : New.LocField v₀, a * x ^ 2 + b * y ^ 2 = 1 := by
    by_cases hden : q₂ ^ 2 - a * q₃ ^ 2 = 0
    · by_cases h1 : q₁ = 0
      · have h0 : q₀ = 0 := sq_eq_zero_iff.mp (by
          rw [h1, hden, zero_pow two_ne_zero, mul_zero, sub_zero, mul_zero] at hn'; exact hn')
        have h3 : q₃ ≠ 0 := fun h3 ↦ hq (by
          have h2 : q₂ = 0 := sq_eq_zero_iff.mp (by rw [h3] at hden; simpa using hden)
          exact QuaternionAlgebra.ext h0 h1 h2 h3)
        exact ⟨q₂ / (a * q₃), 0, by
          dsimp [a] at ha ⊢; field_simp [ha, h3]
          dsimp [a] at hden; linear_combination hden⟩
      · exact ⟨q₀ / (a * q₁), 0, by
          dsimp [a] at ha ⊢; field_simp [ha, h1]
          dsimp [a, b] at hn' hden; linear_combination hn' + algebraMap F (New.LocField v₀) D.b * hden⟩
    · set D0 := q₂ ^ 2 - a * q₃ ^ 2
      set c := (q₀ * q₂ - a * q₁ * q₃) / D0
      set d := (q₁ * q₂ - q₀ * q₃) / D0
      have hcd : c ^ 2 - a * d ^ 2 = b := by
        dsimp [c, d]; field_simp [hden]
        linear_combination (q₂ ^ 2 - a * q₃ ^ 2) * hn'
      by_cases hc : c = 0
      · have hd : d ≠ 0 := fun hd ↦ hb (by rw [hc, hd] at hcd; simp at hcd; exact hcd.symm)
        exact ⟨(1 + a) / (2 * a), (1 - a) / (2 * a * d), by
          dsimp [a] at ha ⊢; field_simp [ha, hd]
          rw [hc] at hcd; dsimp [a, b] at hcd; linear_combination -(1 - algebraMap F (New.LocField v₀) D.a) ^ 2 * hcd⟩
      · exact ⟨d / c, 1 / c, by field_simp [hc]; linear_combination -hcd⟩
  obtain ⟨x, y, hxy⟩ := hconic
  exact hram ⟨quatSplitOfConic ha hb hxy⟩

def quatInv {D : QuatAlg F} {v₀ : New.FinPlace F} (q : D.atFinPlace v₀) :
    D.atFinPlace v₀ :=
  (quatNrd q)⁻¹ • star q

omit [IsTotallyReal F] in
lemma coe_quat_eq {R : Type*} [CommRing R] {a b : R} (c : R) :
    algebraMap R ℍ[R, a, b] c = ⟨c, 0, 0, 0⟩ := rfl

omit [IsTotallyReal F] in
lemma quat_mul_inv (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) {q : D.atFinPlace v₀} (hq : q ≠ 0) :
    q * quatInv q = 1 := by
  have hn : quatNrd q ≠ 0 := quatNrd_ne_zero_of_ne_zero D v₀ hram hq
  dsimp [quatInv]
  have hqs : q * star q = ⟨quatNrd q, 0, 0, 0⟩ :=
    QuaternionAlgebra.ext (by simp [quatNrd]) (by simp; ring) (by simp; ring) (by simp; ring)
  calc q * ((quatNrd q)⁻¹ • star q)
      = (quatNrd q)⁻¹ • (q * star q) := Algebra.mul_smul_comm _ _ _
    _ = (quatNrd q)⁻¹ • ⟨quatNrd q, 0, 0, 0⟩ := congrArg ((quatNrd q)⁻¹ • ·) hqs
    _ = 1 := QuaternionAlgebra.ext (by simp [inv_mul_cancel₀ hn]) (by simp) (by simp) (by simp)

end DivAlgLocalOrder

end Lib.HilbertGalois.LDM
