module

public import Lib.GaloisRep.Main.LocalConditions
public import Lib.General.LinearAlgebra.MatrixPolynomials
public import Lib.HilbertGalois.Rational.GlueDvrHelpers
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Odd 2D field descent to `GL₂(FractionRing O')`

Conjugates a trace-nondegenerate odd representation `R : Gal(New.Ω/ℚ) →* GL₂(PadicAlgCl ℓ)`
whose traces lie in `j(O')` into `GL₂(FractionRing O')` via a `diag(1, -1)` eigenbasis of `R(c)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Polynomial
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Rational

private lemma exists_conj_diag_involution {k : Type*} [Field k] [CharZero k]
    (A : GL (Fin 2) k) (hsq : A ^ 2 = 1) (hdet : A.val.det = -1) :
    ∃ P : GL (Fin 2) k, P * A * P⁻¹ =
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : k), 0; 0, -1] (by norm_num [Matrix.det_fin_two]) := by
  have htr : A.val.trace = 0 := by
    have hch : A.val * A.val - A.val.trace • A.val + A.val.det • (1 : Matrix (Fin 2) (Fin 2) k) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring
    have hA2 : A.val * A.val = 1 := by rw [← Units.val_mul, ← pow_two, hsq, Units.val_one]
    rw [hA2, hdet] at hch
    have htrA : A.val.trace • A.val = 0 := by
      ext i j
      have hij := congrFun (congrFun hch i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at hij ⊢
      linear_combination -hij
    have hmul := congrArg (· * A⁻¹.val) htrA
    simp only [Matrix.smul_mul, Matrix.zero_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one] at hmul
    simpa using congrFun (congrFun hmul 0) 0
  have hex : ∀ s : k, s = 1 ∨ s = -1 → ∃ v : Fin 2 → k, v ≠ 0 ∧ A.val *ᵥ v = s • v := fun s hs ↦ by
    let B := A.val - s • (1 : Matrix (Fin 2) (Fin 2) k)
    have hdet_s : B.det = 0 := by
      rw [Matrix.det_fin_two]
      simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, sub_zero]
      have h1 : A.val 0 0 + A.val 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
      have h2 : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = -1 := by rwa [Matrix.det_fin_two] at hdet
      rcases hs with rfl | rfl
      · linear_combination h2 - h1
      · linear_combination h2 + h1
    have hrow : ∃ v : Fin 2 → k, v ≠ 0 ∧ B *ᵥ v = 0 := by
      by_cases h00 : B 0 0 = 0 ∧ B 0 1 = 0
      · by_cases h10 : B 1 0 = 0
        · refine ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00.1, h00.2, h10]
        · refine ⟨![-B 1 1, B 1 0], fun h ↦ h10 (congrFun h 1), ?_⟩
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00.1, h00.2]; ring
      · refine ⟨![-B 0 1, B 0 0], fun h ↦ h00 ⟨congrFun h 1, neg_eq_zero.mp (congrFun h 0)⟩, ?_⟩
        ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.zero_apply]
          change B 1 0 * (-B 0 1) + B 1 1 * B 0 0 = 0
          rw [Matrix.det_fin_two] at hdet_s; linear_combination hdet_s
    obtain ⟨v, hv0, hBv⟩ := hrow
    exact ⟨v, hv0, sub_eq_zero.mp (by simpa [B, Matrix.sub_mulVec, Matrix.smul_mulVec] using hBv)⟩
  obtain ⟨v₁, hv₁0, hv₁⟩ := hex 1 (Or.inl rfl)
  obtain ⟨v₂, hv₂0, hv₂⟩ := hex (-1) (Or.inr rfl)
  let Qmat : Matrix (Fin 2) (Fin 2) k := !![v₁ 0, v₂ 0; v₁ 1, v₂ 1]
  have hdetQ : Qmat.det ≠ 0 := by
    intro hd
    have hcol : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 = 0 := by
      simpa [Qmat, Matrix.det_fin_two, mul_comm] using hd
    have hlin : ∃ c : k, v₂ = c • v₁ := by
      rcases eq_or_ne (v₁ 0) 0 with h0 | h0
      · have h1 : v₁ 1 ≠ 0 := fun h1 ↦ hv₁0 (by ext i; fin_cases i <;> assumption)
        have hv20 : v₂ 0 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp (by simpa [h0] using hcol))).resolve_right h1
        exact ⟨v₂ 1 / v₁ 1, by ext i; fin_cases i <;> simp [h0, hv20, div_mul_cancel₀ _ h1]⟩
      · exact ⟨v₂ 0 / v₁ 0, by
          ext i; fin_cases i
          · simp [div_mul_cancel₀ _ h0]
          · change v₂ 1 = (v₂ 0 / v₁ 0) * v₁ 1
            rw [div_mul_eq_mul_div, eq_comm, div_eq_iff h0]; linear_combination -hcol⟩
    obtain ⟨c, rfl⟩ := hlin
    have h1 : A.val *ᵥ (c • v₁) = c • v₁ := by rw [Matrix.mulVec_smul, hv₁, one_smul]
    have h2 : c • v₁ = -(c • v₁) := by simpa [neg_one_smul] using h1.symm.trans hv₂
    have h3 : (2 : k) • (c • v₁) = 0 := by
      ext i; have hi := congrFun h2 i
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linear_combination hi
    exact hv₂0 ((smul_eq_zero.mp h3).resolve_left two_ne_zero)
  let Q : GL (Fin 2) k := Matrix.GeneralLinearGroup.mkOfDetNeZero Qmat hdetQ
  refine ⟨Q⁻¹, Units.ext ?_⟩
  have hQval : Q.val = Qmat := rfl
  have hAQ : A.val * Q.val = Q.val * !![(1 : k), 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j
    · simpa [hQval, Qmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv₁ 0
    · simpa [hQval, Qmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv₂ 0
    · simpa [hQval, Qmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv₁ 1
    · simpa [hQval, Qmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv₂ 1
  change Q⁻¹.val * A.val * Q.val = !![(1 : k), 0; 0, -1]
  rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]

/-- Odd 2D descent to `GL₂(FractionRing O')` via `diag(1, -1)` eigenbasis of `R(c)`. -/
theorem exists_field_descent_of_odd {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    (R : New.GalRep ℓ ℚ (Fin 2)) (hR_nd : New.IsTraceNondeg R)
    (htr : ∀ g : Gal(New.Ω/ℚ), ∃ t : O', (R g).val.trace = j t)
    (hodd : ∃ c : Gal(New.Ω/ℚ), c ^ 2 = 1 ∧ (R c).val.det = -1) :
    ∃ (R_K : Gal(New.Ω/ℚ) →* GL (Fin 2) (FractionRing O')) (P : GL (Fin 2) (PadicAlgCl ℓ)),
      ∀ g : Gal(New.Ω/ℚ), Matrix.GeneralLinearGroup.map (padicFracHom j) (R_K g) = P * R g * P⁻¹ := by
  let K' := FractionRing O'
  let jK : K' →+* PadicAlgCl ℓ := padicFracHom j
  have hjK_inj : Function.Injective jK := jK.injective
  have hjK_coe : ∀ x : O', jK (algebraMap O' K' x) = j x := fun x ↦
    IsFractionRing.lift_algebraMap (padicAlgHom_injective j) x
  obtain ⟨c, hc2, hcdet⟩ := hodd
  obtain ⟨P₁, hP₁⟩ := exists_conj_diag_involution (R c) (by rw [← map_pow, hc2, map_one]) hcdet
  let R₁ : Gal(New.Ω/ℚ) →* GL (Fin 2) (PadicAlgCl ℓ) := (MulAut.conj P₁).toMonoidHom.comp R
  have hR₁_c_val : (R₁ c).val = !![(1 : PadicAlgCl ℓ), 0; 0, -1] := congrArg Units.val hP₁
  have hR₁_nd : New.IsTraceNondeg R₁ := by
    intro x hx htr_x
    have hy_span : P₁⁻¹.val * x * P₁.val ∈
        Submodule.span (PadicAlgCl ℓ) (Set.range fun g : Gal(New.Ω/ℚ) ↦ (R g).val) := by
      refine Submodule.span_induction (p := fun z _ ↦ P₁⁻¹.val * z * P₁.val ∈
          Submodule.span (PadicAlgCl ℓ) (Set.range fun g : Gal(New.Ω/ℚ) ↦ (R g).val))
        (fun z hz ↦ ?_) (by simp) (fun a b _ _ ha hb ↦ by
          rw [mul_add, add_mul]; exact Submodule.add_mem _ ha hb)
        (fun s a _ ha ↦ by
          rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ s ha) hx
      obtain ⟨g, rfl⟩ := hz
      refine Submodule.subset_span ⟨g, ?_⟩
      change (R g).val = P₁⁻¹.val * (P₁ * R g * P₁⁻¹).val * P₁.val
      simp only [Units.val_mul, ← Matrix.mul_assoc]
      rw [← Units.val_mul P₁⁻¹, inv_mul_cancel, Units.val_one, Matrix.one_mul,
        Matrix.mul_assoc, ← Units.val_mul P₁⁻¹, inv_mul_cancel, Units.val_one, Matrix.mul_one]
    have hy0 : P₁⁻¹.val * x * P₁.val = 0 := hR_nd _ hy_span fun g ↦ by
      have h2 : P₁⁻¹.val * x * P₁.val * (R g).val = P₁⁻¹.val * (x * (R₁ g).val) * P₁.val := by
        change P₁⁻¹.val * x * P₁.val * (R g).val = P₁⁻¹.val * (x * (P₁ * R g * P₁⁻¹).val) * P₁.val
        simp only [Units.val_mul, Matrix.mul_assoc]
        congr 3; rw [← Units.val_mul P₁⁻¹, inv_mul_cancel, Units.val_one, Matrix.mul_one]
      rw [h2, Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
      exact htr_x g
    have h3 := congrArg (fun M ↦ P₁.val * M * P₁⁻¹.val) hy0
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h3
    calc x = (P₁.val * P₁⁻¹.val) * x * (P₁.val * P₁⁻¹.val) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_one]
      _ = P₁.val * (P₁⁻¹.val * x * P₁.val) * P₁⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = 0 := h3
  have htr₁ : ∀ g, ∃ t : K', (R₁ g).val.trace = jK t := fun g ↦ by
    obtain ⟨t, ht⟩ := htr g
    refine ⟨algebraMap O' K' t, ?_⟩
    rw [hjK_coe, ← ht]; simp only [R₁, MulAut.conj_apply, MonoidHom.coe_comp, Function.comp_apply,
      MulEquiv.coe_toMonoidHom, Units.val_mul]; rw [Matrix.trace_mul_cycle]; simp
  have hdiag_mem : ∀ g, (∃ a : K', (R₁ g).val 0 0 = jK a) ∧ (∃ d : K', (R₁ g).val 1 1 = jK d) := fun g ↦ by
    obtain ⟨t₁, ht₁⟩ := htr₁ g; obtain ⟨t₂, ht₂⟩ := htr₁ (c * g)
    have he1 : (R₁ g).val 0 0 + (R₁ g).val 1 1 = jK t₁ := by simpa [Matrix.trace, Fin.sum_univ_two] using ht₁
    have he2 : (R₁ g).val 0 0 - (R₁ g).val 1 1 = jK t₂ := by
      have : (R₁ (c * g)).val = (R₁ c).val * (R₁ g).val := by simp [map_mul]
      rw [this, hR₁_c_val] at ht₂
      simpa [Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        sub_eq_add_neg] using ht₂
    refine ⟨⟨(t₁ + t₂) / 2, ?_⟩, ⟨(t₁ - t₂) / 2, ?_⟩⟩
    · rw [map_div₀, map_add, map_ofNat, eq_div_iff two_ne_zero]; linear_combination he1 + he2
    · rw [map_div₀, map_sub, map_ofNat, eq_div_iff two_ne_zero]; linear_combination he1 - he2
  have hprod_mem : ∀ g h, ∃ x : K', (R₁ g).val 0 1 * (R₁ h).val 1 0 = jK x := fun g h ↦ by
    obtain ⟨a, ha⟩ := (hdiag_mem g).1; obtain ⟨b, hb⟩ := (hdiag_mem h).1
    obtain ⟨ab, hab⟩ := (hdiag_mem (g * h)).1
    refine ⟨ab - a * b, ?_⟩
    have hm : (R₁ (g * h)).val 0 0 = (R₁ g).val 0 0 * (R₁ h).val 0 0 + (R₁ g).val 0 1 * (R₁ h).val 1 0 := by
      simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [map_sub, map_mul, ← ha, ← hb, ← hab, hm]; ring
  have hdesc : ∃ P₂ : GL (Fin 2) (PadicAlgCl ℓ), ∀ g i m,
      ∃ x : K', (P₂ * R₁ g * P₂⁻¹).val i m = jK x := by
    by_cases h01 : ∃ g₀, (R₁ g₀).val 0 1 ≠ 0
    · obtain ⟨g₀, hg₀⟩ := h01
      let D : GL (Fin 2) (PadicAlgCl ℓ) :=
        Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : PadicAlgCl ℓ), 0; 0, (R₁ g₀).val 0 1]
          (by simpa [Matrix.det_fin_two] using hg₀)
      have hD_val : D.val = !![(1 : PadicAlgCl ℓ), 0; 0, (R₁ g₀).val 0 1] := rfl
      have h10_ne : ∃ h₀, (R₁ h₀).val 1 0 ≠ 0 := by
        by_contra hall; push Not at hall
        let x : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ) := !![0, (R₁ g₀).val 0 1; 0, 0]
        have hx_span : x ∈ Submodule.span (PadicAlgCl ℓ) (Set.range fun g : Gal(New.Ω/ℚ) ↦ (R₁ g).val) := by
          have hmem : ∀ g, (R₁ g).val ∈ Submodule.span (PadicAlgCl ℓ) (Set.range fun g : Gal(New.Ω/ℚ) ↦ (R₁ g).val) :=
            fun g ↦ Submodule.subset_span ⟨g, rfl⟩
          have h1 : x = (1 / 4 : PadicAlgCl ℓ) • ((R₁ g₀).val - (R₁ (g₀ * c)).val +
              (R₁ (c * g₀)).val - (R₁ (c * g₀ * c)).val) := by
            ext i m; fin_cases i <;> fin_cases m <;> dsimp
            all_goals simp [x, map_mul, hR₁_c_val, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
            ring
          rw [h1]
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _
            (Submodule.sub_mem _ (hmem _) (hmem _)) (hmem _)) (hmem _))
        have hx0 : x = 0 := hR₁_nd x hx_span fun h ↦ by
          simp [x, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hall h]
        exact hg₀ (by simpa [x] using congrFun (congrFun hx0 0) 1)
      obtain ⟨h₀, hh₀⟩ := h10_ne
      obtain ⟨c0, hc0⟩ := hprod_mem g₀ h₀
      have hc0_ne : c0 ≠ 0 := fun h ↦ mul_ne_zero hg₀ hh₀ (by rw [hc0, h, map_zero])
      refine ⟨D, fun g i m ↦ ?_⟩
      have hD_inv : D⁻¹.val = !![(1 : PadicAlgCl ℓ), 0; 0, ((R₁ g₀).val 0 1)⁻¹] := by
        have hmul : D.val * !![(1 : PadicAlgCl ℓ), 0; 0, ((R₁ g₀).val 0 1)⁻¹] = 1 := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [hD_val, hg₀]
        have := congrArg (D⁻¹.val * ·) hmul
        simpa [← Matrix.mul_assoc] using this.symm
      fin_cases i <;> fin_cases m
      · obtain ⟨a, ha⟩ := (hdiag_mem g).1
        refine ⟨a, ?_⟩
        change (D * R₁ g * D⁻¹).val 0 0 = jK a
        simp [hD_val, hD_inv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ha]
      · obtain ⟨p, hp⟩ := hprod_mem g h₀
        refine ⟨p / c0, ?_⟩
        change (D * R₁ g * D⁻¹).val 0 1 = jK (p / c0)
        have hent : (D * R₁ g * D⁻¹).val 0 1 = (R₁ g).val 0 1 * ((R₁ g₀).val 0 1)⁻¹ := by
          simp [Units.val_mul, hD_val, hD_inv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        rw [hent, map_div₀, ← hp, ← hc0]; field_simp [hg₀, hh₀]
      · obtain ⟨q, hq⟩ := hprod_mem g₀ g
        refine ⟨q, ?_⟩
        change (D * R₁ g * D⁻¹).val 1 0 = jK q
        have hent : (D * R₁ g * D⁻¹).val 1 0 = (R₁ g₀).val 0 1 * (R₁ g).val 1 0 := by
          simp [Units.val_mul, hD_val, hD_inv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        rw [hent, hq]
      · obtain ⟨d', hd'⟩ := (hdiag_mem g).2
        refine ⟨d', ?_⟩
        change (D * R₁ g * D⁻¹).val 1 1 = jK d'
        have hent : (D * R₁ g * D⁻¹).val 1 1 = (R₁ g₀).val 0 1 * (R₁ g).val 1 1 * ((R₁ g₀).val 0 1)⁻¹ := by
          simp [Units.val_mul, hD_val, hD_inv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        rw [hent, mul_comm ((R₁ g₀).val 0 1), mul_assoc, mul_inv_cancel₀ hg₀, mul_one, hd']
    · push Not at h01
      have h10 : ∀ h, (R₁ h).val 1 0 = 0 := by
        intro h₀; by_contra hh₀
        let x : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ) := !![0, 0; (R₁ h₀).val 1 0, 0]
        have hx_span : x ∈ Submodule.span (PadicAlgCl ℓ) (Set.range fun g : Gal(New.Ω/ℚ) ↦ (R₁ g).val) := by
          have hmem : ∀ g, (R₁ g).val ∈ Submodule.span (PadicAlgCl ℓ) (Set.range fun g : Gal(New.Ω/ℚ) ↦ (R₁ g).val) :=
            fun g ↦ Submodule.subset_span ⟨g, rfl⟩
          have h1 : x = (1 / 4 : PadicAlgCl ℓ) • ((R₁ h₀).val + (R₁ (h₀ * c)).val -
              (R₁ (c * h₀)).val - (R₁ (c * h₀ * c)).val) := by
            ext i m; fin_cases i <;> fin_cases m <;> dsimp
            all_goals simp [x, map_mul, hR₁_c_val, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
            ring
          rw [h1]
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _
            (Submodule.add_mem _ (hmem _) (hmem _)) (hmem _)) (hmem _))
        have hx0 : x = 0 := hR₁_nd x hx_span fun g ↦ by
          simp [x, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h01 g]
        exact hh₀ (by simpa [x] using congrFun (congrFun hx0 1) 0)
      refine ⟨1, fun g i m ↦ ?_⟩
      fin_cases i <;> fin_cases m
      · simpa using (hdiag_mem g).1
      · exact ⟨0, by simp [h01 g]⟩
      · exact ⟨0, by simp [h10 g]⟩
      · simpa using (hdiag_mem g).2
  obtain ⟨P₂, hP₂⟩ := hdesc
  let P := P₂ * P₁
  have hP_mem : ∀ g i m, ∃ x : K', (P * R g * P⁻¹).val i m = jK x := fun g i m ↦ by
    have : P * R g * P⁻¹ = P₂ * R₁ g * P₂⁻¹ := by simp [P, R₁, MulAut.conj_apply, mul_assoc]
    rw [this]; exact hP₂ g i m
  let M_K : Gal(New.Ω/ℚ) → Matrix (Fin 2) (Fin 2) K' := fun g i m ↦ (hP_mem g i m).choose
  have hM_map : ∀ g, (M_K g).map jK = (P * R g * P⁻¹).val := fun g ↦ by
    ext i m; exact (hP_mem g i m).choose_spec.symm
  have hM_det : ∀ g, (M_K g).det ≠ 0 := fun g h0 ↦
    (P * R g * P⁻¹).det.ne_zero (by
      change (P * R g * P⁻¹).val.det = 0
      rw [← hM_map g, Matrix.det_fin_two, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
        Matrix.map_apply, ← map_mul, ← map_mul, ← map_sub, ← Matrix.det_fin_two, h0, map_zero])
  let R_K : Gal(New.Ω/ℚ) →* GL (Fin 2) K' :=
    { toFun := fun g ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero (M_K g) (hM_det g)
      map_one' := Units.ext (Matrix.ext fun i m ↦ hjK_inj (by
        change (M_K 1).map jK i m = jK ((1 : Matrix (Fin 2) (Fin 2) K') i m)
        rw [hM_map 1]
        have h1 : (P * R 1 * P⁻¹).val = 1 := by simp
        rw [h1]; by_cases h : i = m <;> simp [h, Matrix.one_apply]))
      map_mul' := fun g h ↦ Units.ext (Matrix.ext fun i m ↦ hjK_inj (by
        change (M_K (g * h)).map jK i m = ((M_K g * M_K h).map jK) i m
        rw [Matrix.map_mul, hM_map, hM_map, hM_map]; simp [map_mul, mul_assoc])) }
  exact ⟨R_K, P, fun g ↦ Units.ext (hM_map g)⟩

end Lib.HilbertGalois.Rational
