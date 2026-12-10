module

public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
public import Lib.General.Algebra.AdicCompletion
import Lib.HilbertGalois.Rational.GlueDvrHelpers
import Lib.HilbertGalois.Rational.GlueSemisimple
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Descent of `IsOrdinaryBasisAt` across decomposition groups

Proves `isOrdinaryBasisAt_of_semisimp_conj_aux`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial
  Lib.BrumerStark
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Rational

private lemma subgroup_union_eq_left_or_right {G : Type*} [Group G] (H₁ H₂ : Subgroup G)
    (h : ∀ g : G, g ∈ H₁ ∨ g ∈ H₂) : (∀ g : G, g ∈ H₁) ∨ (∀ g : G, g ∈ H₂) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := hnot
  have hg₁_in : g₁ ∈ H₂ := (h g₁).resolve_left hg₁
  have hg₂_in : g₂ ∈ H₁ := (h g₂).resolve_right hg₂
  rcases h (g₁ * g₂) with h12 | h12
  · exact hg₁ (by simpa using H₁.mul_mem h12 (H₁.inv_mem hg₂_in))
  · exact hg₂ (by simpa using H₂.mul_mem (H₂.inv_mem hg₁_in) h12)

private lemma charpoly_map_fin_two {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix (Fin 2) (Fin 2) R) :
    (M.map f).charpoly = M.charpoly.map f := by
  rw [charpoly_fin_two, charpoly_fin_two]
  simp [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

/-- Descent of `IsOrdinaryBasisAt` across `decompGroup Gal(New.Ω/ℚ) A ≤ K.fixingSubgroup`. -/
theorem isOrdinaryBasisAt_of_semisimp_conj_aux {ℓ : ℕ} [New.ThePrime ℓ]
    {K : IntermediateField ℚ New.Ω} [NumberField K]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (A : ValuationSubring New.Ω) (_hA : New.IsPlaceOver A v)
    (hdec : New.decompGroup Gal(New.Ω/ℚ) A ≤ K.fixingSubgroup) (u : O')
    {ρ : Gal(New.Ω/ℚ) →* GL (Fin 2) O'} {ρ₀ : Gal(New.Ω/K) →* GL (Fin 2) O'}
    (hconj :
      (∃ P : GL (Fin 2) (PadicAlgCl ℓ), ∀ g : K.fixingSubgroup,
        Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) =
          P * Matrix.GeneralLinearGroup.map j.toRingHom (ρ₀ (K.fixingSubgroupEquiv g)) * P⁻¹) ∨
      ((∀ g : K.fixingSubgroup,
          (ρ g.val : Matrix (Fin 2) (Fin 2) O').charpoly =
            (ρ₀ (K.fixingSubgroupEquiv g) : Matrix (Fin 2) (Fin 2) O').charpoly) ∧
        ∃ Q : GL (Fin 2) (PadicAlgCl ℓ), ∀ g : K.fixingSubgroup,
          (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) * Q⁻¹).val 1 0 = 0 ∧
          (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) * Q⁻¹).val 0 1 = 0))
    (hord : ∃ M₀ : GL (Fin 2) (FractionRing O'),
      IsOrdinaryBasisAt ρ₀ A (Ideal.absNorm v.asIdeal) u M₀) :
    ∃ M : GL (Fin 2) (FractionRing O'),
      IsOrdinaryBasisAt ρ A (Ideal.absNorm v.asIdeal) u M := by
  classical
  let K' := FractionRing O'
  let jK : K' →+* PadicAlgCl ℓ := padicFracHom j
  let : Algebra K' (PadicAlgCl ℓ) := jK.toAlgebra
  have hjK_coe : ∀ x : O', jK (algebraMap O' K' x) = j x := fun x ↦
    IsFractionRing.lift_algebraMap (padicAlgHom_injective j) x
  obtain ⟨M₀, hM₀⟩ := hord
  let liftD : New.decompGroup Gal(New.Ω/ℚ) A →* New.decompGroup Gal(New.Ω/K) A :=
    { toFun := fun g ↦ ⟨K.fixingSubgroupEquiv ⟨g.val, hdec g.2⟩, g.2⟩
      map_one' := Subtype.ext (map_one K.fixingSubgroupEquiv)
      map_mul' := fun a b ↦
        Subtype.ext (map_mul K.fixingSubgroupEquiv ⟨a.val, hdec a.2⟩ ⟨b.val, hdec b.2⟩) }
  let η : New.decompGroup Gal(New.Ω/ℚ) A → K' :=
    fun g ↦ conjByGL M₀ (repMatrixK ρ₀ (liftD g).val) 1 1
  have hη_mul : ∀ a b : New.decompGroup Gal(New.Ω/ℚ) A, η (a * b) = η a * η b := fun a b ↦ by
    have ha := (hM₀ (liftD a).val (liftD a).2).1
    have hmul : conjByGL M₀ (repMatrixK ρ₀ (liftD (a * b)).val) =
        conjByGL M₀ (repMatrixK ρ₀ (liftD a).val) * conjByGL M₀ (repMatrixK ρ₀ (liftD b).val) := by
      rw [map_mul liftD, Subgroup.coe_mul]
      simp only [conjByGL, repMatrixK, map_mul, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc]
      congr 1; congr 1
      rw [← Matrix.mul_assoc (M₀ : Matrix (Fin 2) (Fin 2) K'), ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.one_mul]
    simp only [η, hmul, Matrix.mul_apply, Fin.sum_univ_two, ha, zero_mul, zero_add]
  have hη_one : η 1 = 1 := by simp [η, conjByGL, repMatrixK]
  have hη_ne : ∀ g, η g ≠ 0 := fun g h0 ↦ by
    have := hη_mul g g⁻¹; rw [mul_inv_cancel, hη_one, h0, zero_mul] at this; exact one_ne_zero this
  have hmap_rep : ∀ (g : Gal(New.Ω/ℚ)),
      (repMatrixK ρ g).map jK = (Matrix.GeneralLinearGroup.map j.toRingHom (ρ g)).val := fun g ↦ by
    ext a b; exact hjK_coe _
  have hmap_rep0 : ∀ (g : Gal(New.Ω/K)),
      (repMatrixK ρ₀ g).map jK = (Matrix.GeneralLinearGroup.map j.toRingHom (ρ₀ g)).val := fun g ↦ by
    ext a b; exact hjK_coe _
  have hex_w : ∃ w : Fin 2 → PadicAlgCl ℓ, w ≠ 0 ∧ ∀ g : New.decompGroup Gal(New.Ω/ℚ) A,
      ((repMatrixK ρ g.val).map jK)ᵀ *ᵥ w = jK (η g) • w := by
    rcases hconj with ⟨P, hP⟩ | ⟨hchar, Q, hQ⟩
    · let M₀J : GL (Fin 2) (PadicAlgCl ℓ) := Matrix.GeneralLinearGroup.map jK M₀
      let Rmat : GL (Fin 2) (PadicAlgCl ℓ) := M₀J⁻¹ * P⁻¹
      let w : Fin 2 → PadicAlgCl ℓ := Rmat.val ᵀ *ᵥ ![0, 1]
      have hw0 : w ≠ 0 := fun h ↦ by
        have h2 := congrArg ((Rmat⁻¹).val ᵀ *ᵥ ·) h
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
        exact one_ne_zero (congrFun h2 1)
      refine ⟨w, hw0, fun g ↦ ?_⟩
      have hconj_g : Rmat.val * ((repMatrixK ρ g.val).map jK) * Rmat⁻¹.val =
          (conjByGL M₀ (repMatrixK ρ₀ (liftD g).val)).map jK := by
        rw [hmap_rep, hP ⟨g.val, hdec g.2⟩]
        simp only [Rmat, M₀J, conjByGL, Matrix.map_mul, hmap_rep0, Units.val_mul,
          liftD, MonoidHom.coe_mk, OneHom.coe_mk, mul_inv_rev]
        simp only [Matrix.mul_assoc, ← Units.val_mul]
        simp [mul_assoc]
      have hrow : ((conjByGL M₀ (repMatrixK ρ₀ (liftD g).val)).map jK)ᵀ *ᵥ ![0, 1] =
          jK (η g) • ![0, 1] := by
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, (hM₀ (liftD g).val (liftD g).2).1, η]
      have hstep : Rmat⁻¹.val ᵀ *ᵥ (((repMatrixK ρ g.val).map jK)ᵀ *ᵥ w) =
          jK (η g) • ![0, 1] := by
        dsimp [w]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          ← Matrix.transpose_mul, ← Matrix.mul_assoc, hconj_g, hrow]
      have := congrArg (Rmat.val ᵀ *ᵥ ·) hstep
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_smul] at this
      exact this
    · let d0 : New.decompGroup Gal(New.Ω/ℚ) A → PadicAlgCl ℓ :=
        fun g ↦ (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) * Q⁻¹).val 0 0
      let d1 : New.decompGroup Gal(New.Ω/ℚ) A → PadicAlgCl ℓ :=
        fun g ↦ (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) * Q⁻¹).val 1 1
      have hd0_mul : ∀ a b, d0 (a * b) = d0 a * d0 b := fun a b ↦ by
        have h1 : Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ (a * b).val) * Q⁻¹ =
            (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ a.val) * Q⁻¹) *
            (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ b.val) * Q⁻¹) := by
          simp only [Subgroup.coe_mul, map_mul]; group
        have ha2 : (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ a.val) * Q⁻¹).val 0 1 = 0 :=
          (hQ ⟨a.val, hdec a.2⟩).2
        dsimp only [d0]; rw [h1, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha2, zero_mul, add_zero]
      have hd1_mul : ∀ a b, d1 (a * b) = d1 a * d1 b := fun a b ↦ by
        have h1 : Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ (a * b).val) * Q⁻¹ =
            (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ a.val) * Q⁻¹) *
            (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ b.val) * Q⁻¹) := by
          simp only [Subgroup.coe_mul, map_mul]; group
        have ha1 : (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ a.val) * Q⁻¹).val 1 0 = 0 :=
          (hQ ⟨a.val, hdec a.2⟩).1
        dsimp only [d1]; rw [h1, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha1, zero_mul, zero_add]
      let H₁ : Subgroup (New.decompGroup Gal(New.Ω/ℚ) A) :=
        { carrier := {g | d0 g = jK (η g)}
          one_mem' := by simp [d0, hη_one]
          mul_mem' := fun {a b} ha hb ↦ by
            change d0 (a * b) = jK (η (a * b)); rw [hd0_mul, hη_mul, map_mul, ha, hb]
          inv_mem' := fun {a} ha ↦ by
            change d0 a⁻¹ = jK (η a⁻¹)
            have h1 : d0 a * d0 a⁻¹ = 1 := by rw [← hd0_mul, mul_inv_cancel]; simp [d0]
            have h2 : jK (η a) * jK (η a⁻¹) = 1 := by rw [← map_mul, ← hη_mul, mul_inv_cancel, hη_one, map_one]
            rw [show d0 a = jK (η a) from ha] at h1
            exact mul_left_cancel₀ (map_ne_zero_iff jK jK.injective |>.mpr (hη_ne a)) (h1.trans h2.symm) }
      let H₂ : Subgroup (New.decompGroup Gal(New.Ω/ℚ) A) :=
        { carrier := {g | d1 g = jK (η g)}
          one_mem' := by simp [d1, hη_one]
          mul_mem' := fun {a b} ha hb ↦ by
            change d1 (a * b) = jK (η (a * b)); rw [hd1_mul, hη_mul, map_mul, ha, hb]
          inv_mem' := fun {a} ha ↦ by
            change d1 a⁻¹ = jK (η a⁻¹)
            have h1 : d1 a * d1 a⁻¹ = 1 := by rw [← hd1_mul, mul_inv_cancel]; simp [d1]
            have h2 : jK (η a) * jK (η a⁻¹) = 1 := by rw [← map_mul, ← hη_mul, mul_inv_cancel, hη_one, map_one]
            rw [show d1 a = jK (η a) from ha] at h1
            exact mul_left_cancel₀ (map_ne_zero_iff jK jK.injective |>.mpr (hη_ne a)) (h1.trans h2.symm) }
      have hcover : ∀ g : New.decompGroup Gal(New.Ω/ℚ) A, g ∈ H₁ ∨ g ∈ H₂ := fun g ↦ by
        have hcp : (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) * Q⁻¹).val.charpoly =
            ((conjByGL M₀ (repMatrixK ρ₀ (liftD g).val)).map jK).charpoly := by
          rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj,
            ← hmap_rep, charpoly_map_fin_two, charpoly_map_fin_two]
          have hc1 : (repMatrixK ρ g.val).charpoly =
              ((ρ g.val : Matrix (Fin 2) (Fin 2) O').charpoly).map (algebraMap O' K') := by
            rw [repMatrixK, charpoly_map_fin_two]
          have hc2 : (conjByGL M₀ (repMatrixK ρ₀ (liftD g).val)).charpoly =
              ((ρ₀ (liftD g).val : Matrix (Fin 2) (Fin 2) O').charpoly).map (algebraMap O' K') := by
            rw [conjByGL, Matrix.coe_units_inv, Matrix.charpoly_units_conj', repMatrixK, charpoly_map_fin_two]
          rw [hc1, hc2, hchar ⟨g.val, hdec g.2⟩]; rfl
        have heval := congrArg (Polynomial.eval (jK (η g))) hcp
        rw [charpoly_fin_two, charpoly_fin_two] at heval
        have hdiag_g := hQ ⟨g.val, hdec g.2⟩
        have hL : Polynomial.eval (jK (η g))
            (X ^ 2 - C (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) * Q⁻¹).val.trace * X +
              C (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) * Q⁻¹).val.det) =
            (jK (η g) - d0 g) * (jK (η g) - d1 g) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.det_fin_two, Fin.sum_univ_two,
            hdiag_g.1, hdiag_g.2, mul_zero, sub_zero, eval_add, eval_sub, eval_pow, eval_mul,
            eval_X, eval_C, d0, d1]
          ring
        have hR : Polynomial.eval (jK (η g))
            (X ^ 2 - C ((conjByGL M₀ (repMatrixK ρ₀ (liftD g).val)).map jK).trace * X +
              C ((conjByGL M₀ (repMatrixK ρ₀ (liftD g).val)).map jK).det) = 0 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.det_fin_two, Fin.sum_univ_two,
            Matrix.map_apply, (hM₀ (liftD g).val (liftD g).2).1, map_zero, mul_zero, sub_zero,
            eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, η]
          ring
        rw [hL, hR] at heval
        rcases mul_eq_zero.mp heval with h0 | h1
        · exact Or.inl (sub_eq_zero.mp h0).symm
        · exact Or.inr (sub_eq_zero.mp h1).symm
      rcases subgroup_union_eq_left_or_right H₁ H₂ hcover with hall | hall
      · refine ⟨Q.val ᵀ *ᵥ ![1, 0], fun h ↦ ?_, fun g ↦ ?_⟩
        · have h2 := congrArg ((Q⁻¹).val ᵀ *ᵥ ·) h
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel,
            Units.val_one, Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
          exact one_ne_zero (congrFun h2 0)
        · have h1 : (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) * Q⁻¹).val ᵀ *ᵥ ![1, 0] =
              jK (η g) • ![1, 0] := by
            ext i; fin_cases i
            · dsimp; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
              exact hall g
            · dsimp; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
              exact (hQ ⟨g.val, hdec g.2⟩).2
          have h2 := congrArg (Q.val ᵀ *ᵥ ·) h1
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mulVec_smul] at h2
          have h3 : (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) * Q⁻¹).val * Q.val =
              Q.val * (repMatrixK ρ g.val).map jK := by
            rw [hmap_rep]; simp [Units.val_mul, mul_assoc]
          rw [h3, Matrix.transpose_mul, ← Matrix.mulVec_mulVec] at h2; exact h2
      · refine ⟨Q.val ᵀ *ᵥ ![0, 1], fun h ↦ ?_, fun g ↦ ?_⟩
        · have h2 := congrArg ((Q⁻¹).val ᵀ *ᵥ ·) h
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel,
            Units.val_one, Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
          exact one_ne_zero (congrFun h2 1)
        · have h1 : (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) * Q⁻¹).val ᵀ *ᵥ ![0, 1] =
              jK (η g) • ![0, 1] := by
            ext i; fin_cases i
            · dsimp; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_add]
              exact (hQ ⟨g.val, hdec g.2⟩).1
            · dsimp; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_add]
              exact hall g
          have h2 := congrArg (Q.val ᵀ *ᵥ ·) h1
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mulVec_smul] at h2
          have h3 : (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) * Q⁻¹).val * Q.val =
              Q.val * (repMatrixK ρ g.val).map jK := by
            rw [hmap_rep]; simp [Units.val_mul, mul_assoc]
          rw [h3, Matrix.transpose_mul, ← Matrix.mulVec_mulVec] at h2; exact h2
  obtain ⟨w, hw0, hw_eig⟩ := hex_w
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, w i₀ ≠ 0 := Function.ne_iff.mp hw0
  let B := Module.Basis.ofVectorSpace K' (PadicAlgCl ℓ)
  have hex_coord : ∃ b, B.repr (w i₀) b ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : B.repr (w i₀) = 0 := Finsupp.ext fun b ↦ hall b
    exact hi₀ (by rw [← B.linearCombination_repr (w i₀), hzero, map_zero])
  obtain ⟨b₀, hb₀⟩ := hex_coord
  let φ : PadicAlgCl ℓ →ₗ[K'] K' := (Finsupp.lapply b₀).comp B.repr.toLinearMap
  let w₀ : Fin 2 → K' := fun i ↦ φ (w i)
  have hw₀_ne : w₀ ≠ 0 := fun h ↦ hb₀ (congrFun h i₀)
  have hw₀_eig : ∀ g : New.decompGroup Gal(New.Ω/ℚ) A, (repMatrixK ρ g.val) ᵀ *ᵥ w₀ = η g • w₀ := by
    intro g; ext i
    have he := congrArg φ (congrFun (hw_eig g) i)
    have hL : φ ((((repMatrixK ρ g.val).map jK)ᵀ *ᵥ w) i) = ((repMatrixK ρ g.val) ᵀ *ᵥ w₀) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
        Fin.sum_univ_two, map_add, show ∀ (c : K') (x : PadicAlgCl ℓ), jK c * x = c • x from fun _ _ ↦ rfl,
        LinearMap.map_smul, smul_eq_mul, w₀]
    have hR : φ ((jK (η g) • w) i) = (η g • w₀) i := by
      simp only [Pi.smul_apply, show jK (η g) * w i = (η g) • w i from rfl,
        LinearMap.map_smul, smul_eq_mul, w₀]
    rw [← hL, ← hR]; exact he
  let M_inv_mat : Matrix (Fin 2) (Fin 2) K' :=
    if w₀ 0 ≠ 0 then !![0, 1; w₀ 0, w₀ 1] else !![1, 0; w₀ 0, w₀ 1]
  have hdet_inv : M_inv_mat.det ≠ 0 := by
    by_cases h0 : w₀ 0 = 0
    · have h1 : w₀ 1 ≠ 0 := fun h1 ↦ hw₀_ne (by ext i; fin_cases i; exact h0; exact h1)
      simpa [M_inv_mat, h0, Matrix.det_fin_two] using h1
    · simp [M_inv_mat, h0, Matrix.det_fin_two]
  let M_inv : GL (Fin 2) K' := Matrix.GeneralLinearGroup.mkOfDetNeZero M_inv_mat hdet_inv
  refine ⟨M_inv⁻¹, fun g hg ↦ ?_⟩
  let gD : New.decompGroup Gal(New.Ω/ℚ) A := ⟨g, hg⟩
  have hrow1 : ∀ j' : Fin 2, (M_inv.val * repMatrixK ρ g) 1 j' = η gD * M_inv.val 1 j' := fun j' ↦ by
    have hrow_eq : M_inv.val 1 = w₀ := by
      ext k; dsimp [M_inv, M_inv_mat]; split_ifs <;> fin_cases k <;> rfl
    have he := congrFun (hw₀_eig gD) j'
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow_eq, mul_comm] using he
  have hconj_row1 : ∀ j' : Fin 2, conjByGL M_inv⁻¹ (repMatrixK ρ g) 1 j' =
      η gD * (1 : Matrix (Fin 2) (Fin 2) K') 1 j' := fun j' ↦ by
    simp only [conjByGL, inv_inv, Matrix.mul_apply, Fin.sum_univ_two, hrow1]
    have hmul1 : M_inv.val * M_inv⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h1 := congrFun (congrFun hmul1 1) j'
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1
    rw [mul_assoc, mul_assoc, ← mul_add, h1]
  refine ⟨by simpa using hconj_row1 0, fun hin ↦ ?_, fun hfrob ↦ ?_⟩
  · have h1 := (hM₀ (liftD gD).val (liftD gD).2).2.1 hin
    simpa [η, h1] using hconj_row1 1
  · have h1 := (hM₀ (liftD gD).val (liftD gD).2).2.2 hfrob
    simpa [η, h1] using hconj_row1 1

end Lib.HilbertGalois.Rational
