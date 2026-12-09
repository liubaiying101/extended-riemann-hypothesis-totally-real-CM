module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP49Aux1
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP45
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F]

lemma elliptic_F_act_spec (v : New.FinPlace F) (d_Δ : ℕ) {t Δ : New.LocField v}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (h2v : Valued.v (2 : New.LocField v) = 1)
    (δ₀ : GL (Fin 2) (New.LocField v)) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (z : GL (Fin 2) (New.LocField v)) (hz : z ∈ Subgroup.centralizer {δ₀})
    (a : ellipticFAlpha v d_Δ) :
    ∃ a' : ellipticFAlpha v d_Δ, ∃ c : (New.LocField v)ˣ, ∃ k₁ ∈ New.localIntGL (Fin 2) v,
      z * ellipticFRep v d_Δ a =
        Matrix.GeneralLinearGroup.scalar (Fin 2) c * ellipticFRep v d_Δ a' * k₁ := by
  have hrep_ball : ∀ i j : Fin 2, Valued.v (((ellipticFRep v d_Δ a)⁻¹ * δ₀ *
      ellipticFRep v d_Δ a).1 i j) ≤ 1 :=
    (elliptic_F_ball_iff v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ (a.1.1.val : ℤ) a.1.2.out.1).mpr
      ⟨a.1.1.val, rfl, by omega, a.2⟩
  refine elliptic_F_canon v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ (z * ellipticFRep v d_Δ a) fun i j ↦ ?_
  have hz_d : z⁻¹ * δ₀ * z = δ₀ := by
    have hcm : δ₀ * z = z * δ₀ := hz δ₀ rfl
    calc z⁻¹ * δ₀ * z = z⁻¹ * (δ₀ * z) := by group
      _ = z⁻¹ * (z * δ₀) := by rw [hcm]
      _ = δ₀ := by group
  rw [show (z * ellipticFRep v d_Δ a)⁻¹ * δ₀ * (z * ellipticFRep v d_Δ a) =
      (ellipticFRep v d_Δ a)⁻¹ * (z⁻¹ * δ₀ * z) * ellipticFRep v d_Δ a by group, hz_d]
  exact hrep_ball i j

def ellipticFAct (v : New.FinPlace F) (d_Δ : ℕ) {t Δ : New.LocField v}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (h2v : Valued.v (2 : New.LocField v) = 1)
    (δ₀ : GL (Fin 2) (New.LocField v)) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (z : GL (Fin 2) (New.LocField v)) (hz : z ∈ Subgroup.centralizer {δ₀})
    (a : ellipticFAlpha v d_Δ) : ellipticFAlpha v d_Δ :=
  (elliptic_F_act_spec v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ z hz a).choose

lemma elliptic_F_act_eq (v : New.FinPlace F) (d_Δ : ℕ) {t Δ : New.LocField v}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (h2v : Valued.v (2 : New.LocField v) = 1)
    (δ₀ : GL (Fin 2) (New.LocField v)) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (z : GL (Fin 2) (New.LocField v)) (hz : z ∈ Subgroup.centralizer {δ₀})
    (a : ellipticFAlpha v d_Δ) :
    ∃ c : (New.LocField v)ˣ, ∃ k₁ ∈ New.localIntGL (Fin 2) v,
      z * ellipticFRep v d_Δ a = Matrix.GeneralLinearGroup.scalar (Fin 2) c *
        ellipticFRep v d_Δ (ellipticFAct v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ z hz a) * k₁ :=
  (elliptic_F_act_spec v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ z hz a).choose_spec

lemma elliptic_F_act_one (v : New.FinPlace F) (d_Δ : ℕ) {t Δ : New.LocField v}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (h2v : Valued.v (2 : New.LocField v) = 1)
    (δ₀ : GL (Fin 2) (New.LocField v)) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (a : ellipticFAlpha v d_Δ) :
    ellipticFAct v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ 1 (Subgroup.centralizer {δ₀}).one_mem a = a := by
  obtain ⟨c, k₁, hk₁, heq⟩ :=
    elliptic_F_act_eq v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ 1 (Subgroup.centralizer {δ₀}).one_mem a
  rw [one_mul] at heq
  exact (elliptic_F_uniq v d_Δ hk₁ heq).symm

lemma elliptic_F_act_mul (v : New.FinPlace F) (d_Δ : ℕ) {t Δ : New.LocField v}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (h2v : Valued.v (2 : New.LocField v) = 1)
    (δ₀ : GL (Fin 2) (New.LocField v)) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    {z₁ z₂ : GL (Fin 2) (New.LocField v)}
    (hz₁ : z₁ ∈ Subgroup.centralizer {δ₀}) (hz₂ : z₂ ∈ Subgroup.centralizer {δ₀})
    (a : ellipticFAlpha v d_Δ) :
    ellipticFAct v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ (z₁ * z₂)
        ((Subgroup.centralizer {δ₀}).mul_mem hz₁ hz₂) a =
      ellipticFAct v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ z₁ hz₁
        (ellipticFAct v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ z₂ hz₂ a) := by
  let K_v := New.localIntGL (Fin 2) v
  let act := ellipticFAct v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀
  let rep := ellipticFRep v d_Δ
  have hsc_mul (x y : (New.LocField v)ˣ) :
      Matrix.GeneralLinearGroup.scalar (Fin 2) x * Matrix.GeneralLinearGroup.scalar (Fin 2) y =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (x * y) :=
    (MonoidHom.map_mul (Matrix.GeneralLinearGroup.scalar (Fin 2)) x y).symm
  have hsc_inv (x : (New.LocField v)ˣ) :
      (Matrix.GeneralLinearGroup.scalar (Fin 2) x)⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) x⁻¹ :=
    (MonoidHom.map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)) x).symm
  have hm₁₂ := (Subgroup.centralizer {δ₀}).mul_mem hz₁ hz₂
  obtain ⟨c₁₂, k₁₂, hk₁₂, h12⟩ := elliptic_F_act_eq v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ (z₁ * z₂) hm₁₂ a
  obtain ⟨c₂, k₂, hk₂, h2⟩ := elliptic_F_act_eq v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ z₂ hz₂ a
  obtain ⟨c₁, k₁, hk₁, h1⟩ := elliptic_F_act_eq v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ z₁ hz₁ (act z₂ hz₂ a)
  have heq : rep (act (z₁ * z₂) hm₁₂ a) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁₂⁻¹ * c₁ * c₂) *
        rep (act z₁ hz₁ (act z₂ hz₂ a)) * (k₁ * k₂ * k₁₂⁻¹) := by
    have hmul : Matrix.GeneralLinearGroup.scalar (Fin 2) c₁₂ *
          rep (act (z₁ * z₂) hm₁₂ a) * k₁₂ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂) *
          rep (act z₁ hz₁ (act z₂ hz₂ a)) * (k₁ * k₂) := by
      calc Matrix.GeneralLinearGroup.scalar (Fin 2) c₁₂ *
            rep (act (z₁ * z₂) hm₁₂ a) * k₁₂
          = (z₁ * z₂) * rep a := h12.symm
        _ = z₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂ * rep (act z₂ hz₂ a) * k₂) := by
              rw [mul_assoc, h2]
        _ = (z₁ * Matrix.GeneralLinearGroup.scalar (Fin 2) c₂) * rep (act z₂ hz₂ a) * k₂ := by group
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c₂ * (z₁ * rep (act z₂ hz₂ a)) * k₂ := by
              rw [← elliptic_F_sc_comm v c₂ z₁]; group
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c₂ *
              (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ * rep (act z₁ hz₁ (act z₂ hz₂ a)) * k₁) * k₂ := by
              rw [h1]
        _ = _ := by
              simp only [mul_assoc]
              rw [← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂)
                (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁), hsc_mul c₂ c₁, mul_comm c₂ c₁]
    calc rep (act (z₁ * z₂) hm₁₂ a)
        = (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁₂)⁻¹ *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁₂ * rep (act (z₁ * z₂) hm₁₂ a) * k₁₂) * k₁₂⁻¹ := by
              group
      _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁₂⁻¹ *
            Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)) *
            rep (act z₁ hz₁ (act z₂ hz₂ a)) * (k₁ * k₂ * k₁₂⁻¹) := by
            rw [hmul, hsc_inv c₁₂]; group
      _ = _ := by rw [hsc_mul c₁₂⁻¹ (c₁ * c₂), ← mul_assoc c₁₂⁻¹ c₁ c₂]
  exact elliptic_F_uniq v d_Δ (K_v.mul_mem (K_v.mul_mem hk₁ hk₂) (K_v.inv_mem hk₁₂)) heq

lemma elliptic_F_tau_inv_aux (v : New.FinPlace F) (d_Δ : ℕ) {t Δ : New.LocField v}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (h2v : Valued.v (2 : New.LocField v) = 1)
    (δ₀ : GL (Fin 2) (New.LocField v)) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (Pi_δ : GL (Fin 2) (New.LocField v))
    (hPi_Z : Pi_δ ∈ Subgroup.centralizer {δ₀})
    (hPi_sq : Pi_δ ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 Δ (fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩)))
    (a : ellipticFAlpha v d_Δ) :
    let act := ellipticFAct v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀
    act Pi_δ hPi_Z (act Pi_δ hPi_Z a) = a := by
  intro act
  let K_v := New.localIntGL (Fin 2) v
  let rep := ellipticFRep v d_Δ
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
  have hsc_mul (x y : (New.LocField v)ˣ) :
      Matrix.GeneralLinearGroup.scalar (Fin 2) x * Matrix.GeneralLinearGroup.scalar (Fin 2) y =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (x * y) :=
    (MonoidHom.map_mul (Matrix.GeneralLinearGroup.scalar (Fin 2)) x y).symm
  have hsc_inv (x : (New.LocField v)ˣ) :
      (Matrix.GeneralLinearGroup.scalar (Fin 2) x)⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) x⁻¹ :=
    (MonoidHom.map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)) x).symm
  obtain ⟨c₁, k₁, hk₁, h1⟩ := elliptic_F_act_eq v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ Pi_δ hPi_Z a
  obtain ⟨c₂, k₂, hk₂, h2⟩ := elliptic_F_act_eq v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ Pi_δ hPi_Z (act Pi_δ hPi_Z a)
  have hsq : Pi_δ * (Pi_δ * rep a) = (Pi_δ ^ 2) * rep a := by rw [pow_two, mul_assoc]
  rw [hPi_sq] at hsq
  have heq : rep (act Pi_δ hPi_Z (act Pi_δ hPi_Z a)) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (c₂⁻¹ * c₁⁻¹ * Units.mk0 Δ hΔ_ne) *
        rep a * (k₁⁻¹ * k₂⁻¹) := by
    have hmul : Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂) *
          rep (act Pi_δ hPi_Z (act Pi_δ hPi_Z a)) * (k₂ * k₁) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 Δ hΔ_ne) * rep a := by
      calc Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂) *
            rep (act Pi_δ hPi_Z (act Pi_δ hPi_Z a)) * (k₂ * k₁)
          = Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ *
              (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂ *
                rep (act Pi_δ hPi_Z (act Pi_δ hPi_Z a)) * k₂) * k₁ := by rw [map_mul]; group
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ *
              (Pi_δ * rep (act Pi_δ hPi_Z a)) * k₁ := by rw [← h2]
        _ = Pi_δ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ * rep (act Pi_δ hPi_Z a) * k₁) := by
              rw [← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁), elliptic_F_sc_comm v c₁ Pi_δ]
              group
        _ = Pi_δ * (Pi_δ * rep a) := by rw [← h1]
        _ = _ := hsq
    calc rep (act Pi_δ hPi_Z (act Pi_δ hPi_Z a))
        = (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂))⁻¹ *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂) *
              rep (act Pi_δ hPi_Z (act Pi_δ hPi_Z a)) * (k₂ * k₁)) * (k₂ * k₁)⁻¹ := by group
      _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)⁻¹ *
            Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 Δ hΔ_ne)) *
            rep a * (k₁⁻¹ * k₂⁻¹) := by
          rw [hmul, hsc_inv (c₁ * c₂), mul_inv_rev]; group
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) (c₂⁻¹ * c₁⁻¹ * Units.mk0 Δ hΔ_ne) *
            rep a * (k₁⁻¹ * k₂⁻¹) := by
          rw [hsc_mul, mul_inv_rev]
  exact elliptic_F_uniq v d_Δ (K_v.mul_mem (K_v.inv_mem hk₁) (K_v.inv_mem hk₂)) heq

lemma elliptic_F_tau_comm_aux (v : New.FinPlace F) (d_Δ : ℕ) {t Δ : New.LocField v}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (h2v : Valued.v (2 : New.LocField v) = 1)
    (δ₀ : GL (Fin 2) (New.LocField v)) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (Pi_δ : GL (Fin 2) (New.LocField v)) (hPi_Z : Pi_δ ∈ Subgroup.centralizer {δ₀})
    (hZ_comm : ∀ a b, a ∈ Subgroup.centralizer {δ₀} → b ∈ Subgroup.centralizer {δ₀} → a * b = b * a)
    {m : GL (Fin 2) (New.LocField v)} (hm : m ∈ Subgroup.centralizer {δ₀})
    (a : ellipticFAlpha v d_Δ) :
    let act := ellipticFAct v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀
    act Pi_δ hPi_Z (act m hm a) = act m hm (act Pi_δ hPi_Z a) := by
  intro act
  let K_v := New.localIntGL (Fin 2) v
  let rep := ellipticFRep v d_Δ
  obtain ⟨c₁, k₁, hk₁, h1⟩ := elliptic_F_act_eq v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ m hm a
  obtain ⟨c₂, k₂, hk₂, h2⟩ := elliptic_F_act_eq v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ Pi_δ hPi_Z (act m hm a)
  obtain ⟨c₃, k₃, hk₃, h3⟩ := elliptic_F_act_eq v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ Pi_δ hPi_Z a
  obtain ⟨c₄, k₄, hk₄, h4⟩ := elliptic_F_act_eq v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ m hm (act Pi_δ hPi_Z a)
  change m * rep a = Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ * rep (act m hm a) * k₁ at h1
  change Pi_δ * rep (act m hm a) =
    Matrix.GeneralLinearGroup.scalar (Fin 2) c₂ * rep (act Pi_δ hPi_Z (act m hm a)) * k₂ at h2
  change Pi_δ * rep a = Matrix.GeneralLinearGroup.scalar (Fin 2) c₃ * rep (act Pi_δ hPi_Z a) * k₃ at h3
  change m * rep (act Pi_δ hPi_Z a) =
    Matrix.GeneralLinearGroup.scalar (Fin 2) c₄ * rep (act m hm (act Pi_δ hPi_Z a)) * k₄ at h4
  have hcomm : Pi_δ * (m * rep a) = m * (Pi_δ * rep a) := by
    rw [← mul_assoc, hZ_comm Pi_δ m hPi_Z hm, mul_assoc]
  have hL : Pi_δ * (m * rep a) = Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂) *
      rep (act Pi_δ hPi_Z (act m hm a)) * (k₂ * k₁) := by
    calc Pi_δ * (m * rep a)
        = Pi_δ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ * rep (act m hm a) * k₁) := by rw [h1]
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ * (Pi_δ * rep (act m hm a)) * k₁ := by
            rw [← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁), elliptic_F_sc_comm v c₁ Pi_δ]; group
      _ = _ := by rw [h2, map_mul]; group
  have hR : m * (Pi_δ * rep a) = Matrix.GeneralLinearGroup.scalar (Fin 2) (c₃ * c₄) *
      rep (act m hm (act Pi_δ hPi_Z a)) * (k₄ * k₃) := by
    calc m * (Pi_δ * rep a)
        = m * (Matrix.GeneralLinearGroup.scalar (Fin 2) c₃ * rep (act Pi_δ hPi_Z a) * k₃) := by rw [h3]
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c₃ * (m * rep (act Pi_δ hPi_Z a)) * k₃ := by
            rw [← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₃), elliptic_F_sc_comm v c₃ m]; group
      _ = _ := by rw [h4, map_mul]; group
  have heq : rep (act Pi_δ hPi_Z (act m hm a)) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) ((c₁ * c₂)⁻¹ * (c₃ * c₄)) *
        rep (act m hm (act Pi_δ hPi_Z a)) * (k₄ * k₃ * (k₂ * k₁)⁻¹) := by
    calc rep (act Pi_δ hPi_Z (act m hm a))
        = (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂))⁻¹ *
            (Pi_δ * (m * rep a)) * (k₂ * k₁)⁻¹ := by rw [hL]; group
      _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂))⁻¹ *
            (m * (Pi_δ * rep a)) * (k₂ * k₁)⁻¹ := by rw [hcomm]
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) ((c₁ * c₂)⁻¹ * (c₃ * c₄)) *
            rep (act m hm (act Pi_δ hPi_Z a)) * (k₄ * k₃ * (k₂ * k₁)⁻¹) := by
          rw [hR, ← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂))⁻¹,
            ← MonoidHom.map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)),
            ← mul_assoc _ (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₃ * c₄)),
            ← MonoidHom.map_mul (Matrix.GeneralLinearGroup.scalar (Fin 2))]; group
  exact elliptic_F_uniq v d_Δ (K_v.mul_mem (K_v.mul_mem hk₄ hk₃) (K_v.inv_mem (K_v.mul_mem hk₂ hk₁))) heq

lemma elliptic_F_tau_free_aux (v : New.FinPlace F) (d_Δ : ℕ) {t Δ : New.LocField v}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (h2v : Valued.v (2 : New.LocField v) = 1)
    (δ₀ : GL (Fin 2) (New.LocField v)) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (Pi_δ : GL (Fin 2) (New.LocField v)) (hPi_Z : Pi_δ ∈ Subgroup.centralizer {δ₀})
    (hPi_det : Valued.v (Pi_δ.det : New.LocField v) = WithZero.exp (-(d_Δ : ℤ)))
    (ho : ¬ Even d_Δ)
    {m : GL (Fin 2) (New.LocField v)} (hm : m ∈ Subgroup.centralizer {δ₀})
    (hm_det : Valued.v (m.det : New.LocField v) = 1)
    (a : ellipticFAlpha v d_Δ) :
    let act := ellipticFAct v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀
    act m hm (act Pi_δ hPi_Z a) ≠ a := by
  intro act hma
  let K_v := New.localIntGL (Fin 2) v
  let rep := ellipticFRep v d_Δ
  obtain ⟨c₁, k₁, hk₁, h1⟩ := elliptic_F_act_eq v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ Pi_δ hPi_Z a
  obtain ⟨c₂, k₂, hk₂, h2⟩ := elliptic_F_act_eq v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ m hm (act Pi_δ hPi_Z a)
  change Pi_δ * rep a = Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ * rep (act Pi_δ hPi_Z a) * k₁ at h1
  change m * rep (act Pi_δ hPi_Z a) =
    Matrix.GeneralLinearGroup.scalar (Fin 2) c₂ * rep (act m hm (act Pi_δ hPi_Z a)) * k₂ at h2
  rw [hma] at h2
  have heq : m * Pi_δ * rep a =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂) * rep a * (k₂ * k₁) := by
    calc m * Pi_δ * rep a = m * (Pi_δ * rep a) := by group
      _ = m * (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ * rep (act Pi_δ hPi_Z a) * k₁) := by rw [h1]
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ * (m * rep (act Pi_δ hPi_Z a)) * k₁ := by
            rw [← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁), elliptic_F_sc_comm v c₁ m]; group
      _ = _ := by rw [h2, map_mul]; group
  have hdet_eq : ((m * Pi_δ).det : New.LocField v) =
      ((Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂) * (rep a * (k₂ * k₁) * (rep a)⁻¹)).det :
        New.LocField v) := by
    have h' : m * Pi_δ = Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂) *
        (rep a * (k₂ * k₁) * (rep a)⁻¹) := by
      calc m * Pi_δ = (m * Pi_δ * rep a) * (rep a)⁻¹ := by group
        _ = _ := by rw [heq]; group
    exact congrArg (fun g : GL (Fin 2) (New.LocField v) ↦ (g.det : New.LocField v)) h'
  have hsc_det : Valued.v (((Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)).det : New.LocField v)) =
      Valued.v ((c₁ * c₂ : (New.LocField v)ˣ) : New.LocField v) ^ 2 := by
    change Valued.v ((Matrix.scalar (Fin 2) ((c₁ * c₂ : (New.LocField v)ˣ).1)).det) = _
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two, ← sq, map_pow]
  have hconj_det : Valued.v (((rep a * (k₂ * k₁) * (rep a)⁻¹).det : New.LocField v)) = 1 := by
    rw [conj_det_eq (rep a) (k₂ * k₁)]
    exact ((mem_localIntGL_iff_det v _).mp (K_v.mul_mem hk₂ hk₁)).2
  have hval := congrArg Valued.v hdet_eq
  rw [map_mul, Units.val_mul, map_mul, hm_det, one_mul, hPi_det, map_mul, Units.val_mul, map_mul,
    hsc_det, hconj_det, mul_one] at hval
  have hc_ne : ((c₁ * c₂ : (New.LocField v)ˣ) : New.LocField v) ≠ 0 := (c₁ * c₂).ne_zero
  obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hc_ne)
  rw [← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at hval
  have hlog := congrArg Multiplicative.toAdd hval
  simp only [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul] at hlog
  obtain ⟨d₀, hd₀⟩ := Nat.not_even_iff_odd.mp ho
  omega

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
