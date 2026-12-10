module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorClass
public import Lib.HilbertGalois.Quaternion.QuadTwistedConj
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorAbelian
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Projective-to-strict centralizer unfolding on `GL₂(F₀)`

* `quadZ0NormOne`, `quadZ0Rel`, `finite_quadZ0NormOne_quot_rel`.
* `twistedProjCentralizer_quot_equiv`: `P_γ / (T_γ ⊔ Z₀) ≃* Z₀¹ / Z₀_rel` for any `γ` with
  `quadTwistedNormGL2 F d γ = map δ` (`IsTotallyImaginaryElliptic δ`, `tr δ ≠ 0`).
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section ProjToStrict

/-- Norm-1 subgroup `Z₀¹` of `gl2CenterUnitsIn (quadExtLevel F d 𝔫)` and `(1 - σ) Z₀`. -/
def quadZ0NormOne (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Subgroup (gl2CenterUnitsIn (quadExtLevel F d 𝔫)) where
  carrier := {z₀ | quadTwistedNormGL2 F d z₀.1 = 1}
  one_mem' := by simp [quadTwistedNormGL2]
  mul_mem' {a b} ha hb := by
    change quadTwistedNormGL2 F d (a.1 * b.1) = 1
    have ha' : a.1 * quadSigmaGL2 F d a.1 = 1 := ha
    have hb' : b.1 * quadSigmaGL2 F d b.1 = 1 := hb
    rw [quadTwistedNormGL2, map_mul]
    have hc := gl2CenterUnitsIn_comm_gl2 b.2 (quadSigmaGL2 F d a.1)
    calc (a.1 * b.1) * (quadSigmaGL2 F d a.1 * quadSigmaGL2 F d b.1)
        = a.1 * (b.1 * quadSigmaGL2 F d a.1) * quadSigmaGL2 F d b.1 := by group
      _ = a.1 * (quadSigmaGL2 F d a.1 * b.1) * quadSigmaGL2 F d b.1 := by rw [hc]
      _ = (a.1 * quadSigmaGL2 F d a.1) * (b.1 * quadSigmaGL2 F d b.1) := by group
      _ = 1 := by rw [ha', hb', mul_one]
  inv_mem' {a} ha := by
    change quadTwistedNormGL2 F d a⁻¹.1 = 1
    have ha' : a.1 * quadSigmaGL2 F d a.1 = 1 := ha
    have hc := gl2CenterUnitsIn_comm_gl2 a.2 (quadSigmaGL2 F d a.1)
    rw [quadTwistedNormGL2, Subgroup.coe_inv, map_inv]
    calc a.1⁻¹ * (quadSigmaGL2 F d a.1)⁻¹ = (quadSigmaGL2 F d a.1 * a.1)⁻¹ := (mul_inv_rev _ _).symm
      _ = (a.1 * quadSigmaGL2 F d a.1)⁻¹ := by rw [hc]
      _ = 1 := by rw [ha', inv_one]

def quadZ0Rel (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Subgroup (gl2CenterUnitsIn (quadExtLevel F d 𝔫)) where
  carrier := {z | ∃ z₀ : gl2CenterUnitsIn (quadExtLevel F d 𝔫),
    z.1 = z₀.1 * (quadSigmaGL2 F d z₀.1)⁻¹}
  one_mem' := ⟨1, by simp⟩
  mul_mem' {a b} := by
    rintro ⟨za, ha⟩ ⟨zb, hb⟩; refine ⟨za * zb, ?_⟩
    rw [Subgroup.coe_mul, ha, hb, Subgroup.coe_mul, map_mul, mul_inv_rev]
    have hc1 := gl2CenterUnitsIn_comm_gl2 zb.2 (quadSigmaGL2 F d za.1)⁻¹
    have hc2 := gl2CenterUnitsIn_comm_gl2 ((gl2CenterUnitsIn _).inv_mem (quadSigmaGL2_mem_Z0 F 𝔫 za.2))
      (quadSigmaGL2 F d zb.1)⁻¹
    calc za.1 * (quadSigmaGL2 F d za.1)⁻¹ * (zb.1 * (quadSigmaGL2 F d zb.1)⁻¹)
        = za.1 * ((quadSigmaGL2 F d za.1)⁻¹ * zb.1) * (quadSigmaGL2 F d zb.1)⁻¹ := by group
      _ = za.1 * (zb.1 * (quadSigmaGL2 F d za.1)⁻¹) * (quadSigmaGL2 F d zb.1)⁻¹ := by rw [← hc1]
      _ = za.1 * zb.1 * ((quadSigmaGL2 F d za.1)⁻¹ * (quadSigmaGL2 F d zb.1)⁻¹) := by group
      _ = za.1 * zb.1 * ((quadSigmaGL2 F d zb.1)⁻¹ * (quadSigmaGL2 F d za.1)⁻¹) := by rw [hc2]
  inv_mem' {a} := by
    rintro ⟨za, ha⟩; refine ⟨za⁻¹, ?_⟩
    rw [Subgroup.coe_inv, ha, Subgroup.coe_inv, map_inv, inv_inv, mul_inv_rev, inv_inv]
    exact gl2CenterUnitsIn_comm_gl2 (quadSigmaGL2_mem_Z0 F 𝔫 za.2) za.1⁻¹

lemma quadZ0Rel_le_normOne (d : ℕ)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (𝔫 : (Ideal (𝓞 F))⁰) :
    quadZ0Rel F d 𝔫 ≤ quadZ0NormOne F d 𝔫 := by
  rintro z hrel; obtain ⟨z₀, hz₀⟩ := hrel
  change quadTwistedNormGL2 F d z.1 = 1
  rw [quadTwistedNormGL2, hz₀, map_mul, map_inv, quadSigmaGL2_involutive F hσ]
  calc z₀.1 * (quadSigmaGL2 F d z₀.1)⁻¹ * (quadSigmaGL2 F d z₀.1 * z₀.1⁻¹)
      = z₀.1 * ((quadSigmaGL2 F d z₀.1)⁻¹ * quadSigmaGL2 F d z₀.1) * z₀.1⁻¹ := by group
    _ = 1 := by group

lemma finite_quadZ0NormOne_quot_rel (d : ℕ)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (𝔫 : (Ideal (𝓞 F))⁰) :
    Finite (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) := by
  let _ : CommGroup (gl2CenterUnitsIn (quadExtLevel F d 𝔫)) :=
    { mul_comm := fun a b ↦ Subtype.ext (gl2CenterUnitsIn_comm_gl2 a.2 b.1) }
  refine finite_quot_of_sq_le_of_inj_units (K := quadExtField F d)
    (H := quadZ0NormOne F d 𝔫) (N := quadZ0Rel F d 𝔫) (quadZ0Rel_le_normOne F d hσ 𝔫)
    ((gl2CenterUnitsInToUnit (quadExtLevel F d 𝔫)).comp (quadZ0NormOne F d 𝔫).subtype)
    (fun a b h ↦ Subtype.ext ((gl2CenterUnitsInToUnit_injective _) h)) ?_
  intro z hz; refine ⟨z, ?_⟩
  have h1 : z.1 * quadSigmaGL2 F d z.1 = 1 := hz
  have hinv : (quadSigmaGL2 F d z.1)⁻¹ = z.1 := by
    calc (quadSigmaGL2 F d z.1)⁻¹ = (z.1 * quadSigmaGL2 F d z.1) * (quadSigmaGL2 F d z.1)⁻¹ := by
          rw [h1, one_mul]
      _ = z.1 := by group
  rw [sq, hinv]; rfl

/-- Strict twisted centralizer `{t ∈ GL₂(F₀) | t γ σ(t)⁻¹ = γ}`. -/
def quadTwistedStrictCent (d : ℕ) (γ : GL (Fin 2) (quadExtField F d)) :
    Subgroup (GL (Fin 2) (quadExtField F d)) where
  carrier := {t | t * γ * (quadSigmaGL2 F d t)⁻¹ = γ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a * b) * γ * (quadSigmaGL2 F d (a * b))⁻¹ = γ
    rw [map_mul, mul_inv_rev]
    calc a * b * γ * ((quadSigmaGL2 F d b)⁻¹ * (quadSigmaGL2 F d a)⁻¹)
        = a * (b * γ * (quadSigmaGL2 F d b)⁻¹) * (quadSigmaGL2 F d a)⁻¹ := by group
      _ = a * γ * (quadSigmaGL2 F d a)⁻¹ := by rw [hb]
      _ = γ := ha
  inv_mem' {a} ha := by
    change a⁻¹ * γ * (quadSigmaGL2 F d a⁻¹)⁻¹ = γ
    rw [map_inv, inv_inv]
    calc a⁻¹ * γ * quadSigmaGL2 F d a
        = a⁻¹ * (a * γ * (quadSigmaGL2 F d a)⁻¹) * quadSigmaGL2 F d a := by rw [ha]
      _ = γ := by group

lemma Z0_le_quadTwistedProjCentralizer (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (γ : GL (Fin 2) (quadExtField F d)) :
    gl2CenterUnitsIn (quadExtLevel F d 𝔫) ≤ quadTwistedProjCentralizer F d 𝔫 γ := fun z hz ↦ by
  show z * γ * (quadSigmaGL2 F d z)⁻¹ * γ⁻¹ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)
  have hc := gl2CenterUnitsIn_comm_gl2 ((gl2CenterUnitsIn _).inv_mem (quadSigmaGL2_mem_Z0 F 𝔫 hz)) γ
  have heq : z * γ * (quadSigmaGL2 F d z)⁻¹ * γ⁻¹ = z * (quadSigmaGL2 F d z)⁻¹ := calc
    z * γ * (quadSigmaGL2 F d z)⁻¹ * γ⁻¹
        = z * (γ * (quadSigmaGL2 F d z)⁻¹) * γ⁻¹ := by group
      _ = z * ((quadSigmaGL2 F d z)⁻¹ * γ) * γ⁻¹ := by rw [← hc]
      _ = z * (quadSigmaGL2 F d z)⁻¹ := by group
  rw [heq]
  exact (gl2CenterUnitsIn _).mul_mem hz ((gl2CenterUnitsIn _).inv_mem (quadSigmaGL2_mem_Z0 F 𝔫 hz))

lemma quadTwistedStrictCent_le_proj (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (γ : GL (Fin 2) (quadExtField F d)) :
    quadTwistedStrictCent F d γ ≤ quadTwistedProjCentralizer F d 𝔫 γ := fun t ht ↦ by
  show t * γ * (quadSigmaGL2 F d t)⁻¹ * γ⁻¹ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)
  rw [(ht : t * γ * (quadSigmaGL2 F d t)⁻¹ = γ), mul_inv_cancel]; exact one_mem _

lemma twistedProj_norm_eq_one {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {δ : GL (Fin 2) F} (htr : Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ≠ 0)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    {𝔫 : (Ideal (𝓞 F))⁰} {t : GL (Fin 2) (quadExtField F d)}
    (ht : t ∈ quadTwistedProjCentralizer F d 𝔫 γ) :
    quadTwistedNormGL2 F d (t * γ * (quadSigmaGL2 F d t)⁻¹ * γ⁻¹) = 1 := by
  let z₀ := t * γ * (quadSigmaGL2 F d t)⁻¹ * γ⁻¹
  have hz₀ : z₀ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) := ht
  have hz_eq : t * γ * (quadSigmaGL2 F d t)⁻¹ = z₀ * γ := by
    change t * γ * (quadSigmaGL2 F d t)⁻¹ = (t * γ * (quadSigmaGL2 F d t)⁻¹ * γ⁻¹) * γ; group
  have hN : quadTwistedNormGL2 F d (t * γ * (quadSigmaGL2 F d t)⁻¹) =
      quadTwistedNormGL2 F d (z₀ * γ) := congrArg (quadTwistedNormGL2 F d) hz_eq
  rw [quadTwistedNormGL2_twistedConj F hσ, hnorm] at hN
  have hNR : quadTwistedNormGL2 F d (z₀ * γ) =
      quadTwistedNormGL2 F d z₀ * Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ := by
    rw [quadTwistedNormGL2, map_mul, ← hnorm, quadTwistedNormGL2]
    have hc := gl2CenterUnitsIn_comm_gl2 (quadSigmaGL2_mem_Z0 F 𝔫 hz₀) γ
    calc (z₀ * γ) * (quadSigmaGL2 F d z₀ * quadSigmaGL2 F d γ)
        = z₀ * (γ * quadSigmaGL2 F d z₀) * quadSigmaGL2 F d γ := by group
      _ = z₀ * (quadSigmaGL2 F d z₀ * γ) * quadSigmaGL2 F d γ := by rw [← hc]
      _ = (z₀ * quadSigmaGL2 F d z₀) * (γ * quadSigmaGL2 F d γ) := by group
  rw [hNR] at hN
  have hnz_mem : quadTwistedNormGL2 F d z₀ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) :=
    (gl2CenterUnitsIn _).mul_mem hz₀ (quadSigmaGL2_mem_Z0 F 𝔫 hz₀)
  obtain ⟨⟨a, ha⟩, _⟩ := hnz_mem
  have htr_lhs : Matrix.trace ((t * Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ *
      t⁻¹ : GL (Fin 2) (quadExtField F d)) : Matrix (Fin 2) (Fin 2) (quadExtField F d)) =
      algebraMap F (quadExtField F d) (Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F)) := by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, show t⁻¹.1 * t.1 = 1 from Units.inv_val t,
      one_mul]
    simp [Matrix.trace_fin_two]
  have htr_rhs : Matrix.trace ((quadTwistedNormGL2 F d z₀ *
      Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ :
        GL (Fin 2) (quadExtField F d)) : Matrix (Fin 2) (Fin 2) (quadExtField F d)) =
      (a : quadExtField F d) *
        algebraMap F (quadExtField F d) (Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F)) := by
    rw [← ha]; simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two, mul_add]
  have htr_eq := congrArg (fun M : GL (Fin 2) (quadExtField F d) ↦ Matrix.trace M.1) hN
  rw [htr_lhs, htr_rhs] at htr_eq
  have htr_ne : algebraMap F (quadExtField F d) (Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F)) ≠ 0 :=
    fun h ↦ htr ((algebraMap F (quadExtField F d)).injective (h.trans (map_zero _).symm))
  have ha1 : a = 1 := Units.ext (mul_right_cancel₀ htr_ne (by simpa using htr_eq.symm))
  rw [← ha, ha1, map_one]

private lemma scalar_comm_gl2 {K : Type*} [Field K] (u : Kˣ) (g : GL (Fin 2) K) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) u * g = g * Matrix.GeneralLinearGroup.scalar (Fin 2) u := by
  apply Units.ext; ext i j
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

/-- Exact quotient equivalence `P_γ ⧸ (T_γ ⊔ Z₀) ≃ Z₀¹ ⧸ Z₀_rel`. -/
def twistedProjCentralizerQuotEquiv {d : ℕ} (hd : 0 < d)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {δ : GL (Fin 2) F} (htr : Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ≠ 0)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    let P := quadTwistedProjCentralizer F d 𝔫 γ
    let T_γ := quadTwistedStrictCent F d γ
    let Z₀ := gl2CenterUnitsIn (quadExtLevel F d 𝔫)
    (P ⧸ (T_γ ⊔ Z₀).subgroupOf P) ≃
      (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) := by
  intro P T_γ Z₀
  let φ : P →* quadZ0NormOne F d 𝔫 :=
    { toFun := fun t ↦ ⟨⟨t.1 * γ * (quadSigmaGL2 F d t.1)⁻¹ * γ⁻¹, t.2⟩,
        twistedProj_norm_eq_one F hσ htr hnorm t.2⟩
      map_one' := Subtype.ext (Subtype.ext (by simp))
      map_mul' := fun a b ↦ Subtype.ext (Subtype.ext (by
        let zb : GL (Fin 2) (quadExtField F d) := b.1 * γ * (quadSigmaGL2 F d b.1)⁻¹ * γ⁻¹
        have hc1 := gl2CenterUnitsIn_comm_gl2 b.2 a.1
        change (a.1 * b.1) * γ * (quadSigmaGL2 F d (a.1 * b.1))⁻¹ * γ⁻¹ =
          (a.1 * γ * (quadSigmaGL2 F d a.1)⁻¹ * γ⁻¹) * zb
        rw [map_mul, mul_inv_rev]
        have hstep1 : a.1 * b.1 * γ * ((quadSigmaGL2 F d b.1)⁻¹ * (quadSigmaGL2 F d a.1)⁻¹) * γ⁻¹ =
            (a.1 * zb) * (γ * (quadSigmaGL2 F d a.1)⁻¹ * γ⁻¹) := by
          dsimp only [zb]
          simp only [mul_assoc, inv_mul_cancel_left]
        rw [hstep1, ← hc1]
        have hstep2 : zb * a.1 * (γ * (quadSigmaGL2 F d a.1)⁻¹ * γ⁻¹) =
            zb * (a.1 * γ * (quadSigmaGL2 F d a.1)⁻¹ * γ⁻¹) := by
          simp only [mul_assoc]
        rw [hstep2]
        exact gl2CenterUnitsIn_comm_gl2 b.2 (a.1 * γ * (quadSigmaGL2 F d a.1)⁻¹ * γ⁻¹))) }
  let _ : CommGroup (quadZ0NormOne F d 𝔫) :=
    { mul_comm := fun a b ↦ Subtype.ext (Subtype.ext (gl2CenterUnitsIn_comm_gl2 a.1.2 b.1.1)) }
  let π : P →* (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) :=
    (QuotientGroup.mk' ((quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫))).comp φ
  have hsq0 : quadExtSqrtMem F d ≠ 0 := fun h0 ↦ hd.ne' (Nat.cast_injective
    (R := quadExtField F d) (by
      have hsq : (quadExtSqrtMem F d) ^ 2 = (d : quadExtField F d) :=
        Subtype.ext (Rational.realQuadSqrt_sq d)
      rw [← hsq, h0, zero_pow two_ne_zero]; exact Nat.cast_zero.symm))
  have hsurj : Function.Surjective π := fun q ↦ by
    induction q using Quotient.inductionOn' with | h z =>
    obtain ⟨⟨a, ha⟩, _⟩ := z.1.2
    have h1 : Matrix.GeneralLinearGroup.scalar (Fin 2) a *
        quadSigmaGL2 F d (Matrix.GeneralLinearGroup.scalar (Fin 2) a) = 1 := by
      rw [ha]; exact z.2
    rw [quadSigmaGL2, map_scalar_gl2, ← map_mul] at h1
    have hnorm_a : (a : quadExtField F d) * quadExtGalAut F d (a : quadExtField F d) = 1 := by
      have h00 := congrArg (fun M : GL (Fin 2) (quadExtField F d) ↦ M.1 0 0) h1
      simpa [Matrix.GeneralLinearGroup.coe_scalar] using h00
    have hσ_a : quadExtGalAut F d (a : quadExtField F d) = (a : quadExtField F d)⁻¹ :=
      eq_inv_of_mul_eq_one_right hnorm_a
    obtain ⟨s, hs_eq⟩ : ∃ s : (quadExtField F d)ˣ,
        s * (Units.map (quadExtGalAut F d).toRingHom.toMonoidHom s)⁻¹ = a := by
      by_cases hneg : (a : quadExtField F d) = -1
      · refine ⟨Units.mk0 _ hsq0, Units.ext ?_⟩
        rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, Units.val_mk0]
        show quadExtSqrtMem F d * (quadExtGalAut F d (quadExtSqrtMem F d))⁻¹ = a
        rw [hσ, inv_neg, mul_neg, mul_inv_cancel₀ hsq0, hneg]
      · have h1a0 : 1 + (a : quadExtField F d) ≠ 0 := fun h0 ↦ hneg (eq_neg_of_add_eq_zero_right h0)
        refine ⟨Units.mk0 _ h1a0, Units.ext ?_⟩
        rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, Units.val_mk0]
        show (1 + (a : quadExtField F d)) * (quadExtGalAut F d (1 + (a : quadExtField F d)))⁻¹ = a
        have h2 : 1 + (a : quadExtField F d)⁻¹ = (1 + (a : quadExtField F d)) * (a : quadExtField F d)⁻¹ := by
          rw [add_mul, one_mul, mul_inv_cancel₀ a.ne_zero, add_comm]
        rw [map_add, map_one, hσ_a, h2, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ h1a0, one_mul]
    let g := Matrix.GeneralLinearGroup.scalar (Fin 2) s
    have hg_eq : g * γ * (quadSigmaGL2 F d g)⁻¹ * γ⁻¹ = z.1.1 := by
      dsimp only [g]
      rw [quadSigmaGL2, map_scalar_gl2, ← map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)),
        mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) s) γ, ← scalar_comm_gl2 _ γ, ← mul_assoc,
        ← map_mul (Matrix.GeneralLinearGroup.scalar (Fin 2)), hs_eq, mul_inv_cancel_right, ha]
    have hgP : g ∈ P := by change g * γ * (quadSigmaGL2 F d g)⁻¹ * γ⁻¹ ∈ Z₀; rw [hg_eq]; exact z.1.2
    exact ⟨⟨g, hgP⟩, congrArg QuotientGroup.mk (Subtype.ext (Subtype.ext hg_eq))⟩
  have hker : π.ker = (T_γ ⊔ Z₀).subgroupOf P := by
    ext t
    simp only [π, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨w, hw⟩
      have hw_inv : w⁻¹.1 * t.1 ∈ T_γ := by
        change (w⁻¹.1 * t.1) * γ * (quadSigmaGL2 F d (w⁻¹.1 * t.1))⁻¹ = γ
        have heq : t.1 * γ * (quadSigmaGL2 F d t.1)⁻¹ * γ⁻¹ = w.1 * (quadSigmaGL2 F d w.1)⁻¹ := hw
        have heq' : t.1 * γ * (quadSigmaGL2 F d t.1)⁻¹ = w.1 * (quadSigmaGL2 F d w.1)⁻¹ * γ := by
          rw [← heq]; group
        rw [Subgroup.coe_inv, map_mul, map_inv, mul_inv_rev, inv_inv]
        calc w.1⁻¹ * t.1 * γ * ((quadSigmaGL2 F d t.1)⁻¹ * quadSigmaGL2 F d w.1)
            = w.1⁻¹ * (t.1 * γ * (quadSigmaGL2 F d t.1)⁻¹) * quadSigmaGL2 F d w.1 := by simp only [mul_assoc]
          _ = w.1⁻¹ * (w.1 * (quadSigmaGL2 F d w.1)⁻¹ * γ) * quadSigmaGL2 F d w.1 := by rw [heq']
          _ = (quadSigmaGL2 F d w.1)⁻¹ * (γ * quadSigmaGL2 F d w.1) := by
              simp only [mul_assoc, inv_mul_cancel_left]
          _ = (quadSigmaGL2 F d w.1)⁻¹ * (quadSigmaGL2 F d w.1 * γ) := by
              rw [gl2CenterUnitsIn_comm_gl2 (quadSigmaGL2_mem_Z0 F 𝔫 w.2) γ]
          _ = γ := by simp only [← mul_assoc, inv_mul_cancel, one_mul]
      have ht_eq : t.1 = (w⁻¹.1 * t.1) * w.1 := by
        rw [Subgroup.coe_inv, mul_assoc, ← gl2CenterUnitsIn_comm_gl2 w.2 t.1, inv_mul_cancel_left]
      rw [ht_eq]; exact Subgroup.mul_mem_sup hw_inv w.2
    · intro ht
      have ht' : t.1 ∈ ((T_γ ⊔ Z₀ : Subgroup _) : Set (GL (Fin 2) (quadExtField F d))) := ht
      have hZn : Z₀.Normal :=
        ⟨fun n hn g ↦ by rwa [← gl2CenterUnitsIn_comm_gl2 hn g, mul_inv_cancel_right]⟩
      rw [Subgroup.mul_normal (hN := hZn) T_γ Z₀] at ht'
      obtain ⟨a, ha, w, hw, haw⟩ := Set.mem_mul.mp ht'
      refine ⟨⟨w, hw⟩, ?_⟩
      change t.1 * γ * (quadSigmaGL2 F d t.1)⁻¹ * γ⁻¹ = w * (quadSigmaGL2 F d w)⁻¹
      rw [← haw, map_mul, mul_inv_rev]
      have hσw : (quadSigmaGL2 F d w)⁻¹ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) :=
        (gl2CenterUnitsIn _).inv_mem (quadSigmaGL2_mem_Z0 F 𝔫 hw)
      have hw_c := gl2CenterUnitsIn_comm_gl2 hw
        (γ * ((quadSigmaGL2 F d w)⁻¹ * (quadSigmaGL2 F d a)⁻¹ * γ⁻¹))
      have hσw_c := gl2CenterUnitsIn_comm_gl2 hσw ((quadSigmaGL2 F d a)⁻¹ * γ⁻¹)
      have hwσ_c := gl2CenterUnitsIn_comm_gl2 hσw w
      calc (a * w) * γ * ((quadSigmaGL2 F d w)⁻¹ * (quadSigmaGL2 F d a)⁻¹) * γ⁻¹
          = a * (w * (γ * ((quadSigmaGL2 F d w)⁻¹ * (quadSigmaGL2 F d a)⁻¹ * γ⁻¹))) := by simp only [mul_assoc]
        _ = a * ((γ * ((quadSigmaGL2 F d w)⁻¹ * (quadSigmaGL2 F d a)⁻¹ * γ⁻¹)) * w) := by rw [hw_c]
        _ = a * γ * ((quadSigmaGL2 F d w)⁻¹ * ((quadSigmaGL2 F d a)⁻¹ * γ⁻¹)) * w := by simp only [mul_assoc]
        _ = a * γ * (((quadSigmaGL2 F d a)⁻¹ * γ⁻¹) * (quadSigmaGL2 F d w)⁻¹) * w := by rw [hσw_c]
        _ = (a * γ * (quadSigmaGL2 F d a)⁻¹) * γ⁻¹ * ((quadSigmaGL2 F d w)⁻¹ * w) := by simp only [mul_assoc]
        _ = γ * γ⁻¹ * (w * (quadSigmaGL2 F d w)⁻¹) := by
            rw [(ha : a * γ * (quadSigmaGL2 F d a)⁻¹ = γ), hwσ_c]
        _ = w * (quadSigmaGL2 F d w)⁻¹ := by simp only [mul_inv_cancel, one_mul]
  rw [← hker]
  exact (QuotientGroup.quotientKerEquivOfSurjective π hsurj).toEquiv

end ProjToStrict

end Lib.HilbertGalois
