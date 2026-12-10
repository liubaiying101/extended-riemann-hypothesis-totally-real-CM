module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP22
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP19
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP24Aux1
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityElliptic

lemma p24_eram1_either {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {p₀ q₀ : New.LocField v}
    (hnorm : ∀ x : EllAlg p₀ q₀,
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2) (Valued.v x.im ^ 2))
    (x : EllAlg p₀ q₀) (hre : Valued.v x.re ≤ 1) (him : Valued.v x.im ≤ 1)
    (hnm : Valued.v (ellNm x) = 1) :
    Valued.v x.re = 1 ∨ Valued.v x.im = 1 := by
  rw [hnorm] at hnm
  rcases le_total (Valued.v x.re ^ 2) (Valued.v x.im ^ 2) with h | h
  · rw [max_eq_right h] at hnm
    right; exact le_antisymm him (by_contra fun hlt ↦ by
      rw [not_le] at hlt; exact absurd hnm (ne_of_lt ((sq_lt_sq_withZero hlt).trans_eq (one_pow 2))))
  · rw [max_eq_left h] at hnm
    left; exact le_antisymm hre (by_contra fun hlt ↦ by
      rw [not_le] at hlt; exact absurd hnm (ne_of_lt ((sq_lt_sq_withZero hlt).trans_eq (one_pow 2))))

lemma p24_eram1_im_one {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {p₀ q₀ : New.LocField v}
    (hq₀ : Valued.v q₀ = 1) (hp₀ : Valued.v p₀ ≤ 1)
    (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - p₀ * α + q₀ = 0)
    (hnorm : ∀ x : EllAlg p₀ q₀,
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2) (Valued.v x.im ^ 2))
    (g : ↥(ellCentSubgroup hirred ⊓ New.localIntGL (Fin 2) v))
    (hnv : Valued.v (g.1.1 0 0) ≠ 1) :
    Valued.v (g.1.1 1 0) = 1 := by
  have he1 : (1 : ℕ) = 1 ∨ (1 : ℕ) = 2 := Or.inl rfl
  obtain ⟨x, hx, hg, hre, him, hnm⟩ :=
    p24_U_entry v he1 (by simpa using hq₀) (by simpa using hp₀) hirred (by simpa using hnorm) g.1 g.2
  have h00 : g.1.1 0 0 = x.re := by rw [hg]; rfl
  have h10 : g.1.1 1 0 = x.im := by rw [hg]; rfl
  rw [h10]
  exact (p24_eram1_either v hnorm x hre him hnm).resolve_left (h00 ▸ hnv)

lemma p24_eram1_s_le {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v))
    (hgK : g ∈ New.localIntGL (Fin 2) v)
    (hnv : Valued.v (g.1 0 0) ≠ 1) :
    Valued.v ((New.uniformizer v).1⁻¹ * g.1 0 0) ≤ 1 := by
  have hϖ_v : Valued.v (New.uniformizer v).1 = WithZero.exp (-1) := New.v_uniformizer v
  have h00_lt : Valued.v (g.1 0 0) < 1 :=
    lt_of_le_of_ne (((mem_intGL_iff_det_fin2 v g).mp hgK).1 0 0) hnv
  rw [map_mul, map_inv₀, hϖ_v, ← WithZero.exp_neg, neg_neg]
  calc WithZero.exp 1 * Valued.v (g.1 0 0)
      ≤ WithZero.exp 1 * WithZero.exp (-1) :=
        mul_le_mul_of_nonneg_left (v_lt_one_iff_le_exp_neg_one.mp h00_lt) zero_le
    _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]

lemma p24_eram1_card {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {p₀ q₀ : New.LocField v}
    (hq₀ : Valued.v q₀ = 1) (hp₀ : Valued.v p₀ ≤ 1)
    (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - p₀ * α + q₀ = 0)
    (hnorm : ∀ x : EllAlg p₀ q₀,
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2) (Valued.v x.im ^ 2))
    (d : ℕ) (hd0 : d ≠ 0) :
    let E := New.LocField v
    let K_v := New.localIntGL (Fin 2) v
    let Z := ellCentSubgroup hirred
    let U := Z ⊓ K_v
    let h_d := diagGL2 (1 : Eˣ) (New.uniformizer v ^ d)
    let U_d := Z ⊓ K_v.map (MulAut.conj h_d).toMonoidHom
    Nat.card (U ⧸ U_d.subgroupOf U) = v.q ^ d + v.q ^ (d - 1) := by
  intro E K_v Z U h_d U_d
  let ϖ_v := New.uniformizer v
  have hϖ_v : Valued.v ϖ_v.1 = WithZero.exp (-1) := New.v_uniformizer v
  have he1 : (1 : ℕ) = 1 ∨ (1 : ℕ) = 2 := Or.inl rfl
  have hq₀' : Valued.v q₀ = if (1 : ℕ) = 1 then 1 else WithZero.exp (-1) := by simpa using hq₀
  have hp₀' : Valued.v p₀ ≤ if (1 : ℕ) = 1 then 1 else WithZero.exp (-1) := by simpa using hp₀
  have hnorm' : ∀ x : EllAlg p₀ q₀, Valued.v (ellNm x) = max (Valued.v x.re ^ 2)
      ((if (1 : ℕ) = 1 then 1 else WithZero.exp (-1)) * Valued.v x.im ^ 2) := by
    intro x; simpa using hnorm x
  have hunit_inv (z : E) (hz : Valued.v z = 1) : Valued.v z⁻¹ ≤ 1 := by
    rw [map_inv₀, hz, inv_one]
  have hcoset := fun x₁ x₂ hx₁ hx₂ hU₁ hU₂ ↦
    p24_coset_iff v he1 hq₀' hp₀' hirred hnorm' d x₁ x₂ hx₁ hx₂ hU₁ hU₂
  have hU_entry := fun g hg ↦ p24_U_entry v he1 hq₀' hp₀' hirred hnorm' g hg
  have h_elt_in_U := fun a b h1 ↦ p24_elt_in_U v he1 hq₀' hp₀' hirred hnorm' a b h1
  have hUd_sub_d : ∀ g₁ g₂ : U, (g₁⁻¹ * g₂ : U).1 ∈ U_d →
      (Valued.v (g₁.1.1 0 0) = 1 ↔ Valued.v (g₂.1.1 0 0) = 1) := by
    intro g₁ g₂ hquot
    obtain ⟨x₁, hx₁, hg₁, hre₁, him₁, hnm₁⟩ := hU_entry g₁.1 g₁.2
    obtain ⟨x₂, hx₂, hg₂, hre₂, him₂, hnm₂⟩ := hU_entry g₂.1 g₂.2
    have hdiff_le : Valued.v (x₁.re * x₂.im - x₁.im * x₂.re) ≤ WithZero.exp (-(d : ℤ)) := by
      have heq : QuotientGroup.mk (s := U_d.subgroupOf U) ⟨ellToMatGL hirred x₁ hx₁, hg₁ ▸ g₁.2⟩ =
          QuotientGroup.mk ⟨ellToMatGL hirred x₂ hx₂, hg₂ ▸ g₂.2⟩ := by
        rw [QuotientGroup.eq]
        change (ellToMatGL hirred x₁ hx₁)⁻¹ * ellToMatGL hirred x₂ hx₂ ∈ U_d
        simpa [← hg₁, ← hg₂] using hquot
      exact (hcoset x₁ x₂ hx₁ hx₂ (hg₁ ▸ g₁.2) (hg₂ ▸ g₂.2)).mp heq
    have hdiff_lt : Valued.v (x₁.re * x₂.im - x₁.im * x₂.re) < 1 :=
      lt_of_le_of_lt hdiff_le (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    have h00_1 : g₁.1.1 0 0 = x₁.re := by rw [hg₁]; rfl
    have h00_2 : g₂.1.1 0 0 = x₂.re := by rw [hg₂]; rfl
    rw [h00_1, h00_2]
    constructor <;> intro hv
    · by_contra hne
      have him₂_1 : Valued.v x₂.im = 1 := (p24_eram1_either v hnorm x₂ hre₂ him₂ hnm₂).resolve_left hne
      have hv1 : Valued.v (x₁.re * x₂.im) = 1 := by rw [map_mul, hv, him₂_1, mul_one]
      have hv2 : Valued.v (x₁.im * x₂.re) < 1 := by
        rw [map_mul]
        calc Valued.v x₁.im * Valued.v x₂.re ≤ 1 * Valued.v x₂.re := mul_le_mul_of_nonneg_right him₁ zero_le
          _ < 1 := by rw [one_mul]; exact lt_of_le_of_ne hre₂ hne
      have hsub : Valued.v (x₁.re * x₂.im - x₁.im * x₂.re) = 1 := by
        refine le_antisymm (Valued.v.map_sub_le hv1.le hv2.le) ?_
        by_contra hlt; rw [not_le] at hlt
        have h_eq : x₁.re * x₂.im = (x₁.re * x₂.im - x₁.im * x₂.re) + x₁.im * x₂.re := by ring
        have hle := (Valuation.map_add_le_max' Valued.v (x₁.re * x₂.im - x₁.im * x₂.re) (x₁.im * x₂.re)).trans_lt
          (max_lt hlt hv2)
        exact absurd (by change Valued.v _ < 1 at hle; rwa [← h_eq, hv1] at hle) (lt_irrefl (1 : WithZero (Multiplicative ℤ)))
      exact absurd hdiff_lt (not_lt_of_ge hsub.ge)
    · by_contra hne
      have him₁_1 : Valued.v x₁.im = 1 := (p24_eram1_either v hnorm x₁ hre₁ him₁ hnm₁).resolve_left hne
      have hv1 : Valued.v (x₁.im * x₂.re) = 1 := by rw [map_mul, him₁_1, hv, one_mul]
      have hv2 : Valued.v (x₁.re * x₂.im) < 1 := by
        rw [map_mul]
        calc Valued.v x₁.re * Valued.v x₂.im ≤ Valued.v x₁.re * 1 := mul_le_mul_of_nonneg_left him₂ zero_le
          _ < 1 := by rw [mul_one]; exact lt_of_le_of_ne hre₁ hne
      have hsub : Valued.v (x₁.re * x₂.im - x₁.im * x₂.re) = 1 := by
        refine le_antisymm (Valued.v.map_sub_le hv2.le hv1.le) ?_
        by_contra hlt; rw [not_le] at hlt
        have h_eq : x₁.im * x₂.re = x₁.re * x₂.im + (-(x₁.re * x₂.im - x₁.im * x₂.re)) := by ring
        have hlt_neg : Valued.v (-(x₁.re * x₂.im - x₁.im * x₂.re)) < 1 := by rwa [Valuation.map_neg]
        have hle := (Valuation.map_add_le_max' Valued.v (x₁.re * x₂.im)
          (-(x₁.re * x₂.im - x₁.im * x₂.re))).trans_lt (max_lt hv2 hlt_neg)
        exact absurd (by change Valued.v _ < 1 at hle; rwa [← h_eq, hv1] at hle) (lt_irrefl (1 : WithZero (Multiplicative ℤ)))
      exact absurd hdiff_lt (not_lt_of_ge hsub.ge)
  let Q_d := New.LocInt v ⧸ (AddMonoidHom.mulLeft (p24_varpi_pow v d)).range
  let Q_dm1 := New.LocInt v ⧸ (AddMonoidHom.mulLeft (p24_varpi_pow v (d - 1))).range
  let _ := (p24_Q_card v d).1
  let _ := (p24_Q_card v (d - 1)).1
  have h_im_1_fn := fun (g : U) (hnv : Valued.v (g.1.1 0 0) ≠ 1) ↦
    p24_eram1_im_one v hq₀ hp₀ hirred hnorm g hnv
  have hs_le_fn := fun (g : U) (hnv : Valued.v (g.1.1 0 0) ≠ 1) ↦
    p24_eram1_s_le v g.1 g.2.2 hnv
  let toSum (g : U) : Q_d ⊕ Q_dm1 :=
    if hv : Valued.v (g.1.1 0 0) = 1 then
      let r_inv : New.LocInt v := ⟨(g.1.1 0 0)⁻¹, hunit_inv _ hv⟩
      let r_im : New.LocInt v := ⟨g.1.1 1 0, ((mem_intGL_iff_det_fin2 v g.1).mp g.2.2).1 1 0⟩
      Sum.inl (QuotientAddGroup.mk (r_inv * r_im))
    else
      let u_im_inv : New.LocInt v := ⟨(g.1.1 1 0)⁻¹, hunit_inv _ (h_im_1_fn g hv)⟩
      let s : New.LocInt v := ⟨ϖ_v.1⁻¹ * g.1.1 0 0, hs_le_fn g hv⟩
      Sum.inr (QuotientAddGroup.mk (u_im_inv * s))
  have htoSum_inl (g : U) (hv : Valued.v (g.1.1 0 0) = 1) :
      toSum g = Sum.inl (QuotientAddGroup.mk
        (⟨(g.1.1 0 0)⁻¹, hunit_inv _ hv⟩ * ⟨g.1.1 1 0, ((mem_intGL_iff_det_fin2 v g.1).mp g.2.2).1 1 0⟩)) :=
    dite_eq_left hv
  have htoSum_inr (g : U) (hnv : Valued.v (g.1.1 0 0) ≠ 1)
      (h_im_1 : Valued.v (g.1.1 1 0) = 1) (hs_le : Valued.v (ϖ_v.1⁻¹ * g.1.1 0 0) ≤ 1) :
      toSum g = Sum.inr (QuotientAddGroup.mk
        (⟨(g.1.1 1 0)⁻¹, hunit_inv _ h_im_1⟩ * ⟨ϖ_v.1⁻¹ * g.1.1 0 0, hs_le⟩)) :=
    dite_eq_right hnv
  let liftToSum : U ⧸ U_d.subgroupOf U → Q_d ⊕ Q_dm1 :=
    Quotient.lift toSum fun g₁ g₂ hrel ↦ by
      have hmem : (g₁⁻¹ * g₂ : U).1 ∈ U_d := (QuotientGroup.leftRel_apply (s := U_d.subgroupOf U)).mp hrel
      have hiff := hUd_sub_d g₁ g₂ hmem
      obtain ⟨x₁, hx₁, hg₁, _, _, _⟩ := hU_entry g₁.1 g₁.2
      obtain ⟨x₂, hx₂, hg₂, _, _, _⟩ := hU_entry g₂.1 g₂.2
      have hdiff_le : Valued.v (x₁.re * x₂.im - x₁.im * x₂.re) ≤ WithZero.exp (-(d : ℤ)) := by
        have heq : QuotientGroup.mk (s := U_d.subgroupOf U) ⟨ellToMatGL hirred x₁ hx₁, hg₁ ▸ g₁.2⟩ =
            QuotientGroup.mk ⟨ellToMatGL hirred x₂ hx₂, hg₂ ▸ g₂.2⟩ := by
          rw [QuotientGroup.eq]; change (ellToMatGL hirred x₁ hx₁)⁻¹ * ellToMatGL hirred x₂ hx₂ ∈ U_d
          simpa [← hg₁, ← hg₂] using hmem
        exact (hcoset x₁ x₂ hx₁ hx₂ (hg₁ ▸ g₁.2) (hg₂ ▸ g₂.2)).mp heq
      have h00_1 : g₁.1.1 0 0 = x₁.re := by rw [hg₁]; rfl
      have h10_1 : g₁.1.1 1 0 = x₁.im := by rw [hg₁]; rfl
      have h00_2 : g₂.1.1 0 0 = x₂.re := by rw [hg₂]; rfl
      have h10_2 : g₂.1.1 1 0 = x₂.im := by rw [hg₂]; rfl
      by_cases hv1 : Valued.v (g₁.1.1 0 0) = 1
      · have hv2 : Valued.v (g₂.1.1 0 0) = 1 := hiff.mp hv1
        rw [htoSum_inl g₁ hv1, htoSum_inl g₂ hv2]
        congr 1
        rw [QuotientAddGroup.eq, p24_mulLeft_iff v d]
        change Valued.v (-((g₁.1.1 0 0)⁻¹ * g₁.1.1 1 0) + (g₂.1.1 0 0)⁻¹ * g₂.1.1 1 0) ≤
          WithZero.exp (-(d : ℤ))
        have hne1 : x₁.re ≠ 0 := fun h0 ↦ by rw [h00_1, h0, map_zero] at hv1; exact zero_ne_one hv1
        have hne2 : x₂.re ≠ 0 := fun h0 ↦ by rw [h00_2, h0, map_zero] at hv2; exact zero_ne_one hv2
        have hv1' : Valued.v x₁.re = 1 := h00_1 ▸ hv1
        have hv2' : Valued.v x₂.re = 1 := h00_2 ▸ hv2
        have heq : -((g₁.1.1 0 0)⁻¹ * g₁.1.1 1 0) + (g₂.1.1 0 0)⁻¹ * g₂.1.1 1 0 =
            (x₁.re)⁻¹ * (x₂.re)⁻¹ * (x₁.re * x₂.im - x₁.im * x₂.re) := by
          rw [h00_1, h10_1, h00_2, h10_2]; field_simp [hne1, hne2]; ring
        rw [heq, map_mul, map_mul, map_inv₀, map_inv₀, hv1', hv2', inv_one, mul_one, one_mul]
        exact hdiff_le
      · have hv2 : Valued.v (g₂.1.1 0 0) ≠ 1 := mt hiff.mpr hv1
        have h10_1_v := h_im_1_fn g₁ hv1
        have h10_2_v := h_im_1_fn g₂ hv2
        rw [htoSum_inr g₁ hv1 h10_1_v (hs_le_fn g₁ hv1), htoSum_inr g₂ hv2 h10_2_v (hs_le_fn g₂ hv2)]
        congr 1
        rw [QuotientAddGroup.eq, p24_mulLeft_iff v (d - 1)]
        have hne1 : x₁.im ≠ 0 := fun h0 ↦ by rw [h10_1, h0, map_zero] at h10_1_v; exact zero_ne_one h10_1_v
        have hne2 : x₂.im ≠ 0 := fun h0 ↦ by rw [h10_2, h0, map_zero] at h10_2_v; exact zero_ne_one h10_2_v
        have h10_1' : Valued.v x₁.im = 1 := h10_1 ▸ h10_1_v
        have h10_2' : Valued.v x₂.im = 1 := h10_2 ▸ h10_2_v
        change Valued.v (-((g₁.1.1 1 0)⁻¹ * (ϖ_v.1⁻¹ * g₁.1.1 0 0)) +
            (g₂.1.1 1 0)⁻¹ * (ϖ_v.1⁻¹ * g₂.1.1 0 0)) ≤ WithZero.exp (-((d - 1 : ℕ) : ℤ))
        have heq : -((g₁.1.1 1 0)⁻¹ * (ϖ_v.1⁻¹ * g₁.1.1 0 0)) +
            (g₂.1.1 1 0)⁻¹ * (ϖ_v.1⁻¹ * g₂.1.1 0 0) =
            ϖ_v.1⁻¹ * (x₁.im)⁻¹ * (x₂.im)⁻¹ * (x₁.im * x₂.re - x₁.re * x₂.im) := by
          rw [h00_1, h10_1, h00_2, h10_2]; field_simp [hne1, hne2]; ring
        rw [heq, map_mul, map_mul, map_mul, map_inv₀, map_inv₀, map_inv₀, hϖ_v,
          h10_1', h10_2', inv_one, mul_one, mul_one,
          ← Valuation.map_neg Valued.v, neg_sub, ← WithZero.exp_neg, neg_neg]
        calc WithZero.exp 1 * Valued.v (x₁.re * x₂.im - x₁.im * x₂.re)
            ≤ WithZero.exp 1 * WithZero.exp (-(d : ℤ)) :=
              mul_le_mul_of_nonneg_left hdiff_le zero_le
          _ = WithZero.exp (-((d - 1 : ℕ) : ℤ)) := by
              rw [← WithZero.exp_add]; congr 1; omega
  have h_bij : Function.Bijective liftToSum := by
    constructor
    · intro q₁ q₂ h
      obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
      obtain ⟨x₁, hx₁, hg₁, _, _, _⟩ := hU_entry g₁.1 g₁.2
      obtain ⟨x₂, hx₂, hg₂, _, _, _⟩ := hU_entry g₂.1 g₂.2
      have h00_1 : g₁.1.1 0 0 = x₁.re := by rw [hg₁]; rfl
      have h10_1 : g₁.1.1 1 0 = x₁.im := by rw [hg₁]; rfl
      have h00_2 : g₂.1.1 0 0 = x₂.re := by rw [hg₂]; rfl
      have h10_2 : g₂.1.1 1 0 = x₂.im := by rw [hg₂]; rfl
      dsimp only [liftToSum, Quotient.lift_mk] at h
      by_cases hv1 : Valued.v (g₁.1.1 0 0) = 1 <;> by_cases hv2 : Valued.v (g₂.1.1 0 0) = 1
      · rw [htoSum_inl g₁ hv1, htoSum_inl g₂ hv2] at h
        have hmk := Sum.inl.inj h
        rw [QuotientAddGroup.eq, p24_mulLeft_iff v d] at hmk
        have hne1 : x₁.re ≠ 0 := fun h0 ↦ by rw [h00_1, h0, map_zero] at hv1; exact zero_ne_one hv1
        have hne2 : x₂.re ≠ 0 := fun h0 ↦ by rw [h00_2, h0, map_zero] at hv2; exact zero_ne_one hv2
        have hv1' : Valued.v x₁.re = 1 := h00_1 ▸ hv1
        have hv2' : Valued.v x₂.re = 1 := h00_2 ▸ hv2
        have heq : x₁.re * x₂.im - x₁.im * x₂.re =
            x₁.re * x₂.re * (-((g₁.1.1 0 0)⁻¹ * g₁.1.1 1 0) + (g₂.1.1 0 0)⁻¹ * g₂.1.1 1 0) := by
          rw [h00_1, h10_1, h00_2, h10_2]; field_simp [hne1, hne2]; ring
        have hle : Valued.v (x₁.re * x₂.im - x₁.im * x₂.re) ≤ WithZero.exp (-(d : ℤ)) := by
          rw [heq, map_mul, map_mul, hv1', hv2', one_mul, one_mul]
          exact hmk
        rw [show g₁ = ⟨ellToMatGL hirred x₁ hx₁, hg₁ ▸ g₁.2⟩ from Subtype.ext hg₁,
          show g₂ = ⟨ellToMatGL hirred x₂ hx₂, hg₂ ▸ g₂.2⟩ from Subtype.ext hg₂]
        exact (hcoset x₁ x₂ hx₁ hx₂ _ _).mpr hle
      · rw [htoSum_inl g₁ hv1, htoSum_inr g₂ hv2 (h_im_1_fn g₂ hv2) (hs_le_fn g₂ hv2)] at h
        cases h
      · rw [htoSum_inr g₁ hv1 (h_im_1_fn g₁ hv1) (hs_le_fn g₁ hv1), htoSum_inl g₂ hv2] at h
        cases h
      · have h10_1_v := h_im_1_fn g₁ hv1
        have h10_2_v := h_im_1_fn g₂ hv2
        rw [htoSum_inr g₁ hv1 h10_1_v (hs_le_fn g₁ hv1), htoSum_inr g₂ hv2 h10_2_v (hs_le_fn g₂ hv2)] at h
        have hmk := Sum.inr.inj h
        rw [QuotientAddGroup.eq, p24_mulLeft_iff v (d - 1)] at hmk
        have hne1 : x₁.im ≠ 0 := fun h0 ↦ by rw [h10_1, h0, map_zero] at h10_1_v; exact zero_ne_one h10_1_v
        have hne2 : x₂.im ≠ 0 := fun h0 ↦ by rw [h10_2, h0, map_zero] at h10_2_v; exact zero_ne_one h10_2_v
        have h10_1' : Valued.v x₁.im = 1 := h10_1 ▸ h10_1_v
        have h10_2' : Valued.v x₂.im = 1 := h10_2 ▸ h10_2_v
        have heq : x₁.re * x₂.im - x₁.im * x₂.re =
            ϖ_v.1 * x₁.im * x₂.im * (-(-((g₁.1.1 1 0)⁻¹ * (ϖ_v.1⁻¹ * g₁.1.1 0 0)) +
              (g₂.1.1 1 0)⁻¹ * (ϖ_v.1⁻¹ * g₂.1.1 0 0))) := by
          rw [h00_1, h10_1, h00_2, h10_2]; field_simp [hne1, hne2, ϖ_v.ne_zero]; ring
        have hle : Valued.v (x₁.re * x₂.im - x₁.im * x₂.re) ≤ WithZero.exp (-(d : ℤ)) := by
          rw [heq, map_mul, map_mul, map_mul, Valuation.map_neg Valued.v, hϖ_v,
            h10_1', h10_2', mul_one, mul_one]
          calc WithZero.exp (-1) * Valued.v (-((g₁.1.1 1 0)⁻¹ * (ϖ_v.1⁻¹ * g₁.1.1 0 0)) +
                  (g₂.1.1 1 0)⁻¹ * (ϖ_v.1⁻¹ * g₂.1.1 0 0))
              ≤ WithZero.exp (-1) * WithZero.exp (-((d - 1 : ℕ) : ℤ)) :=
                mul_le_mul_of_nonneg_left hmk zero_le
            _ = WithZero.exp (-(d : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
        rw [show g₁ = ⟨ellToMatGL hirred x₁ hx₁, hg₁ ▸ g₁.2⟩ from Subtype.ext hg₁,
          show g₂ = ⟨ellToMatGL hirred x₂ hx₂, hg₂ ▸ g₂.2⟩ from Subtype.ext hg₂]
        exact (hcoset x₁ x₂ hx₁ hx₂ _ _).mpr hle
    · rintro (q | q)
      · obtain ⟨r, rfl⟩ := Quotient.exists_rep q
        obtain ⟨hx, hxU⟩ := h_elt_in_U 1 r (Or.inl (by simp))
        refine ⟨QuotientGroup.mk ⟨ellToMatGL hirred ⟨1, r.1⟩ hx, hxU⟩, ?_⟩
        dsimp only [liftToSum, Quotient.lift_mk]
        have h00 : (ellToMatGL hirred ⟨1, r.1⟩ hx).1 0 0 = 1 := rfl
        have hv1 : Valued.v ((ellToMatGL hirred ⟨1, r.1⟩ hx).1 0 0) = 1 := by rw [h00, map_one]
        rw [htoSum_inl ⟨ellToMatGL hirred ⟨1, r.1⟩ hx, hxU⟩ hv1]
        congr 1; apply QuotientAddGroup.eq.mpr; rw [p24_mulLeft_iff v d]
        change Valued.v (-((1 : E)⁻¹ * r.1) + r.1) ≤ _
        simp
      · obtain ⟨s, rfl⟩ := Quotient.exists_rep q
        let a : New.LocInt v := ⟨ϖ_v.1 * s.1, by
          change Valued.v (ϖ_v.1 * s.1) ≤ 1
          rw [map_mul, hϖ_v]
          exact mul_le_one' (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega) s.2⟩
        obtain ⟨hx, hxU⟩ := h_elt_in_U a 1 (Or.inr ⟨rfl, by simp⟩)
        refine ⟨QuotientGroup.mk ⟨ellToMatGL hirred ⟨a.1, 1⟩ hx, hxU⟩, ?_⟩
        dsimp only [liftToSum, Quotient.lift_mk]
        have h00 : (ellToMatGL hirred ⟨a.1, 1⟩ hx).1 0 0 = ϖ_v.1 * s.1 := rfl
        have hnv : Valued.v ((ellToMatGL hirred ⟨a.1, 1⟩ hx).1 0 0) ≠ 1 := by
          rw [h00, map_mul, hϖ_v]
          intro h1
          have hle := mul_le_mul_of_nonneg_left s.2 (zero_le : 0 ≤ WithZero.exp (-1))
          rw [mul_one] at hle
          have : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1) := h1 ▸ hle
          rw [← WithZero.exp_zero, WithZero.exp_le_exp] at this
          omega
        have him1 : Valued.v ((ellToMatGL hirred ⟨a.1, 1⟩ hx).1 1 0) = 1 := by
          change Valued.v (1 : E) = 1; exact map_one _
        have hs_le' : Valued.v (ϖ_v.1⁻¹ * (ellToMatGL hirred ⟨a.1, 1⟩ hx).1 0 0) ≤ 1 := by
          change Valued.v (ϖ_v.1⁻¹ * (ϖ_v.1 * s.1)) ≤ 1
          rw [← mul_assoc, inv_mul_cancel₀ ϖ_v.ne_zero, one_mul]; exact s.2
        rw [htoSum_inr ⟨ellToMatGL hirred ⟨a.1, 1⟩ hx, hxU⟩ hnv him1 hs_le']
        congr 1; apply QuotientAddGroup.eq.mpr; rw [p24_mulLeft_iff v (d - 1)]
        change Valued.v (-((1 : E)⁻¹ * (ϖ_v.1⁻¹ * (ϖ_v.1 * s.1))) + s.1) ≤ _
        rw [inv_one, one_mul, ← mul_assoc, inv_mul_cancel₀ ϖ_v.ne_zero, one_mul, neg_add_cancel, map_zero]
        exact zero_le
  have hcard := Nat.card_congr (Equiv.ofBijective liftToSum h_bij)
  rw [Nat.card_sum, (p24_Q_card v d).2, (p24_Q_card v (d - 1)).2] at hcard
  exact hcard

end CoreIdentityElliptic

end Lib.HilbertGalois.QBCI
