module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP19
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP20
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section SplitVanish

omit [NumberField.IsTotallyReal F] in
lemma subgroup_commens_cocycle {G : Type*} [Group G] (A B C : Subgroup G)
    (hAB : Finite (A ⧸ (A ⊓ B).subgroupOf A)) (hBA : Finite (B ⧸ (A ⊓ B).subgroupOf B))
    (hBC : Finite (B ⧸ (B ⊓ C).subgroupOf B)) (hCB : Finite (C ⧸ (B ⊓ C).subgroupOf C))
    (hAC : Finite (A ⧸ (A ⊓ C).subgroupOf A)) (hCA : Finite (C ⧸ (A ⊓ C).subgroupOf C)) :
    ((Nat.card (A ⧸ (A ⊓ B).subgroupOf A) : ℂ) / (Nat.card (B ⧸ (A ⊓ B).subgroupOf B) : ℂ)) *
      ((Nat.card (B ⧸ (B ⊓ C).subgroupOf B) : ℂ) / (Nat.card (C ⧸ (B ⊓ C).subgroupOf C) : ℂ)) =
      (Nat.card (A ⧸ (A ⊓ C).subgroupOf A) : ℂ) / (Nat.card (C ⧸ (A ⊓ C).subgroupOf C) : ℂ) := by
  let D : Subgroup G := A ⊓ B ⊓ C
  have hfin_DA : Finite (A ⧸ D.subgroupOf A) := by
    let φ : A ⧸ D.subgroupOf A → (A ⧸ (A ⊓ B).subgroupOf A) × (A ⧸ (A ⊓ C).subgroupOf A) :=
      fun q => Quotient.liftOn' q (fun a => (a, a)) fun a₁ a₂ h => by
        rw [QuotientGroup.leftRel_apply] at h
        refine Prod.ext (Quotient.sound' ?_) (Quotient.sound' ?_) <;>
          rw [QuotientGroup.leftRel_apply]
        · exact ⟨h.1.1, h.1.2⟩
        · exact ⟨h.1.1, h.2⟩
    refine Finite.of_injective φ fun q₁ q₂ h => ?_
    induction q₁ using Quotient.inductionOn' with | h a₁ =>
    induction q₂ using Quotient.inductionOn' with | h a₂ =>
    have hp := Prod.ext_iff.mp h
    have h₁ := (QuotientGroup.leftRel_apply).mp (Quotient.exact' hp.1)
    have h₂ := (QuotientGroup.leftRel_apply).mp (Quotient.exact' hp.2)
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    exact ⟨⟨h₁.1, h₁.2⟩, h₂.2⟩
  have hfin_DB : Finite (B ⧸ D.subgroupOf B) := by
    let φ : B ⧸ D.subgroupOf B → (B ⧸ (A ⊓ B).subgroupOf B) × (B ⧸ (B ⊓ C).subgroupOf B) :=
      fun q => Quotient.liftOn' q (fun b => (b, b)) fun b₁ b₂ h => by
        rw [QuotientGroup.leftRel_apply] at h
        refine Prod.ext (Quotient.sound' ?_) (Quotient.sound' ?_) <;>
          rw [QuotientGroup.leftRel_apply]
        · exact h.1
        · exact ⟨h.1.2, h.2⟩
    refine Finite.of_injective φ fun q₁ q₂ h => ?_
    induction q₁ using Quotient.inductionOn' with | h b₁ =>
    induction q₂ using Quotient.inductionOn' with | h b₂ =>
    have hp := Prod.ext_iff.mp h
    have h₁ := (QuotientGroup.leftRel_apply).mp (Quotient.exact' hp.1)
    have h₂ := (QuotientGroup.leftRel_apply).mp (Quotient.exact' hp.2)
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    exact ⟨h₁, h₂.2⟩
  have hfin_DC : Finite (C ⧸ D.subgroupOf C) := by
    let φ : C ⧸ D.subgroupOf C → (C ⧸ (A ⊓ C).subgroupOf C) × (C ⧸ (B ⊓ C).subgroupOf C) :=
      fun q => Quotient.liftOn' q (fun c => (c, c)) fun c₁ c₂ h => by
        rw [QuotientGroup.leftRel_apply] at h
        refine Prod.ext (Quotient.sound' ?_) (Quotient.sound' ?_) <;>
          rw [QuotientGroup.leftRel_apply]
        · exact ⟨h.1.1, h.2⟩
        · exact ⟨h.1.2, h.2⟩
    refine Finite.of_injective φ fun q₁ q₂ h => ?_
    induction q₁ using Quotient.inductionOn' with | h c₁ =>
    induction q₂ using Quotient.inductionOn' with | h c₂ =>
    have hp := Prod.ext_iff.mp h
    have h₁ := (QuotientGroup.leftRel_apply).mp (Quotient.exact' hp.1)
    have h₂ := (QuotientGroup.leftRel_apply).mp (Quotient.exact' hp.2)
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    exact ⟨⟨h₁.1, h₂.1⟩, h₂.2⟩
  have hfin_DAB : Finite ((A ⊓ B : Subgroup G) ⧸ D.subgroupOf (A ⊓ B)) := by
    let φ : (A ⊓ B : Subgroup G) ⧸ D.subgroupOf (A ⊓ B) → A ⧸ D.subgroupOf A :=
      fun q => Quotient.liftOn' q (fun x => QuotientGroup.mk (⟨x.1, x.2.1⟩ : A)) fun x₁ x₂ h => by
        apply QuotientGroup.eq.mpr
        rw [QuotientGroup.leftRel_apply] at h
        exact h
    refine Finite.of_injective φ fun q₁ q₂ h => ?_
    induction q₁ using Quotient.inductionOn' with | h x₁ =>
    induction q₂ using Quotient.inductionOn' with | h x₂ =>
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.mp
      (show QuotientGroup.mk (⟨x₁.1, x₁.2.1⟩ : A) = QuotientGroup.mk (⟨x₂.1, x₂.2.1⟩ : A) from h)
  have hfin_DBC : Finite ((B ⊓ C : Subgroup G) ⧸ D.subgroupOf (B ⊓ C)) := by
    let φ : (B ⊓ C : Subgroup G) ⧸ D.subgroupOf (B ⊓ C) → B ⧸ D.subgroupOf B :=
      fun q => Quotient.liftOn' q (fun x => QuotientGroup.mk (⟨x.1, x.2.1⟩ : B)) fun x₁ x₂ h => by
        apply QuotientGroup.eq.mpr
        rw [QuotientGroup.leftRel_apply] at h
        exact h
    refine Finite.of_injective φ fun q₁ q₂ h => ?_
    induction q₁ using Quotient.inductionOn' with | h x₁ =>
    induction q₂ using Quotient.inductionOn' with | h x₂ =>
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.mp
      (show QuotientGroup.mk (⟨x₁.1, x₁.2.1⟩ : B) = QuotientGroup.mk (⟨x₂.1, x₂.2.1⟩ : B) from h)
  have hfin_DAC : Finite ((A ⊓ C : Subgroup G) ⧸ D.subgroupOf (A ⊓ C)) := by
    let φ : (A ⊓ C : Subgroup G) ⧸ D.subgroupOf (A ⊓ C) → A ⧸ D.subgroupOf A :=
      fun q => Quotient.liftOn' q (fun x => QuotientGroup.mk (⟨x.1, x.2.1⟩ : A)) fun x₁ x₂ h => by
        apply QuotientGroup.eq.mpr
        rw [QuotientGroup.leftRel_apply] at h
        exact h
    refine Finite.of_injective φ fun q₁ q₂ h => ?_
    induction q₁ using Quotient.inductionOn' with | h x₁ =>
    induction q₂ using Quotient.inductionOn' with | h x₂ =>
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.mp
      (show QuotientGroup.mk (⟨x₁.1, x₁.2.1⟩ : A) = QuotientGroup.mk (⟨x₂.1, x₂.2.1⟩ : A) from h)
  have hcard_mul (X Y : Subgroup G) (hY : Y ≤ X) (hD_le : D ≤ Y)
      [Finite (X ⧸ Y.subgroupOf X)] [Finite (Y ⧸ D.subgroupOf Y)] [Finite (X ⧸ D.subgroupOf X)] :
      Nat.card (X ⧸ Y.subgroupOf X) * Nat.card (Y ⧸ D.subgroupOf Y) = Nat.card (X ⧸ D.subgroupOf X) := by
    let QX := X ⧸ D.subgroupOf X
    let QY := Y ⧸ D.subgroupOf Y
    let QXY := X ⧸ Y.subgroupOf X
    let π : X → QXY := fun x => QuotientGroup.mk x
    let π_q : QX → QXY := fun q =>
      Quotient.liftOn' q (fun x => π x) fun x₁ x₂ h => by
        rw [QuotientGroup.leftRel_apply] at h
        exact QuotientGroup.eq.mpr (hD_le h)
    have hremY (q : QX) : ((π_q q).out⁻¹ * q.out).1 ∈ Y := by
      have h1 : (QuotientGroup.mk (π_q q).out : QXY) = (QuotientGroup.mk q.out : QXY) := by
        rw [QuotientGroup.out_eq' (π_q q)]
        conv_lhs => rw [← QuotientGroup.out_eq' q]
        rfl
      simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.mp h1
    let toFun : QX → QY × QXY := fun q =>
      (QuotientGroup.mk ⟨((π_q q).out⁻¹ * q.out).1, hremY q⟩, π_q q)
    let invFun : QY × QXY → QX := fun p =>
      QuotientGroup.mk (p.2.out * ⟨p.1.out.1, hY p.1.out.2⟩)
    have heqv : QX ≃ QY × QXY :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun q => by
          dsimp [toFun, invFun]
          set y₀ : Y := ⟨((π_q q).out⁻¹ * q.out).1, hremY q⟩
          have hout_eq : (QuotientGroup.mk y₀ : QY).out.1⁻¹ * y₀.1 ∈ D := by
            simpa [Subgroup.mem_subgroupOf] using
              QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk y₀ : QY))
          conv_rhs => rw [← QuotientGroup.out_eq' q]
          apply QuotientGroup.eq.mpr
          change (((π_q q).out * ⟨(QuotientGroup.mk y₀ : QY).out.1,
              hY (QuotientGroup.mk y₀ : QY).out.2⟩ : X)⁻¹ * q.out : X).1 ∈ D
          have hval : (((π_q q).out * ⟨(QuotientGroup.mk y₀ : QY).out.1,
              hY (QuotientGroup.mk y₀ : QY).out.2⟩ : X)⁻¹ * q.out : X).1 =
              (QuotientGroup.mk y₀ : QY).out.1⁻¹ * y₀.1 := by
            dsimp [y₀]; simp [_root_.mul_inv_rev, mul_assoc]
          rw [hval]
          exact hout_eq
        right_inv := fun ⟨b, c⟩ => by
          dsimp [toFun, invFun]
          set x : X := c.out * ⟨b.out.1, hY b.out.2⟩
          have hπx : π_q (QuotientGroup.mk x) = c := by
            change QuotientGroup.mk x = c
            conv_rhs => rw [← QuotientGroup.out_eq' c]
            apply QuotientGroup.eq.mpr
            change (x⁻¹ * c.out : X).1 ∈ Y
            rw [show x = c.out * ⟨b.out.1, hY b.out.2⟩ from rfl, _root_.mul_inv_rev,
              mul_assoc, inv_mul_cancel, mul_one]
            exact Y.inv_mem b.out.2
          have hfst : QuotientGroup.mk ⟨((π_q (QuotientGroup.mk x)).out⁻¹ * (QuotientGroup.mk x).out).1,
              hremY (QuotientGroup.mk x)⟩ = b := by
            have hx_out : (x.1⁻¹ * (QuotientGroup.mk x : QX).out.1) ∈ D := by
              simpa [Subgroup.mem_subgroupOf] using
                QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk x : QX)).symm
            conv_rhs => rw [← QuotientGroup.out_eq' b]
            apply QuotientGroup.eq.mpr
            change (⟨((π_q (QuotientGroup.mk x : QX)).out⁻¹ * (QuotientGroup.mk x : QX).out).1,
              hremY (QuotientGroup.mk x : QX)⟩⁻¹ * b.out : Y).1 ∈ D
            have h1 : (⟨((π_q (QuotientGroup.mk x : QX)).out⁻¹ * (QuotientGroup.mk x : QX).out).1,
                hremY (QuotientGroup.mk x : QX)⟩⁻¹ * b.out : Y).1 =
                ((x.1⁻¹ * (QuotientGroup.mk x : QX).out.1))⁻¹ := by
              simp only [hπx]
              change ((c.out : G)⁻¹ * (QuotientGroup.mk x : QX).out.1)⁻¹ * b.out.1 =
                (x.1⁻¹ * (QuotientGroup.mk x : QX).out.1)⁻¹
              rw [show x.1 = c.out.1 * b.out.1 from rfl]
              group
            rw [h1]
            exact D.inv_mem hx_out
          exact Prod.ext hfst hπx }
    rw [Nat.card_congr heqv, Nat.card_prod, mul_comm]
  have h1 := hcard_mul A (A ⊓ B) inf_le_left (fun x hx => hx.1)
  have h2 := hcard_mul B (A ⊓ B) inf_le_right (fun x hx => hx.1)
  have h3 := hcard_mul B (B ⊓ C) inf_le_left (fun x hx => ⟨hx.1.2, hx.2⟩)
  have h4 := hcard_mul C (B ⊓ C) inf_le_right (fun x hx => ⟨hx.1.2, hx.2⟩)
  have h5 := hcard_mul A (A ⊓ C) inf_le_left (fun x hx => ⟨hx.1.1, hx.2⟩)
  have h6 := hcard_mul C (A ⊓ C) inf_le_right (fun x hx => ⟨hx.1.1, hx.2⟩)
  have hDB_nz : (Nat.card (B ⧸ D.subgroupOf B) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hDC_nz : (Nat.card (C ⧸ D.subgroupOf C) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hBA_nz : (Nat.card (B ⧸ (A ⊓ B).subgroupOf B) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hCB_nz : (Nat.card (C ⧸ (B ⊓ C).subgroupOf C) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hCA_nz : (Nat.card (C ⧸ (A ⊓ C).subgroupOf C) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hc1 : (Nat.card (A ⧸ (A ⊓ B).subgroupOf A) : ℂ) * (Nat.card ((A ⊓ B : Subgroup G) ⧸ D.subgroupOf (A ⊓ B)) : ℂ) =
      (Nat.card (A ⧸ D.subgroupOf A) : ℂ) := by exact_mod_cast h1
  have hc2 : (Nat.card (B ⧸ (A ⊓ B).subgroupOf B) : ℂ) * (Nat.card ((A ⊓ B : Subgroup G) ⧸ D.subgroupOf (A ⊓ B)) : ℂ) =
      (Nat.card (B ⧸ D.subgroupOf B) : ℂ) := by exact_mod_cast h2
  have hc3 : (Nat.card (B ⧸ (B ⊓ C).subgroupOf B) : ℂ) * (Nat.card ((B ⊓ C : Subgroup G) ⧸ D.subgroupOf (B ⊓ C)) : ℂ) =
      (Nat.card (B ⧸ D.subgroupOf B) : ℂ) := by exact_mod_cast h3
  have hc4 : (Nat.card (C ⧸ (B ⊓ C).subgroupOf C) : ℂ) * (Nat.card ((B ⊓ C : Subgroup G) ⧸ D.subgroupOf (B ⊓ C)) : ℂ) =
      (Nat.card (C ⧸ D.subgroupOf C) : ℂ) := by exact_mod_cast h4
  have hc5 : (Nat.card (A ⧸ (A ⊓ C).subgroupOf A) : ℂ) * (Nat.card ((A ⊓ C : Subgroup G) ⧸ D.subgroupOf (A ⊓ C)) : ℂ) =
      (Nat.card (A ⧸ D.subgroupOf A) : ℂ) := by exact_mod_cast h5
  have hc6 : (Nat.card (C ⧸ (A ⊓ C).subgroupOf C) : ℂ) * (Nat.card ((A ⊓ C : Subgroup G) ⧸ D.subgroupOf (A ⊓ C)) : ℂ) =
      (Nat.card (C ⧸ D.subgroupOf C) : ℂ) := by exact_mod_cast h6
  have h12 : (Nat.card (A ⧸ (A ⊓ B).subgroupOf A) : ℂ) / (Nat.card (B ⧸ (A ⊓ B).subgroupOf B) : ℂ) =
      (Nat.card (A ⧸ D.subgroupOf A) : ℂ) / (Nat.card (B ⧸ D.subgroupOf B) : ℂ) := by
    rw [div_eq_div_iff hBA_nz hDB_nz, ← hc1, ← hc2]; ring
  have h34 : (Nat.card (B ⧸ (B ⊓ C).subgroupOf B) : ℂ) / (Nat.card (C ⧸ (B ⊓ C).subgroupOf C) : ℂ) =
      (Nat.card (B ⧸ D.subgroupOf B) : ℂ) / (Nat.card (C ⧸ D.subgroupOf C) : ℂ) := by
    rw [div_eq_div_iff hCB_nz hDC_nz, ← hc3, ← hc4]; ring
  have h56 : (Nat.card (A ⧸ (A ⊓ C).subgroupOf A) : ℂ) / (Nat.card (C ⧸ (A ⊓ C).subgroupOf C) : ℂ) =
      (Nat.card (A ⧸ D.subgroupOf A) : ℂ) / (Nat.card (C ⧸ D.subgroupOf C) : ℂ) := by
    rw [div_eq_div_iff hCA_nz hDC_nz, ← hc5, ← hc6]; ring
  rw [h12, h34, h56, div_mul_div_cancel₀ hDB_nz]

omit [NumberField.IsTotallyReal F] in
lemma quotient_inf_congr_mulAut {G : Type*} [Group G] (φ : MulAut G)
    (X Y X' Y' : Subgroup G) (hX : X.map φ.toMonoidHom = X') (hY : Y.map φ.toMonoidHom = Y') :
    Nat.card (X ⧸ (X ⊓ Y).subgroupOf X) = Nat.card (X' ⧸ (X' ⊓ Y').subgroupOf X') := by
  let toFun : (X ⧸ (X ⊓ Y).subgroupOf X) → (X' ⧸ (X' ⊓ Y').subgroupOf X') := fun q =>
    Quotient.liftOn' q (fun x => QuotientGroup.mk ⟨φ x.1, by rw [← hX]; exact Subgroup.mem_map_of_mem _ x.2⟩)
      fun x₁ x₂ h => by
        rw [QuotientGroup.leftRel_apply] at h
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
        have h1 : (⟨φ x₁.1, by rw [← hX]; exact Subgroup.mem_map_of_mem _ x₁.2⟩⁻¹ *
            ⟨φ x₂.1, by rw [← hX]; exact Subgroup.mem_map_of_mem _ x₂.2⟩ : X').1 = φ (x₁.1⁻¹ * x₂.1) := by
          simp [map_mul, map_inv]
        change _ ∈ X' ⊓ Y'
        rw [h1]
        exact ⟨by rw [← hX]; exact Subgroup.mem_map_of_mem _ h.1,
          by rw [← hY]; exact Subgroup.mem_map_of_mem _ h.2⟩
  have hinv_mem (x' : X') : φ.symm x'.1 ∈ X := by
    have hm : x'.1 ∈ X.map φ.toMonoidHom := hX ▸ x'.2
    obtain ⟨x, hx, hfx⟩ := Subgroup.mem_map.mp hm
    change φ x = x'.1 at hfx
    rw [← hfx]; simpa using hx
  let invFun : (X' ⧸ (X' ⊓ Y').subgroupOf X') → (X ⧸ (X ⊓ Y).subgroupOf X) := fun q =>
    Quotient.liftOn' q (fun x' => QuotientGroup.mk ⟨φ.symm x'.1, hinv_mem x'⟩)
      fun x₁ x₂ h => by
        rw [QuotientGroup.leftRel_apply] at h
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
        have h1 : (⟨φ.symm x₁.1, hinv_mem x₁⟩⁻¹ * ⟨φ.symm x₂.1, hinv_mem x₂⟩ : X).1 =
            φ.symm (x₁.1⁻¹ * x₂.1) := by
          simp [map_mul, map_inv]
        change _ ∈ X ⊓ Y
        rw [h1]
        refine ⟨?_, ?_⟩
        · have hm1 : x₁.1⁻¹ * x₂.1 ∈ X.map φ.toMonoidHom := by
            rw [hX]
            change (x₁⁻¹ * x₂ : X').1 ∈ X'
            exact h.1
          obtain ⟨a, ha, hfa⟩ := Subgroup.mem_map.mp hm1
          change φ a = x₁.1⁻¹ * x₂.1 at hfa
          rw [← hfa]; simpa using ha
        · have hm2 : x₁.1⁻¹ * x₂.1 ∈ Y.map φ.toMonoidHom := by
            rw [hY]
            change (x₁⁻¹ * x₂ : X').1 ∈ Y'
            exact h.2
          obtain ⟨b, hb, hfb⟩ := Subgroup.mem_map.mp hm2
          change φ b = x₁.1⁻¹ * x₂.1 at hfb
          rw [← hfb]; simpa using hb
  refine Nat.card_congr ⟨toFun, invFun, ?_, ?_⟩
  · intro q
    induction q using Quotient.inductionOn' with | h x =>
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
    have hx_im : φ x.1 ∈ X' := by rw [← hX]; exact Subgroup.mem_map_of_mem _ x.2
    have heq : (⟨φ.symm (φ x.1), hinv_mem ⟨φ x.1, hx_im⟩⟩ : X) = x :=
      Subtype.ext (φ.symm_apply_apply x.1)
    change (_⁻¹ * _ : X).1 ∈ X ⊓ Y
    rw [heq, inv_mul_cancel]
    exact (X ⊓ Y).one_mem
  · intro q
    induction q using Quotient.inductionOn' with | h x' =>
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
    have hmem' : φ (φ.symm x'.1) ∈ X' := by
      have hm : φ (φ.symm x'.1) ∈ X.map φ.toMonoidHom := Subgroup.mem_map_of_mem _ (hinv_mem x')
      rwa [hX] at hm
    have heq : (⟨φ (φ.symm x'.1), hmem'⟩ : X') = x' := Subtype.ext (φ.apply_symm_apply x'.1)
    change (_⁻¹ * _ : X').1 ∈ X' ⊓ Y'
    rw [heq, inv_mul_cancel]
    exact (X' ⊓ Y').one_mem

omit [NumberField.IsTotallyReal F] in
lemma finite_subgroup_inter_K_tree (v₀ : New.FinPlace F)
    (Z : Subgroup (GL (Fin 2) (New.LocField v₀))) (x y : GL (Fin 2) (New.LocField v₀)) :
    let Kx := Z ⊓ (K_tree v₀).map (MulAut.conj x).toMonoidHom
    let Ky := Z ⊓ (K_tree v₀).map (MulAut.conj y).toMonoidHom
    Finite (Kx ⧸ (Kx ⊓ Ky).subgroupOf Kx) := by
  intro Kx Ky
  have _ : Finite (K_tree v₀ ⧸
      (K_tree v₀ ⊓ (K_tree v₀).map (MulAut.conj (x⁻¹ * y)).toMonoidHom).subgroupOf (K_tree v₀)) :=
    finite_K_tree_inter_conj v₀ (x⁻¹ * y)
  have hconj_x (a : Kx) : x⁻¹ * a.1 * x ∈ K_tree v₀ := by
    obtain ⟨k, hk, hka⟩ := a.2.2
    change x * k * x⁻¹ = a.1 at hka
    have heq : x⁻¹ * a.1 * x = k := by rw [← hka]; group
    rwa [heq]
  let φ : Kx ⧸ (Kx ⊓ Ky).subgroupOf Kx →
      K_tree v₀ ⧸ (K_tree v₀ ⊓ (K_tree v₀).map (MulAut.conj (x⁻¹ * y)).toMonoidHom).subgroupOf (K_tree v₀) :=
    fun q => Quotient.liftOn' q (fun a => QuotientGroup.mk ⟨x⁻¹ * a.1 * x, hconj_x a⟩) fun a b h => by
        rw [QuotientGroup.leftRel_apply] at h
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
        have h1 : (⟨x⁻¹ * a.1 * x, hconj_x a⟩⁻¹ * ⟨x⁻¹ * b.1 * x, hconj_x b⟩ : K_tree v₀).1 =
            x⁻¹ * (a.1⁻¹ * b.1) * x := by
          change (x⁻¹ * a.1 * x)⁻¹ * (x⁻¹ * b.1 * x) = _; group
        change _ ∈ _
        rw [h1]
        refine ⟨?_, ?_⟩
        · obtain ⟨k, hk, hka⟩ := h.1.2
          change x * k * x⁻¹ = (a⁻¹ * b : Kx).1 at hka
          have heq : x⁻¹ * (a.1⁻¹ * b.1) * x = k := by
            change x⁻¹ * (a⁻¹ * b : Kx).1 * x = k
            rw [← hka]; group
          rwa [heq]
        · obtain ⟨k, hk, hka⟩ := h.2.2
          change y * k * y⁻¹ = (a⁻¹ * b : Kx).1 at hka
          change _ ∈ (K_tree v₀).map (MulAut.conj (x⁻¹ * y)).toMonoidHom
          rw [Subgroup.mem_map]
          refine ⟨k, hk, ?_⟩
          change (x⁻¹ * y) * k * (x⁻¹ * y)⁻¹ = x⁻¹ * (a.1⁻¹ * b.1) * x
          have hka' : y * k * y⁻¹ = a.1⁻¹ * b.1 := hka
          rw [← hka']; group
  refine Finite.of_injective φ fun q₁ q₂ h => ?_
  induction q₁ using Quotient.inductionOn' with | h a =>
  induction q₂ using Quotient.inductionOn' with | h b =>
  have hrel := QuotientGroup.eq.mp h
  apply QuotientGroup.eq.mpr
  rw [Subgroup.mem_subgroupOf]
  have h1 : (⟨x⁻¹ * a.1 * x, hconj_x a⟩⁻¹ * ⟨x⁻¹ * b.1 * x, hconj_x b⟩ : K_tree v₀).1 =
      x⁻¹ * (a.1⁻¹ * b.1) * x := by
    change (x⁻¹ * a.1 * x)⁻¹ * (x⁻¹ * b.1 * x) = _; group
  rw [Subgroup.mem_subgroupOf] at hrel
  have hrel' : x⁻¹ * (a.1⁻¹ * b.1) * x ∈
      K_tree v₀ ⊓ (K_tree v₀).map (MulAut.conj (x⁻¹ * y)).toMonoidHom := by
    rwa [← h1]
  refine ⟨Kx.mul_mem (Kx.inv_mem a.2) b.2, Z.mul_mem (Z.inv_mem a.2.1) b.2.1, ?_⟩
  obtain ⟨k, hk, hka⟩ := hrel'.2
  change _ ∈ (K_tree v₀).map (MulAut.conj y).toMonoidHom
  rw [Subgroup.mem_map]
  refine ⟨k, hk, ?_⟩
  change (x⁻¹ * y) * k * (x⁻¹ * y)⁻¹ = x⁻¹ * (a.1⁻¹ * b.1) * x at hka
  change y * k * y⁻¹ = a.1⁻¹ * b.1
  calc y * k * y⁻¹ = x * ((x⁻¹ * y) * k * (x⁻¹ * y)⁻¹) * x⁻¹ := by group
    _ = x * (x⁻¹ * (a.1⁻¹ * b.1) * x) * x⁻¹ := by rw [hka]
    _ = a.1⁻¹ * b.1 := by group

end SplitVanish

end Lib.HilbertGalois.LCO
