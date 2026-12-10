module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.DiamondIdealReps
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.EtaleDiamondLin
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.SheafLinTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamond
import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondDet
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# `O_unr`-Integral Diamond Hodge Linearization on `ω_{U_c}`

Instantiates `EtaleDiamondHodgeData` on `(unramifiedCurve U c, unramifiedAbelian U c)` from
prime-to-`p` RM ideal-quotient isogenies `RMDiamondIsogenyData`, supplying:
- the exact `Norm(𝔞)⁻¹` unit normalization and `σU`-invariance,
- unit & 1-cocycle coherence via `rmAbelianScheme_det_over_baseChange` and
  `absNorm_span_singleton_eq_algebraNorm_of_isTotallyPositive`,
- `mkRMDiamondHodgeLinearization`: `SheafLinearization σU (globalHodgeLine U_c A_c g).obj`,
- `mkRMDiamondHodgeLinearizationCover`: pullback to any equivariant cover `f : U' ⟶ U_c`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain Limits
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section RMDiamondOnUnramifiedCurve

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Concrete prime-to-`p` RM ideal-quotient diamond data on `(unramifiedCurve U c, unramifiedAbelian U c)`,
automatically discharging `u d = (Ideal.absNorm (𝔞 d))⁻¹`, `σU`-invariance, unit coherence, and
cocycle coherence via `rmAbelianScheme_det_over_baseChange`. -/
structure RMDiamondIsogenyData (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) {G : Type} [Group G] (σU : G →* Aut (unramifiedCurve U c)) : Type 1 where
  𝔞 : G → Ideal (𝓞 F)
  h𝔞_ne : ∀ d, 𝔞 d ≠ ⊥
  hp_ndvd : ∀ d, ¬ p ∣ Ideal.absNorm (𝔞 d)
  ψ : ∀ d, (rmIdealQuotient U c (𝔞 d) (h𝔞_ne d) (hp_ndvd d)).quotient ≅
    (unramifiedAbelian U c).baseChange (σU d⁻¹).asIso.hom
  h_one : ∃ α₁ β₁ : 𝓞 F, NumberField.IsTotallyPositive (α₁ : F) ∧
    NumberField.IsTotallyPositive (β₁ : F) ∧
    ¬ p ∣ Ideal.absNorm (Ideal.span {α₁}) ∧ ¬ p ∣ Ideal.absNorm (Ideal.span {β₁}) ∧
    𝔞 1 * Ideal.span {β₁} = Ideal.span {α₁} ∧
    (unramifiedRMAction U c).act β₁ ≫
      (rmIdealQuotient U c (𝔞 1) (h𝔞_ne 1) (hp_ndvd 1)).π ≫ (ψ 1).hom ≫
      (eqToIso (congrArg (unramifiedAbelian U c).baseChange (aut_inv_one_hom σU)) ≪≫
        abelianBaseChangeIdIso (unramifiedAbelian U c)).hom =
      (unramifiedRMAction U c).act α₁
  h_mul : ∀ d₁ d₂ : G,
    let φ : ∀ d : G, unramifiedAbelian U c ⟶
        (unramifiedAbelian U c).baseChange (σU d⁻¹).asIso.hom :=
      fun d ↦ (rmIdealQuotient U c (𝔞 d) (h𝔞_ne d) (hp_ndvd d)).π ≫ (ψ d).hom
    let e₁₂ := abelianBaseChangeCompIso (unramifiedAbelian U c)
        (σU d₂⁻¹).asIso.hom (σU d₁⁻¹).asIso.hom ≪≫
      eqToIso (congrArg (unramifiedAbelian U c).baseChange (aut_inv_mul_hom σU d₁ d₂).symm)
    ∃ α β : 𝓞 F, NumberField.IsTotallyPositive (α : F) ∧
      NumberField.IsTotallyPositive (β : F) ∧
      ¬ p ∣ Ideal.absNorm (Ideal.span {α}) ∧ ¬ p ∣ Ideal.absNorm (Ideal.span {β}) ∧
      𝔞 (d₁ * d₂) * Ideal.span {β} = 𝔞 d₁ * 𝔞 d₂ * Ideal.span {α} ∧
      (unramifiedRMAction U c).act β ≫ φ (d₁ * d₂) =
        (unramifiedRMAction U c).act α ≫ φ d₁ ≫
          baseChangeMap (σU d₁⁻¹).asIso.hom (φ d₂) ≫ e₁₂.hom

/-- For totally positive `α : 𝓞 F` prime to `p`, `(unramifiedRMAction U c).act α` acts on
`globalHodgeLine U_c A_c g` by `Ideal.absNorm (Ideal.span {α})`. -/
lemma hodgeIso_rmAct_totPos (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) {α : 𝓞 F} (hα_pos : NumberField.IsTotallyPositive (α : F))
    (hp : ¬ p ∣ Ideal.absNorm (Ideal.span {α})) :
    let hN := isUnit_natCast_unramifiedCurve U c (Ideal.absNorm (Ideal.span {α})) hp
    have : Etale (AbelianScheme.toOverHom ((unramifiedRMAction U c).act α)).left :=
      (etale_rmAct_of_isUnit_absNorm (unramifiedAbelian U c) (unramifiedRMAction U c) hN).1
    (hodgeIso_of_etaleIsog (unramifiedCurve U c) (Module.finrank ℚ F)
      ((unramifiedRMAction U c).act α)).hom.hom =
      (globalHodgeLine (unramifiedCurve U c) (unramifiedAbelian U c)
        (Module.finrank ℚ F)).obj.globalSectionsSmul
        ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(unramifiedCurve U c, ⊤)) := by
  intro hN _
  have hα : α ≠ 0 := fun h ↦ by
    have := NumberField.isTotallyPositive_iff.mp hα_pos
      (Classical.arbitrary (InfinitePlace F)) (IsTotallyReal.isReal _)
    simp [h] at this
  have hdet := rmAbelianScheme_det_over_baseChange (U.G.X c) (unramifiedToUab U c) α hα hN
  rw [← absNorm_span_singleton_eq_algebraNorm_of_isTotallyPositive hα_pos] at hdet
  dsimp only [unramifiedAbelian, unramifiedRMAction]
  simpa using hdet

/-- Convert concrete `RMDiamondIsogenyData` on `(U_c, A_c)` into `EtaleDiamondHodgeData` with exact
unit cocycle `u d = (Ideal.absNorm (𝔞 d))⁻¹`. -/
def RMDiamondIsogenyData.toEtaleDiamondHodgeData (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) {G : Type} [Group G] {σU : G →* Aut (unramifiedCurve U c)}
    (R : RMDiamondIsogenyData U c σU) :
    EtaleDiamondHodgeData σU (unramifiedAbelian U c) (Module.finrank ℚ F) where
  φ d := (rmIdealQuotient U c (R.𝔞 d) (R.h𝔞_ne d) (R.hp_ndvd d)).π ≫ (R.ψ d).hom
  etale_φ d := by
    have := (rmIdealQuotient U c (R.𝔞 d) (R.h𝔞_ne d) (R.hp_ndvd d)).etale
    have := isIso_toOverHom_of_isIso (R.ψ d).hom
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  u d := (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm (R.𝔞 d)) (R.hp_ndvd d)).unit⁻¹
  hu_inv d₁ d₂ := by
    let u₀ := (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm (R.𝔞 d₂)) (R.hp_ndvd d₂)).unit
    have hmul := congrArg ((σU d₁⁻¹).asIso.hom.appTop.hom) u₀.mul_inv
    rw [map_mul, map_one, show (u₀ : Γ(unramifiedCurve U c, ⊤)) = (Ideal.absNorm (R.𝔞 d₂) : ℕ)
      from IsUnit.unit_spec _, map_natCast] at hmul
    calc (σU d₁⁻¹).asIso.hom.appTop.hom (u₀⁻¹).1
        = (u₀⁻¹).1 * (((Ideal.absNorm (R.𝔞 d₂) : ℕ) : Γ(unramifiedCurve U c, ⊤)) *
            (σU d₁⁻¹).asIso.hom.appTop.hom (u₀⁻¹).1) := by
          rw [← mul_assoc, ← show (u₀ : Γ(unramifiedCurve U c, ⊤)) = _ from IsUnit.unit_spec _,
            u₀.inv_mul, one_mul]
      _ = (u₀⁻¹).1 := by rw [hmul, mul_one]
  h_one := by
    obtain ⟨α₁, β₁, hα₁, hβ₁, hpα₁, hpβ₁, hideal, hcomm⟩ := R.h_one
    let S' := unramifiedCurve U c; let A' := unramifiedAbelian U c
    let g := Module.finrank ℚ F
    let hNα := isUnit_natCast_unramifiedCurve U c (Ideal.absNorm (Ideal.span {α₁})) hpα₁
    let hNβ := isUnit_natCast_unramifiedCurve U c (Ideal.absNorm (Ideal.span {β₁})) hpβ₁
    let hN1 := isUnit_natCast_unramifiedCurve U c (Ideal.absNorm (R.𝔞 1)) (R.hp_ndvd 1)
    have : Etale (AbelianScheme.toOverHom ((unramifiedRMAction U c).act α₁)).left :=
      (etale_rmAct_of_isUnit_absNorm A' (unramifiedRMAction U c) hNα).1
    have : Etale (AbelianScheme.toOverHom ((unramifiedRMAction U c).act β₁)).left :=
      (etale_rmAct_of_isUnit_absNorm A' (unramifiedRMAction U c) hNβ).1
    let e₁ := eqToIso (congrArg A'.baseChange (aut_inv_one_hom σU)) ≪≫ abelianBaseChangeIdIso A'
    let φ₁ : A' ⟶ A' :=
      ((rmIdealQuotient U c (R.𝔞 1) (R.h𝔞_ne 1) (R.hp_ndvd 1)).π ≫ (R.ψ 1).hom) ≫ e₁.hom
    have hEtφ₁ : Etale (AbelianScheme.toOverHom φ₁).left := by
      have := (rmIdealQuotient U c (R.𝔞 1) (R.h𝔞_ne 1) (R.hp_ndvd 1)).etale
      have := isIso_toOverHom_of_isIso (R.ψ 1).hom; have := isIso_toOverHom_of_isIso e₁.hom
      simp only [φ₁, AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
    have hEtL : Etale (AbelianScheme.toOverHom ((unramifiedRMAction U c).act β₁ ≫ φ₁)).left := by
      rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
    have hcomm' : (unramifiedRMAction U c).act β₁ ≫ φ₁ = (unramifiedRMAction U c).act α₁ := by
      dsimp only [φ₁]; simp only [Category.assoc]; exact hcomm
    have h0 := congrArg (fun k ↦ k.hom.hom)
      ((hodgeIso_of_etaleIsog_comp S' g ((unramifiedRMAction U c).act β₁) φ₁).symm.trans
        (hodgeIso_of_etaleIsog_congr S' g hcomm'))
    dsimp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom] at h0
    rw [hodgeIso_rmAct_totPos U c hβ₁ hpβ₁, hodgeIso_rmAct_totPos U c hα₁ hpα₁] at h0
    have hnorm : ((Ideal.absNorm (R.𝔞 1) : ℕ) : Γ(S', ⊤)) *
        ((Ideal.absNorm (Ideal.span {β₁}) : ℕ) : Γ(S', ⊤)) =
        ((Ideal.absNorm (Ideal.span {α₁}) : ℕ) : Γ(S', ⊤)) := by
      have := congrArg (fun I : Ideal (𝓞 F) ↦ ((Ideal.absNorm I : ℕ) : Γ(S', ⊤))) hideal
      simpa [map_mul] using this
    have hunit1 : hN1.unit * hNβ.unit = hNα.unit := by
      ext; simpa [IsUnit.unit_spec] using hnorm
    have hsc_u : hN1.unit⁻¹ = hNα.unit⁻¹ * hNβ.unit := by
      rw [← hunit1, mul_inv_rev, mul_comm hNβ.unit⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    have hsc : (hN1.unit⁻¹).1 = (hNα.unit⁻¹).1 * ((Ideal.absNorm (Ideal.span {β₁}) : ℕ) : Γ(S', ⊤)) := by
      simpa [IsUnit.unit_spec] using congrArg Units.val hsc_u
    have hinvα : (hNα.unit⁻¹).1 * ((Ideal.absNorm (Ideal.span {α₁}) : ℕ) : Γ(S', ⊤)) = 1 := by
      simp
    change (hodgeIso_of_etaleIsog S' g φ₁).hom.hom ≫
      (globalHodgeLine (unramifiedCurve U c) (unramifiedAbelian U c)
        (Module.finrank ℚ F)).obj.globalSectionsSmul (hN1.unit⁻¹).1 = 𝟙 _
    rw [hsc, Scheme.Modules.globalSectionsSmul_mul, ← Category.assoc, h0,
      ← Scheme.Modules.globalSectionsSmul_mul, hinvα, Scheme.Modules.globalSectionsSmul_one]
  h_mul d₁ d₂ := by
    obtain ⟨α, β, hα, hβ, hpα, hpβ, hideal, hcomm⟩ := R.h_mul d₁ d₂
    let S' := unramifiedCurve U c; let A' := unramifiedAbelian U c
    let g := Module.finrank ℚ F
    have := smooth_baseChange A' g (σU (d₁ * d₂)⁻¹).asIso.hom
    let φ : ∀ d : G, A' ⟶ A'.baseChange (σU d⁻¹).asIso.hom :=
      fun d ↦ (rmIdealQuotient U c (R.𝔞 d) (R.h𝔞_ne d) (R.hp_ndvd d)).π ≫ (R.ψ d).hom
    let e₁₂ := abelianBaseChangeCompIso A' (σU d₂⁻¹).asIso.hom (σU d₁⁻¹).asIso.hom ≪≫
      eqToIso (congrArg A'.baseChange (aut_inv_mul_hom σU d₁ d₂).symm)
    let ψ₁₂ : A' ⟶ A'.baseChange (σU (d₁ * d₂)⁻¹).asIso.hom :=
      φ d₁ ≫ baseChangeMap (σU d₁⁻¹).asIso.hom (φ d₂) ≫ e₁₂.hom
    let hNα := isUnit_natCast_unramifiedCurve U c (Ideal.absNorm (Ideal.span {α})) hpα
    let hNβ := isUnit_natCast_unramifiedCurve U c (Ideal.absNorm (Ideal.span {β})) hpβ
    let hN1 := isUnit_natCast_unramifiedCurve U c (Ideal.absNorm (R.𝔞 d₁)) (R.hp_ndvd d₁)
    let hN2 := isUnit_natCast_unramifiedCurve U c (Ideal.absNorm (R.𝔞 d₂)) (R.hp_ndvd d₂)
    let hN12 := isUnit_natCast_unramifiedCurve U c (Ideal.absNorm (R.𝔞 (d₁ * d₂))) (R.hp_ndvd (d₁ * d₂))
    have : Etale (AbelianScheme.toOverHom ((unramifiedRMAction U c).act α)).left :=
      (etale_rmAct_of_isUnit_absNorm A' (unramifiedRMAction U c) hNα).1
    have : Etale (AbelianScheme.toOverHom ((unramifiedRMAction U c).act β)).left :=
      (etale_rmAct_of_isUnit_absNorm A' (unramifiedRMAction U c) hNβ).1
    have hEtφ : ∀ d, Etale (AbelianScheme.toOverHom (φ d)).left := fun d ↦ by
      have := (rmIdealQuotient U c (R.𝔞 d) (R.h𝔞_ne d) (R.hp_ndvd d)).etale
      have := isIso_toOverHom_of_isIso (R.ψ d).hom
      rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
    have : Etale (AbelianScheme.toOverHom (φ (d₁ * d₂))).left := hEtφ (d₁ * d₂)
    have : Etale (AbelianScheme.toOverHom ψ₁₂).left := by
      have := hEtφ d₁; have := hEtφ d₂; have := etale_baseChangeMap (σU d₁⁻¹).asIso.hom (φ d₂)
      have := isIso_toOverHom_of_isIso e₁₂.hom
      simp only [ψ₁₂, AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
    have hEtL : Etale (AbelianScheme.toOverHom ((unramifiedRMAction U c).act β ≫ φ (d₁ * d₂))).left := by
      rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
    have hEtR : Etale (AbelianScheme.toOverHom ((unramifiedRMAction U c).act α ≫ ψ₁₂)).left := by
      rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
    have h0 := congrArg (fun k ↦ k.hom.hom)
      ((hodgeIso_of_etaleIsog_comp S' g ((unramifiedRMAction U c).act β) (φ (d₁ * d₂))).symm.trans
        ((hodgeIso_of_etaleIsog_congr S' g hcomm).trans
          (hodgeIso_of_etaleIsog_comp S' g ((unramifiedRMAction U c).act α) ψ₁₂)))
    dsimp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom] at h0
    rw [hodgeIso_rmAct_totPos U c hβ hpβ, hodgeIso_rmAct_totPos U c hα hpα] at h0
    have hnorm : ((Ideal.absNorm (R.𝔞 (d₁ * d₂)) : ℕ) : Γ(S', ⊤)) *
        ((Ideal.absNorm (Ideal.span {β}) : ℕ) : Γ(S', ⊤)) =
        ((Ideal.absNorm (R.𝔞 d₁) : ℕ) : Γ(S', ⊤)) * ((Ideal.absNorm (R.𝔞 d₂) : ℕ) : Γ(S', ⊤)) *
          ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(S', ⊤)) := by
      have := congrArg (fun I : Ideal (𝓞 F) ↦ ((Ideal.absNorm I : ℕ) : Γ(S', ⊤))) hideal
      simpa [map_mul, mul_assoc] using this
    have h12 : hN12.unit * hNβ.unit = hN1.unit * hN2.unit * hNα.unit := by
      ext; simpa [IsUnit.unit_spec] using hnorm
    let vu : Γ(S', ⊤)ˣ := hN12.unit⁻¹ * hNβ.unit⁻¹
    have hvL_u : vu * hNβ.unit = hN12.unit⁻¹ := by
      dsimp only [vu]; rw [mul_assoc, inv_mul_cancel, mul_one]
    have hvR_u : vu * hNα.unit = hN1.unit⁻¹ * hN2.unit⁻¹ := by
      have hvu : vu = (hN12.unit * hNβ.unit)⁻¹ := by
        dsimp only [vu]; rw [mul_inv_rev, mul_comm]
      rw [hvu, h12, mul_inv_rev, mul_inv_rev, mul_comm hNα.unit⁻¹, mul_assoc, inv_mul_cancel,
        mul_one, mul_comm]
    have hvL : vu.1 * ((Ideal.absNorm (Ideal.span {β}) : ℕ) : Γ(S', ⊤)) = (hN12.unit⁻¹).1 := by
      simpa [IsUnit.unit_spec] using congrArg Units.val hvL_u
    have hvR : vu.1 * ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(S', ⊤)) =
        (hN1.unit⁻¹ * hN2.unit⁻¹).1 := by
      simpa [IsUnit.unit_spec] using congrArg Units.val hvR_u
    have h0v := congrArg (· ≫ (globalHodgeLine (unramifiedCurve U c) (unramifiedAbelian U c)
      (Module.finrank ℚ F)).obj.globalSectionsSmul (vu.1 : Γ(unramifiedCurve U c, ⊤))) h0
    dsimp only [S', A', g] at hvL hvR h0v
    rw [Category.assoc, Category.assoc, ← Scheme.Modules.globalSectionsSmul_mul,
      ← Scheme.Modules.globalSectionsSmul_mul, hvL, hvR] at h0v
    exact h0v

/-- Canonical `O_unr`-integral diamond / narrow-class Hodge linearization on `ω_{U_c}`. -/
def mkRMDiamondHodgeLinearization (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) {G : Type} [Group G] {σU : G →* Aut (unramifiedCurve U c)}
    (R : RMDiamondIsogenyData U c σU) :
    SheafLinearization σU
      (globalHodgeLine (unramifiedCurve U c) (unramifiedAbelian U c) (Module.finrank ℚ F)).obj :=
  R.toEtaleDiamondHodgeData.toSheafLinearization

/-- Pullback of `mkRMDiamondHodgeLinearization` to any `G`-equivariant cover `f : U' ⟶ U_c`. -/
def mkRMDiamondHodgeLinearizationCover (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) {G : Type} [Group G] {U' : Scheme.{0}}
    {σU' : G →* Aut U'} {σU : G →* Aut (unramifiedCurve U c)}
    (f : U' ⟶ unramifiedCurve U c)
    (hf : ∀ d : G, (σU' d).asIso.hom ≫ f = f ≫ (σU d).asIso.hom)
    (R : RMDiamondIsogenyData U c σU) :
    SheafLinearization σU'
      ((Scheme.Modules.pullback f).obj
        (globalHodgeLine (unramifiedCurve U c) (unramifiedAbelian U c) (Module.finrank ℚ F)).obj) :=
  SheafLinearization.pullback f hf (mkRMDiamondHodgeLinearization U c R)

end RMDiamondOnUnramifiedCurve

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
