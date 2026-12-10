module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartRatio
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Galois Action `galL` on Global Sections `Γ(Y0Ext_O, L0Ext_O^{⊗ d})` (`ExtGalL`)

Glues the twisted local sections on `{W_ext ep (galIndexPerm ep σ i)}` to construct the additive
endomorphism `galL ep d σ` of `Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)`, proves
`qOExt_galL : qOExt ep d (galL ep d σ s) = mapQ0_ext ep σ (qOExt ep d s)`, and deduces
semilinearity (`galL_smul`), group action (`galL_id`, `galL_mul`), and multiplicativity
(`galL_tensorMul`) directly from `qOExt_injective`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory New New.LineBundle NumberField
  Opposite TauCeti TauCeti.AlgebraicGeometry TopCat.Presheaf
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section GaloisOnL0Ext

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

def galLocalRatio (ep : ExtParams P 𝔫 cl) (d : ℕ) (σ : Gal(K_ext ep/ℚ))
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) (i : ExtIndex ep) :
    Γ(Y0Ext_O ep, W_ext ep (galIndexPerm ep σ i)) :=
  y0BaseMap ep (W_ext ep (galIndexPerm ep σ i)) ((galPhaseUnit ep σ i : O_ext ep) ^ d) *
    ((galY0Ext ep σ).appLE (W_ext ep i) (W_ext ep (galIndexPerm ep σ i))
      (galY0Ext_preimage_W ep σ i).ge).hom (extractRatio_W ep d i s)

lemma galLocalRatio_compat (ep : ExtParams P 𝔫 cl) (d : ℕ) (σ : Gal(K_ext ep/ℚ))
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) (i j : ExtIndex ep) :
    let W := W_ext ep (galIndexPerm ep σ i) ⊓ W_ext ep (galIndexPerm ep σ j)
    (Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ _).op (galLocalRatio ep d σ s i) =
      ((Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ _).op
          (ratio_Y0 ep (galIndexPerm ep σ i) (galIndexPerm ep σ j))) ^ d *
        (Y0Ext_O ep).presheaf.map (homOfLE inf_le_right : W ⟶ _).op (galLocalRatio ep d σ s j) := by
  intro W
  let U := W_ext ep i ⊓ W_ext ep j
  have hW : W ≤ galY0Ext ep σ ⁻¹ᵁ U := by
    rw [Scheme.Hom.preimage_inf, galY0Ext_preimage_W, galY0Ext_preimage_W]
  have hcomp := extractRatio_W_compat ep d i j s
  have h_app := congrArg ((galY0Ext ep σ).appLE U W hW).hom hcomp
  have hl : ((galY0Ext ep σ).appLE U W hW).hom
      ((Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : U ⟶ W_ext ep i).op (extractRatio_W ep d i s)) =
      (Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ W_ext ep (galIndexPerm ep σ i)).op
        (((galY0Ext ep σ).appLE (W_ext ep i) (W_ext ep (galIndexPerm ep σ i))
          (galY0Ext_preimage_W ep σ i).ge).hom (extractRatio_W ep d i s)) := by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have hr : ((galY0Ext ep σ).appLE U W hW).hom
      ((Y0Ext_O ep).presheaf.map (homOfLE inf_le_right : U ⟶ W_ext ep j).op (extractRatio_W ep d j s)) =
      (Y0Ext_O ep).presheaf.map (homOfLE inf_le_right : W ⟶ W_ext ep (galIndexPerm ep σ j)).op
        (((galY0Ext ep σ).appLE (W_ext ep j) (W_ext ep (galIndexPerm ep σ j))
          (galY0Ext_preimage_W ep σ j).ge).hom (extractRatio_W ep d j s)) := by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have hrat : ((galY0Ext ep σ).appLE U W hW).hom
      ((Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : U ⟶ W_ext ep i).op (ratio_Y0 ep i j)) =
      y0BaseMap ep W ((galPhaseUnit ep σ j * (galPhaseUnit ep σ i)⁻¹ : (O_ext ep)ˣ) : O_ext ep) *
        (Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ W_ext ep (galIndexPerm ep σ i)).op
          (ratio_Y0 ep (galIndexPerm ep σ i) (galIndexPerm ep σ j)) := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
      ← Scheme.Hom.appLE_map _ (galY0Ext_preimage_W ep σ i).ge (homOfLE inf_le_left : W ⟶ _).op,
      CommRingCat.comp_apply, ratio_Y0_galY0Ext, map_mul, y0BaseMap_res]
  rw [map_mul, map_pow, hl, hr, hrat, mul_pow] at h_app
  dsimp only [galLocalRatio]
  rw [map_mul, map_mul, y0BaseMap_res, y0BaseMap_res, h_app]
  have hu : (y0BaseMap ep W ((galPhaseUnit ep σ i : O_ext ep) ^ d)) *
      (y0BaseMap ep W ((galPhaseUnit ep σ j * (galPhaseUnit ep σ i)⁻¹ : (O_ext ep)ˣ) : O_ext ep) ^ d) =
      y0BaseMap ep W ((galPhaseUnit ep σ j : O_ext ep) ^ d) := by
    rw [← map_pow, ← map_mul, ← mul_pow, Units.val_mul, mul_comm (galPhaseUnit ep σ j : O_ext ep),
      ← mul_assoc, Units.mul_inv, one_mul]
  calc y0BaseMap ep W ((galPhaseUnit ep σ i : O_ext ep) ^ d) *
        (y0BaseMap ep W ((galPhaseUnit ep σ j * (galPhaseUnit ep σ i)⁻¹ : (O_ext ep)ˣ) : O_ext ep) ^ d *
          (Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ _).op
            (ratio_Y0 ep (galIndexPerm ep σ i) (galIndexPerm ep σ j)) ^ d *
          (Y0Ext_O ep).presheaf.map (homOfLE inf_le_right : W ⟶ _).op _)
      = (y0BaseMap ep W ((galPhaseUnit ep σ i : O_ext ep) ^ d) *
          y0BaseMap ep W ((galPhaseUnit ep σ j * (galPhaseUnit ep σ i)⁻¹ : (O_ext ep)ˣ) : O_ext ep) ^ d) *
          ((Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ _).op
            (ratio_Y0 ep (galIndexPerm ep σ i) (galIndexPerm ep σ j)) ^ d *
          (Y0Ext_O ep).presheaf.map (homOfLE inf_le_right : W ⟶ _).op _) := by ring
    _ = y0BaseMap ep W ((galPhaseUnit ep σ j : O_ext ep) ^ d) *
          ((Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ _).op
            (ratio_Y0 ep (galIndexPerm ep σ i) (galIndexPerm ep σ j)) ^ d *
          (Y0Ext_O ep).presheaf.map (homOfLE inf_le_right : W ⟶ _).op _) := by rw [hu]
    _ = _ := by ring

def galLocalSection (ep : ExtParams P 𝔫 cl) (d : ℕ) (σ : Gal(K_ext ep/ℚ))
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) (i : ExtIndex ep) :
    Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, W_ext ep (galIndexPerm ep σ i)) :=
  galLocalRatio ep d σ s i • sectionTensorPow (L0Ext_O ep) d (g1_W_ext_i ep (galIndexPerm ep σ i))

lemma galLocalSection_compat (ep : ExtParams P 𝔫 cl) (d : ℕ) (σ : Gal(K_ext ep/ℚ))
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) :
    IsCompatible ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf)
      (fun i ↦ W_ext ep (galIndexPerm ep σ i)) (galLocalSection ep d σ s) := fun i j ↦ by
  let W := W_ext ep (galIndexPerm ep σ i) ⊓ W_ext ep (galIndexPerm ep σ j)
  dsimp only [galLocalSection]
  change ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map
      (homOfLE inf_le_left : W ⟶ W_ext ep (galIndexPerm ep σ i)).op) _ =
    ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map
      (homOfLE inf_le_right : W ⟶ W_ext ep (galIndexPerm ep σ j)).op) _
  have hml : ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map
      (homOfLE inf_le_left : W ⟶ W_ext ep (galIndexPerm ep σ i)).op)
      (galLocalRatio ep d σ s i • sectionTensorPow (L0Ext_O ep) d (g1_W_ext_i ep (galIndexPerm ep σ i))) =
      (Y0Ext_O ep).presheaf.map
        (homOfLE inf_le_left : W ⟶ W_ext ep (galIndexPerm ep σ i)).op (galLocalRatio ep d σ s i) •
        ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map
          (homOfLE inf_le_left : W ⟶ W_ext ep (galIndexPerm ep σ i)).op)
          (sectionTensorPow (L0Ext_O ep) d (g1_W_ext_i ep (galIndexPerm ep σ i))) :=
    ((TauCeti.tensorPow (L0Ext_O ep) d).obj.val.map _).hom.map_smul _ _
  have hmr : ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map
      (homOfLE inf_le_right : W ⟶ W_ext ep (galIndexPerm ep σ j)).op)
      (galLocalRatio ep d σ s j • sectionTensorPow (L0Ext_O ep) d (g1_W_ext_i ep (galIndexPerm ep σ j))) =
      (Y0Ext_O ep).presheaf.map
        (homOfLE inf_le_right : W ⟶ W_ext ep (galIndexPerm ep σ j)).op (galLocalRatio ep d σ s j) •
        ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map
          (homOfLE inf_le_right : W ⟶ W_ext ep (galIndexPerm ep σ j)).op)
          (sectionTensorPow (L0Ext_O ep) d (g1_W_ext_i ep (galIndexPerm ep σ j))) :=
    ((TauCeti.tensorPow (L0Ext_O ep) d).obj.val.map _).hom.map_smul _ _
  have hg1_i : (L0Ext_O ep).obj.presheaf.map
        (homOfLE inf_le_left : W ⟶ W_ext ep (galIndexPerm ep σ i)).op
        (g1_W_ext_i ep (galIndexPerm ep σ i)) =
      (L0Ext_O ep).obj.presheaf.map (homOfLE (inf_le_left.trans le_top) : W ⟶ ⊤).op
        (g1_ext_i ep (galIndexPerm ep σ i)) := by
    dsimp only [g1_W_ext_i]; rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
  have hg1_j : (L0Ext_O ep).obj.presheaf.map
        (homOfLE inf_le_right : W ⟶ W_ext ep (galIndexPerm ep σ j)).op
        (g1_W_ext_i ep (galIndexPerm ep σ j)) =
      (L0Ext_O ep).obj.presheaf.map (homOfLE (inf_le_right.trans le_top) : W ⟶ ⊤).op
        (g1_ext_i ep (galIndexPerm ep σ j)) := by
    dsimp only [g1_W_ext_i]; rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
  rw [hml, hmr, map_sectionTensorPow, map_sectionTensorPow, hg1_i, hg1_j,
    galLocalRatio_compat ep d σ s i j]
  have hrel : (L0Ext_O ep).obj.presheaf.map (homOfLE (inf_le_right.trans le_top) : W ⟶ ⊤).op
        (g1_ext_i ep (galIndexPerm ep σ j)) =
      (Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ W_ext ep (galIndexPerm ep σ i)).op
          (ratio_Y0 ep (galIndexPerm ep σ i) (galIndexPerm ep σ j)) •
        (L0Ext_O ep).obj.presheaf.map (homOfLE (inf_le_left.trans le_top) : W ⟶ ⊤).op
          (g1_ext_i ep (galIndexPerm ep σ i)) :=
    g1_ext_i_rel ep (galIndexPerm ep σ i) (galIndexPerm ep σ j)
  rw [hrel, sectionTensorPow_smul, smul_smul, mul_comm]

/-- Glued global section map `galLFun ep d σ` on `Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)`. -/
def galLFun (ep : ExtParams P 𝔫 cl) (d : ℕ) (σ : Gal(K_ext ep/ℚ))
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) :
    Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤) :=
  let U := fun i : ExtIndex ep ↦ W_ext ep (galIndexPerm ep σ i)
  have hcov : ⨆ i : ExtIndex ep, U i = ⊤ :=
    (congrArg iSup (funext fun i ↦ (galY0Ext_preimage_W ep σ i).symm)).trans
      (New.isOpenCover_preimage (isOpenCover_W_ext ep) (galY0Ext ep σ)).iSup_eq_top
  let s_sup := (TopCat.Presheaf.IsSheaf.isSheafUniqueGluing
    ((TauCeti.tensorPow (L0Ext_O ep) d).obj.isSheaf) U
    (galLocalSection ep d σ s) (galLocalSection_compat ep d σ s)).choose
  (TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map (eqToHom hcov.symm).op s_sup

lemma galLFun_spec_zero (ep : ExtParams P 𝔫 cl) (d : ℕ) (σ : Gal(K_ext ep/ℚ))
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) :
    (TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map (homOfLE le_top : W0_ext ep ⟶ ⊤).op
        (galLFun ep d σ s) =
      ((galY0Ext ep σ).appLE (W0_ext ep) (W0_ext ep) (galY0Ext_preimage_W0 ep σ).ge).hom
          (extractRatio_W0_ext ep d s) •
        sectionTensorPow (L0Ext_O ep) d (g1_W0_ext ep) := by
  let U := fun i : ExtIndex ep ↦ W_ext ep (galIndexPerm ep σ i)
  have hgl := (TopCat.Presheaf.IsSheaf.isSheafUniqueGluing
    ((TauCeti.tensorPow (L0Ext_O ep) d).obj.isSheaf) U
    (galLocalSection ep d σ s) (galLocalSection_compat ep d σ s)).choose_spec.1 (Sum.inl (Sum.inl 0))
  change ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map
      (TopologicalSpace.Opens.leSupr U (Sum.inl (Sum.inl 0))).op) _ =
    galLocalSection ep d σ s (Sum.inl (Sum.inl 0)) at hgl
  have hzero : W_ext ep (galIndexPerm ep σ (Sum.inl (Sum.inl 0))) = W0_ext ep := by
    rw [galIndexPerm_zero]; rfl
  have hres : (TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map (homOfLE le_top : W0_ext ep ⟶ ⊤).op
      (galLFun ep d σ s) =
      (TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map (eqToHom hzero.symm).op
        (galLocalSection ep d σ s (Sum.inl (Sum.inl 0))) := by
    dsimp only [galLFun]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← hgl,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    congr 2
  rw [hres]
  dsimp only [galLocalSection]
  have hm0 : ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map (eqToHom hzero.symm).op)
      (galLocalRatio ep d σ s (Sum.inl (Sum.inl 0)) •
        sectionTensorPow (L0Ext_O ep) d (g1_W_ext_i ep (galIndexPerm ep σ (Sum.inl (Sum.inl 0))))) =
      (Y0Ext_O ep).presheaf.map (eqToHom hzero.symm).op (galLocalRatio ep d σ s (Sum.inl (Sum.inl 0))) •
        ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map (eqToHom hzero.symm).op)
          (sectionTensorPow (L0Ext_O ep) d (g1_W_ext_i ep (galIndexPerm ep σ (Sum.inl (Sum.inl 0))))) :=
    ((TauCeti.tensorPow (L0Ext_O ep) d).obj.val.map _).hom.map_smul _ _
  rw [hm0, map_sectionTensorPow]
  dsimp only [galLocalRatio]
  congr 1
  · rw [map_mul, galPhaseUnit_denom, Units.val_one, one_pow, map_one, map_one, one_mul,
      extractRatio_W_zero]
    exact ConcreteCategory.congr_hom ((galY0Ext ep σ).appLE_map _ (eqToHom hzero.symm).op) _
  · congr 1
    dsimp only [g1_W_ext_i, g1_W0_ext]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    congr 2
    exact galIndexPerm_zero ep σ

theorem qOExt_galLFun (ep : ExtParams P 𝔫 cl) (d : ℕ) (σ : Gal(K_ext ep/ℚ))
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) :
    qOExt ep d (galLFun ep d σ s) = mapQ0_ext ep σ (qOExt ep d s) := by
  have hr : extractRatio_W0_ext ep d (galLFun ep d σ s) =
      ((galY0Ext ep σ).appLE (W0_ext ep) (W0_ext ep) (galY0Ext_preimage_W0 ep σ).ge).hom
        (extractRatio_W0_ext ep d s) :=
    (extractRatio_W0_ext_eq_iff ep d (galLFun ep d σ s) _).mpr (galLFun_spec_zero ep d σ s)
  change qO_V0_ext ep (extractRatio_W0_ext ep d (galLFun ep d σ s)) * denomQ0_ext ep ^ d =
    mapQ0_ext ep σ (qO_V0_ext ep (extractRatio_W0_ext ep d s) * denomQ0_ext ep ^ d)
  have hden : mapQ0_ext ep σ (denomQ0_ext ep) = denomQ0_ext ep :=
    Subtype.ext (rmExtDenomQSeries_gal_fixed ep σ)
  rw [hr, qO_V0_ext_galY0Ext, map_mul, map_pow, hden]

/-- Additive Galois action `galL ep d σ` on `Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)`. -/
def galL (ep : ExtParams P 𝔫 cl) (d : ℕ) (σ : Gal(K_ext ep/ℚ)) :
    Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤) →+
      Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤) where
  toFun := galLFun ep d σ
  map_zero' := qOExt_injective ep d <| by rw [qOExt_galLFun, map_zero, map_zero]
  map_add' s₁ s₂ := qOExt_injective ep d <| by
    rw [qOExt_galLFun, map_add, map_add, map_add, qOExt_galLFun, qOExt_galLFun]

lemma qOExt_galL (ep : ExtParams P 𝔫 cl) (d : ℕ) (σ : Gal(K_ext ep/ℚ))
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) :
    qOExt ep d (galL ep d σ s) = mapQ0_ext ep σ (qOExt ep d s) :=
  qOExt_galLFun ep d σ s

theorem galL_smul (ep : ExtParams P 𝔫 cl) (d : ℕ) (σ : Gal(K_ext ep/ℚ)) (o : O_ext ep)
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) :
    letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
    letI : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) d).obj ⊤
    galL ep d σ (o • s) = ringOfIntegersAlgEquiv σ o • galL ep d σ s := by
  let : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
  let : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) d).obj ⊤
  have h1 : qOExt ep d (galL ep d σ (o • s)) =
      mapQ0_ext ep σ (constHomRingQ0 ep o * qOExt ep d s) := by
    rw [qOExt_galL, (qOExt ep d).map_smul o s, Algebra.smul_def]; rfl
  have h2 : qOExt ep d (ringOfIntegersAlgEquiv σ o • galL ep d σ s) =
      constHomRingQ0 ep (ringOfIntegersAlgEquiv σ o) * mapQ0_ext ep σ (qOExt ep d s) := by
    rw [(qOExt ep d).map_smul (ringOfIntegersAlgEquiv σ o) (galL ep d σ s), qOExt_galL,
      Algebra.smul_def]; rfl
  refine qOExt_injective ep d ((h1.trans ?_).trans h2.symm)
  rw [map_mul]; congr 1
  exact Subtype.ext (FormalQSeries.ext (funext fun ν ↦ by
    change ringOfIntegersAlgEquiv σ (if ν = PosSupport.zero (rmExtQLattice ep) then o else 0) =
      if ν = PosSupport.zero (rmExtQLattice ep) then ringOfIntegersAlgEquiv σ o else 0
    split_ifs <;> simp))

theorem galL_id (ep : ExtParams P 𝔫 cl) (d : ℕ)
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) : galL ep d 1 s = s :=
  qOExt_injective ep d <| by
    rw [qOExt_galL]; exact Subtype.ext (FormalQSeries.ext (funext fun ν ↦ rfl))

theorem galL_mul (ep : ExtParams P 𝔫 cl) (d : ℕ) (σ τ : Gal(K_ext ep/ℚ))
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) :
    galL ep d (σ * τ) s = galL ep d σ (galL ep d τ s) :=
  qOExt_injective ep d <| by
    rw [qOExt_galL, qOExt_galL, qOExt_galL]
    exact Subtype.ext (FormalQSeries.ext (funext fun ν ↦ by
      change (ringOfIntegersAlgEquiv (σ * τ)) _ =
        (ringOfIntegersAlgEquiv σ) ((ringOfIntegersAlgEquiv τ) _)
      exact Subtype.ext (AlgEquiv.mul_apply σ τ _)))

theorem galL_tensorMul (ep : ExtParams P 𝔫 cl) (d₁ d₂ : ℕ) (σ : Gal(K_ext ep/ℚ))
    (s₁ : Γ((TauCeti.tensorPow (L0Ext_O ep) d₁).obj, ⊤))
    (s₂ : Γ((TauCeti.tensorPow (L0Ext_O ep) d₂).obj, ⊤)) :
    galL ep (d₁ + d₂) σ ((HodgeFrame.tensorPowAddIso (L0Ext_O ep) d₁ d₂).inv.hom.app ⊤
        (mulSections _ _ ⊤ s₁ s₂)) =
      (HodgeFrame.tensorPowAddIso (L0Ext_O ep) d₁ d₂).inv.hom.app ⊤
        (mulSections _ _ ⊤ (galL ep d₁ σ s₁) (galL ep d₂ σ s₂)) :=
  qOExt_injective ep (d₁ + d₂) <| by
    rw [qOExt_galL, qOExt_mul, qOExt_mul, map_mul, qOExt_galL, qOExt_galL]

end GaloisOnL0Ext

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
