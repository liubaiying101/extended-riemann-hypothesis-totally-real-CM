module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.OrbitIntegral
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.ChartTransferHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.ChartBasicOpen
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.LocalFiniteness
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.TameCuspLocus
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.Main
import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.NormScheme
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Tactic.HaveI

/-!
# Local Finiteness Chart Transfer via Zariski's Main Theorem

1. `FormalCuspChartData.ofProperFiniteFibre`: transfers a `FormalCuspChartData` along any proper
   surjective morphism `toZ : Y ⟶ Z` whose fibre over `D_Z.c` is finite, using Zariski's Main
   Theorem (`exists_isFinite_morphismRestrict_of_finite_preimage_singleton`), `restrictBasicOpen`,
   `restrictToOpen`, `ofFiniteCover`, and `chartOfOpenImmersion`.
2. `standardCuspChart_yOrbUnr_of_proper`: standard-`∞` chart on `yOrbUnr U 𝔫 o`, eliminating
   `[IsFinite (yOrbμToMinCompact ...)]`, `hW_ne`, and `hConst` (via `orbitK1ConstantsPropμ`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

section ProperFiniteFibre

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- Transfers a `FormalCuspChartData` along any proper surjective morphism `toZ : Y ⟶ Z` whose
fibre over `D_Z.c` is finite, without requiring global finiteness of `toZ`. -/
def FormalCuspChartData.ofProperFiniteFibre
    {Y Z : Scheme.{0}} [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
    [IsNormalScheme Y] [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z]
    {toYBase : Y ⟶ Spec (.of O)} {toZBase : Z ⟶ Spec (.of O)}
    (D_Z : FormalCuspChartData (F := F) O toZBase)
    (hdim_Z : ringKrullDim (Z.presheaf.stalk D_Z.c) ≤ ringKrullDim D_Z.T)
    (hGR_Y : ∀ y : Y, IsGRing (Y.presheaf.stalk y))
    (toZ : Y ⟶ Z) [IsProper toZ] (htoZ_over : toZ ≫ toZBase = toYBase)
    (hsurj : Function.Surjective toZ)
    (hfin : (toZ ⁻¹' {D_Z.c}).Finite)
    {L' : Submodule ℤ F} {M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ} {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'} [U'.FiniteIndex]
    (ι_T : D_Z.T →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)
    (hι_inj : Function.Injective ι_T) (hι_int : ι_T.IsIntegral)
    (hι_const : ∀ o : O,
      ι_T (FormalRingQ0Lat.constHom O o) = FormalRingQ0Lat.constHom O o)
    (qExpK : Y.functionField →+*
      FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O))
    (hqExpK : ∀ b : Γ(Z, D_Z.W),
      haveI : Nonempty (toZ ⁻¹ᵁ D_Z.W : Y.Opens) := by
        obtain ⟨y, hy⟩ := hsurj D_Z.c
        exact ⟨⟨y, show toZ y ∈ D_Z.W by rw [hy]; exact D_Z.hc_mem⟩⟩
      qExpK (Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W) (toZ.app D_Z.W b)) =
        algebraMap _ _ (ι_T (D_Z.φ b))) :
    FormalCuspChartData (F := F) O toYBase := by
  let : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) := isDomain_formalRingQ0Lat
  let : IsDomain D_Z.T := isDomain_formalRingQ0Lat
  let wZ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton toZ D_Z.c hfin
  let V : Z.Opens := wZ.choose
  have hcV : D_Z.c ∈ V := wZ.choose_spec.1
  haveI : IsFinite (toZ ∣_ V) := wZ.choose_spec.2
  let hs_ex := D_Z.hW.exists_basicOpen_le ⟨D_Z.c, hcV⟩ D_Z.hc_mem
  let s : Γ(Z, D_Z.W) := hs_ex.choose
  have hs_le : Z.basicOpen s ≤ V := hs_ex.choose_spec.1
  have hcs : D_Z.c ∈ Z.basicOpen s := hs_ex.choose_spec.2
  let D_s := D_Z.restrictBasicOpen s hcs
  let D_V := D_s.restrictToOpen V hs_le
  have hdim_V : ringKrullDim (V.toScheme.presheaf.stalk D_V.c) ≤ ringKrullDim D_V.T := by
    have heq := ringKrullDim_eq_of_ringEquiv (asIso (V.ι.stalkMap D_V.c)).commRingCatIsoToRingEquiv
    exact heq.symm.le.trans hdim_Z
  let U_Y : Y.Opens := toZ ⁻¹ᵁ V
  let hy₀_ex := hsurj D_Z.c
  let y₀ : Y := hy₀_ex.choose
  have hy₀ : toZ y₀ = D_Z.c := hy₀_ex.choose_spec
  have hy₀V : toZ y₀ ∈ V := by rw [hy₀]; exact hcV
  have hy₀V' : y₀ ∈ toZ ⁻¹ᵁ V := hy₀V
  let y₀_sub : (toZ ⁻¹ᵁ V).toScheme := ⟨y₀, hy₀V'⟩
  haveI : Nonempty U_Y := ⟨y₀_sub⟩
  haveI : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  haveI : IsLocallyNoetherian U_Y.toScheme := isLocallyNoetherian_of_isOpenImmersion U_Y.ι
  haveI : IsNormalScheme U_Y.toScheme := IsNormalScheme.of_isOpenImmersion U_Y.ι
  have hGR_UY : ∀ y : U_Y.toScheme, IsGRing (U_Y.toScheme.presheaf.stalk y) := fun y ↦
    have := hGR_Y (U_Y.ι y)
    IsGRing.of_ringEquiv (asIso (U_Y.ι.stalkMap y)).commRingCatIsoToRingEquiv
  have hW_ne_UY : Nonempty ((toZ ∣_ V) ⁻¹ᵁ D_V.W : U_Y.toScheme.Opens) :=
    ⟨⟨y₀_sub, by
      have h1 : V.ι ((toZ ∣_ V) y₀_sub) = toZ y₀ := by
        have hm := congrArg (fun f : (toZ ⁻¹ᵁ V).toScheme ⟶ Z ↦ f y₀_sub)
          (morphismRestrict_ι toZ V)
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hm
        exact hm
      dsimp only [Scheme.Hom.mem_preimage, D_V, FormalCuspChartData.restrictToOpen]
      change V.ι ((toZ ∣_ V) y₀_sub) ∈ D_s.W
      rw [h1, hy₀]; exact hcs⟩⟩
  have he_base : (toZ ∣_ V) ≫ (V.ι ≫ toZBase) = U_Y.ι ≫ toYBase := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, htoZ_over]
  let isoFF_UY : U_Y.toScheme.functionField ≅ Y.functionField :=
    (asIso (U_Y.ι.stalkMap (genericPoint U_Y.toScheme))).symm ≪≫
      eqToIso (congrArg Y.presheaf.stalk (genericPoint_eq_of_isOpenImmersion U_Y.ι))
  let eFF_UY : U_Y.toScheme.functionField ≃+* Y.functionField :=
    isoFF_UY.commRingCatIsoToRingEquiv
  let qExpK_UY : U_Y.toScheme.functionField →+*
      FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) :=
    qExpK.comp eFF_UY.toRingHom
  have hqExpK_UY : ∀ b_V : Γ(V.toScheme, D_V.W),
      qExpK_UY (U_Y.toScheme.germToFunctionField ((toZ ∣_ V) ⁻¹ᵁ D_V.W)
          ((toZ ∣_ V).app D_V.W b_V)) =
        algebraMap _ _ (ι_T (D_V.φ b_V)) := by
    intro b_V
    let W_s := Z.basicOpen s
    have hW_s_le : W_s ≤ D_Z.W := Z.basicOpen_le s
    let res_Z : Γ(Z, D_Z.W) →+* Γ(Z, W_s) := (Z.presheaf.map (homOfLE hW_s_le).op).hom
    let : Algebra Γ(Z, D_Z.W) Γ(Z, W_s) := res_Z.toAlgebra
    have : IsLocalization.Away s Γ(Z, W_s) := D_Z.hW.isLocalization_basicOpen s
    let himg : V.ι ''ᵁ D_V.W = W_s := by
      dsimp only [D_V, D_s, FormalCuspChartData.restrictToOpen,
        FormalCuspChartData.restrictBasicOpen]
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, V.opensRange_ι, inf_of_le_right hs_le]
    let W_V : V.toScheme.Opens := V.ι ⁻¹ᵁ W_s
    have himg' : V.ι ''ᵁ W_V = W_s := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, V.opensRange_ι, inf_of_le_right hs_le]
    let isoΓ : Γ(Z, W_s) ≅ Γ(V.toScheme, W_V) :=
      Z.presheaf.mapIso (eqToIso himg').op ≪≫ V.ι.appIso W_V
    have hiso_hom : isoΓ.hom = V.ι.app W_s := by
      dsimp only [isoΓ, Iso.trans_hom, Functor.mapIso_hom]
      rw [Scheme.Hom.appIso_hom]
      change Z.presheaf.map (eqToHom himg').op ≫ V.ι.appLE (V.ι ''ᵁ W_V) W_V _ = V.ι.app W_s
      rw [Scheme.Hom.appLE, ← Category.assoc, V.ι.naturality (eqToHom himg').op, Category.assoc,
        ← V.toScheme.presheaf.map_comp, ← op_comp,
        Subsingleton.elim (homOfLE (V.ι.preimage_image_eq W_V).ge ≫ _) (𝟙 _),
        op_id, V.toScheme.presheaf.map_id, Category.comp_id]
    have : IsIso (V.ι.app W_s) := by rw [← hiso_hom]; infer_instance
    let b_V' : Γ(V.toScheme, W_V) := b_V
    let b_s : Γ(Z, W_s) := (inv (V.ι.app W_s)).hom b_V'
    have hb_s_eq : V.ι.app W_s b_s = b_V' := ConcreteCategory.congr_hom (IsIso.inv_hom_id _) b_V'
    have hD_V_φ : D_V.φ b_V = D_s.φ b_s := rfl
    obtain ⟨m, b₀, hb₀⟩ := IsLocalization.Away.surj s b_s
    have hpre_eq : (toZ ∣_ V) ⁻¹ᵁ D_V.W = U_Y.ι ⁻¹ᵁ (toZ ⁻¹ᵁ W_s) := by
      change (toZ ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ W_s) = U_Y.ι ⁻¹ᵁ (toZ ⁻¹ᵁ W_s)
      rw [← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage]
    have hg_pre_eq : toZ ⁻¹ᵁ W_s ≤ toZ ⁻¹ᵁ D_Z.W := toZ.preimage_mono hW_s_le
    have : Nonempty (toZ ⁻¹ᵁ W_s : Y.Opens) :=
      ⟨⟨y₀, show toZ y₀ ∈ W_s by rw [hy₀]; exact hcs⟩⟩
    have : Nonempty (toZ ⁻¹ᵁ D_Z.W : Y.Opens) :=
      ⟨⟨y₀, show toZ y₀ ∈ D_Z.W by rw [hy₀]; exact D_Z.hc_mem⟩⟩
    have hgerm_eq (x : Γ(Z, W_s)) :
        eFF_UY (U_Y.toScheme.germToFunctionField ((toZ ∣_ V) ⁻¹ᵁ D_V.W)
            ((toZ ∣_ V).app D_V.W (V.ι.app W_s x))) =
          Y.germToFunctionField (toZ ⁻¹ᵁ W_s) (toZ.app W_s x) := by
      have hcomp_app : U_Y.toScheme.presheaf.map (eqToHom hpre_eq.symm).op
            ((toZ ∣_ V).app D_V.W (V.ι.app W_s x)) =
          U_Y.ι.app (toZ ⁻¹ᵁ W_s) (toZ.app W_s x) := by
        have h1 := Scheme.Hom.congr_app (morphismRestrict_ι toZ V) W_s
        rw [Scheme.Hom.comp_app, Scheme.Hom.comp_app] at h1
        have h2 := ConcreteCategory.congr_hom h1 x
        simp only [ConcreteCategory.comp_apply] at h2
        have h3 := congrArg (U_Y.toScheme.presheaf.map (eqToHom hpre_eq.symm).op) h2
        have h_map : ∀ {A B C : U_Y.toScheme.Opens} (f : C ⟶ B) (g : B ⟶ A)
            (y : Γ(U_Y.toScheme, A)),
            U_Y.toScheme.presheaf.map f.op (U_Y.toScheme.presheaf.map g.op y) =
              U_Y.toScheme.presheaf.map (f ≫ g).op y := fun f g y ↦ by
          rw [← ConcreteCategory.comp_apply, ← U_Y.toScheme.presheaf.map_comp, ← op_comp]
        erw [h_map, eqToHom_trans, eqToHom_refl, op_id, U_Y.toScheme.presheaf.map_id,
          ConcreteCategory.id_apply] at h3
        exact h3
      have hη_UY : genericPoint U_Y.toScheme ∈ (toZ ∣_ V) ⁻¹ᵁ D_V.W :=
        TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _
      have hη_UY' : genericPoint U_Y.toScheme ∈ U_Y.ι ⁻¹ᵁ (toZ ⁻¹ᵁ W_s) := by
        rw [← hpre_eq]; exact hη_UY
      have hη_UY'' : U_Y.ι (genericPoint U_Y.toScheme) ∈ toZ ⁻¹ᵁ W_s := hη_UY'
      have hη_Y : genericPoint Y ∈ toZ ⁻¹ᵁ W_s := by
        rw [← genericPoint_eq_of_isOpenImmersion U_Y.ι]
        exact hη_UY''
      have hres_germ : U_Y.toScheme.presheaf.germ ((toZ ∣_ V) ⁻¹ᵁ D_V.W)
            (genericPoint U_Y.toScheme) hη_UY ((toZ ∣_ V).app D_V.W (V.ι.app W_s x)) =
          U_Y.toScheme.presheaf.germ (U_Y.ι ⁻¹ᵁ (toZ ⁻¹ᵁ W_s)) (genericPoint U_Y.toScheme)
            hη_UY'' (U_Y.ι.app (toZ ⁻¹ᵁ W_s) (toZ.app W_s x)) := by
        rw [← hcomp_app]
        exact (U_Y.toScheme.presheaf.germ_res_apply (eqToHom hpre_eq.symm)
          (genericPoint U_Y.toScheme) hη_UY'' _).symm
      have hstalk := Scheme.Hom.germ_stalkMap_apply U_Y.ι (toZ ⁻¹ᵁ W_s)
        (genericPoint U_Y.toScheme) hη_UY'' (toZ.app W_s x)
      dsimp only [eFF_UY, isoFF_UY, Iso.trans_hom, Iso.symm_hom, Category.assoc]
      change (ConcreteCategory.hom (eqToIso (congrArg Y.presheaf.stalk
          (genericPoint_eq_of_isOpenImmersion U_Y.ι))).hom)
          ((ConcreteCategory.hom (inv (U_Y.ι.stalkMap (genericPoint U_Y.toScheme))))
            (U_Y.toScheme.presheaf.germ _ (genericPoint U_Y.toScheme) hη_UY
              ((toZ ∣_ V).app D_V.W (V.ι.app W_s x)))) =
        Y.presheaf.germ (toZ ⁻¹ᵁ W_s) (genericPoint Y) hη_Y (toZ.app W_s x)
      rw [hres_germ, ← hstalk, ← ConcreteCategory.comp_apply (U_Y.ι.stalkMap _),
        IsIso.hom_inv_id, ConcreteCategory.id_apply]
      have h_eq : ∀ {y : Y} (hy : y = genericPoint Y) (hyW : y ∈ toZ ⁻¹ᵁ W_s),
          (ConcreteCategory.hom (eqToIso (congrArg Y.presheaf.stalk hy)).hom)
              (Y.presheaf.germ (toZ ⁻¹ᵁ W_s) y hyW (toZ.app W_s x)) =
            Y.presheaf.germ (toZ ⁻¹ᵁ W_s) (genericPoint Y) hη_Y (toZ.app W_s x) := by
        intro y hy hyW; subst hy; rfl
      exact h_eq (genericPoint_eq_of_isOpenImmersion U_Y.ι) _
    have hY_mul : Y.germToFunctionField (toZ ⁻¹ᵁ W_s) (toZ.app W_s b_s) *
          Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W) (toZ.app D_Z.W s) ^ m =
        Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W) (toZ.app D_Z.W b₀) := by
      have hnat_s : Y.presheaf.map (homOfLE hg_pre_eq).op (toZ.app D_Z.W s) =
          toZ.app W_s (res_Z s) :=
        ConcreteCategory.congr_hom (toZ.naturality (homOfLE hW_s_le).op).symm s
      have hnat_b₀ : Y.presheaf.map (homOfLE hg_pre_eq).op (toZ.app D_Z.W b₀) =
          toZ.app W_s (res_Z b₀) :=
        ConcreteCategory.congr_hom (toZ.naturality (homOfLE hW_s_le).op).symm b₀
      have hgs : Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W) (toZ.app D_Z.W s) =
          Y.germToFunctionField (toZ ⁻¹ᵁ W_s) (toZ.app W_s (res_Z s)) := by
        rw [← hnat_s]
        exact (TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hg_pre_eq) (genericPoint Y) _ _).symm
      have hgb₀ : Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W) (toZ.app D_Z.W b₀) =
          Y.germToFunctionField (toZ ⁻¹ᵁ W_s) (toZ.app W_s (res_Z b₀)) := by
        rw [← hnat_b₀]
        exact (TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hg_pre_eq) (genericPoint Y) _ _).symm
      rw [hgs, hgb₀, ← map_pow, ← map_mul, ← map_pow, ← map_mul]
      exact congrArg (fun a ↦ Y.germToFunctionField (toZ ⁻¹ᵁ W_s) (toZ.app W_s a)) hb₀
    have hs_unit : IsUnit (D_Z.φ s) := by
      rw [← D_Z.hψ_germ s]; exact ((Z.mem_basicOpen s D_Z.c D_Z.hc_mem).mp hcs).map D_Z.ψ
    have hT_ne : algebraMap (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)
        (FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)) (ι_T (D_Z.φ s)) ≠ 0 := by
      intro h0
      have h1 : ι_T (D_Z.φ s) = 0 :=
        IsFractionRing.injective (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)
          (FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)) (by rwa [map_zero])
      exact hs_unit.ne_zero (hι_inj (by rw [h1, map_zero]))
    have hq_mul : qExpK_UY (U_Y.toScheme.germToFunctionField ((toZ ∣_ V) ⁻¹ᵁ D_V.W)
            ((toZ ∣_ V).app D_V.W b_V)) *
          algebraMap _ _ (ι_T (D_Z.φ s)) ^ m =
        algebraMap _ _ (ι_T (D_Z.φ b₀)) := by
      have h_app_b : (toZ ∣_ V).app D_V.W b_V = (toZ ∣_ V).app D_V.W (V.ι.app W_s b_s) :=
        congrArg ((toZ ∣_ V).app D_V.W) hb_s_eq.symm
      rw [h_app_b]
      change qExpK (eFF_UY _) * _ = _
      rw [hgerm_eq b_s, ← hqExpK s, ← hqExpK b₀, ← map_pow, ← map_mul, hY_mul]
    let b_s' : Γ(Z, D_s.W) := b_s
    let res_s : Γ(Z, D_s.W) := res_Z s
    let res_b₀ : Γ(Z, D_s.W) := res_Z b₀
    have hb₀_ds : b_s' * res_s ^ m = res_b₀ := hb₀
    have hD_s_T : D_s.φ b_s' * D_s.φ res_s ^ m = D_s.φ res_b₀ := by
      rw [← map_pow, ← map_mul, hb₀_ds]
    let x_b : D_Z.T := D_V.φ b_V
    let y_s : D_Z.T := D_s.φ res_s
    let y_b₀ : D_Z.T := D_s.φ res_b₀
    have hs' : D_Z.φ s = y_s := (D_Z.restrictBasicOpen_app_res (hcs := hcs) s).symm
    have hb₀' : D_Z.φ b₀ = y_b₀ := (D_Z.restrictBasicOpen_app_res (hcs := hcs) b₀).symm
    have hx : x_b * D_Z.φ s ^ m = D_Z.φ b₀ := by
      rw [hs', hb₀']
      change D_s.φ b_s' * D_s.φ res_s ^ m = D_s.φ res_b₀
      exact hD_s_T
    have h_ι_eq : ι_T x_b * ι_T (D_Z.φ s) ^ m = ι_T (D_Z.φ b₀) := by
      rw [← map_pow, ← map_mul, hx]
    have hD_mul : algebraMap (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)
            (FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)) (ι_T (D_V.φ b_V)) *
          algebraMap _ _ (ι_T (D_Z.φ s)) ^ m =
        algebraMap _ _ (ι_T (D_Z.φ b₀)) := by
      change algebraMap _ _ (ι_T x_b) * algebraMap _ _ (ι_T (D_Z.φ s)) ^ m = _
      rw [← map_pow, ← map_mul, h_ι_eq]
    exact mul_right_cancel₀ (pow_ne_zero m hT_ne) (hq_mul.trans hD_mul.symm)
  let D_pre : FormalCuspChartData (F := F) O (U_Y.ι ≫ toYBase) :=
    FormalCuspChartData.ofFiniteCover D_V hdim_V inferInstance hGR_UY
      (toZ ∣_ V) he_base hW_ne_UY ι_T hι_inj hι_int hι_const qExpK_UY hqExpK_UY
  exact chartOfOpenImmersion D_pre U_Y.ι rfl

end ProperFiniteFibre

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

section StandardProperChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact (Nat.Prime p)] [NeZero m_aux] {hpm : ¬p ∣ m_aux}

/-- Unconditional standard-`∞` `FormalCuspChartData` on `yOrbUnr U 𝔫 o`, eliminating both
`[IsFinite (yOrbμToMinCompact ...)]`, `hW_ne`, and `hConst` (discharged via `orbitK1ConstantsPropμ`
and Zariski's Main Theorem). -/
def standardCuspChart_yOrbUnr_of_proper (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    {L' : Submodule ℤ F} {M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ} {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'} [U'.FiniteIndex]
    (ι_T :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      (standardCuspChart_Y_tame_unr_cusp U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).T →+*
        FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' U.S.OUnr)
    (hι_inj : Function.Injective ι_T) (hι_int : ι_T.IsIntegral)
    (hι_const : ∀ o₀ : U.S.OUnr,
      ι_T (FormalRingQ0Lat.constHom U.S.OUnr o₀) = FormalRingQ0Lat.constHom U.S.OUnr o₀)
    (qExpK :
      letI : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) :=
        isIntegral_yOrbUnr_of_constants U 𝔫 o (orbitK1ConstantsPropμ U.G 𝔫 (orbitBaseClass 𝔫 o))
      (yOrbUnr U 𝔫 o).functionField →+*
        FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' U.S.OUnr))
    (hqExpK : ∀ b : Γ(Y_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2),
        (standardCuspChart_Y_tame_unr_cusp U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).W),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      letI : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) :=
        isIntegral_yOrbUnr_of_constants U 𝔫 o (orbitK1ConstantsPropμ U.G 𝔫 (orbitBaseClass 𝔫 o))
      let D_Z := standardCuspChart_Y_tame_unr_cusp U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
      have : Nonempty (yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W : (yOrbUnr U 𝔫 o).Opens) := by
        obtain ⟨y, hy⟩ := surjective_yOrbUnrToTame U 𝔫 o j D_Z.c
        exact ⟨⟨y, show yOrbUnrToTame U 𝔫 o j y ∈ D_Z.W by rw [hy]; exact D_Z.hc_mem⟩⟩
      qExpK ((yOrbUnr U 𝔫 o).germToFunctionField (yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W)
          ((yOrbUnrToTame U 𝔫 o j).app D_Z.W b)) =
        algebraMap _ _ (ι_T (D_Z.φ b))) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let hConst := orbitK1ConstantsPropμ U.G 𝔫 (orbitBaseClass 𝔫 o)
  letI : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) :=
    isIntegral_yOrbUnr_of_constants U 𝔫 o hConst
  letI : IsNormalScheme (yOrbUnr U 𝔫 o) := isNormalScheme_yOrbUnr U 𝔫 o
  letI : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := isLocallyNoetherian_yOrbUnr U 𝔫 o
  letI : IsLocallyNoetherian (Y_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) :=
    isLocallyNoetherian_Y_tame_unr U _
  letI : IsProper (yOrbUnrToTame U 𝔫 o j) := isProper_yOrbUnrToTame U 𝔫 o j
  FormalCuspChartData.ofProperFiniteFibre
    (standardCuspChart_Y_tame_unr_cusp U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
    (ringKrullDim_stalk_le_standardCuspChart_Y_tame_unr_cusp U hg _)
    (isGRing_stalk_yOrbUnr U 𝔫 o)
    (yOrbUnrToTame U 𝔫 o j) (yOrbUnrToTame_base U 𝔫 o j)
    (surjective_yOrbUnrToTame U 𝔫 o j)
    (finite_preimage_yOrbUnrToTame_of_cusp U 𝔫 o j
      (standardCuspChart_Y_tame_unr_cusp_c_mem_cuspLocus U hg _))
    ι_T hι_inj hι_int hι_const qExpK (fun b ↦ hqExpK b)

end StandardProperChart

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
