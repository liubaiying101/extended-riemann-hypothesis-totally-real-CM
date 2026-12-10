module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.AugIdealTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.ProperChartTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.AugIdealTransferExtra
import Mathlib.Tactic.HaveI

/-!
# Augmentation Ideal Prime Containment Along `FormalCuspChartData.ofProperFiniteFibre`

Proves `augIdeal_le_prime_of_properFiniteFibre`, transferring the `ModPCuspSep` prime-containment
property (`FormalRingQ0Lat.augIdeal O ≤ Q`) along `FormalCuspChartData.ofProperFiniteFibre`.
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
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly

section ProperChartAugIdeal

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- Auxiliary `qExpK_UY` compatibility along the open subset `U_Y = toZ ⁻¹ᵁ V` used by
`FormalCuspChartData.ofProperFiniteFibre`. -/
lemma ofProperFiniteFibre_hqExpK [CharZero O]
    {Y Z : Scheme.{0}} [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
    [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z]
    {toZBase : Z ⟶ Spec (.of O)}
    (D_Z : FormalCuspChartData (F := F) O toZBase)
    (toZ : Y ⟶ Z) [IsProper toZ] (hsurj : Function.Surjective toZ)
    (V : Z.Opens) (hcV : D_Z.c ∈ V) (s : Γ(Z, D_Z.W))
    (hs_le : Z.basicOpen s ≤ V) (hcs : D_Z.c ∈ Z.basicOpen s)
    {L' : Submodule ℤ F} {M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ} {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'} [U'.FiniteIndex]
    (ι_T : D_Z.T →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)
    (hι_inj : Function.Injective ι_T)
    (qExpK : letI : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) := isDomain_formalRingQ0Lat
      Y.functionField →+* FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O))
    (hqExpK : ∀ b : Γ(Z, D_Z.W),
      letI : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) := isDomain_formalRingQ0Lat
      have : Nonempty (toZ ⁻¹ᵁ D_Z.W : Y.Opens) := by
        obtain ⟨y, hy⟩ := hsurj D_Z.c
        exact ⟨⟨y, show toZ y ∈ D_Z.W by rw [hy]; exact D_Z.hc_mem⟩⟩
      qExpK (Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W) (toZ.app D_Z.W b)) =
        algebraMap _ _ (ι_T (D_Z.φ b)))
    (b_V : Γ(V.toScheme, ((D_Z.restrictBasicOpen s hcs).restrictToOpen V hs_le).W)) :
    let : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) := isDomain_formalRingQ0Lat
    let D_V := (D_Z.restrictBasicOpen s hcs).restrictToOpen V hs_le
    let U_Y : Y.Opens := toZ ⁻¹ᵁ V
    let _ : IsLocallyNoetherian U_Y.toScheme := isLocallyNoetherian_of_isOpenImmersion U_Y.ι
    have : Nonempty U_Y := ⟨⟨(hsurj D_Z.c).choose, show toZ (hsurj D_Z.c).choose ∈ V by
      rw [(hsurj D_Z.c).choose_spec]; exact hcV⟩⟩
    let _ : AlgebraicGeometry.IsIntegral U_Y.toScheme := inferInstance
    let isoFF_UY : U_Y.toScheme.functionField ≅ Y.functionField :=
      (asIso (U_Y.ι.stalkMap (genericPoint U_Y.toScheme))).symm ≪≫
        eqToIso (congrArg Y.presheaf.stalk (genericPoint_eq_of_isOpenImmersion U_Y.ι))
    let qExpK_UY := qExpK.comp isoFF_UY.commRingCatIsoToRingEquiv.toRingHom
    have : Nonempty ((toZ ∣_ V) ⁻¹ᵁ D_V.W : U_Y.toScheme.Opens) := by
      let hy₀ := hsurj D_Z.c
      let y₀_sub : U_Y := ⟨hy₀.choose, show toZ hy₀.choose ∈ V by rw [hy₀.choose_spec]; exact hcV⟩
      refine ⟨⟨y₀_sub, ?_⟩⟩
      change V.ι ((toZ ∣_ V) y₀_sub) ∈ Z.basicOpen s
      have hm : V.ι ((toZ ∣_ V) y₀_sub) = toZ hy₀.choose :=
        congrArg (fun f : (toZ ⁻¹ᵁ V).toScheme ⟶ Z ↦ f y₀_sub) (morphismRestrict_ι toZ V)
      rw [hm, hy₀.choose_spec]; exact hcs
    qExpK_UY (U_Y.toScheme.germToFunctionField ((toZ ∣_ V) ⁻¹ᵁ D_V.W)
        ((toZ ∣_ V).app D_V.W b_V)) =
      algebraMap _ _ (ι_T (D_V.φ b_V)) := by
  classical
  let _ : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) := isDomain_formalRingQ0Lat
  let _ : IsDomain D_Z.T := isDomain_formalRingQ0Lat
  let D_s := D_Z.restrictBasicOpen s hcs
  let D_V := D_s.restrictToOpen V hs_le
  let U_Y : Y.Opens := toZ ⁻¹ᵁ V
  let hy₀_ex := hsurj D_Z.c
  let y₀ : Y := hy₀_ex.choose
  have hy₀ : toZ y₀ = D_Z.c := hy₀_ex.choose_spec
  let y₀_sub : U_Y := ⟨y₀, show toZ y₀ ∈ V by rw [hy₀]; exact hcV⟩
  have : Nonempty U_Y := ⟨y₀_sub⟩
  have : IsLocallyNoetherian U_Y.toScheme := isLocallyNoetherian_of_isOpenImmersion U_Y.ι
  have : AlgebraicGeometry.IsIntegral U_Y.toScheme := inferInstance
  have : Nonempty ((toZ ∣_ V) ⁻¹ᵁ D_V.W : U_Y.toScheme.Opens) := by
    refine ⟨⟨y₀_sub, ?_⟩⟩
    change V.ι ((toZ ∣_ V) y₀_sub) ∈ Z.basicOpen s
    have hm : V.ι ((toZ ∣_ V) y₀_sub) = toZ y₀ :=
      congrArg (fun f : (toZ ⁻¹ᵁ V).toScheme ⟶ Z ↦ f y₀_sub) (morphismRestrict_ι toZ V)
    rw [hm, hy₀]; exact hcs
  let isoFF_UY : U_Y.toScheme.functionField ≅ Y.functionField :=
    (asIso (U_Y.ι.stalkMap (genericPoint U_Y.toScheme))).symm ≪≫
      eqToIso (congrArg Y.presheaf.stalk (genericPoint_eq_of_isOpenImmersion U_Y.ι))
  let eFF_UY : U_Y.toScheme.functionField ≃+* Y.functionField :=
    isoFF_UY.commRingCatIsoToRingEquiv
  let qExpK_UY := qExpK.comp eFF_UY.toRingHom
  let W_s := Z.basicOpen s
  have hW_s_le : W_s ≤ D_Z.W := Z.basicOpen_le s
  let res_Z : Γ(Z, D_Z.W) →+* Γ(Z, W_s) := (Z.presheaf.map (homOfLE hW_s_le).op).hom
  let _ : Algebra Γ(Z, D_Z.W) Γ(Z, W_s) := res_Z.toAlgebra
  have _ : IsLocalization.Away s Γ(Z, W_s) := D_Z.hW.isLocalization_basicOpen s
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
  obtain ⟨m, b₀, hb₀⟩ := IsLocalization.Away.surj s b_s
  have hpre_eq : (toZ ∣_ V) ⁻¹ᵁ D_V.W = U_Y.ι ⁻¹ᵁ (toZ ⁻¹ᵁ W_s) := by
    change (toZ ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ W_s) = U_Y.ι ⁻¹ᵁ (toZ ⁻¹ᵁ W_s)
    rw [← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage]
  have hg_pre_eq : toZ ⁻¹ᵁ W_s ≤ toZ ⁻¹ᵁ D_Z.W := toZ.preimage_mono hW_s_le
  have : Nonempty (toZ ⁻¹ᵁ W_s : Y.Opens) := ⟨⟨y₀, show toZ y₀ ∈ W_s by rw [hy₀]; exact hcs⟩⟩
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
      have h_map : ∀ {A B C : U_Y.toScheme.Opens} (f : C ⟶ B) (g : B ⟶ A) (y : Γ(U_Y.toScheme, A)),
          U_Y.toScheme.presheaf.map f.op (U_Y.toScheme.presheaf.map g.op y) =
            U_Y.toScheme.presheaf.map (f ≫ g).op y := fun f g y ↦ by
        rw [← ConcreteCategory.comp_apply, ← U_Y.toScheme.presheaf.map_comp, ← op_comp]
      erw [h_map, eqToHom_trans, eqToHom_refl, op_id, U_Y.toScheme.presheaf.map_id,
        ConcreteCategory.id_apply] at h3
      exact h3
    have hη_UY : genericPoint U_Y.toScheme ∈ (toZ ∣_ V) ⁻¹ᵁ D_V.W :=
      TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _
    have hη_UY'' : U_Y.ι (genericPoint U_Y.toScheme) ∈ toZ ⁻¹ᵁ W_s := by
      rw [hpre_eq] at hη_UY; exact hη_UY
    have hη_Y : genericPoint Y ∈ toZ ⁻¹ᵁ W_s := by
      rw [← genericPoint_eq_of_isOpenImmersion U_Y.ι]; exact hη_UY''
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

/-- Transfers `FormalRingQ0Lat.augIdeal O ≤ Q` along `FormalCuspChartData.ofProperFiniteFibre`. -/
theorem augIdeal_le_prime_of_properFiniteFibre [CharZero O]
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
    (hL_le : D_Z.L ≤ L') (hM_le : (D_Z.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi')
    {d_lat : ℕ} (hd : 0 < d_lat) (hd_mem : ∀ ν ∈ L', (d_lat : ℤ) • ν ∈ D_Z.L)
    {U' : Subgroup (𝓞 F)ˣ} (hU_le : U' ≤ D_Z.U)
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'}
    [(U'.subgroupOf D_Z.U).FiniteIndex] [U'.FiniteIndex]
    (hι_int : (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := hL')
      (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := hUL') O).IsIntegral)
    (qExpK : Y.functionField →+*
      FractionRing (FormalRingQ0Lat L' M_hi' hL' U' (hU_le.trans D_Z.hU) hUL' O))
    (hqExpK : ∀ b : Γ(Z, D_Z.W),
      have : Nonempty (toZ ⁻¹ᵁ D_Z.W : Y.Opens) := by
        obtain ⟨y, hy⟩ := hsurj D_Z.c
        exact ⟨⟨y, show toZ y ∈ D_Z.W by rw [hy]; exact D_Z.hc_mem⟩⟩
      qExpK (Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W) (toZ.app D_Z.W b)) =
        algebraMap _ _ (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL)
          (hL₁ := hL') (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := hUL') O (D_Z.φ b)))
    (sec₂ : Spec (.of O) ⟶ Y)
    (hpt : sec₂ (closedPoint O) =
      (D_Z.ofProperFiniteFibre hdim_Z hGR_Y toZ htoZ_over hsurj hfin
        (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := hL')
          (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := hUL') O)
        (formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le O) hι_int
        (formalRingQ0LatOfLeUnitLe_constHom hL_le hM_le hU_le O)
        qExpK hqExpK).c)
    (haug_Z : ∀ (hptZ : (sec₂ ≫ toZ) (closedPoint O) = D_Z.c) (Q_Z : Ideal D_Z.T), Q_Z.IsPrime →
      Q_Z.comap (formalRingQ0LatAdicLiftHom D_Z.ψ) =
        RingHom.ker (sectionCompletedEvalHom D_Z (sec₂ ≫ toZ) hptZ) →
      FormalRingQ0Lat.augIdeal O ≤ Q_Z)
    (Q : Ideal (D_Z.ofProperFiniteFibre hdim_Z hGR_Y toZ htoZ_over hsurj hfin
        (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := hL')
          (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := hUL') O)
        (formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le O) hι_int
        (formalRingQ0LatOfLeUnitLe_constHom hL_le hM_le hU_le O)
        qExpK hqExpK).T) [Q.IsPrime]
    (hQ : Q.comap (formalRingQ0LatAdicLiftHom
        (D_Z.ofProperFiniteFibre hdim_Z hGR_Y toZ htoZ_over hsurj hfin
          (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := hL')
            (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := hUL') O)
          (formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le O) hι_int
          (formalRingQ0LatOfLeUnitLe_constHom hL_le hM_le hU_le O)
          qExpK hqExpK).ψ) =
      RingHom.ker (sectionCompletedEvalHom _ sec₂ hpt)) :
    FormalRingQ0Lat.augIdeal (L := L') (M_hi := M_hi') (hL_hi := hL')
      (U := U') (hU := hU_le.trans D_Z.hU) (hUL := hUL') O ≤ Q := by
  let ι_T := formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := hL')
    (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := hUL') O
  let wZ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton toZ D_Z.c hfin
  let V : Z.Opens := wZ.choose
  have hcV : D_Z.c ∈ V := wZ.choose_spec.1
  have : IsFinite (toZ ∣_ V) := wZ.choose_spec.2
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
  have : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  have : IsLocallyNoetherian U_Y.toScheme := isLocallyNoetherian_of_isOpenImmersion U_Y.ι
  have hnorm_UY : IsNormalScheme U_Y.toScheme := IsNormalScheme.of_isOpenImmersion U_Y.ι
  have hGR_UY : ∀ y : U_Y.toScheme, IsGRing (U_Y.toScheme.presheaf.stalk y) := fun y ↦
    have := hGR_Y (U_Y.ι y)
    IsGRing.of_ringEquiv (asIso (U_Y.ι.stalkMap y)).commRingCatIsoToRingEquiv
  have he_base : (toZ ∣_ V) ≫ (V.ι ≫ toZBase) = U_Y.ι ≫ toYBase := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, htoZ_over]
  let hy₀_ex := hsurj D_Z.c
  let y₀ : Y := hy₀_ex.choose
  have hy₀ : toZ y₀ = D_Z.c := hy₀_ex.choose_spec
  let y₀_sub : U_Y := ⟨y₀, show toZ y₀ ∈ V by rw [hy₀]; exact hcV⟩
  have : Nonempty U_Y := ⟨y₀_sub⟩
  have hW_ne_UY : Nonempty ((toZ ∣_ V) ⁻¹ᵁ D_V.W : U_Y.toScheme.Opens) := by
    refine ⟨⟨y₀_sub, ?_⟩⟩
    change V.ι ((toZ ∣_ V) y₀_sub) ∈ Z.basicOpen s
    have hm : V.ι ((toZ ∣_ V) y₀_sub) = toZ y₀ :=
      congrArg (fun f : (toZ ⁻¹ᵁ V).toScheme ⟶ Z ↦ f y₀_sub) (morphismRestrict_ι toZ V)
    rw [hm, hy₀]; exact hcs
  let isoFF_UY : U_Y.toScheme.functionField ≅ Y.functionField :=
    (asIso (U_Y.ι.stalkMap (genericPoint U_Y.toScheme))).symm ≪≫
      eqToIso (congrArg Y.presheaf.stalk (genericPoint_eq_of_isOpenImmersion U_Y.ι))
  let qExpK_UY := qExpK.comp isoFF_UY.commRingCatIsoToRingEquiv.toRingHom
  have hqExpK_UY := fun b_V ↦ ofProperFiniteFibre_hqExpK D_Z toZ hsurj V hcV s hs_le hcs ι_T
    (formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le O) qExpK hqExpK b_V
  let D_pre : FormalCuspChartData (F := F) O (U_Y.ι ≫ toYBase) :=
    FormalCuspChartData.ofFiniteCover D_V hdim_V hnorm_UY hGR_UY
      (toZ ∣_ V) he_base hW_ne_UY ι_T
      (formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le O) hι_int
      (formalRingQ0LatOfLeUnitLe_constHom hL_le hM_le hU_le O) qExpK_UY hqExpK_UY
  have hpt_pre : sec₂ (closedPoint O) = (chartOfOpenImmersion D_pre U_Y.ι rfl).c := hpt
  have hsec_UY : Set.range sec₂.base ⊆ (U_Y : Set Y) :=
    range_section_subset_open_of_closedPoint_mem U_Y sec₂ (by
      rw [hpt_pre]; exact (D_pre.c).2)
  let sec_UY : Spec (.of O) ⟶ U_Y.toScheme := IsOpenImmersion.lift U_Y.ι sec₂ (by
    rw [Scheme.Opens.range_ι]; exact hsec_UY)
  have hsec_UY_ι : sec_UY ≫ U_Y.ι = sec₂ := IsOpenImmersion.lift_fac _ _ _
  let Q_pre : Ideal (chartOfOpenImmersion D_pre U_Y.ι rfl).T := Q
  have _ : Q_pre.IsPrime := ‹Q.IsPrime›
  refine augIdeal_le_prime_ofOpenImmersion D_pre U_Y.ι rfl sec₂ hpt_pre sec_UY hsec_UY_ι
    (fun hpt_UY Q' hQ'p hQ' ↦ ?_) Q_pre hQ
  let Q'' : Ideal (FormalRingQ0Lat L' M_hi' hL' U' (hU_le.trans D_V.hU) hUL' O) := Q'
  have _ : Q''.IsPrime := hQ'p
  refine augIdeal_le_prime_ofFiniteCover D_V hdim_V hnorm_UY hGR_UY (toZ ∣_ V) he_base
    hW_ne_UY hL_le hM_le hd hd_mem hU_le hι_int qExpK_UY hqExpK_UY sec_UY hpt_UY
    (fun hpt_V Q_V hQ_Vp hQ_V ↦ ?_) Q'' hQ'
  let Q_V' : Ideal D_V.T := Q_V
  have _ : Q_V'.IsPrime := hQ_Vp
  refine augIdeal_le_prime_of_restrictToOpen D_s V hs_le (sec_UY ≫ (toZ ∣_ V)) hpt_V
    (fun hpt_s Q_s hQ_sp hQ_s ↦ ?_) Q_V' hQ_V
  let Q_s' : Ideal D_s.T := Q_s
  have _ : Q_s'.IsPrime := hQ_sp
  have hcomp_s : (sec_UY ≫ (toZ ∣_ V)) ≫ V.ι = sec₂ ≫ toZ := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hsec_UY_ι]
  have hpt_s' : (sec₂ ≫ toZ) (closedPoint O) = D_s.c := by
    rw [← hcomp_s]; exact hpt_s
  have hev_s : sectionCompletedEvalHom D_s ((sec_UY ≫ (toZ ∣_ V)) ≫ V.ι) hpt_s =
      sectionCompletedEvalHom D_s (sec₂ ≫ toZ) hpt_s' := by
    suffices H : ∀ (sec' : Spec (.of O) ⟶ Z) (hcomp : (sec_UY ≫ (toZ ∣_ V)) ≫ V.ι = sec')
        (hpt' : sec' (closedPoint O) = D_s.c),
        sectionCompletedEvalHom D_s ((sec_UY ≫ (toZ ∣_ V)) ≫ V.ι) hpt_s =
          sectionCompletedEvalHom D_s sec' hpt' from
      H (sec₂ ≫ toZ) hcomp_s hpt_s'
    intro sec' hcomp hpt'; cases hcomp; rfl
  have hQ_s' : Q_s'.comap (formalRingQ0LatAdicLiftHom D_s.ψ) =
      RingHom.ker (sectionCompletedEvalHom D_s (sec₂ ≫ toZ) hpt_s') := by
    rw [← hev_s]; exact hQ_s
  exact augIdeal_le_prime_of_restrictBasicOpen D_Z s hcs (sec₂ ≫ toZ) hpt_s' haug_Z Q_s' hQ_s'

end ProperChartAugIdeal

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
