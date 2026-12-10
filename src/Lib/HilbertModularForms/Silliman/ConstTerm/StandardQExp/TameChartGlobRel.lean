module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameGlobQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalChartQExpHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.TateAnalyticInstantiations
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameChartGeom
import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.CodimTwo
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedBirational
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

/-!
# Global Section Rational Relation on `augMinCompactOpen` (`TameChartGlobRel`)

Relates sections `x ∈ Γ(U.G.Y c, tameWGlob U c)` to fractions `a / b` on the Segre chart of
`(tameGlobalSetupOfSetup U c).C_aug` along `r_aug : augMinCompactOpen ⟶ Gc.C_aug`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section TameGlobRel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Canonical morphism `augMinCompactOpen (U.G.X c) (U.G.C_aug c) ⟶ Gc.C_aug.scheme.left`. -/
def tameAugToSegre (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).toScheme ⟶
      (tameGlobalSetupOfSetup U c).C_aug.scheme.left :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c) ≫
    rmAugGraphSection (U.G.X c) (U.G.C_aug c) ≫ (canonYTameGlobalIso U c).eCaug.inv

/-- If `eCaug^* (ψ_Y_to_C_aug (germ x)) = germ a / germ b` in `K(Gc.C_aug)`, then
`(r_aug^* b) * (ι^* x) = r_aug^* a` on `U_aug.ι ⁻¹ᵁ tameWGlob U c ⊓ r_aug ⁻¹ᵁ W_seg`. -/
theorem tameWGlob_segre_mul_eq (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F)
    (x : Γ(U.G.Y c, tameWGlob U c))
    (a b :
      letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
        isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
      letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
        isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
      Γ((tameGlobalSetupOfSetup U c).C_aug.scheme.left,
        (rmAugLevelSegreBundle (tameGlobalSetupOfSetup U c).C_aug).opens
          (canonYTamePkgCuspData U hg c).dQ.b₀))
    (hb_ne : b ≠ 0)
    (hab :
      letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
        isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
      letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
        isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : AlgebraicGeometry.IsIntegral (U.G.C_aug c).scheme.left := isIntegral_C_aug_glob U.G c
      letI : AlgebraicGeometry.IsIntegral (tameGlobalSetupOfSetup U c).C_aug.scheme.left :=
        isIntegral_rmAugLevelClosure (tameGlobalSetupOfSetup U c).X (tameGlobalSetupOfSetup U c).C_aug
      letI : IsDominant (canonYTameGlobalIso U c).eCaug.hom :=
        isDominant_of_iso (canonYTameGlobalIso U c).eCaug
      letI : Nonempty (tameWGlob U c) := ⟨⟨prY_tame_unr U c (canonYTameUnrChart U hg c).c, by
        have := (canonYTameUnrChart U hg c).hc_mem; rw [canonYTameUnrChart_W_eq] at this; exact this⟩⟩
      letI : Nonempty ((rmAugLevelSegreBundle (tameGlobalSetupOfSetup U c).C_aug).opens
          (canonYTamePkgCuspData U hg c).dQ.b₀) := (canonYTamePkgCuspData U hg c).dQ.hW_ne
      ((tameGlobalSetupOfSetup U c).C_aug.scheme.left.germToFunctionField _).hom a /
          ((tameGlobalSetupOfSetup U c).C_aug.scheme.left.germToFunctionField _).hom b =
        (dominantFunctionFieldMap (canonYTameGlobalIso U c).eCaug.hom).hom
          ((ψ_Y_to_C_aug U.G c).hom (((U.G.Y c).germToFunctionField (tameWGlob U c)).hom x))) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
      isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
    letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
      isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
    let U_aug := augMinCompactOpen (U.G.X c) (U.G.C_aug c)
    let W_seg := (rmAugLevelSegreBundle (tameGlobalSetupOfSetup U c).C_aug).opens
      (canonYTamePkgCuspData U hg c).dQ.b₀
    let V_ab : U_aug.toScheme.Opens := U_aug.ι ⁻¹ᵁ tameWGlob U c ⊓ tameAugToSegre U c ⁻¹ᵁ W_seg
    (((tameAugToSegre U c).appLE W_seg V_ab inf_le_right).hom b) *
        ((U_aug.ι.appLE (tameWGlob U c) V_ab inf_le_left).hom x) =
      ((tameAugToSegre U c).appLE W_seg V_ab inf_le_right).hom a := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let _ : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let Gc := tameGlobalSetupOfSetup U c; let cd := canonYTamePkgCuspData U hg c
  let iso := canonYTameGlobalIso U c
  let _ : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let _ : AlgebraicGeometry.IsIntegral Gc.C_aug.scheme.left := isIntegral_rmAugLevelClosure Gc.X Gc.C_aug
  let _ : AlgebraicGeometry.IsIntegral (U.G.C_aug c).scheme.left := isIntegral_C_aug_glob U.G c
  have _ : IsDominant iso.eCaug.hom := isDominant_of_iso iso.eCaug
  have _ : IsDominant iso.eCaug.inv := isDominant_of_iso iso.eCaug.symm
  let U_aug := augMinCompactOpen (U.G.X c) (U.G.C_aug c)
  have _ : AlgebraicGeometry.IsIntegral U_aug.toScheme := isIntegral_augMinCompactOpen U c
  let W_seg := (rmAugLevelSegreBundle Gc.C_aug).opens cd.dQ.b₀
  let _ : Nonempty W_seg := cd.dQ.hW_ne
  let _ : Nonempty (tameWGlob U c) := ⟨⟨prY_tame_unr U c (canonYTameUnrChart U hg c).c, by
    have := (canonYTameUnrChart U hg c).hc_mem; rw [canonYTameUnrChart_W_eq] at this; exact this⟩⟩
  let r_aug := tameAugToSegre U c
  let V_ab : U_aug.toScheme.Opens := U_aug.ι ⁻¹ᵁ tameWGlob U c ⊓ r_aug ⁻¹ᵁ W_seg
  have hgen_Y : (rmAugMinCompactData (U.G.X c) (U.G.C_aug c)).genMap.toNormalization =
      Spec.map (ψ_Y_to_C_aug U.G c) ≫ (U.G.Y c).fromSpecStalk (genericPoint (U.G.Y c)) :=
    (ψ_Y_to_C_aug_spec U.G c).symm
  have hη_Uaug : genericPoint (U.G.Y c) ∈ U_aug := by
    have hne : (U_aug : Set (U.G.Y c)).Nonempty := by
      obtain ⟨y₀, hy₀⟩ := nonempty_U_tame_unr U c
      exact ⟨prY_tame_unr U c y₀, hy₀⟩
    exact ((genericPoint_spec (U.G.Y c)).mem_open_set_iff U_aug.2).mpr
      (let ⟨w, hw⟩ := hne; ⟨w, trivial, hw⟩)
  let g_U : Spec (U.G.C_aug c).scheme.left.functionField ⟶ U_aug.toScheme :=
    IsOpenImmersion.lift U_aug.ι (rmAugMinCompactData (U.G.X c) (U.G.C_aug c)).genMap.toNormalization
      (by
        rintro _ ⟨w, rfl⟩
        rw [Scheme.Opens.range_ι, hgen_Y, Scheme.Hom.comp_apply]
        have hst : ((U.G.Y c).fromSpecStalk (genericPoint (U.G.Y c)))
            (Spec.map (ψ_Y_to_C_aug U.G c) w) = genericPoint (U.G.Y c) := by
          have := Subsingleton.elim (Spec.map (ψ_Y_to_C_aug U.G c) w)
            (IsLocalRing.closedPoint (U.G.Y c).functionField)
          rw [this]; exact Scheme.fromSpecStalk_closedPoint
        rwa [hst])
  have hg_U_ι : g_U ≫ U_aug.ι = (rmAugMinCompactData (U.G.X c) (U.G.C_aug c)).genMap.toNormalization :=
    IsOpenImmersion.lift_fac _ _ _
  have hg_U_graph : g_U ≫ finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c) ≫
      rmAugGraphSection (U.G.X c) (U.G.C_aug c) =
      (U.G.C_aug c).scheme.left.fromSpecStalk (genericPoint (U.G.C_aug c).scheme.left) :=
    finiteToAbelianOfRmMinCompactAug_comp_graphSection (U.G.X c) (U.G.C_aug c) (U.G.hA3 c) g_U hg_U_ι
  have hg_U_r : g_U ≫ r_aug =
      Spec.map (dominantFunctionFieldMap iso.eCaug.inv) ≫
        Gc.C_aug.scheme.left.fromSpecStalk (genericPoint Gc.C_aug.scheme.left) := by
    dsimp only [r_aug, tameAugToSegre]
    rw [← Category.assoc, ← Category.assoc, Category.assoc g_U, hg_U_graph]
    exact (specMap_dominantFunctionFieldMap_comp_fromSpecStalk iso.eCaug.inv).symm
  let w0 : Spec (U.G.C_aug c).scheme.left.functionField :=
    IsLocalRing.closedPoint (U.G.C_aug c).scheme.left.functionField
  have hdom_r : IsDominant r_aug := by
    refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset ?_ (genericPoint_spec Gc.C_aug.scheme.left))⟩
    refine closure_mono (Set.singleton_subset_iff.mpr ?_)
    refine ⟨g_U w0, ?_⟩
    rw [← Scheme.Hom.comp_apply, hg_U_r, Scheme.Hom.comp_apply]
    have := Subsingleton.elim (Spec.map (dominantFunctionFieldMap iso.eCaug.inv) w0)
      (IsLocalRing.closedPoint Gc.C_aug.scheme.left.functionField)
    rw [this]; exact Scheme.fromSpecStalk_closedPoint
  have hV_ab_ne : Nonempty V_ab := by
    have h1 : genericPoint U_aug.toScheme ∈ U_aug.ι ⁻¹ᵁ tameWGlob U c := by
      change U_aug.ι (genericPoint U_aug.toScheme) ∈ tameWGlob U c
      rw [Scheme.Hom.genericPoint_eq_of_isDominant]
      exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (tameWGlob U c)
    have h2 : genericPoint U_aug.toScheme ∈ r_aug ⁻¹ᵁ W_seg := by
      change r_aug (genericPoint U_aug.toScheme) ∈ W_seg
      rw [Scheme.Hom.genericPoint_eq_of_isDominant]
      exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W_seg
    exact ⟨⟨genericPoint U_aug.toScheme, h1, h2⟩⟩
  have hg_U_pt : g_U w0 = genericPoint U_aug.toScheme := by
    apply U_aug.ι.isOpenEmbedding.injective
    change (g_U ≫ U_aug.ι) w0 = U_aug.ι (genericPoint U_aug.toScheme)
    rw [hg_U_ι, hgen_Y, Scheme.Hom.comp_apply, Scheme.Hom.genericPoint_eq_of_isDominant]
    have := Subsingleton.elim (Spec.map (ψ_Y_to_C_aug U.G c) w0)
      (IsLocalRing.closedPoint (U.G.Y c).functionField)
    rw [this]; exact Scheme.fromSpecStalk_closedPoint
  have hg_Vab : ⊤ ≤ g_U ⁻¹ᵁ V_ab := fun w _ ↦ by
    have hw : w = w0 := Subsingleton.elim _ _
    rw [hw]; change g_U w0 ∈ V_ab
    rw [hg_U_pt]; exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V_ab
  have hg_inj : Function.Injective (g_U.appLE V_ab ⊤ hg_Vab ≫ (Scheme.ΓSpecIso _).hom).hom := by
    intro s₁ s₂ hs
    have hgerm_eq : (g_U.stalkMap w0).hom
          (U_aug.toScheme.presheaf.germ V_ab (g_U w0) (hg_Vab trivial) s₁) =
        (g_U.stalkMap w0).hom
          (U_aug.toScheme.presheaf.germ V_ab (g_U w0) (hg_Vab trivial) s₂) := by
      have hnat := ConcreteCategory.congr_hom
        (g_U.germ_stalkMap V_ab w0 (hg_Vab trivial))
      have h1 : (Spec (U.G.C_aug c).scheme.left.functionField).presheaf.germ ⊤
          w0 trivial ((g_U.appLE V_ab ⊤ hg_Vab).hom s₁) =
          (Spec (U.G.C_aug c).scheme.left.functionField).presheaf.germ ⊤
          w0 trivial ((g_U.appLE V_ab ⊤ hg_Vab).hom s₂) := by
        congr 1; exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1 hs
      have hres (s : Γ(U_aug.toScheme, V_ab)) :
          (Spec (U.G.C_aug c).scheme.left.functionField).presheaf.germ ⊤
            w0 trivial ((g_U.appLE V_ab ⊤ hg_Vab).hom s) =
          (Spec (U.G.C_aug c).scheme.left.functionField).presheaf.germ (g_U ⁻¹ᵁ V_ab)
            w0 (hg_Vab trivial) ((g_U.app V_ab).hom s) :=
        TopCat.Presheaf.germ_res_apply _ (homOfLE hg_Vab) w0 trivial _
      rw [hres, hres] at h1
      exact (hnat s₁).trans (h1.trans (hnat s₂).symm)
    have hfield : IsField (U_aug.toScheme.presheaf.stalk (g_U w0)) := by
      rw [hg_U_pt]; exact Field.toIsField (U_aug.toScheme.functionField)
    have hstalk_inj : Function.Injective (g_U.stalkMap w0).hom := by
      let _ := hfield.toField
      exact RingHom.injective (g_U.stalkMap w0).hom
    have hg_s := hstalk_inj hgerm_eq
    apply U_aug.toScheme.germToFunctionField_injective V_ab
    have hheq : ∀ (x₁ x₂ : U_aug.toScheme) (hxy : x₁ = x₂) (hx : x₁ ∈ V_ab) (hy : x₂ ∈ V_ab),
        U_aug.toScheme.presheaf.germ V_ab x₁ hx s₁ = U_aug.toScheme.presheaf.germ V_ab x₁ hx s₂ →
        U_aug.toScheme.presheaf.germ V_ab x₂ hy s₁ = U_aug.toScheme.presheaf.germ V_ab x₂ hy s₂ := by
      rintro x₁ _ rfl _ _ h; exact h
    exact hheq _ _ hg_U_pt (hg_Vab trivial) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V_ab) hg_s
  apply hg_inj
  rw [map_mul]
  have hcomp_ι : ((g_U.appLE V_ab ⊤ hg_Vab ≫ (Scheme.ΓSpecIso _).hom).hom)
        ((U_aug.ι.appLE (tameWGlob U c) V_ab inf_le_left).hom x) =
      (ψ_Y_to_C_aug U.G c).hom (((U.G.Y c).germToFunctionField (tameWGlob U c)).hom x) := by
    have h1 := Scheme.Hom.appLE_comp_appLE g_U U_aug.ι (tameWGlob U c) V_ab ⊤ inf_le_left hg_Vab
    have hst : ((U.G.Y c).fromSpecStalk (genericPoint (U.G.Y c))).appLE (tameWGlob U c) ⊤
          (Scheme.fromSpecStalk_preimage_eq_top (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _)).ge =
        (U.G.Y c).germToFunctionField (tameWGlob U c) ≫ (Scheme.ΓSpecIso (U.G.Y c).functionField).inv := by
      change _ ≫ (Spec _).presheaf.map _ = _
      rw [Scheme.fromSpecStalk_app (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _),
        Category.assoc, Category.assoc, ← Functor.map_comp, ← op_comp]; rfl
    have hsp : (Spec.map (ψ_Y_to_C_aug U.G c)).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge ≫
          (Scheme.ΓSpecIso (U.G.C_aug c).scheme.left.functionField).hom =
        (Scheme.ΓSpecIso (U.G.Y c).functionField).hom ≫ ψ_Y_to_C_aug U.G c := by
      rw [show (Spec.map (ψ_Y_to_C_aug U.G c)).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge =
          (Spec.map (ψ_Y_to_C_aug U.G c)).appTop from Scheme.Hom.appLE_eq_app _]
      exact Scheme.ΓSpecIso_naturality _
    have h2 : (g_U ≫ U_aug.ι).appLE (tameWGlob U c) ⊤ (by
          rw [Scheme.Hom.comp_preimage]; exact hg_Vab.trans (g_U.preimage_mono inf_le_left)) ≫
          (Scheme.ΓSpecIso (U.G.C_aug c).scheme.left.functionField).hom =
        ((U.G.Y c).germToFunctionField (tameWGlob U c)) ≫ ψ_Y_to_C_aug U.G c := by
      have hcongr : ∀ {f₁ f₂ : Spec (U.G.C_aug c).scheme.left.functionField ⟶ U.G.Y c} (hf : f₁ = f₂)
          (h₁ : ⊤ ≤ f₁ ⁻¹ᵁ tameWGlob U c) (h₂ : ⊤ ≤ f₂ ⁻¹ᵁ tameWGlob U c),
          f₁.appLE (tameWGlob U c) ⊤ h₁ = f₂.appLE (tameWGlob U c) ⊤ h₂ := by
        rintro f₁ _ rfl _ _; rfl
      have hpre_rhs : ⊤ ≤ (Spec.map (ψ_Y_to_C_aug U.G c) ≫ (U.G.Y c).fromSpecStalk (genericPoint _)) ⁻¹ᵁ
          tameWGlob U c := by
        rw [Scheme.Hom.comp_preimage,
          Scheme.fromSpecStalk_preimage_eq_top (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _)]
        exact (Scheme.Hom.preimage_top _).ge
      rw [hcongr (hg_U_ι.trans hgen_Y) _ hpre_rhs,
        ← Scheme.Hom.appLE_comp_appLE (Spec.map (ψ_Y_to_C_aug U.G c))
        ((U.G.Y c).fromSpecStalk (genericPoint _)) (tameWGlob U c) ⊤ ⊤
        (Scheme.fromSpecStalk_preimage_eq_top (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _)).ge
        (Scheme.Hom.preimage_top _).ge,
        Category.assoc, hsp, hst, Category.assoc, ← Category.assoc (Scheme.ΓSpecIso _).inv,
        Iso.inv_hom_id, Category.id_comp]
    change (U_aug.ι.appLE (tameWGlob U c) V_ab inf_le_left ≫
      g_U.appLE V_ab ⊤ hg_Vab ≫ (Scheme.ΓSpecIso _).hom) x = _
    rw [← Category.assoc, h1, h2]; rfl
  have hcomp_r (s_seg : Γ(Gc.C_aug.scheme.left, W_seg)) :
      ((g_U.appLE V_ab ⊤ hg_Vab ≫ (Scheme.ΓSpecIso _).hom).hom)
        ((r_aug.appLE W_seg V_ab inf_le_right).hom s_seg) =
      (dominantFunctionFieldMap iso.eCaug.inv).hom
        ((Gc.C_aug.scheme.left.germToFunctionField W_seg).hom s_seg) := by
    have h1 := Scheme.Hom.appLE_comp_appLE g_U r_aug W_seg V_ab ⊤ inf_le_right hg_Vab
    have hst : (Gc.C_aug.scheme.left.fromSpecStalk (genericPoint Gc.C_aug.scheme.left)).appLE W_seg ⊤
          (Scheme.fromSpecStalk_preimage_eq_top (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _)).ge =
        Gc.C_aug.scheme.left.germToFunctionField W_seg ≫
          (Scheme.ΓSpecIso Gc.C_aug.scheme.left.functionField).inv := by
      change _ ≫ (Spec _).presheaf.map _ = _
      rw [Scheme.fromSpecStalk_app (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _),
        Category.assoc, Category.assoc, ← Functor.map_comp, ← op_comp]; rfl
    have hsp : (Spec.map (dominantFunctionFieldMap iso.eCaug.inv)).appLE ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge ≫
          (Scheme.ΓSpecIso (U.G.C_aug c).scheme.left.functionField).hom =
        (Scheme.ΓSpecIso Gc.C_aug.scheme.left.functionField).hom ≫
          dominantFunctionFieldMap iso.eCaug.inv := by
      rw [show (Spec.map (dominantFunctionFieldMap iso.eCaug.inv)).appLE ⊤ ⊤
            (Scheme.Hom.preimage_top _).ge =
          (Spec.map (dominantFunctionFieldMap iso.eCaug.inv)).appTop from Scheme.Hom.appLE_eq_app _]
      exact Scheme.ΓSpecIso_naturality _
    have h2 : (g_U ≫ r_aug).appLE W_seg ⊤ (by
          rw [Scheme.Hom.comp_preimage]; exact hg_Vab.trans (g_U.preimage_mono inf_le_right)) ≫
          (Scheme.ΓSpecIso (U.G.C_aug c).scheme.left.functionField).hom =
        (Gc.C_aug.scheme.left.germToFunctionField W_seg) ≫ dominantFunctionFieldMap iso.eCaug.inv := by
      have hcongr : ∀ {f₁ f₂ : Spec (U.G.C_aug c).scheme.left.functionField ⟶ Gc.C_aug.scheme.left}
          (hf : f₁ = f₂) (h₁ : ⊤ ≤ f₁ ⁻¹ᵁ W_seg) (h₂ : ⊤ ≤ f₂ ⁻¹ᵁ W_seg),
          f₁.appLE W_seg ⊤ h₁ = f₂.appLE W_seg ⊤ h₂ := by
        rintro f₁ _ rfl _ _; rfl
      have hpre_rhs : ⊤ ≤ (Spec.map (dominantFunctionFieldMap iso.eCaug.inv) ≫
          Gc.C_aug.scheme.left.fromSpecStalk (genericPoint _)) ⁻¹ᵁ W_seg := by
        rw [Scheme.Hom.comp_preimage,
          Scheme.fromSpecStalk_preimage_eq_top (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _)]
        exact (Scheme.Hom.preimage_top _).ge
      rw [hcongr hg_U_r _ hpre_rhs,
        ← Scheme.Hom.appLE_comp_appLE (Spec.map (dominantFunctionFieldMap iso.eCaug.inv))
        (Gc.C_aug.scheme.left.fromSpecStalk (genericPoint _)) W_seg ⊤ ⊤
        (Scheme.fromSpecStalk_preimage_eq_top (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _)).ge
        (Scheme.Hom.preimage_top _).ge,
        Category.assoc, hsp, hst, Category.assoc, ← Category.assoc (Scheme.ΓSpecIso _).inv,
        Iso.inv_hom_id, Category.id_comp]
    change (r_aug.appLE W_seg V_ab inf_le_right ≫
      g_U.appLE V_ab ⊤ hg_Vab ≫ (Scheme.ΓSpecIso _).hom) s_seg = _
    rw [← Category.assoc, h1, h2]; rfl
  rw [hcomp_ι, hcomp_r b, hcomp_r a]
  have hinv_hom : (dominantFunctionFieldMap iso.eCaug.inv).hom
      ((dominantFunctionFieldMap iso.eCaug.hom).hom
        ((ψ_Y_to_C_aug U.G c).hom (((U.G.Y c).germToFunctionField (tameWGlob U c)).hom x))) =
      (ψ_Y_to_C_aug U.G c).hom (((U.G.Y c).germToFunctionField (tameWGlob U c)).hom x) := by
    have hdom_congr : ∀ {f g : (U.G.C_aug c).scheme.left ⟶ (U.G.C_aug c).scheme.left}
        [IsDominant f] [IsDominant g], f = g → dominantFunctionFieldMap f = dominantFunctionFieldMap g := by
      rintro f _ _ _ rfl; rfl
    change (dominantFunctionFieldMap iso.eCaug.hom ≫ dominantFunctionFieldMap iso.eCaug.inv).hom _ = _
    rw [← dominantFunctionFieldMap_comp, hdom_congr iso.eCaug.inv_hom_id,
      dominantFunctionFieldMap_id]; rfl
  have hab' := congrArg (dominantFunctionFieldMap iso.eCaug.inv).hom hab
  rw [hinv_hom, map_div₀] at hab'
  have hgb_ne : (dominantFunctionFieldMap iso.eCaug.inv).hom
      ((Gc.C_aug.scheme.left.germToFunctionField W_seg).hom b) ≠ 0 := by
    refine (map_ne_zero_iff _ (RingHom.injective _)).mpr fun hg0 ↦ ?_
    exact hb_ne (Gc.C_aug.scheme.left.germToFunctionField_injective W_seg (hg0.trans (map_zero _).symm))
  rw [← hab']; exact mul_div_cancel₀ _ hgb_ne

end TameGlobRel

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
