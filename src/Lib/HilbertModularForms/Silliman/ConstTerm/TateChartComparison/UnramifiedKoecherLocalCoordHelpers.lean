module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorFamily
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.PowDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaChartCompat
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowRel
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherPull

/-!
# Helpers for Unramified-Curve Local Coordinates
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter IsLocalRing
  Limits MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti
  TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section LocalPowCoordUnrHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma pullbackComp_inv_app_pullbackSectionsLE {S₁ S₂ S₃ : Scheme.{0}}
    (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (fg : S₁ ⟶ S₃) (hfg : f ≫ g = fg)
    (L : InvertibleSheaf S₃) (U : S₃.Opens) (hU : ⊤ ≤ fg ⁻¹ᵁ U) (s : Γ(L.obj, U)) :
    let hU' : ⊤ ≤ f ⁻¹ᵁ (g ⁻¹ᵁ U) := by
      have : f ⁻¹ᵁ (g ⁻¹ᵁ U) = fg ⁻¹ᵁ U := by rw [← hfg]; rfl
      rw [this]; exact hU
    ((eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) hfg.symm) ≪≫
        ((InvertibleSheaf.pullbackComp f g).app L).symm).hom.hom.app ⊤)
        (fg.pullbackSectionsLE L.obj U ⊤ hU s) =
      f.pullbackSectionsLE ((InvertibleSheaf.pullback g).obj L).obj (g ⁻¹ᵁ U) ⊤ hU'
        (g.pullbackSectionsLE L.obj U (g ⁻¹ᵁ U) le_rfl s) := by
  intro hU'
  subst hfg
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToHom_refl, Category.id_comp,
    Iso.app_inv, InvertibleSheaf.pullbackComp_inv_app_hom, Scheme.Modules.Hom.comp_app]
  exact Scheme.Hom.pullbackSectionsLE_comp g L.obj U f (g ⁻¹ᵁ U) le_rfl hU' s

lemma pullbackComp_hom_app_pullbackSectionsLE {S₁ S₂ S₃ : Scheme.{0}}
    (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (fg : S₁ ⟶ S₃) (hfg : f ≫ g = fg)
    (L : InvertibleSheaf S₃) (U : S₃.Opens) (hU : ⊤ ≤ fg ⁻¹ᵁ U) (s : Γ(L.obj, U)) :
    let hU' : ⊤ ≤ f ⁻¹ᵁ (g ⁻¹ᵁ U) := by
      have : f ⁻¹ᵁ (g ⁻¹ᵁ U) = fg ⁻¹ᵁ U := by rw [← hfg]; rfl
      rw [this]; exact hU
    ((((InvertibleSheaf.pullbackComp f g).app L) ≪≫
        eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) hfg)).hom.hom.app ⊤)
        (f.pullbackSectionsLE ((InvertibleSheaf.pullback g).obj L).obj (g ⁻¹ᵁ U) ⊤ hU'
          (g.pullbackSectionsLE L.obj U (g ⁻¹ᵁ U) le_rfl s)) =
      fg.pullbackSectionsLE L.obj U ⊤ hU s := by
  intro hU'
  subst hfg
  simp only [Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.comp_id,
    Iso.app_hom, InvertibleSheaf.pullbackComp_hom_app_hom, Scheme.Modules.Hom.comp_app]
  exact Scheme.Hom.pullbackSectionsLE_comp_hom g L.obj U f (g ⁻¹ᵁ U) le_rfl hU' s

lemma localPowCoord_scheme_abstract
    {S_u S_ab U_f : Scheme.{0}} (p_u : S_u ⟶ S_ab) (ι_unr : U_f ⟶ S_u)
    {ι_f : U_f ⟶ S_ab} (hfac : ι_unr ≫ p_u = ι_f)
    (L_H L_θ : InvertibleSheaf S_ab) (N : ℕ)
    (e_unr : TauCeti.tensorPow ((InvertibleSheaf.pullback p_u).obj L_H) N ≅
      TauCeti.tensorPow ((InvertibleSheaf.pullback p_u).obj L_θ) (2 * N))
    {V' : S_ab.Opens} (htop_f : ⊤ ≤ ι_f ⁻¹ᵁ V')
    (s_m : Γ(L_H.obj, V')) (t₀ : Γ(L_θ.obj, ⊤))
    (ht₀_f : ((InvertibleSheaf.pullback ι_f).obj L_θ).obj.nonvanishingLocus
      (RMChartMinorCtx.pullbackSectionTop ι_f L_θ ⊤ (by simp) t₀) = ⊤)
    (g_m : Γ(S_u, p_u ⁻¹ᵁ V'))
    (hg_m : e_unr.hom.hom.app (p_u ⁻¹ᵁ V')
        (sectionTensorPow ((InvertibleSheaf.pullback p_u).obj L_H) N
          (p_u.pullbackSectionsLE L_H.obj V' (p_u ⁻¹ᵁ V') le_rfl s_m)) =
      g_m • sectionTensorPow ((InvertibleSheaf.pullback p_u).obj L_θ) (2 * N)
        (((InvertibleSheaf.pullback p_u).obj L_θ).obj.presheaf.map
          (homOfLE (p_u.preimage_mono (le_top : V' ≤ ⊤))).op
          (p_u.pullbackSectionsLE L_θ.obj ⊤ (p_u ⁻¹ᵁ ⊤) le_rfl t₀))) :
    let L_Hf := (InvertibleSheaf.pullback ι_f).obj L_H
    let L_θf := (InvertibleSheaf.pullback ι_f).obj L_θ
    let s_θ := RMChartMinorCtx.pullbackSectionTop ι_f L_θ ⊤ (by simp) t₀
    let e_θ : L_θf ≅ 𝟙_ (AlgebraicGeometry.InvertibleSheaf U_f) :=
      ObjectProperty.isoMk _ (isoUnitOfGenerator L_θf.obj s_θ ht₀_f).symm
    let isoH := eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L_H) hfac.symm) ≪≫
      ((InvertibleSheaf.pullbackComp ι_unr p_u).app L_H).symm
    let isoθ := (InvertibleSheaf.pullbackComp ι_unr p_u).app L_θ ≪≫
      eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L_θ) hfac)
    let L_H_unr := (InvertibleSheaf.pullback p_u).obj L_H
    let L_θ_unr := (InvertibleSheaf.pullback p_u).obj L_θ
    let htop_unr : ⊤ ≤ ι_unr ⁻¹ᵁ (p_u ⁻¹ᵁ V') := by
      have : ι_unr ⁻¹ᵁ (p_u ⁻¹ᵁ V') = ι_f ⁻¹ᵁ V' := by
        rw [← Scheme.Hom.comp_preimage]; exact congrArg (· ⁻¹ᵁ V') hfac
      rw [this]; exact htop_f
    let iso_triv : TauCeti.tensorPow L_Hf.obj N ≅ (𝟙_ U_f.Modules : U_f.Modules) :=
      (eqToIso (AlgebraicGeometry.InvertibleSheaf.tensorPow_obj _ N)).symm ≪≫
        (ObjectProperty.ι _).mapIso
          ((TauCeti.tensorPowMapIso isoH N ≪≫
            (monoidalTensorPowIso (InvertibleSheaf.pullback ι_unr) L_H_unr N).symm ≪≫
            (InvertibleSheaf.pullback ι_unr).mapIso e_unr ≪≫
            monoidalTensorPowIso (InvertibleSheaf.pullback ι_unr) L_θ_unr (2 * N) ≪≫
            TauCeti.tensorPowMapIso isoθ (2 * N)) ≪≫
            TauCeti.tensorPowMapIso e_θ (2 * N) ≪≫
            TauCeti.tensorPowUnitIso (2 * N))
    Scheme.Modules.Hom.app iso_triv.hom ⊤
        (Scheme.Modules.tensorPowSection
          (RMChartMinorCtx.pullbackSectionTop ι_f L_H V' htop_f s_m) N) =
      (ι_unr.appLE (p_u ⁻¹ᵁ V') ⊤ htop_unr).hom g_m := by
  intro L_Hf L_θf s_θ e_θ isoH isoθ L_H_unr L_θ_unr htop_unr iso_triv
  let V'_unr := p_u ⁻¹ᵁ V'
  let t₀_unr : Γ(L_θ_unr.obj, p_u ⁻¹ᵁ ⊤) := p_u.pullbackSectionsLE L_θ.obj ⊤ (p_u ⁻¹ᵁ ⊤) le_rfl t₀
  let s_m_unr : Γ(L_H_unr.obj, V'_unr) := p_u.pullbackSectionsLE L_H.obj V' V'_unr le_rfl s_m
  let gm_f := RMChartMinorCtx.pullbackSectionTop ι_f L_H V' htop_f s_m
  have htop_ι : ⊤ ≤ ι_unr ⁻¹ᵁ (p_u ⁻¹ᵁ ⊤) := by
    have : ι_unr ⁻¹ᵁ (p_u ⁻¹ᵁ ⊤) = ι_f ⁻¹ᵁ ⊤ := by
      rw [← Scheme.Hom.comp_preimage]; exact congrArg (· ⁻¹ᵁ ⊤) hfac
    rw [this]; simp
  have he_θ_app : e_θ.hom.hom.app ⊤ s_θ = (1 : Γ(U_f, ⊤)) := by
    have h1 := isoUnitOfGenerator_hom_app_one L_θf.obj s_θ ht₀_f
    change (isoUnitOfGenerator L_θf.obj s_θ ht₀_f).inv.app ⊤ s_θ = (1 : Γ(U_f, ⊤))
    conv_lhs => arg 2; rw [← h1]
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have h_glob_eq : Scheme.Modules.Hom.app iso_triv.hom ⊤ (Scheme.Modules.tensorPowSection gm_f N) =
      ((TauCeti.tensorPowUnitIso (C := AlgebraicGeometry.InvertibleSheaf U_f) (2 * N)).hom.hom.app ⊤)
        ((TauCeti.tensorPowMapIso e_θ (2 * N)).hom.hom.app ⊤
          ((TauCeti.tensorPowMapIso isoθ (2 * N)).hom.hom.app ⊤
            ((monoidalTensorPowIso (InvertibleSheaf.pullback ι_unr) L_θ_unr (2 * N)).hom.hom.app ⊤
              (((InvertibleSheaf.pullback ι_unr).map e_unr.hom).hom.app ⊤
                ((monoidalTensorPowIso (InvertibleSheaf.pullback ι_unr) L_H_unr N).inv.hom.app ⊤
                  ((TauCeti.tensorPowMapIso isoH N).hom.hom.app ⊤ (sectionTensorPow L_Hf N gm_f))))))) := by
    rw [sectionTensorPow_eq_tensorPowSection L_Hf N gm_f]; rfl
  have h_isoH_m : (TauCeti.tensorPowMapIso isoH N).hom.hom.app ⊤ (sectionTensorPow L_Hf N gm_f) =
      sectionTensorPow ((InvertibleSheaf.pullback ι_unr).obj L_H_unr) N
        (ι_unr.pullbackSectionsLE L_H_unr.obj V'_unr ⊤ htop_unr s_m_unr) := by
    erw [tensorPowMapIso_hom_app_sectionTensorPow]
    refine congrArg (sectionTensorPow _ N) ?_
    have hgm : gm_f = ι_f.pullbackSectionsLE L_H.obj V' ⊤ htop_f s_m :=
      pullbackSectionTop_eq ι_f L_H V' htop_f s_m
    rw [hgm]
    exact pullbackComp_inv_app_pullbackSectionsLE ι_unr p_u ι_f hfac L_H V' htop_f s_m
  have h_pull_m : (monoidalTensorPowIso (InvertibleSheaf.pullback ι_unr) L_H_unr N).inv.hom.app ⊤
        (sectionTensorPow ((InvertibleSheaf.pullback ι_unr).obj L_H_unr) N
          (ι_unr.pullbackSectionsLE L_H_unr.obj V'_unr ⊤ htop_unr s_m_unr)) =
      ι_unr.pullbackSectionsLE (TauCeti.tensorPow L_H_unr N).obj V'_unr ⊤ htop_unr
        (sectionTensorPow L_H_unr N s_m_unr) := by
    rw [← monoidalTensorPowIso_pullback_sectionTensorPow ι_unr L_H_unr N htop_unr s_m_unr]
    exact invertIso_app_cancel (monoidalTensorPowIso (InvertibleSheaf.pullback ι_unr) L_H_unr N) ⊤ _
  have h_eunr_nat : (((InvertibleSheaf.pullback ι_unr).map e_unr.hom).hom.app ⊤)
        (ι_unr.pullbackSectionsLE (TauCeti.tensorPow L_H_unr N).obj V'_unr ⊤ htop_unr
          (sectionTensorPow L_H_unr N s_m_unr)) =
      (ι_unr.appLE V'_unr ⊤ htop_unr).hom g_m •
        ι_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj (p_u ⁻¹ᵁ ⊤) ⊤ htop_ι
          (sectionTensorPow L_θ_unr (2 * N) t₀_unr) := by
    have hnat := (Scheme.Hom.pullbackSectionsLE_naturality ι_unr (TauCeti.tensorPow L_H_unr N).obj
      V'_unr ⊤ htop_unr e_unr.hom.hom (sectionTensorPow L_H_unr N s_m_unr)).symm
    change ι_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj V'_unr ⊤ htop_unr
        (e_unr.hom.hom.app V'_unr (sectionTensorPow L_H_unr N s_m_unr)) = _ at hnat
    erw [← hnat, hg_m]
    rw [(ι_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj V'_unr ⊤ htop_unr).map_smulₛₗ]
    refine congrArg ((ι_unr.appLE V'_unr ⊤ htop_unr).hom g_m • ·) ?_
    rw [← map_sectionTensorPow L_θ_unr (2 * N) _ t₀_unr]
    erw [← Scheme.Hom.pullbackSectionsLE_map ι_unr (TauCeti.tensorPow L_θ_unr (2 * N)).obj
      (p_u ⁻¹ᵁ ⊤) ⊤ htop_ι _ htop_unr (sectionTensorPow L_θ_unr (2 * N) t₀_unr)]
  have h_mθ : (monoidalTensorPowIso (InvertibleSheaf.pullback ι_unr) L_θ_unr (2 * N)).hom.hom.app ⊤
        (ι_unr.pullbackSectionsLE (TauCeti.tensorPow L_θ_unr (2 * N)).obj (p_u ⁻¹ᵁ ⊤) ⊤ htop_ι
          (sectionTensorPow L_θ_unr (2 * N) t₀_unr)) =
      sectionTensorPow ((InvertibleSheaf.pullback ι_unr).obj L_θ_unr) (2 * N)
        (ι_unr.pullbackSectionsLE L_θ_unr.obj (p_u ⁻¹ᵁ ⊤) ⊤ htop_ι t₀_unr) := by
    erw [monoidalTensorPowIso_pullback_sectionTensorPow ι_unr L_θ_unr (2 * N) htop_ι t₀_unr]
  have h_isoθ_m : (TauCeti.tensorPowMapIso isoθ (2 * N)).hom.hom.app ⊤
        (sectionTensorPow ((InvertibleSheaf.pullback ι_unr).obj L_θ_unr) (2 * N)
          (ι_unr.pullbackSectionsLE L_θ_unr.obj (p_u ⁻¹ᵁ ⊤) ⊤ htop_ι t₀_unr)) =
      sectionTensorPow L_θf (2 * N) s_θ := by
    erw [tensorPowMapIso_hom_app_sectionTensorPow isoθ (2 * N)]
    refine congrArg (sectionTensorPow L_θf (2 * N)) ?_
    dsimp only [s_θ]; rw [pullbackSectionTop_eq ι_f L_θ ⊤ (by simp) t₀]
    exact pullbackComp_hom_app_pullbackSectionsLE ι_unr p_u ι_f hfac L_θ ⊤ (by simp) t₀
  rw [h_glob_eq, h_isoH_m, h_pull_m, h_eunr_nat]
  erw [Scheme.Modules.Hom.app_smul (monoidalTensorPowIso (InvertibleSheaf.pullback ι_unr) L_θ_unr (2 * N)).hom.hom]
  rw [h_mθ]
  erw [Scheme.Modules.Hom.app_smul (TauCeti.tensorPowMapIso isoθ (2 * N)).hom.hom]
  rw [h_isoθ_m, Scheme.Modules.Hom.app_smul (TauCeti.tensorPowMapIso e_θ (2 * N)).hom.hom,
    tensorPowMapIso_hom_app_sectionTensorPow, he_θ_app,
    Scheme.Modules.Hom.app_smul (TauCeti.tensorPowUnitIso (C := AlgebraicGeometry.InvertibleSheaf U_f) (2 * N)).hom.hom,
    tensorPowUnitIso_hom_sectionTensorPow_one_gen (2 * N)]
  change (ι_unr.appLE V'_unr ⊤ htop_unr).hom g_m * (1 : Γ(U_f, ⊤)) = _
  exact mul_one _

omit [NumberField.IsTotallyReal F] [Fact p.Prime] [NeZero m_aux] in
lemma pull_hodgePow_direct_unr {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (hg : Fintype.card (InfinitePlace F) = g) (N : ℕ)
    {V' : S.Opens} (σ_S : Γ((globalHodgeLine S A g).obj, V'))
    (q : Spec (.of ℂ) ⟶ S) (hVq : ⊤ ≤ q ⁻¹ᵁ V') [New.AddObj (A.baseChange q).toOver]
    (u_q : Uniformisation (A.baseChange q).toOver (RMComplexSpace F))
    (h0_q : (A.baseChange q).zeroSection = (u_q.expMap 0).left) :
    let L_H := globalHodgeLine S A g
    let _ : Module ℂ Γ(((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow L_H N)).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    have := smooth_baseChange A g q
    let c : ℂ := hodgeLinePowComplexEval u_q h0_q g hg 1
      (((ρ_ (hodgeLine ℂ (A.baseChange q) g)).inv.hom.app ⊤)
        ((globalHodgeLinePullbackModIso S A g ℂ q).hom.app ⊤
          (q.pullbackSectionsLE L_H.obj V' ⊤ hVq σ_S)))
    q.pullbackSectionsLE (TauCeti.tensorPow L_H N).obj V' ⊤ hVq (sectionTensorPow L_H N σ_S) =
      c ^ N • (globalHodgeLinePowPullbackIso S A g N ℂ q).inv.hom.app ⊤
        (sectionTensorPow (hodgeLine ℂ (A.baseChange q) g) N (dzWedge u_q h0_q g hg)) := by
  intro L_H _ _ c
  have := smooth_baseChange A g q
  have h1 := pull_hodgePow_of_evalOne A g hg N (le_rfl : V' ≤ V') σ_S q hVq hVq u_q h0_q c rfl
  have hmap_id : L_H.obj.presheaf.map (homOfLE (le_rfl : V' ≤ V')).op σ_S = σ_S := by
    change L_H.obj.presheaf.map (𝟙 (Opposite.op V')) σ_S = σ_S
    rw [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  dsimp only at h1
  rw [hmap_id] at h1
  exact h1

omit [NumberField.IsTotallyReal F] [Fact p.Prime] [NeZero m_aux] in
lemma iso_hom_inv_app_cancel {S : Scheme.{0}} {M₁ M₂ : S.Modules} (e : M₁ ≅ M₂)
    (U : S.Opens) (x : Γ(M₂, U)) : e.hom.app U (e.inv.app U x) = x := by
  have hcomp := congrArg (fun α : M₂ ⟶ M₂ ↦ α.app U x) e.inv_hom_id
  rw [Scheme.Modules.Hom.comp_app] at hcomp
  erw [ConcreteCategory.comp_apply] at hcomp
  rw [Scheme.Modules.Hom.id_app] at hcomp
  exact hcomp.trans (ConcreteCategory.id_apply _)


end LocalPowCoordUnrHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
