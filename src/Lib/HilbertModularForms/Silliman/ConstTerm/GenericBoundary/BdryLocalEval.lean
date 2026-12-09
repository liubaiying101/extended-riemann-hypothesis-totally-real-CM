module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspSkyscraperProd
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.LocalTrivTensor
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSectionsPullback

/-!
# Local Trivialization Formula for `bdryEvalO_gen` (`BdryLocalEval`)

Evaluates `(bdryEvalO_gen ... q s).1 c.1.out` via `localTrivSection` on a trivializing open
`V' ⊇ range (sec c)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary

section BdryEvalLocal

variable {F : Type} [Field F] [NumberField F]

/-- Local trivialization formula for `(bdryEvalO_gen ... q s).1 c.1.out` on any open
`V' ⊇ range (sec c)` trivializing `ℒ`. -/
theorem bdryEvalO_gen_eval_out_eq_local {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {O : Type} [CommRing O]
    {Y : Scheme.{0}} (s_O : Y ⟶ Spec (.of O))
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (ℒ : InvertibleSheaf Y) (ℰ : Y.Modules) (k : ℤ)
    (φ_O : ℰ ⟶ (letI := cuspBdryModule k CB.σ_O;
      cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O)))
    (htriv : (InvertibleSheaf.pullback CB.iBdry_O).obj ℒ ≅ InvertibleSheaf.trivial _)
    (c : CuspPUnramFin p 𝔫) (V' : Y.Opens)
    (hsecV' : Set.range (sec c).base ⊆ (V' : Set Y))
    (eV' : (InvertibleSheaf.pullback V'.ι).obj ℒ ≅ InvertibleSheaf.trivial V'.toScheme)
    (q : ℕ) (s : Γ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ, ⊤)) :
    let _ := cuspBdryModule k CB.σ_O
    let g_c : Spec (.of O) ⟶ Spec (.of CB.A_O) := Spec.map (CommRingCat.ofHom (bdryEvalHom CB c))
    let e_bdry := pullbackTrivAlong g_c CB.iBdry_O (sec c) (CB.hsec_factor c) htriv
    let secV' : Spec (.of O) ⟶ V'.toScheme :=
      IsOpenImmersion.lift V'.ι (sec c) (by rwa [Scheme.Opens.range_ι])
    let e_V' := pullbackTrivAlong secV' V'.ι (sec c) (IsOpenImmersion.lift_fac _ _ _) eV'
    let u_bdry : Oˣ :=
      Units.map (Scheme.ΓSpecIso (.of O)).hom.hom.toMonoidHom (trivAutUnit (e_V'.symm ≪≫ e_bdry))
    have hpre : (⊤ : (Spec (.of O)).Opens) ≤ sec c ⁻¹ᵁ V' := fun z _ ↦ hsecV' ⟨z, rfl⟩
    (bdryEvalO_gen s_O ℒ ℰ CB.iBdry_O CB.hiBdry_O CB.σ_O k φ_O htriv q s).1 c.1.out =
      (u_bdry : O) ^ q *
        (tilde.isoTop (R := .of O) (ModuleCat.of O O)).inv.hom
          ((tilde (R := .of O) (ModuleCat.of O O)).presheaf.map (homOfLE hpre).op
            ((φ_O ≫ cuspSkyscraperProj k CB c).app V' (localTrivSection V' ℒ ℰ eV' q s))) := by
  let _ := cuspBdryModule k CB.σ_O
  intro _ g_c e_bdry secV' e_V' u_bdry hpre
  let M_O := ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O)
  let NO := tilde (R := .of O) (ModuleCat.of O O)
  let h_mod : tilde (R := .of CB.A_O) M_O ⟶ (pushforward g_c).obj NO :=
    tilde.map (cuspCoordProjMod k CB c) ≫
      (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom (bdryEvalHom CB c))
        (ModuleCat.of O O)).hom
  have hh_mod_top (y : Γ(tilde (R := .of CB.A_O) M_O, ⊤)) :
      ((tilde.isoTop (R := .of CB.A_O) M_O).inv.hom y).1 c.1.out =
        (tilde.isoTop (R := .of O) (ModuleCat.of O O)).inv.hom (h_mod.app ⊤ y : Γ(NO, ⊤)) := by
    let v := (tilde.isoTop (R := .of CB.A_O) M_O).inv.hom y
    have hy : y = tilde.toOpen (R := .of CB.A_O) M_O ⊤ v :=
      (ConcreteCategory.congr_hom (tilde.isoTop (R := .of CB.A_O) M_O).inv_hom_id y).symm
    have hto : (h_mod.app ⊤ (tilde.toOpen (R := .of CB.A_O) M_O ⊤ v) : Γ(NO, ⊤)) =
        tilde.toOpen (R := .of O) (ModuleCat.of O O) ⊤ (v.1 c.1.out) := by
      have h2 := tilde_map_val_app_toOpen (R := .of CB.A_O) (cuspCoordProjMod k CB c) ⊤ v
      have h3 := tildeRestrictScalarsIsoPushforward_hom_toOpen
        (CommRingCat.ofHom (bdryEvalHom CB c)) (ModuleCat.of O O) (v.1 c.1.out)
      exact (congrArg _ h2).trans h3
    have hinv : (tilde.isoTop (R := .of O) (ModuleCat.of O O)).inv.hom
        (tilde.toOpen (R := .of O) (ModuleCat.of O O) ⊤ (v.1 c.1.out)) = v.1 c.1.out :=
      ConcreteCategory.congr_hom (tilde.isoTop (R := .of O) (ModuleCat.of O O)).hom_inv_id
        (v.1 c.1.out)
    change v.1 c.1.out = _
    rw [hy, hto, hinv]
  let y₀ : Γ(tilde (R := .of CB.A_O) M_O, ⊤) :=
    ((tensorLeft (TauCeti.tensorPow ℒ q).obj).map φ_O ≫
      (tensorPowPushforwardIso CB.iBdry_O ℒ htriv q).hom.app (tilde M_O)).app ⊤ s
  change ((tilde.isoTop (R := .of CB.A_O) M_O).inv.hom y₀).1 c.1.out = _
  rw [hh_mod_top y₀]
  let ψ : ℰ ⟶ (pushforward CB.iBdry_O).obj ((pushforward g_c).obj NO) :=
    φ_O ≫ (pushforward CB.iBdry_O).map h_mod
  let α := ((pullbackPushforwardAdjunction CB.iBdry_O).homEquiv _ _).symm ψ
  let β := ((pullbackPushforwardAdjunction g_c).homEquiv _ _).symm α
  have hstep1 : (h_mod.app ⊤ y₀ : Γ(NO, ⊤)) =
      β.app ⊤ (g_c.pullbackSections _ ⊤
        ((trivTensorMor CB.iBdry_O ℒ ℰ htriv q).app ⊤ (CB.iBdry_O.pullbackSections _ ⊤ s))) := by
    have hα : ((pullbackPushforwardAdjunction CB.iBdry_O).homEquiv _ _).symm φ_O ≫ h_mod = α :=
      (Adjunction.homEquiv_naturality_right_symm _ φ_O h_mod).symm
    have hy₀ := tensorPowPushforwardIso_app_top_eq CB.iBdry_O ℒ φ_O htriv q s
    refine (congrArg (h_mod.app ⊤) hy₀).trans ?_
    change (((pullbackPushforwardAdjunction CB.iBdry_O).homEquiv _ _).symm φ_O ≫ h_mod).app ⊤ _ = _
    rw [hα]
    have hβ := pullbackPushforwardAdjunction_homEquiv_app_apply g_c β ⊤
      ((trivTensorMor CB.iBdry_O ℒ ℰ htriv q).app ⊤ (CB.iBdry_O.pullbackSections _ ⊤ s))
    rw [Equiv.apply_symm_apply] at hβ
    exact hβ
  have hfac : g_c ≫ CB.iBdry_O = sec c := CB.hsec_factor c
  let ℳ := (TauCeti.tensorPow ℒ q).obj ⊗ ℰ
  have hstep2 : (g_c.pullbackSections _ ⊤
      ((trivTensorMor CB.iBdry_O ℒ ℰ htriv q).app ⊤ (CB.iBdry_O.pullbackSections _ ⊤ s)) :
      Γ((pullback g_c).obj ((pullback CB.iBdry_O).obj ℰ), ⊤)) =
      ((pullbackCongr hfac.symm).hom.app ℰ ≫ (pullbackComp g_c CB.iBdry_O).inv.app ℰ).app ⊤
        ((trivTensorMor (sec c) ℒ ℰ e_bdry q).app ⊤ ((sec c).pullbackSections ℳ ⊤ s)) := by
    rw [trivTensorMor_pullbackTrivAlong g_c CB.iBdry_O (sec c) hfac ℒ ℰ htriv q]
    have hc : (pullbackCongr hfac).hom.app ℰ ≫ (pullbackCongr hfac.symm).hom.app ℰ = 𝟙 _ := by
      have hsymm : (pullbackCongr hfac.symm).hom.app ℰ = (pullbackCongr hfac).inv.app ℰ := by
        simp [pullbackCongr]
      rw [hsymm, Iso.hom_inv_id_app]
    have hcancel : ((pullbackCongr hfac.symm).hom.app ℳ ≫
        (pullbackComp g_c CB.iBdry_O).inv.app ℳ ≫
        (pullback g_c).map (trivTensorMor CB.iBdry_O ℒ ℰ htriv q) ≫
        (pullbackComp g_c CB.iBdry_O).hom.app ℰ ≫
        (pullbackCongr hfac).hom.app ℰ) ≫
        ((pullbackCongr hfac.symm).hom.app ℰ ≫ (pullbackComp g_c CB.iBdry_O).inv.app ℰ) =
      (pullbackCongr hfac.symm).hom.app ℳ ≫
        (pullbackComp g_c CB.iBdry_O).inv.app ℳ ≫
        (pullback g_c).map (trivTensorMor CB.iBdry_O ℒ ℰ htriv q) := by
      simp only [Category.assoc]
      rw [reassoc_of% hc, Iso.hom_inv_id_app]
      dsimp only [Functor.comp_obj]
      rw [Category.comp_id]
    let s_top : Γ((pullback (sec c)).obj ℳ, ⊤) :=
      (sec c).pullbackSectionsLE ℳ ⊤ ⊤ (sec c).preimage_top.ge s
    have happ := congrArg (fun g : (pullback (sec c)).obj ℳ ⟶ _ ↦ g.app ⊤ s_top) hcancel.symm
    refine (Eq.trans ?_ happ).trans ?_
    · dsimp only [s_top]
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      rw [(sec c).pullbackSectionsLE_congr ℳ ⊤ ⊤ (sec c).preimage_top.ge hfac.symm s,
        CB.iBdry_O.pullbackSectionsLE_comp ℳ ⊤ g_c ⊤ CB.iBdry_O.preimage_top.ge g_c.preimage_top.ge s,
        g_c.pullbackSectionsLE_naturality _ ⊤ ⊤ g_c.preimage_top.ge,
        CB.iBdry_O.pullbackSectionsLE_top ℳ s,
        g_c.pullbackSectionsLE_top _ _]
    · rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      dsimp only [s_top, ℳ]
      rw [(sec c).pullbackSectionsLE_top _ s]
  let t := localTrivSection V' ℒ ℰ eV' q s
  have hpre_gc : (⊤ : (Spec (.of O)).Opens) ≤ g_c ⁻¹ᵁ (CB.iBdry_O ⁻¹ᵁ V') := by
    rw [← Scheme.Hom.comp_preimage, hfac]; exact hpre
  have hstep3 : β.app ⊤ (((pullbackCongr hfac.symm).hom.app ℰ ≫
      (pullbackComp g_c CB.iBdry_O).inv.app ℰ).app ⊤
        ((sec c).pullbackSectionsLE ℰ V' ⊤ hpre t)) =
      NO.presheaf.map (homOfLE hpre).op ((φ_O ≫ cuspSkyscraperProj k CB c).app V' t) := by
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [(sec c).pullbackSectionsLE_congr ℰ V' ⊤ hpre hfac.symm t,
      CB.iBdry_O.pullbackSectionsLE_comp ℰ V' g_c (CB.iBdry_O ⁻¹ᵁ V') le_rfl hpre_gc t,
      adj_symm_app_pullbackSectionsLE g_c α (CB.iBdry_O ⁻¹ᵁ V') ⊤ hpre_gc,
      adj_symm_app_pullbackSectionsLE CB.iBdry_O ψ V' (CB.iBdry_O ⁻¹ᵁ V') le_rfl]
    change NO.presheaf.map (homOfLE hpre_gc).op
        (NO.presheaf.map (homOfLE le_rfl).op (ψ.app V' t)) =
      NO.presheaf.map (homOfLE hpre).op
        (((pushforwardCongr hfac).hom.app NO).app V'
          (((pushforwardComp g_c CB.iBdry_O).hom.app NO).app V' (ψ.app V' t)))
    let w : Γ(NO, g_c ⁻¹ᵁ (CB.iBdry_O ⁻¹ᵁ V')) := ψ.app V' t
    have hcongr_app : ((pushforwardCongr hfac).hom.app NO).app V'
        (((pushforwardComp g_c CB.iBdry_O).hom.app NO).app V' (ψ.app V' t)) =
        NO.presheaf.map (eqToHom (congrArg (· ⁻¹ᵁ V') hfac.symm)).op
          (((pushforwardComp g_c CB.iBdry_O).hom.app NO).app V' (ψ.app V' t)) :=
      ConcreteCategory.congr_hom (pushforwardCongr_hom_app_app hfac V') _
    rw [hcongr_app]
    change NO.presheaf.map (homOfLE hpre_gc).op (NO.presheaf.map (homOfLE le_rfl).op w) =
      NO.presheaf.map (homOfLE hpre).op
        (NO.presheaf.map (eqToHom (congrArg (· ⁻¹ᵁ V') hfac.symm)).op
          (NO.presheaf.map (eqToHom (Scheme.Hom.comp_preimage g_c CB.iBdry_O V')).op w))
    rw [← NO.presheaf.map_comp_apply, ← NO.presheaf.map_comp_apply, ← NO.presheaf.map_comp_apply]
    congr 2
  rw [hstep1, hstep2,
    trivTensorMor_change_triv_app_top (sec c) ℒ ℰ e_V' e_bdry q ((sec c).pullbackSections ℳ ⊤ s),
    Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
    trivTensorMor_pullbackSections_eq_local V' secV' (sec c) (IsOpenImmersion.lift_fac _ _ _)
      ℒ ℰ eV' q s,
    hstep3]
  have hsm : ((trivAutUnit (e_V'.symm ≪≫ e_bdry) : Γ(Spec (.of O), ⊤)) ^ q) =
      (Scheme.ΓSpecIso (.of O)).inv ((u_bdry : O) ^ q) := by
    rw [map_pow]
    exact congrArg (· ^ q)
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of O)).hom_inv_id _).symm
  rw [hsm]
  have hSpec := Scheme.Modules.smul_Spec_def (M := NO) (U := ⊤) ((u_bdry : O) ^ q)
    (NO.presheaf.map (homOfLE hpre).op ((φ_O ≫ cuspSkyscraperProj k CB c).app V' t))
  have hid : (Spec (.of O)).presheaf.map (⊤ : (Spec (.of O)).Opens).leTop.op = 𝟙 _ :=
    (Spec (.of O)).presheaf.map_id _
  rw [hid, ConcreteCategory.id_apply] at hSpec
  exact (congrArg (tilde.isoTop (R := .of O) (ModuleCat.of O O)).inv.hom hSpec.symm).trans
    ((tilde.isoTop (R := .of O) (ModuleCat.of O O)).inv.hom.map_smul _ _)

end BdryEvalLocal

end Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
