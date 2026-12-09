module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.GluedMinorOverlap
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorEval

/-!
# Glued Theta-Chart Minors on `D_+(θ_{m₀}) ⊆ X.U_ab`

Glues `RMChartMinorCtx.localMinor` across affine opens `V ⊆ X.U_ab` into `gluedLocalMinor` on
`rmThetaOpen X m₀`, defines `RMThetaChartCtx.globalMinor`, and proves local nonvanishing at
any DVR point `η`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section GluedThetaMinors

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
  {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
  {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

theorem gluedLocalMinor_exists [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (m₀ : RMLevelIndex (P.t cl) e_pol (r * r * n))
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
    ∃ s : Γ((rmHodgeLine X).obj, rmThetaOpen X m₀),
      ∀ V : X.U_ab.toScheme.affineOpens,
        (rmHodgeLine X).obj.presheaf.map (homOfLE (ctx_V'_le_rmThetaOpen X (rmMinorCtxOfAffine X V m₀))).op s =
          (rmMinorCtxOfAffine X V m₀).localMinor m := by
  let U : X.U_ab.toScheme.affineOpens → X.U_ab.toScheme.Opens := fun V ↦ (rmMinorCtxOfAffine X V m₀).V'
  let t : ∀ V, Γ((rmHodgeLine X).obj, U V) := fun V ↦ (rmMinorCtxOfAffine X V m₀).localMinor m
  have hcov : rmThetaOpen X m₀ ≤ ⨆ V, U V := fun y hy ↦ by
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, _⟩ :=
      X.U_ab.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hy (rmThetaOpen X m₀).isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨V, hV⟩, (mem_ctx_V'_iff X (rmMinorCtxOfAffine X ⟨V, hV⟩ m₀) y).mpr ⟨hyV, hy⟩⟩
  have hcompat : TopCat.Presheaf.IsCompatible (rmHodgeLine X).obj.presheaf U t := fun V₁ V₂ ↦
    TopCat.Sheaf.eq_of_locally_eq' ⟨(rmHodgeLine X).obj.presheaf, (rmHodgeLine X).obj.isSheaf⟩
      (fun W : {W : X.U_ab.toScheme.Opens // IsAffineOpen W ∧ W ≤ U V₁ ⊓ U V₂} ↦ W.1)
      (U V₁ ⊓ U V₂) (fun W ↦ homOfLE W.2.2)
      (fun x hx ↦ by
        obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
          X.U_ab.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hx (U V₁ ⊓ U V₂).isOpen
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hW, hWU⟩, hxW⟩)
      _ _ fun W ↦ by
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
        exact localMinor_overlap_affine X m₀ m V₁ V₂ W.1 W.2.1
          (W.2.2.trans inf_le_left) (W.2.2.trans inf_le_right)
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    ⟨(rmHodgeLine X).obj.presheaf, (rmHodgeLine X).obj.isSheaf⟩
    U (rmThetaOpen X m₀) (fun V ↦ homOfLE (ctx_V'_le_rmThetaOpen X (rmMinorCtxOfAffine X V m₀)))
    hcov t hcompat
  exact ⟨s, hs⟩

/-- Glued local minor section on `rmThetaOpen X m₀ ⊆ X.U_ab`, restricting to `ctx.localMinor m`
on every affine minor chart `ctx.V'`. -/
def gluedLocalMinor [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (m₀ : RMLevelIndex (P.t cl) e_pol (r * r * n))
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
    Γ((rmHodgeLine X).obj, rmThetaOpen X m₀) :=
  (gluedLocalMinor_exists X m₀ m).choose

theorem gluedLocalMinor_res_eq [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    {U_f : Scheme.{0}} {ι_f : U_f ⟶ X.U_ab.toScheme} (ctx : RMChartMinorCtx X ι_f)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
    (rmHodgeLine X).obj.presheaf.map (homOfLE (ctx_V'_le_rmThetaOpen X ctx)).op
        (gluedLocalMinor X ctx.m₀ m) =
      ctx.localMinor m :=
  (gluedLocalMinor_exists X ctx.m₀ m).choose_spec ⟨ctx.V, ctx.hV⟩

/-- Global minor section of `ι_f^* (rmHodgeLine X)` on `U_f` for `ctx : RMThetaChartCtx X ι_f`. -/
def RMThetaChartCtx.globalMinor [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    {X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C}
    {U_f : Scheme.{0}} {ι_f : U_f ⟶ X.U_ab.toScheme} (ctx : RMThetaChartCtx X ι_f)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
    Γ(((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj, ⊤) :=
  RMChartMinorCtx.pullbackSectionTop ι_f (rmHodgeLine X) (rmThetaOpen X ctx.m₀)
    ctx.htop_Dθ (gluedLocalMinor X ctx.m₀ m)

/-- **Local P4 at a single DVR point `η`:** picks ONE affine open `V ⊆ X.U_ab` containing `ι_f η`,
forms `ctx_η : RMChartMinorCtx X (W₀.ι ≫ ι_f)` on `W₀ := ι_f ⁻¹ᵁ (V ⊓ rmThetaOpen X ctx.m₀)`,
and applies `ctx_η.exists_globalMinor_nonvanishing_at_point`. -/
theorem exists_gluedGlobalMinor_nonvanishing_at_point [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    {X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C}
    {U_f : Scheme.{0}} {ι_f : U_f ⟶ X.U_ab.toScheme} (ctx : RMThetaChartCtx X ι_f) (η : U_f) :
    ∃ i₂ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n),
      η ∈ ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj.nonvanishingLocus
        (ctx.globalMinor i₂) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hηV, _⟩ :=
    X.U_ab.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
      (ctx.hι_m₀ (Set.mem_univ η)) (rmThetaOpen X ctx.m₀).isOpen
  let W₀ : U_f.Opens := ι_f ⁻¹ᵁ (V ⊓ rmThetaOpen X ctx.m₀)
  have hηW₀ : η ∈ W₀ := ⟨hηV, ctx.hι_m₀ (Set.mem_univ η)⟩
  let ctx_η : RMChartMinorCtx X (W₀.ι ≫ ι_f) :=
    ⟨V, hV, ctx.m₀, fun x _ ↦ (x.2).1, fun x _ ↦ (x.2).2⟩
  obtain ⟨i₂, hi₂⟩ := ctx_η.exists_globalMinor_nonvanishing_at_point ⟨η, hηW₀⟩
  refine ⟨i₂, ?_⟩
  let L_X := (rmHodgeLine X).obj
  let L_f := ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj
  let e_W₀ : ((InvertibleSheaf.pullback (W₀.ι ≫ ι_f)).obj (rmHodgeLine X)).obj ≅
      (Scheme.Modules.pullback W₀.ι).obj L_f :=
    eqToIso (InvertibleSheaf.pullback_obj_obj (W₀.ι ≫ ι_f) (rmHodgeLine X)) ≪≫
      ((Scheme.Modules.pullbackComp W₀.ι ι_f).app L_X).symm ≪≫
      (Scheme.Modules.pullback W₀.ι).mapIso
        (eqToIso (InvertibleSheaf.pullback_obj_obj ι_f (rmHodgeLine X)).symm)
  have hres_eq : e_W₀.hom.app ⊤ (ctx_η.globalMinor i₂) =
      W₀.ι.pullbackSectionsLE L_f ⊤ ⊤ (Scheme.Hom.preimage_top W₀.ι).ge (ctx.globalMinor i₂) := by
    dsimp only [RMChartMinorCtx.globalMinor, RMThetaChartCtx.globalMinor,
      RMChartMinorCtx.pullbackSectionTop, e_W₀, Iso.trans_hom, eqToIso.hom, Iso.symm_hom,
      Functor.mapIso_hom]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hV' : ctx_η.V' ≤ rmThetaOpen X ctx.m₀ := ctx_V'_le_rmThetaOpen X ctx_η
    have hpre_W₀ : ⊤ ≤ (W₀.ι ≫ ι_f) ⁻¹ᵁ rmThetaOpen X ctx.m₀ :=
      ctx_η.htop_V'.trans ((W₀.ι ≫ ι_f).preimage_mono hV')
    have hpb_res := Scheme.Hom.pullbackSectionsLE_map (W₀.ι ≫ ι_f) L_X (rmThetaOpen X ctx.m₀) ⊤
      hpre_W₀ (homOfLE hV') ctx_η.htop_V' (gluedLocalMinor X ctx.m₀ i₂)
    have heq0 : ∀ z : Γ((Scheme.Modules.pullback (W₀.ι ≫ ι_f)).obj L_X, ⊤),
        (Scheme.Modules.Hom.app (eqToHom
          (AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj (W₀.ι ≫ ι_f) (rmHodgeLine X))) ⊤)
          ((Scheme.Modules.Hom.app (eqToHom
            (AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj (W₀.ι ≫ ι_f) (rmHodgeLine X)).symm) ⊤)
            z) = z := fun z ↦ by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        eqToHom_trans, eqToHom_refl, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    rw [heq0, ← gluedLocalMinor_res_eq X ctx_η i₂]
    erw [hpb_res]
    have hcomp := Scheme.Hom.pullbackSectionsLE_comp ι_f L_X (rmThetaOpen X ctx.m₀) W₀.ι ⊤
      ctx.htop_Dθ (Scheme.Hom.preimage_top W₀.ι).ge (gluedLocalMinor X ctx.m₀ i₂)
    have hnat := Scheme.Hom.pullbackSectionsLE_naturality W₀.ι
      ((Scheme.Modules.pullback ι_f).obj L_X) ⊤ ⊤ (Scheme.Hom.preimage_top W₀.ι).ge
      (eqToIso (InvertibleSheaf.pullback_obj_obj ι_f (rmHodgeLine X)).symm).hom
      (ι_f.pullbackSectionsLE L_X (rmThetaOpen X ctx.m₀) ⊤ ctx.htop_Dθ (gluedLocalMinor X ctx.m₀ i₂))
    erw [hcomp, hnat]; rfl
  have hnv := hi₂
  rw [← Scheme.Modules.nonvanishingLocus_hom_app e_W₀, hres_eq,
    W₀.ι.nonvanishingLocus_pullbackSectionsLE (Scheme.Hom.preimage_top W₀.ι).ge
      (ctx.globalMinor i₂)] at hnv
  exact hnv.2

end GluedThetaMinors

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
