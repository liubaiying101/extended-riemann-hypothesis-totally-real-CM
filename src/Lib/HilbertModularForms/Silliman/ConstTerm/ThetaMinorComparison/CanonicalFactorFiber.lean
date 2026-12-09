module

public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CanonicalFactorHodgeIso
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitAbelianMatch
import Mathlib.Tactic.HaveI

/-!
# Complex Fiber Evaluation of `canonicalFactorHodgeIso` (`CanonicalFactorFiber`)

Computes the exact complex fiber action of `factorOrbHodgeIso` and `canonicalFactorHodgeIso`
relative to `cuspGlobTriv₁` / `liftTriv₁` and `hodgeLineComplexIso`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory NumberField NumberField.InfinitePlace
  TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section CanonFiber

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)

/-- Exact complex fiber evaluation of `factorOrbHodgeIso` against `cuspGlobTriv₁`. -/
theorem factorOrbHodgeIso_comp_cuspGlobTriv₁ (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (γ_q : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫; let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ j.2
    let g := Module.finrank ℚ F; let γ_j := factorCrossMat P p 𝔫 o j
    let x := yOrbAbelianComplexPt U.G 𝔫 c₀ (γ_q • τ)
    let u_j := orbToAbelian U.G 𝔫 o j
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c_j)).toOver.hom := (U.G.X c_j).relDim
    haveI : SmoothOfRelativeDimension g
        ((rmAbelianScheme (U.G.X c_j)).baseChange ((U.G.X c_j).ηU (γ_j • (γ_q • τ)))).toOver.hom :=
      smooth_baseChange _ g _
    letI : New.AddObj ((rmAbelianScheme (U.G.X c_j)).baseChange ((U.G.X c_j).ηU (γ_j • (γ_q • τ)))).toOver :=
      New.pullbackAddObj (A := (U.G.X c_j).A_U) ((U.G.X c_j).ηU (γ_j • (γ_q • τ)))
    have hxj : x ≫ u_j = (U.G.X c_j).ηU (γ_j • (γ_q • τ)) := by
      rw [yOrbAbelianComplexPt_comp_orbToAbelian, ← factorCrossMat_smul P p 𝔫 o j]
    (InvertibleSheaf.pullbackComp x u_j).inv.app (rmHodgeLine (U.G.X c_j)) ≫
        (InvertibleSheaf.pullback x).map (factorOrbHodgeIso P p 𝔫 o q j).hom ≫
        (InvertibleSheaf.pullbackComp x (sheetIncl P p 𝔫 o q)).hom.app (trueCoverGluedHodgeSheaf P p 𝔫) ≫
        (cuspGlobTriv₁ P p 𝔫 o q γ_q τ).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (rmHodgeLine (U.G.X c_j))) hxj) ≫
        (globalHodgeLinePullbackIso (U.G.X c_j).U_ab.toScheme (rmAbelianScheme (U.G.X c_j)) g ℂ
          ((U.G.X c_j).ηU (γ_j • (γ_q • τ)))).hom ≫
        (hodgeLineComplexIso ((U.G.X c_j).u (γ_j • (γ_q • τ)))
          (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 (U.G.X c_j) (γ_j • (γ_q • τ))) g
          card_infinitePlace_eq_finrank).symm.hom ≫
        specCSmulHom ((rmMoebiusMap 1 γ_j (γ_q • τ)).toLinearMap.det * automorphyFactor 1 γ_q τ) := by
  intro U c₀ c_j g γ_j x u_j hxj
  have _ : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c_j)).toOver.hom := (U.G.X c_j).relDim
  let _ : SmoothOfRelativeDimension g ((rmAbelianScheme (U.G.X c_j)).baseChange u_j).toOver.hom :=
    smooth_baseChange _ g u_j
  let _ := U.G.instFin2 c_j
  have h1 := factorCrossIso_fiber_eval P p 𝔫 o j (γ_q • τ)
  dsimp only at h1
  have h2 := rmPullbackTriv_comp_baseChange (U.G.X c_j) u_j x (γ_j • (γ_q • τ)) hxj
  dsimp only at h2
  have haux : ∀ {A B B' C D E Z : InvertibleSheaf (Spec (.of ℂ))}
      (f₁ : A ⟶ B) (f₂ : B ⟶ B') (f₂' : B' ⟶ C) (f₃ : C ⟶ D) (f₄ : D ⟶ E)
      (g₁ : E ⟶ D) (g₂ : D ⟶ C) (g₃ : C ⟶ Z) (g₄ : Z ⟶ Z)
      (r : B' ⟶ Z) (s₁ : Z ⟶ Z) (t : A ⟶ Z) (s₁₂ : Z ⟶ Z)
      (h₄ : f₄ ≫ g₁ = 𝟙 D) (h₃ : f₃ ≫ g₂ = 𝟙 C)
      (hr : f₂' ≫ g₃ = r ≫ s₁) (ht : f₁ ≫ f₂ ≫ r = t) (hs : s₁ ≫ g₄ = s₁₂),
      f₁ ≫ (f₂ ≫ f₂' ≫ f₃) ≫ f₄ ≫ (g₁ ≫ g₂ ≫ g₃ ≫ g₄) = t ≫ s₁₂ := by
    intro _ _ _ _ _ _ _ f₁ f₂ f₂' f₃ f₄ g₁ g₂ g₃ g₄ r s₁ t s₁₂ h₄ h₃ hr ht hs
    simp only [Category.assoc, reassoc_of% h₄, reassoc_of% h₃, reassoc_of% hr, hs, ← ht]
  have hsmul : ∀ z₁ z₂ : ℂ, specCSmulHom z₁ ≫ specCSmulHom z₂ = specCSmulHom (z₁ * z₂) := by
    intro z₁ z₂; apply ObjectProperty.hom_ext
    change (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ ≫
        (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ =
      (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _
    rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul, mul_comm]
  have hmap : (InvertibleSheaf.pullback x).map (factorOrbHodgeIso P p 𝔫 o q j).hom =
      (InvertibleSheaf.pullback x).map (globalHodgeLineBaseChangeIso u_j (rmAbelianScheme (U.G.X c_j)) g).hom ≫
        (InvertibleSheaf.pullback x).map (factorCrossIso P p 𝔫 o j).hom ≫
        (InvertibleSheaf.pullback x).map (sheetGlueIso P p 𝔫 o q).inv := by
    change (InvertibleSheaf.pullback x).map (_ ≫ (_ ≫ _)) = _
    exact ((InvertibleSheaf.pullback x).map_comp _ _).trans
      (congrArg (_ ≫ ·) ((InvertibleSheaf.pullback x).map_comp _ _))
  have hcg : (cuspGlobTriv₁ P p 𝔫 o q γ_q τ).hom =
      (InvertibleSheaf.pullbackComp x (sheetIncl P p 𝔫 o q)).inv.app (trueCoverGluedHodgeSheaf P p 𝔫) ≫
        (InvertibleSheaf.pullback x).map (sheetGlueIso P p 𝔫 o q).hom ≫
        (orbitTriv₀ U o (γ_q • τ)).hom ≫
        specCSmulHom (automorphyFactor 1 γ_q τ) := rfl
  have hmid : (InvertibleSheaf.pullback x).map (sheetGlueIso P p 𝔫 o q).inv ≫
      (InvertibleSheaf.pullback x).map (sheetGlueIso P p 𝔫 o q).hom = 𝟙 _ := by
    rw [← (InvertibleSheaf.pullback x).map_comp, Iso.inv_hom_id, (InvertibleSheaf.pullback x).map_id]
  rw [hmap, hcg]
  have hres := haux
    ((InvertibleSheaf.pullbackComp x u_j).inv.app (rmHodgeLine (U.G.X c_j)))
    ((InvertibleSheaf.pullback x).map (globalHodgeLineBaseChangeIso u_j (rmAbelianScheme (U.G.X c_j)) g).hom)
    ((InvertibleSheaf.pullback x).map (factorCrossIso P p 𝔫 o j).hom)
    ((InvertibleSheaf.pullback x).map (sheetGlueIso P p 𝔫 o q).inv)
    ((InvertibleSheaf.pullbackComp x (sheetIncl P p 𝔫 o q)).hom.app (trueCoverGluedHodgeSheaf P p 𝔫))
    ((InvertibleSheaf.pullbackComp x (sheetIncl P p 𝔫 o q)).inv.app (trueCoverGluedHodgeSheaf P p 𝔫))
    ((InvertibleSheaf.pullback x).map (sheetGlueIso P p 𝔫 o q).hom)
    (orbitTriv₀ U o (γ_q • τ)).hom
    (specCSmulHom (automorphyFactor 1 γ_q τ))
    (rmPullbackTriv (U.G.X c_j) u_j x (γ_j • (γ_q • τ)) hxj).hom
    (specCSmulHom (rmMoebiusMap 1 γ_j (γ_q • τ)).toLinearMap.det)
    _ _ (Iso.hom_inv_id_app _ _) hmid h1 h2 (hsmul _ _)
  exact hres.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

private lemma pullback_factor_iso_collapse {V W X U Z : Scheme.{0}}
    (η : Spec (.of ℂ) ⟶ V) (pW : V ⟶ W) (u : W ⟶ X) (s_i : W ⟶ Z) (ι_s : V ⟶ U) (p_op : U ⟶ Z)
    (f_ab : V ⟶ X) (h1 : f_ab = pW ≫ u) (h2 : pW ≫ s_i = ι_s ≫ p_op)
    (L_j : InvertibleSheaf X) (ω_g : InvertibleSheaf Z)
    (e_orb : (InvertibleSheaf.pullback u).obj L_j ≅ (InvertibleSheaf.pullback s_i).obj ω_g)
    {x : Spec (.of ℂ) ⟶ W} (hηW : η ≫ pW = x)
    {z_g : Spec (.of ℂ) ⟶ Z} (hz : x ≫ s_i = z_g)
    (hηp : (η ≫ ι_s) ≫ p_op = z_g)
    (t_g : (InvertibleSheaf.pullback z_g).obj ω_g ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    {z_j : Spec (.of ℂ) ⟶ X} (hxj : x ≫ u = z_j) (hηj : η ≫ f_ab = z_j)
    (t_j : (InvertibleSheaf.pullback z_j).obj L_j ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (horb : (InvertibleSheaf.pullbackComp x u).inv.app L_j ≫
        (InvertibleSheaf.pullback x).map e_orb.hom ≫
        (InvertibleSheaf.pullbackComp x s_i).hom.app ω_g ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_g) hz) ≫ t_g.hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L_j) hxj) ≫ t_j) :
    let e_can : (InvertibleSheaf.pullback f_ab).obj L_j ≅
        (InvertibleSheaf.pullback ι_s).obj ((InvertibleSheaf.pullback p_op).obj ω_g) :=
      eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj L_j) h1) ≪≫
        (InvertibleSheaf.pullbackComp pW u).symm.app L_j ≪≫
        (InvertibleSheaf.pullback pW).mapIso e_orb ≪≫
        (InvertibleSheaf.pullbackComp pW s_i).app ω_g ≪≫
        eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω_g) h2) ≪≫
        (InvertibleSheaf.pullbackComp ι_s p_op).symm.app ω_g
    (InvertibleSheaf.pullbackComp η f_ab).inv.app L_j ≫
        (InvertibleSheaf.pullback η).map e_can.hom ≫
        (InvertibleSheaf.pullbackComp η ι_s).hom.app ((InvertibleSheaf.pullback p_op).obj ω_g) ≫
        (liftTriv₁ p_op ω_g hηp t_g).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L_j) hηj) ≫ t_j := by
  subst h1; subst hηW; subst hz; subst hxj
  have h_inv : (InvertibleSheaf.pullbackComp η (pW ≫ u)).inv.app L_j ≫
      (InvertibleSheaf.pullback η).map ((InvertibleSheaf.pullbackComp pW u).inv.app L_j) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L_j) (Category.assoc η pW u).symm) ≫
        (InvertibleSheaf.pullbackComp (η ≫ pW) u).inv.app L_j ≫
        (InvertibleSheaf.pullbackComp η pW).inv.app ((InvertibleSheaf.pullback u).obj L_j) := by
    have ha := congrArg (· ≫ (InvertibleSheaf.pullback η).map ((InvertibleSheaf.pullbackComp pW u).inv.app L_j))
      (invertiblePullback_assoc η pW u L_j)
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app] at ha
    dsimp only [CategoryTheory.Functor.comp_obj] at ha
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at ha
    rw [ha]; simp only [Iso.inv_hom_id_app_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h_hom : (InvertibleSheaf.pullback η).map ((InvertibleSheaf.pullbackComp ι_s p_op).inv.app ω_g) ≫
      (InvertibleSheaf.pullbackComp η ι_s).hom.app ((InvertibleSheaf.pullback p_op).obj ω_g) ≫
      (InvertibleSheaf.pullbackComp (η ≫ ι_s) p_op).hom.app ω_g =
      (InvertibleSheaf.pullbackComp η (ι_s ≫ p_op)).hom.app ω_g ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_g) (Category.assoc η ι_s p_op).symm) := by
    have ha := congrArg (· ≫ (InvertibleSheaf.pullbackComp η (ι_s ≫ p_op)).hom.app ω_g ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_g) (Category.assoc η ι_s p_op).symm))
      (invertiblePullback_assoc η ι_s p_op ω_g)
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at ha
    rw [← ha]; simp only [Iso.hom_inv_id_app_assoc, ← CategoryTheory.Functor.map_comp_assoc,
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have h_eq2 : ∀ {a b : V ⟶ Z} (h : a = b),
      (InvertibleSheaf.pullback η).map (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_g) h)) ≫
        (InvertibleSheaf.pullbackComp η b).hom.app ω_g =
      (InvertibleSheaf.pullbackComp η a).hom.app ω_g ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback (η ≫ k)).obj ω_g) h) := by
    intro _ _ h; subst h; simp
  have h_mid : (InvertibleSheaf.pullbackComp η pW).inv.app ((InvertibleSheaf.pullback s_i).obj ω_g) ≫
      (InvertibleSheaf.pullback η).map ((InvertibleSheaf.pullbackComp pW s_i).hom.app ω_g) ≫
      (InvertibleSheaf.pullbackComp η (pW ≫ s_i)).hom.app ω_g =
      (InvertibleSheaf.pullbackComp (η ≫ pW) s_i).hom.app ω_g ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_g) (Category.assoc η pW s_i)) := by
    rw [reassoc_of% (invertiblePullback_assoc η pW s_i ω_g), Iso.inv_hom_id_app, Category.comp_id]
  have h_nat := ((InvertibleSheaf.pullbackComp η pW).inv.naturality e_orb.hom).symm
  dsimp only [liftTriv₁, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Iso.app_hom, Iso.app_inv,
    CategoryTheory.Functor.mapIso_hom] at horb ⊢
  simp only [eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_comp, Category.assoc] at horb ⊢
  rw [reassoc_of% h_inv, reassoc_of% h_nat, reassoc_of% h_hom, reassoc_of% (h_eq2 h2),
    reassoc_of% h_mid]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [horb]

/-- Exact complex fiber evaluation of `canonicalFactorHodgeIso` at any `η_sub` lifting
`yOrbAbelianComplexPt (γ_q • τ)`. -/
theorem canonicalFactorHodgeIso_comp_liftTriv₁ (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (γ_q : GL (Fin 2) F) (τ : HilbertHalfSpace F)
    (η_sub : Spec (.of ℂ) ⟶ (levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q⟩).toScheme)
    (hηW : η_sub ≫ subOpenToOrbAbelian P p 𝔫 o q =
      yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) (γ_q • τ)) :
    let U := mkTrueSetup P p 𝔫; let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
    let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2; let g := Module.finrank ℚ F
    let γ_j := factorCrossMat P p 𝔫 o j
    let f_ab := factorToUnramifiedAbelian U 𝔫 H_lin o q j
    let ι_s := (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι
    let p_op := levelCoverTrueOpenProj U 𝔫
    let ω_g := trueCoverGluedHodgeSheaf P p 𝔫
    have hηp : (η_sub ≫ ι_s) ≫ p_op = cuspGlobPt P p 𝔫 o q γ_q τ := by
      dsimp only [ι_s, p_op]
      rw [Category.assoc, ← subOpenToOrbAbelian_comp_sheetIncl, ← Category.assoc, hηW]; rfl
    have hηj : η_sub ≫ f_ab = (U.G.X c_j).ηU (γ_j • (γ_q • τ)) := by
      dsimp only [f_ab, U, H_lin]
      rw [factorToUnramifiedAbelian_trueSetup_eq, ← Category.assoc, hηW,
        yOrbAbelianComplexPt_comp_orbToAbelian, ← factorCrossMat_smul P p 𝔫 o j]
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c_j)).toOver.hom := (U.G.X c_j).relDim
    haveI : SmoothOfRelativeDimension g
        ((rmAbelianScheme (U.G.X c_j)).baseChange ((U.G.X c_j).ηU (γ_j • (γ_q • τ)))).toOver.hom :=
      smooth_baseChange _ g _
    letI : New.AddObj ((rmAbelianScheme (U.G.X c_j)).baseChange ((U.G.X c_j).ηU (γ_j • (γ_q • τ)))).toOver :=
      New.pullbackAddObj (A := (U.G.X c_j).A_U) ((U.G.X c_j).ηU (γ_j • (γ_q • τ)))
    (InvertibleSheaf.pullbackComp η_sub f_ab).inv.app (rmHodgeLine (U.G.X c_j)) ≫
        (InvertibleSheaf.pullback η_sub).map (canonicalFactorHodgeIso P p 𝔫 o q j).hom ≫
        (InvertibleSheaf.pullbackComp η_sub ι_s).hom.app ((InvertibleSheaf.pullback p_op).obj ω_g) ≫
        (liftTriv₁ p_op ω_g hηp (cuspGlobTriv₁ P p 𝔫 o q γ_q τ)).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (rmHodgeLine (U.G.X c_j))) hηj) ≫
        (globalHodgeLinePullbackIso (U.G.X c_j).U_ab.toScheme (rmAbelianScheme (U.G.X c_j)) g ℂ
          ((U.G.X c_j).ηU (γ_j • (γ_q • τ)))).hom ≫
        (hodgeLineComplexIso ((U.G.X c_j).u (γ_j • (γ_q • τ)))
          (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 (U.G.X c_j) (γ_j • (γ_q • τ))) g
          card_infinitePlace_eq_finrank).symm.hom ≫
        specCSmulHom ((rmMoebiusMap 1 γ_j (γ_q • τ)).toLinearMap.det * automorphyFactor 1 γ_q τ) := by
  intro U H_lin c_j g γ_j f_ab ι_s p_op ω_g hηp hηj
  refine pullback_factor_iso_collapse η_sub (subOpenToOrbAbelian P p 𝔫 o q)
    (orbToAbelian U.G 𝔫 o j) (sheetIncl P p 𝔫 o q) ι_s p_op f_ab
    (factorToUnramifiedAbelian_trueSetup_eq P p 𝔫 o q j)
    (subOpenToOrbAbelian_comp_sheetIncl P p 𝔫 o q)
    (rmHodgeLine (U.G.X c_j)) ω_g (factorOrbHodgeIso P p 𝔫 o q j) hηW rfl hηp
    (cuspGlobTriv₁ P p 𝔫 o q γ_q τ)
    (by rw [yOrbAbelianComplexPt_comp_orbToAbelian, ← factorCrossMat_smul P p 𝔫 o j]) hηj _ ?_
  simpa only [eqToHom_refl, Category.id_comp] using
    factorOrbHodgeIso_comp_cuspGlobTriv₁ P p 𝔫 o q j γ_q τ

end CanonFiber

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
