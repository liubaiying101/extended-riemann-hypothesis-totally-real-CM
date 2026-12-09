module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.AnalyticFrameEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.PullbackFiberTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.OrbitCodim

/-!
# Global Complex Hodge Evaluation and Lift to `levelCoverTrue`

1. `GlobalComplexHodgeEvalData M 𝔫 ω_glob lin_glob ι_glob`:
   cover-global complex uniformisation and weight-1 fiber equivariance datum on
   `(yTrueAbelianOpenμ M 𝔫).toScheme` over any ring hom `ι_glob : M.OGlob →+* ℂ` (canonical
   `ι_glob = M.ιO` or `Gal`-conjugate `ι_glob = φO.comp (trueToUnr U 𝔫)`).
2. `GlobalComplexHodgeEvalData.toComplexHodgeEvalData` & `.ofCanonicalEmbedding`:
   constructs `ComplexHodgeEvalData P (levelCoverTrue U 𝔫) Q (mkS7HodgeSheafODataTrue ...) φO`
   for any `φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

section GlobalComplexEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Global complex uniformisation + weight-1 fiber equivariance datum on
`(yTrueAbelianOpenμ M 𝔫).toScheme` over ANY ring hom `ι_glob : M.OGlob →+* ℂ` (canonical
`ι_glob = M.ιO`, or `Gal`-conjugate `ι_glob = φO.comp (trueToUnr U 𝔫)`). -/
structure GlobalComplexHodgeEvalData (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (ω_glob : InvertibleSheaf (yTrueAbelianOpenμ M 𝔫).toScheme)
    (lin_glob : SheafLinearization
      (restrictAction (yTrueActμ M 𝔫) (isInvariant_yTrueAbelianOpenμ M 𝔫)) ω_glob.obj)
    (ι_glob : M.OGlob →+* ℂ) : Type 2 where
  fam : NarrowClassGroup F → HodgePullbackFamily F
  q_glob : ∀ c : NarrowClassGroup F, (fam c).Y ⟶ (yTrueAbelianOpenμ M 𝔫).toScheme
  hq_glob_over : ∀ c : NarrowClassGroup F,
    q_glob c ≫ (yTrueAbelianOpenμ M 𝔫).ι ≫ yTrueBaseμ M 𝔫 =
      (fam c).sY ≫ Spec.map (CommRingCat.ofHom ι_glob)
  eω_glob : ∀ c : NarrowClassGroup F,
    (InvertibleSheaf.pullback ((fam c).U.ι ≫ q_glob c)).obj ω_glob ≅
      (InvertibleSheaf.pullback (fam c).p_U).obj (globalHodgeLine (fam c).S (fam c).A (fam c).g)
  hgamma₁_glob : ∀ (c : NarrowClassGroup F) (γ : GL (Fin 2) F), γ ∈ Gamma P 𝔫 c →
    ∀ τ : HilbertHalfSpace F,
      ∃ (h : (trueGlobalCoverμ M 𝔫).H₁)
        (hη : ((fam c).D.η (γ • τ) ≫ (fam c).U.ι ≫ q_glob c) ≫
            (restrictAction (yTrueActμ M 𝔫) (isInvariant_yTrueAbelianOpenμ M 𝔫) h.1⁻¹).asIso.hom =
          (fam c).D.η τ ≫ (fam c).U.ι ≫ q_glob c),
        (InvertibleSheaf.pullbackComp ((fam c).D.η (γ • τ) ≫ (fam c).U.ι ≫ q_glob c)
            (restrictAction (yTrueActμ M 𝔫) (isInvariant_yTrueAbelianOpenμ M 𝔫) h.1⁻¹).asIso.hom).inv.app
            ω_glob ≫
          (InvertibleSheaf.pullback ((fam c).D.η (γ • τ) ≫ (fam c).U.ι ≫ q_glob c)).map
            (linωInvHom lin_glob h.1) ≫
          (fiberTriv₁ ω_glob (fam c) (q_glob c) (eω_glob c) (γ • τ)).hom =
        eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω_glob) hη) ≫
          (fiberTriv₁ ω_glob (fam c) (q_glob c) (eω_glob c) τ).hom ≫
          ObjectProperty.homMk
            ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
              (toSpecℂ ⊤ (automorphyFactor 1 γ τ)⁻¹))
  hdia₁_glob : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : NarrowClassGroup F),
    ∃ (c' : NarrowClassGroup F) (γ : GL (Fin 2) F) (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      γ ∈ GL2Plus F ∧ u ∈ K1 𝔫 ∧
      componentRep P c * scalarGL (primeToIdele 𝔫 𝔞) = diagEmb γ * componentRep P c' * u ∧
      ∀ τ : HilbertHalfSpace F,
        ∃ (g : TrueCoverGroup M 𝔫)
          (_hg : (trueGlobalCoverμ M 𝔫).eDia (QuotientGroup.mk g) =
            rayClassMk (narrowRayModulus 𝔫) 𝔞)
          (hη : ((fam c).D.η τ ≫ (fam c).U.ι ≫ q_glob c) ≫
              (restrictAction (yTrueActμ M 𝔫) (isInvariant_yTrueAbelianOpenμ M 𝔫) g⁻¹).asIso.hom =
            (fam c').D.η (γ⁻¹ • τ) ≫ (fam c').U.ι ≫ q_glob c'),
          (InvertibleSheaf.pullbackComp ((fam c).D.η τ ≫ (fam c).U.ι ≫ q_glob c)
              (restrictAction (yTrueActμ M 𝔫) (isInvariant_yTrueAbelianOpenμ M 𝔫) g⁻¹).asIso.hom).inv.app
              ω_glob ≫
            (InvertibleSheaf.pullback ((fam c).D.η τ ≫ (fam c).U.ι ≫ q_glob c)).map
              (linωInvHom lin_glob g) ≫
            (fiberTriv₁ ω_glob (fam c) (q_glob c) (eω_glob c) τ).hom =
          eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω_glob) hη) ≫
            (fiberTriv₁ ω_glob (fam c') (q_glob c') (eω_glob c') (γ⁻¹ • τ)).hom ≫
            ObjectProperty.homMk
              ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
                (toSpecℂ ⊤ (automorphyFactor 1 γ⁻¹ τ)))

/-- Structural map `U.G.OGlob →+* (levelCoverTrue U 𝔫).E.O'` (definitionally `U.S.toUnr`). -/
abbrev trueToUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    U.G.OGlob →+* (levelCoverTrue U 𝔫).E.O' :=
  U.S.toUnr

/-- Unconditional lift of `GlobalComplexHodgeEvalData` across `levelCoverTrueToGlobal U 𝔫` to
`ComplexHodgeEvalData P (levelCoverTrue U 𝔫) Q (mkS7HodgeSheafODataTrue ...) φO` for ANY
embedding `φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ`. -/
def GlobalComplexHodgeEvalData.toComplexHodgeEvalData
    {hg : 2 ≤ Module.finrank ℚ F}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (Q : S7QuotientProjModel (levelCoverTrue U 𝔫))
    (ω_glob : InvertibleSheaf (yTrueAbelianOpenμ U.G 𝔫).toScheme)
    (lin_glob : SheafLinearization
      (restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)) ω_glob.obj)
    (m : ℕ) (hm : 0 < m) (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ)
    (Gdata : GlobalComplexHodgeEvalData U.G 𝔫 ω_glob lin_glob (φO.comp (trueToUnr U 𝔫))) :
    ComplexHodgeEvalData P (levelCoverTrue U 𝔫) Q
      (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm) φO := by
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let φO' : U.S.OUnr →+* ℂ := φO
  let pOpen := levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫)
  have hpOpen_act := levelCoverOfFieldOpenProj_act U 𝔫 (orbitFieldFamμ U.G 𝔫)
  let qY (c : NarrowClassGroup F) : (Gdata.fam c).Y ⟶ (levelCoverTrue U 𝔫).Y' :=
    pullback.lift (Gdata.q_glob c ≫ (yTrueAbelianOpenμ U.G 𝔫).ι)
      ((Gdata.fam c).sY ≫ Spec.map (CommRingCat.ofHom φO')) (by
        calc (Gdata.q_glob c ≫ (yTrueAbelianOpenμ U.G 𝔫).ι) ≫ yTrueBaseμ U.G 𝔫
            = Gdata.q_glob c ≫ (yTrueAbelianOpenμ U.G 𝔫).ι ≫ yTrueBaseμ U.G 𝔫 := Category.assoc _ _ _
          _ = (Gdata.fam c).sY ≫ Spec.map (CommRingCat.ofHom (φO'.comp U.S.toUnr)) :=
                Gdata.hq_glob_over c
          _ = (Gdata.fam c).sY ≫ Spec.map (CommRingCat.ofHom φO') ≫
                Spec.map (CommRingCat.ofHom (algebraMap U.G.OGlob U.S.OUnr)) := by
                rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          _ = ((Gdata.fam c).sY ≫ Spec.map (CommRingCat.ofHom φO')) ≫
                Spec.map (CommRingCat.ofHom (algebraMap U.G.OGlob U.S.OUnr)) :=
                (Category.assoc _ _ _).symm)
  have hqY_fst (c : NarrowClassGroup F) :
      qY c ≫ levelCoverTrueToGlobal U 𝔫 = Gdata.q_glob c ≫ (yTrueAbelianOpenμ U.G 𝔫).ι :=
    pullback.lift_fst _ _ _
  have hqY_snd (c : NarrowClassGroup F) :
      qY c ≫ (levelCoverTrue U 𝔫).sY' = (Gdata.fam c).sY ≫ Spec.map (CommRingCat.ofHom φO) :=
    pullback.lift_snd _ _ _
  have hqY_mem (c : NarrowClassGroup F) :
      Set.range (qY c).base ⊆ Set.range (levelCoverTrueAbelianOpen U 𝔫).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change (qY c ≫ levelCoverTrueToGlobal U 𝔫) x ∈ yTrueAbelianOpenμ U.G 𝔫
    rw [hqY_fst c]
    exact ((Gdata.q_glob c) x).2
  let qUnr (c : NarrowClassGroup F) : (Gdata.fam c).Y ⟶ (levelCoverTrueAbelianOpen U 𝔫).toScheme :=
    IsOpenImmersion.lift (levelCoverTrueAbelianOpen U 𝔫).ι (qY c) (hqY_mem c)
  have hqUnr_ι (c : NarrowClassGroup F) : qUnr c ≫ (levelCoverTrueAbelianOpen U 𝔫).ι = qY c :=
    IsOpenImmersion.lift_fac _ _ _
  have hqUnr_p (c : NarrowClassGroup F) : qUnr c ≫ pOpen = Gdata.q_glob c := by
    apply (cancel_mono (yTrueAbelianOpenμ U.G 𝔫).ι).mp
    calc (qUnr c ≫ pOpen) ≫ (yTrueAbelianOpenμ U.G 𝔫).ι
        = qUnr c ≫ (pOpen ≫ (yTrueAbelianOpenμ U.G 𝔫).ι) := Category.assoc _ _ _
      _ = qUnr c ≫ ((levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫) :=
            congrArg (qUnr c ≫ ·) (Scheme.Hom.resLE_comp_ι _ _)
      _ = (qUnr c ≫ (levelCoverTrueAbelianOpen U 𝔫).ι) ≫ levelCoverTrueToGlobal U 𝔫 :=
            (Category.assoc _ _ _).symm
      _ = qY c ≫ levelCoverTrueToGlobal U 𝔫 := congrArg (· ≫ _) (hqUnr_ι c)
      _ = Gdata.q_glob c ≫ (yTrueAbelianOpenμ U.G 𝔫).ι := hqY_fst c
  have hqUnr_over (c : NarrowClassGroup F) :
      qUnr c ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY' =
        (Gdata.fam c).sY ≫ Spec.map (CommRingCat.ofHom φO) := by
    rw [← Category.assoc, hqUnr_ι, hqY_snd]
  have hlift_eq (c₁ c₂ : NarrowClassGroup F) (τ₁ τ₂ : HilbertHalfSpace F)
      (g : TrueCoverGroup U.G 𝔫)
      (hη_g : ((Gdata.fam c₁).D.η τ₁ ≫ (Gdata.fam c₁).U.ι ≫ Gdata.q_glob c₁) ≫
          (restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫) g⁻¹).asIso.hom =
        (Gdata.fam c₂).D.η τ₂ ≫ (Gdata.fam c₂).U.ι ≫ Gdata.q_glob c₂) :
      ((Gdata.fam c₁).D.η τ₁ ≫ (Gdata.fam c₁).U.ι ≫ qUnr c₁) ≫
          (restrictAction (levelCoverTrue U 𝔫).σY'
            (isInvariant_levelCoverTrueAbelianOpen U 𝔫) g⁻¹).asIso.hom =
        (Gdata.fam c₂).D.η τ₂ ≫ (Gdata.fam c₂).U.ι ≫ qUnr c₂ := by
    apply (cancel_mono (levelCoverTrueAbelianOpen U 𝔫).ι).mp
    apply pullback.hom_ext
    · let g' : (levelCoverTrue U 𝔫).G := g
      change (((Gdata.fam c₁).D.η τ₁ ≫ (Gdata.fam c₁).U.ι ≫ qUnr c₁) ≫
            (restrictAction (levelCoverTrue U 𝔫).σY'
              (isInvariant_levelCoverTrueAbelianOpen U 𝔫) g'⁻¹).asIso.hom) ≫
          (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫 =
        ((Gdata.fam c₂).D.η τ₂ ≫ (Gdata.fam c₂).U.ι ≫ qUnr c₂) ≫
          (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫
      have hfst : ((levelCoverTrue U 𝔫).σY' g'⁻¹).asIso.hom ≫ levelCoverTrueToGlobal U 𝔫 =
          levelCoverTrueToGlobal U 𝔫 ≫ (yTrueActμ U.G 𝔫 g⁻¹).asIso.hom :=
        pullback.lift_fst _ _ _
      have h1 : qUnr c₁ ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫 =
          Gdata.q_glob c₁ ≫ (yTrueAbelianOpenμ U.G 𝔫).ι := by
        rw [← Category.assoc, hqUnr_ι, hqY_fst]
      have h2 : qUnr c₂ ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫 =
          Gdata.q_glob c₂ ≫ (yTrueAbelianOpenμ U.G 𝔫).ι := by
        rw [← Category.assoc, hqUnr_ι, hqY_fst]
      have h1' := reassoc_of% h1
      have hri := reassoc_of% (restrictAction_hom_ι (levelCoverTrue U 𝔫).σY'
        (isInvariant_levelCoverTrueAbelianOpen U 𝔫) g'⁻¹)
      simp only [Category.assoc]
      rw [hri, hfst, h1', h2]
      have hι := congrArg (· ≫ (yTrueAbelianOpenμ U.G 𝔫).ι) hη_g
      simp only [Category.assoc, restrictAction_hom_ι] at hι ⊢
      exact hι
    · let g' : (levelCoverTrue U 𝔫).G := g
      change (((Gdata.fam c₁).D.η τ₁ ≫ (Gdata.fam c₁).U.ι ≫ qUnr c₁) ≫
            (restrictAction (levelCoverTrue U 𝔫).σY'
              (isInvariant_levelCoverTrueAbelianOpen U 𝔫) g'⁻¹).asIso.hom) ≫
          (levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY' =
        ((Gdata.fam c₂).D.η τ₂ ≫ (Gdata.fam c₂).U.ι ≫ qUnr c₂) ≫
          (levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY'
      have hri := reassoc_of% (restrictAction_hom_ι (levelCoverTrue U 𝔫).σY'
        (isInvariant_levelCoverTrueAbelianOpen U 𝔫) g'⁻¹)
      simp only [Category.assoc]
      rw [hri, (levelCoverTrue U 𝔫).hσY'_over g'⁻¹,
        hqUnr_over c₁, hqUnr_over c₂, ← Category.assoc, ← Category.assoc,
        ← Category.assoc, ← Category.assoc]
      have h1 : ((Gdata.fam c₁).D.η τ₁ ≫ (Gdata.fam c₁).U.ι) ≫ (Gdata.fam c₁).sY = 𝟙 (Spec (.of ℂ)) :=
        (Gdata.fam c₁).D.h_over τ₁
      have h2 : ((Gdata.fam c₂).D.η τ₂ ≫ (Gdata.fam c₂).U.ι) ≫ (Gdata.fam c₂).sY = 𝟙 (Spec (.of ℂ)) :=
        (Gdata.fam c₂).D.h_over τ₂
      rw [h1, h2]
  exact
    { fam := Gdata.fam
      q := qUnr
      hq_over := hqUnr_over
      eω := fun c ↦ eωOfPullback pOpen ω_glob (Gdata.fam c) (qUnr c) (Gdata.q_glob c)
        (hqUnr_p c) (Gdata.eω_glob c)
      hgamma₁ := fun c γ hγ τ ↦ by
        obtain ⟨h, hη_g, hfib⟩ := Gdata.hgamma₁_glob c γ hγ τ
        refine ⟨h, hlift_eq c c (γ • τ) τ h.1 hη_g, ?_⟩
        exact pullback_linω_fiberTriv₁_eq pOpen hpOpen_act ω_glob lin_glob (Gdata.fam c)
          (Gdata.fam c) (qUnr c) (qUnr c) (Gdata.q_glob c) (Gdata.q_glob c)
          (hqUnr_p c) (hqUnr_p c) (Gdata.eω_glob c) (Gdata.eω_glob c) h.1 (γ • τ) τ
          (hlift_eq c c (γ • τ) τ h.1 hη_g) hη_g (automorphyFactor 1 γ τ)⁻¹ hfib
      hdia₁ := fun 𝔞 c ↦ by
        obtain ⟨c', γ, u, hγ, hu, hrep, hτ⟩ := Gdata.hdia₁_glob 𝔞 c
        refine ⟨c', γ, u, hγ, hu, hrep, fun τ ↦ ?_⟩
        obtain ⟨g, hg_dia, hη_g, hfib⟩ := hτ τ
        refine ⟨g, hg_dia, hlift_eq c c' τ (γ⁻¹ • τ) g hη_g, ?_⟩
        exact pullback_linω_fiberTriv₁_eq pOpen hpOpen_act ω_glob lin_glob (Gdata.fam c)
          (Gdata.fam c') (qUnr c) (qUnr c') (Gdata.q_glob c) (Gdata.q_glob c')
          (hqUnr_p c) (hqUnr_p c') (Gdata.eω_glob c) (Gdata.eω_glob c') g τ (γ⁻¹ • τ)
          (hlift_eq c c' τ (γ⁻¹ • τ) g hη_g) hη_g (automorphyFactor 1 γ⁻¹ τ) hfib }

/-- Direct specialization for any canonical embedding `φO : U.S.OUnr →+* ℂ` satisfying
`φO.comp (trueToUnr U 𝔫) = U.G.ιO`. -/
def GlobalComplexHodgeEvalData.ofCanonicalEmbedding
    {hg : 2 ≤ Module.finrank ℚ F}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (Q : S7QuotientProjModel (levelCoverTrue U 𝔫))
    (ω_glob : InvertibleSheaf (yTrueAbelianOpenμ U.G 𝔫).toScheme)
    (lin_glob : SheafLinearization
      (restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)) ω_glob.obj)
    (m : ℕ) (hm : 0 < m)
    (Gdata : GlobalComplexHodgeEvalData U.G 𝔫 ω_glob lin_glob U.G.ιO)
    (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ) (hφO : φO.comp (trueToUnr U 𝔫) = U.G.ιO) :
    ComplexHodgeEvalData P (levelCoverTrue U 𝔫) Q
      (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm) φO :=
  (hφO.symm ▸ Gdata).toComplexHodgeEvalData U 𝔫 Q ω_glob lin_glob m hm φO

end GlobalComplexEval

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
