module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.NormalizedTateTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.FormalFactorEval

/-!
# Formal Weight-`k` Relation Through the Theta Minor (`MinorFormal`)

Instantiates `trivSections_factor_rel` at `NormalizedOptionCTateTriv`: for every cusp `c`, a
relation `A • e^{⊗ k}(ι^* s) = B • (f_ab^* gluedLocalMinor m)^{⊗ k}` on an open `W₁` of the sheet
sub-open containing the image of the punctured formal cusp gives
`ι_sub^♯ A * (TT.trivHodge c).trivSections k s = ι_sub^♯ B * puncturedFun (h_T m) ^ k`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section MinorFormal

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Formal weight-`k` relation at cusp `c` through the theta minor `gluedLocalMinor … m`. -/
theorem trivSections_normalized_factor_rel {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
    {data : ∀ c : CuspPUnramFin p 𝔫, OptionCCuspTrivData hg U 𝔫 H_lin OC c}
    {e_fac : ∀ c : CuspPUnramFin p 𝔫,
      ((InvertibleSheaf.pullback
          (factorToUnramifiedAbelian U 𝔫 H_lin (data c).o (data c).q (data c).j)).obj
        (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2)))).obj ≅
      ((InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)).obj}
    (NT : NormalizedOptionCTateTriv U 𝔫 pkgHT OC data e_fac) (c : CuspPUnramFin p 𝔫)
    (e : (InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob) ≅
      (InvertibleSheaf.pullback
          (factorToUnramifiedAbelian U 𝔫 H_lin (data c).o (data c).q (data c).j)).obj
        (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2))))
    (he : e_fac c = (ObjectProperty.ι _).mapIso e.symm)
    (k : ℕ)
    (s : Γ((TauCeti.tensorPow
      ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob) k).obj, ⊤))
    (m : Fin (Module.finrank ℚ F) →
      RMLevelIndex (P.t (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2))
        (U.G.e (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2))
        (U.G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2) *
          U.G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2) * 1))
    (W₁ : (levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).toScheme.Opens)
    (hW₁ : W₁ ≤ (levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).ι ⁻¹ᵁ ⊤)
    (hW₁V : W₁ ≤ factorToUnramifiedAbelian U 𝔫 H_lin (data c).o (data c).q (data c).j ⁻¹ᵁ
      rmThetaOpen (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2))
        (data c).ctx.m₀)
    (hη : ⊤ ≤ (data c).ι_sub ⁻¹ᵁ W₁)
    (A B : Γ((levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).toScheme, W₁))
    (hrel : A • (TauCeti.tensorPow ((InvertibleSheaf.pullback
          (factorToUnramifiedAbelian U 𝔫 H_lin (data c).o (data c).q (data c).j)).obj
          (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2))))
          k).obj.presheaf.map (homOfLE hW₁).op
          ((TauCeti.tensorPowMapIso e k).hom.hom.app
            ((levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).ι ⁻¹ᵁ ⊤)
            ((monoidalTensorPowIso (InvertibleSheaf.pullback
                (levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).ι)
                ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)
                k).hom.hom.app
              ((levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).ι ⁻¹ᵁ ⊤)
              ((eqToHom (InvertibleSheaf.pullback_obj_obj
                  (levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).ι
                  (TauCeti.tensorPow ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj
                    H_lin.ω_glob) k)).symm).app
                ((levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).ι ⁻¹ᵁ ⊤)
                ((levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).ι.pullbackSectionsLE
                  (TauCeti.tensorPow ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj
                    H_lin.ω_glob) k).obj ⊤
                  ((levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).ι ⁻¹ᵁ ⊤) le_rfl s)))) =
        B • sectionTensorPow ((InvertibleSheaf.pullback
            (factorToUnramifiedAbelian U 𝔫 H_lin (data c).o (data c).q (data c).j)).obj
            (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2)))) k
          ((eqToHom (InvertibleSheaf.pullback_obj_obj
              (factorToUnramifiedAbelian U 𝔫 H_lin (data c).o (data c).q (data c).j)
              (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o)
                (data c).j.2)))).symm).app W₁
            ((factorToUnramifiedAbelian U 𝔫 H_lin (data c).o (data c).q
                (data c).j).pullbackSectionsLE
              (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o)
                (data c).j.2))).obj
              (rmThetaOpen (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2))
                (data c).ctx.m₀) W₁ hW₁V
              (gluedLocalMinor (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2))
                (data c).ctx.m₀ m)))) :
    ((data c).ι_sub.appLE W₁ ⊤ hη).hom A * (NT.TT.trivHodge c).trivSections k ⊤ le_top s =
      ((data c).ι_sub.appLE W₁ ⊤ hη).hom B *
        (show Γ((formalPuncturedSpec (OC.chart c).T
            (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme, ⊤) from
          puncturedFun (OC.chart c).T (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')
            ((data c).compat.h_T m)) ^ k := by
  have h := trivSections_factor_rel
    ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)
    (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2)))
    (levelCoverTrueSubOpen U 𝔫 ⟨(data c).o, (data c).q⟩).ι
    (factorToUnramifiedAbelian U 𝔫 H_lin (data c).o (data c).q (data c).j) e (NT.D_X c)
    (data c).ι_sub (NT.hι_X c).symm k s
    (rmThetaOpen (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2))
      (data c).ctx.m₀)
    ((NT.hι_X c).symm ▸ (data c).ctx.htop_Dθ)
    (gluedLocalMinor (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (data c).o) (data c).j.2))
      (data c).ctx.m₀ m) W₁ hW₁ hW₁V hη A B hrel
  rw [NT.htriv_minor c m, ← he] at h
  have hT := congrArg (fun D : FormalTateHodgeTriv
      ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob) (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') ↦ D.trivSections k ⊤ le_top s)
    (NT.hTT_triv c)
  exact (congrArg (((data c).ι_sub.appLE W₁ ⊤ hη).hom A * ·) hT).trans h

end MinorFormal

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
