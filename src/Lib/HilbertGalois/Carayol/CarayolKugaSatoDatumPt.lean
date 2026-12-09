module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoCanonIso
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverTheta
public import Lib.HilbertGalois.Carayol.CarayolSimilModuliPoint

/-!
# Pulled-Back Uniformization `e_Y` & Kuga–Sato `datumPt`

Constructs `CarayolLevelCoverDatum.e_Y`, `e_Y_toBaseAb`, `e_Y_ker`, and the canonical Kuga–Sato
complex point map `CarayolLevelCoverDatum.datumPt ν` on `L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section LevelDatumPt

/-- Pulled-back uniformization map `e_Y` on the level cover `L.G_Y` into `L.toThetaFamily.total`. -/
def CarayolLevelCoverDatum.e_Y {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    (n : carayolSimilAdelic D d × UpperHalfPlane) :
    carayolTangentSpace F →+
      (Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n)) ⟶ L.G_Y.univAb) :=
  letI := pkg.hfinJ; letI := pkg.hModI
  let ptEq := L.h_gbc.pointEquiv (T := Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n)))
  let eIso : (Over.map L.π_base).obj (Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n))) ≅
      Over.mk (pkg.G.complexPts (pkg.hκ.symm.mp n)) :=
    Over.isoMk (Iso.refl _) (by simpa [Over.map] using (L.hπ_pts n).symm)
  let liftBase : (Over.mk (pkg.G.complexPts (pkg.hκ.symm.mp n)) ⟶ pkg.X.total) →+
      ((Over.map L.π_base).obj (Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n))) ⟶ pkg.X.total) :=
    { toFun := fun f ↦ eIso.hom ≫ f
      map_zero' := AddMonObj.comp_zero _
      map_add' := fun f g ↦ AddMonObj.comp_add _ f g }
  ptEq.symm.toAddEquiv.toAddMonoidHom.comp (liftBase.comp (pkg.e (pkg.hκ.symm.mp n)))

lemma CarayolLevelCoverDatum.e_Y_toBaseAb {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    (n : carayolSimilAdelic D d × UpperHalfPlane) (u : carayolTangentSpace F) :
    (L.e_Y n u).left ≫ L.toBaseAb.left = (pkg.e (pkg.hκ.symm.mp n) u).left := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let eIso : (Over.map L.π_base).obj (Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n))) ≅
      Over.mk (pkg.G.complexPts (pkg.hκ.symm.mp n)) :=
    Over.isoMk (Iso.refl _) (by simpa [Over.map] using (L.hπ_pts n).symm)
  have h : (L.h_gbc.pointEquiv (L.e_Y n u)).left = (eIso.hom ≫ pkg.e (pkg.hκ.symm.mp n) u).left :=
    congrArg CommaMorphism.left
      ((L.h_gbc.pointEquiv (T := Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n)))).apply_symm_apply
        (eIso.hom ≫ pkg.e (pkg.hκ.symm.mp n) u))
  rw [New.IsGroupBaseChange.pointEquiv_apply] at h
  simpa [eIso] using h

lemma CarayolLevelCoverDatum.e_Y_ker {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    (n : carayolSimilAdelic D d × UpperHalfPlane) (u : carayolTangentSpace F) :
    L.e_Y n u = 0 ↔ u ∈ carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) n.1) n.2 := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  have hker := pkg.he_ker (pkg.hκ.symm.mp n) u
  have hker' : pkg.e (pkg.hκ.symm.mp n) u = 0 ↔
      u ∈ carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) n.1) n.2 := by
    simpa using hker
  rw [← hker']
  let eIso : (Over.map L.π_base).obj (Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n))) ≅
      Over.mk (pkg.G.complexPts (pkg.hκ.symm.mp n)) :=
    Over.isoMk (Iso.refl _) (by simpa [Over.map] using (L.hπ_pts n).symm)
  change (L.h_gbc.pointEquiv (T := Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n)))).symm
    (eIso.hom ≫ pkg.e (pkg.hκ.symm.mp n) u) = 0 ↔ pkg.e (pkg.hκ.symm.mp n) u = 0
  rw [LinearEquiv.map_eq_zero_iff]
  exact ⟨fun h ↦ by
    have h' := congrArg (eIso.inv ≫ ·) h
    rwa [← Category.assoc, eIso.inv_hom_id, Category.id_comp, AddMonObj.comp_zero] at h',
    fun h ↦ by rw [h, AddMonObj.comp_zero]⟩

/-- Canonical Kuga–Sato complex point `datumPt ν a : Spec ℂ ⟶ Y_ν` on `L.G_Y`. -/
def CarayolLevelCoverDatum.datumPt {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ]
    (hR_alg : algebraMap (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ =
      (cmEmbAt F d τ₀).comp (carayolLevelLocRing D d S_bad pkg.r
        (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev).val.toRingHom)
    (ν : ℕ) (pt : CarayolSimilModuliPoint F D d ν) :
    New.specOver (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ ⟶
      L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν :=
  letI := pkg.hfinJ; letI := pkg.hModI
  let e₀ := Classical.choice hindef.1
  let z' := carayolCanonZ hindef d (e₀ := e₀) pt.g pt.z
  let φ : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp (pt.g, z'))) ⟶ L.toThetaFamily.fibrePower (Fin ν) :=
    Limits.Pi.lift fun i ↦ L.e_Y (pt.g, z') (carayolCanonTorusIso hindef hindef.1 d pt.g pt.z (pt.marked i))
  Over.homMk (φ.left ≫ (carayolKugaSatoIso L.G_Y L.toThetaFamily rfl ν).hom.left) (by
    rw [Category.assoc, (carayolKugaSatoIso L.G_Y L.toThetaFamily rfl ν).hom.w]
    dsimp [Over.map]
    rw [← Category.assoc, φ.w]
    dsimp
    rw [L.h_over, hR_alg]
    rfl)

end LevelDatumPt

end Lib.HilbertGalois.Carayol
