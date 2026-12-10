module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.RescaledComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossIsoSpec
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossTotPos
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitComplexClosure
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLinAssembly
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitAbelianMatch
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Complex Uniformisation Map and Explicit Hodge Bundle Identification

For `U := mkTrueSetup P p 𝔫` and each narrow class `c : NarrowClassGroup F`:
1. Picks `(o, q) : OrbitIndex 𝔫 × OrbitQ 𝔫` with `orbitClass 𝔫 (orbitBaseClass 𝔫 o) q = c`.
2. Builds `classUnifData` on `yOrbComplexScheme U.G 𝔫 o`, shifting `η` by `(classCrossMat P p 𝔫 c)⁻¹`
   so `η τ ≫ p_U = (U.G.X c).ηU τ` on the nose.
3. Builds unrescaled `famUnres_trueSetup` and rescaled `fam_trueSetup` (by `(normFactorScale P c)⁻¹`
   `= N(P.t c)^{+1/(2g)}`, giving `(α^g)⁻¹ = N(P.t c)^{-1/2}` so `hdia₁_glob` holds across
   `OrbitQ` and `normFactor P k c * evalHodgeRaw` is the rational power `(N(P.t c)⁻¹)^k * evalUnres`).
4. Builds `q_glob_trueSetup c`, `hq_glob_over_trueSetup c`, and the explicit `eω_glob_trueSetup c`
   (composing `mkTrueCoverGluedPullbackIsoExplicitBundle`, `Ideal.absNorm 𝔞_c` scaling, and
   `(crossOrbitHodgeIsoAux ...).symm`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.PointFn New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section ClassOrbitDecomposition

variable {F : Type} [Field F] [NumberField F]

/-- Orbit index `o : OrbitIndex 𝔫` containing a narrow ideal class `c : NarrowClassGroup F`. -/
def orbitIdxOfClass (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) : OrbitIndex 𝔫 :=
  QuotientGroup.mk c

lemma exists_orbitQOfClass (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    ∃ q : OrbitQ 𝔫, orbitClass 𝔫 (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c)) q = c := by
  have hmk : (QuotientGroup.mk (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c)) : OrbitIndex 𝔫) =
      QuotientGroup.mk c := Quotient.out_eq (orbitIdxOfClass 𝔫 c)
  have hmem : (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c))⁻¹ * c ∈ (sqClass 𝔫).range :=
    QuotientGroup.eq.mp hmk
  obtain ⟨d, hd⟩ := hmem
  refine ⟨QuotientGroup.mk d, ?_⟩
  rw [orbitClass_mk, hd, mul_comm _ (orbitBaseClass 𝔫 _), mul_inv_cancel_left]

/-- Coset `q : OrbitQ 𝔫` such that `orbitClass 𝔫 (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c)) q = c`. -/
def orbitQOfClass (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) : OrbitQ 𝔫 :=
  (exists_orbitQOfClass 𝔫 c).choose

theorem orbitClass_orbitIdx_orbitQ (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    orbitClass 𝔫 (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c)) (orbitQOfClass 𝔫 c) = c :=
  (exists_orbitQOfClass 𝔫 c).choose_spec

end ClassOrbitDecomposition

section ComplexMapConstructions

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)

/-- Chosen cross-orbit `GL₂⁺(F)` matrix `γ_c` for narrow class `c` (with totally positive scalar factor). -/
def classCrossMat (c : NarrowClassGroup F) : GL (Fin 2) F :=
  (exists_crossOrbitIdealRel_totPos (mkTrueSetup P p 𝔫) (orbitIdxOfClass 𝔫 c) (orbitQOfClass 𝔫 c)).choose

/-- Chosen cross-orbit integral ideal `𝔞_c` for narrow class `c`. -/
def classCrossIdeal (c : NarrowClassGroup F) : Ideal (𝓞 F) :=
  (exists_crossOrbitIdealRel_totPos (mkTrueSetup P p 𝔫) (orbitIdxOfClass 𝔫 c)
    (orbitQOfClass 𝔫 c)).choose_spec.choose

theorem classCrossMat_mem_GL2Plus (c : NarrowClassGroup F) : classCrossMat P p 𝔫 c ∈ GL2Plus F :=
  (exists_crossOrbitIdealRel_totPos (mkTrueSetup P p 𝔫) (orbitIdxOfClass 𝔫 c)
    (orbitQOfClass 𝔫 c)).choose_spec.choose_spec.1

theorem classCrossIdeal_ne_bot (c : NarrowClassGroup F) : classCrossIdeal P p 𝔫 c ≠ ⊥ :=
  (exists_crossOrbitIdealRel_totPos (mkTrueSetup P p 𝔫) (orbitIdxOfClass 𝔫 c)
    (orbitQOfClass 𝔫 c)).choose_spec.choose_spec.2.1

theorem isUnit_absNorm_classCrossIdeal (c : NarrowClassGroup F) {W : Scheme.{0}}
    (sW : W ⟶ Spec (.of (mkTrueSetup P p 𝔫).G.OGlob)) :
    IsUnit ((Ideal.absNorm (classCrossIdeal P p 𝔫 c) : ℕ) : Γ(W, ⊤)) :=
  (exists_crossOrbitIdealRel_totPos (mkTrueSetup P p 𝔫) (orbitIdxOfClass 𝔫 c)
    (orbitQOfClass 𝔫 c)).choose_spec.choose_spec.2.2.1 sW

theorem classCrossMat_smul (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    classCrossMat P p 𝔫 c • τ =
      orbitElem (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c)) 1
        (orbitQOfClass 𝔫 c) • τ :=
  (exists_crossOrbitIdealRel_totPos (mkTrueSetup P p 𝔫) (orbitIdxOfClass 𝔫 c)
    (orbitQOfClass 𝔫 c)).choose_spec.choose_spec.2.2.2.1 τ

theorem classCrossMat_lat (c : NarrowClassGroup F) (v : Fin 2 → F) :
    v ∈ polarizationLattice ((P.t (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c))) :
        FractionalIdeal (𝓞 F)⁰ F) ↔
      v ᵥ* ((classCrossMat P p 𝔫 c)⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
        classCrossIdeal P p 𝔫 c •
          polarizationLattice ((P.t (orbitClass 𝔫 (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c))
            (orbitQOfClass 𝔫 c))) : FractionalIdeal (𝓞 F)⁰ F) :=
  (exists_crossOrbitIdealRel_totPos (mkTrueSetup P p 𝔫) (orbitIdxOfClass 𝔫 c)
    (orbitQOfClass 𝔫 c)).choose_spec.choose_spec.2.2.2.2.1 v

/-- Totally positive scalar decomposition of `classCrossMat P p 𝔫 c`. -/
theorem classCrossMat_totPos_decomp (c : NarrowClassGroup F) :
    ∃ lam : Fˣ, NumberField.IsTotallyPositive (lam : F) ∧
      classCrossMat P p 𝔫 c = Matrix.GeneralLinearGroup.scalar (Fin 2) lam *
        orbitRep P 𝔫 (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c)) (orbitQOfClass 𝔫 c) *
        orbDiaMat (mkTrueSetup P p 𝔫) (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c)) 1 :=
  (exists_crossOrbitIdealRel_totPos (mkTrueSetup P p 𝔫) (orbitIdxOfClass 𝔫 c)
    (orbitQOfClass 𝔫 c)).choose_spec.choose_spec.2.2.2.2.2

/-- Lift any morphism `f : Z ⟶ X` into `(⊤ : X.Opens).toScheme`. -/
def topLift {Z X : Scheme.{0}} (f : Z ⟶ X) : Z ⟶ (⊤ : X.Opens).toScheme :=
  IsOpenImmersion.lift (⊤ : X.Opens).ι f (by simp [Scheme.Opens.range_ι])

@[reassoc (attr := simp)]
theorem topLift_comp_ι {Z X : Scheme.{0}} (f : Z ⟶ X) :
    topLift f ≫ (⊤ : X.Opens).ι = f :=
  IsOpenImmersion.lift_fac _ _ _

/-- Shifted holomorphic uniformisation data on `yOrbComplexScheme U.G 𝔫 (orbitIdxOfClass 𝔫 c)`. -/
def classUnifData (c : NarrowClassGroup F) :
    let U := mkTrueSetup P p 𝔫
    let o := orbitIdxOfClass 𝔫 c
    ComplexUniformisationData F (yOrbComplexScheme U.G 𝔫 o) ⊤ (yOrbComplexBase U.G 𝔫 o) := by
  let U := mkTrueSetup P p 𝔫
  let o := orbitIdxOfClass 𝔫 c
  let γ := classCrossMat P p 𝔫 c
  have hγ : γ ∈ GL2Plus F := classCrossMat_mem_GL2Plus P p 𝔫 c
  refine
    { η := fun τ ↦ topLift (yOrbComplexPtC U.G 𝔫 o (γ⁻¹ • τ))
      h_over := fun τ ↦ by rw [topLift_comp_ι, yOrbComplexPtC_base]
      h_hol := fun z₀ hz₀ ↦ by
        let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
          fun z w ↦ ((γ⁻¹ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
        have hfun : (fun z : InfinitePlace F → ℂ ↦
              topLift (yOrbComplexPtC U.G 𝔫 o (γ⁻¹ • fun w ↦ UpperHalfPlane.ofComplex (z w))) ≫
                (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) =
            (fun z ↦ yOrbComplexPtC U.G 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex (mob z w))) :=
          funext fun z ↦ by
            rw [topLift_comp_ι]; congr 1
            funext w; exact (UpperHalfPlane.ofComplex_apply_of_im_pos _).symm
        rw [hfun]
        have hmem : mob z₀ ∈ halfSpaceSet F := fun w ↦
          ((γ⁻¹ • fun v ↦ UpperHalfPlane.ofComplex (z₀ v)) w).im_pos
        exact (holomorphicAt_yOrbComplexPtC U.G 𝔫 o hmem).comp
          (analyticAt_gl2Plus_mobius (inv_mem hγ) hz₀)
      h_imm := fun z₀ hz₀ ↦ by
        let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
          fun z w ↦ ((γ⁻¹ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
        let mob_inv : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
          fun z w ↦ ((γ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
        have hmem : mob z₀ ∈ halfSpaceSet F := fun w ↦
          ((γ⁻¹ • fun v ↦ UpperHalfPlane.ofComplex (z₀ v)) w).im_pos
        have hfun : (fun z : InfinitePlace F → ℂ ↦
              topLift (yOrbComplexPtC U.G 𝔫 o (γ⁻¹ • fun w ↦ UpperHalfPlane.ofComplex (z w))) ≫
                (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) =
            (fun z ↦ yOrbComplexPtC U.G 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex (mob z w))) :=
          funext fun z ↦ by
            rw [topLift_comp_ι]; congr 1
            funext w; exact (UpperHalfPlane.ofComplex_apply_of_im_pos _).symm
        rw [hfun]
        have himm := isHolomorphicImmersionAt_yOrbComplexPtC U.G 𝔫 o hmem
        have hmob_an : AnalyticAt ℂ mob z₀ := analyticAt_gl2Plus_mobius (inv_mem hγ) hz₀
        have hinv_an : AnalyticAt ℂ mob_inv (mob z₀) := analyticAt_gl2Plus_mobius hγ hmem
        refine ⟨himm.1.comp hmob_an, fun v hv ↦ ?_⟩
        have hjet := (New.isJet_comp_iff hmob_an.differentiableAt.hasFDerivAt himm.1).mp hv
        have hfd0 : fderiv ℂ mob z₀ v = 0 := himm.2 _ hjet
        have h_left : mob_inv ∘ mob =ᶠ[𝓝 z₀] id := by
          filter_upwards [isOpen_halfSpaceSet.mem_nhds hz₀] with z hz
          funext w; dsimp only [Function.comp_apply, mob_inv, mob, id_eq]
          have hof : (fun v ↦ UpperHalfPlane.ofComplex ((γ⁻¹ • fun u ↦ UpperHalfPlane.ofComplex (z u)) v : ℂ)) =
              γ⁻¹ • fun u ↦ UpperHalfPlane.ofComplex (z u) :=
            funext fun v ↦ UpperHalfPlane.ofComplex_apply_of_im_pos _
          rw [hof, ← gl2_mul_smul, mul_inv_cancel, one_smul]
          exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz w))
        have hcomp : (fderiv ℂ mob_inv (mob z₀)).comp (fderiv ℂ mob z₀) =
            ContinuousLinearMap.id ℂ (InfinitePlace F → ℂ) :=
          ((hinv_an.differentiableAt.hasFDerivAt.comp z₀
            hmob_an.differentiableAt.hasFDerivAt).congr_of_eventuallyEq h_left.symm).unique
            (hasFDerivAt_id z₀)
        have hv0 : ((fderiv ℂ mob_inv (mob z₀)).comp (fderiv ℂ mob z₀)) v = v := by
          rw [hcomp]; rfl
        rw [← hv0, ContinuousLinearMap.comp_apply, hfd0, map_zero]
      h_dense := by
        have hrng : Set.range (fun τ : HilbertHalfSpace F ↦
              (topLift (yOrbComplexPtC U.G 𝔫 o (γ⁻¹ • τ)) ≫
                (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) specCPt) =
            Set.range (fun τ : HilbertHalfSpace F ↦ yOrbComplexPtC U.G 𝔫 o τ specCPt) := by
          ext x; constructor
          · rintro ⟨τ, rfl⟩
            exact ⟨γ⁻¹ • τ, by dsimp only; rw [topLift_comp_ι]⟩
          · rintro ⟨τ, rfl⟩
            refine ⟨γ • τ, ?_⟩
            dsimp only; rw [topLift_comp_ι, ← gl2_mul_smul, inv_mul_cancel, one_smul]
        rw [hrng]; exact dense_yOrbComplexPtC U.G 𝔫 o }

/-- Moduli projection `(⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).toScheme ⟶ (U.G.X c).U_ab.toScheme`. -/
def classPU (c : NarrowClassGroup F) :
    let U := mkTrueSetup P p 𝔫
    let o := orbitIdxOfClass 𝔫 c
    (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).toScheme ⟶ (U.G.X c).U_ab.toScheme :=
  let U := mkTrueSetup P p 𝔫
  let o := orbitIdxOfClass 𝔫 c
  let q := orbitQOfClass 𝔫 c
  (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι ≫ yOrbComplexProj U.G 𝔫 o ≫
    orbToAbelian U.G 𝔫 o (1, q) ≫
    eqToHom (congrArg (fun c' ↦ (U.G.X c').U_ab.toScheme) (orbitClass_orbitIdx_orbitQ 𝔫 c))

theorem classUnifData_η_comp_pU (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    (classUnifData P p 𝔫 c).η τ ≫ classPU P p 𝔫 c = ((mkTrueSetup P p 𝔫).G.X c).ηU τ := by
  let U := mkTrueSetup P p 𝔫
  let o := orbitIdxOfClass 𝔫 c
  let q := orbitQOfClass 𝔫 c
  let γ := classCrossMat P p 𝔫 c
  dsimp only [classUnifData, classPU]
  rw [← Category.assoc, topLift_comp_ι, ← Category.assoc, yOrbComplexPtC_proj,
    ← Category.assoc, yOrbAbelianComplexPt_comp_orbToAbelian,
    ← classCrossMat_smul P p 𝔫 c, ← gl2_mul_smul, mul_inv_cancel, one_smul]
  exact etaU_comp_eqToHom U (orbitClass_orbitIdx_orbitQ 𝔫 c) τ

/-- Unrescaled `HodgePullbackFamily F` on `yOrbComplexScheme U.G 𝔫 (orbitIdxOfClass 𝔫 c)`. -/
def famUnres_trueSetup (c : NarrowClassGroup F) : HodgePullbackFamily F :=
  let U := mkTrueSetup P p 𝔫
  let o := orbitIdxOfClass 𝔫 c
  letI := U.G.instFin2 c
  haveI : Nonempty (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens) :=
    ⟨⟨yOrbComplexPtC U.G 𝔫 o (orbitTwistedTau U.G 𝔫 (orbitBaseClass 𝔫 o)) specCPt, trivial⟩⟩
  hodgePullbackFamily_of_lift P c (U.G.X c) (yOrbComplexScheme U.G 𝔫 o) ⊤
    (yOrbComplexBase U.G 𝔫 o) (classUnifData P p 𝔫 c) (classPU P p 𝔫 c)
    (classUnifData_η_comp_pU P p 𝔫 c)

/-- Rescaled `HodgePullbackFamily F` (`(normFactorScale P c)⁻¹ * discrScale F`, scaling
`fiberTriv₁` by `N(P.t c)^{-1/2} * |disc(F)|^{-1/2}` so `hdia₁_glob` holds across `OrbitQ` and
`normFactor P k c * evalHodgeRaw` cancels `N(P.t c) * √|disc(F)|` in `rmThetaDualBasisMatrix`). -/
def fam_trueSetup (c : NarrowClassGroup F) : HodgePullbackFamily F :=
  rescaleHodgePullbackFamily (famUnres_trueSetup P p 𝔫 c)
    ((normFactorScale P c)⁻¹ * discrScale F)
    (mul_ne_zero (inv_ne_zero (normFactorScale_ne_zero P c)) (discrScale_ne_zero F))

/-- Global uniformisation map `(fam_trueSetup P p 𝔫 c).Y ⟶ (yTrueAbelianOpenμ U.G 𝔫).toScheme`. -/
def q_glob_trueSetup (c : NarrowClassGroup F) :
    (fam_trueSetup P p 𝔫 c).Y ⟶ (yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫).toScheme :=
  let U := mkTrueSetup P p 𝔫
  let o := orbitIdxOfClass 𝔫 c
  let q := orbitQOfClass 𝔫 c
  yOrbComplexProj U.G 𝔫 o ≫
    (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι

theorem hq_glob_over_trueSetup (c : NarrowClassGroup F) :
    q_glob_trueSetup P p 𝔫 c ≫ (yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫).ι ≫
        yTrueBaseμ (mkTrueSetup P p 𝔫).G 𝔫 =
      (fam_trueSetup P p 𝔫 c).sY ≫ Spec.map (CommRingCat.ofHom (mkTrueSetup P p 𝔫).G.ιO) := by
  let U := mkTrueSetup P p 𝔫
  let o := orbitIdxOfClass 𝔫 c
  let q := orbitQOfClass 𝔫 c
  have hinv : (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv ≫
      (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι ≫ (yTrueAbelianOpenμ U.G 𝔫).ι =
      (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).ι ≫ yTrueιμ U.G 𝔫 o q := by
    rw [← yTrueSubOpenIsoμ_hom_comp U.G 𝔫 ⟨o, q⟩, Iso.inv_hom_id_assoc]
  have hbase : yTrueιμ U.G 𝔫 o q ≫ yTrueBaseμ U.G 𝔫 = yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o) :=
    yTrueιOfField_base U.G 𝔫 (orbitFieldFamμ U.G 𝔫) o q
  change yOrbComplexProj U.G 𝔫 o ≫ (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv ≫
      (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι ≫ (yTrueAbelianOpenμ U.G 𝔫).ι ≫ yTrueBaseμ U.G 𝔫 =
    yOrbComplexBase U.G 𝔫 o ≫ Spec.map (CommRingCat.ofHom U.G.ιO)
  rw [← Category.assoc (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι, ← Category.assoc (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv,
    hinv, Category.assoc, hbase]
  exact yOrbComplexProj_over U.G 𝔫 o

def pullback_globalHodgeLine_eqToHom {U₀ : Scheme.{0}}
    {c₁ c₂ : NarrowClassGroup F} (hc : c₁ = c₂)
    (u : U₀ ⟶ ((mkTrueSetup P p 𝔫).G.X c₁).U_ab.toScheme) :
    let U := mkTrueSetup P p 𝔫
    let g := Module.finrank ℚ F
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c₁)).toOver.hom := (U.G.X c₁).relDim
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c₂)).toOver.hom := (U.G.X c₂).relDim
    (InvertibleSheaf.pullback u).obj
        (globalHodgeLine (U.G.X c₁).U_ab.toScheme (rmAbelianScheme (U.G.X c₁)) g) ≅
      (InvertibleSheaf.pullback (u ≫ eqToHom (congrArg (fun c' ↦ (U.G.X c').U_ab.toScheme) hc))).obj
        (globalHodgeLine (U.G.X c₂).U_ab.toScheme (rmAbelianScheme (U.G.X c₂)) g) := by
  subst hc
  exact eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj _) (Category.comp_id u).symm)

/-- Shared cross-component Hodge line bundle iso on `(yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme`. -/
def classCrossIso (c : NarrowClassGroup F) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q := orbitQOfClass 𝔫 c
    let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ q; let g := Module.finrank ℚ F
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c_j)).toOver.hom := (U.G.X c_j).relDim
    haveI : SmoothOfRelativeDimension g ((rmAbelianScheme (U.G.X c_j)).baseChange (orbToAbelian U.G 𝔫 o (1, q))).toOver.hom :=
      smooth_baseChange _ g _
    globalHodgeLine (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme
        ((rmAbelianScheme (U.G.X c_j)).baseChange (orbToAbelian U.G 𝔫 o (1, q))) g ≅
      orbitω₀ U o := by
  let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q := orbitQOfClass 𝔫 c
  let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ q
  letI := U.G.instFin1 c₀; letI := U.G.instFin2 c₀
  letI : Fintype (RMLevelIndex (P.t c_j) (U.G.e c_j) (U.G.r c₀ * U.G.r c₀ * 1)) := U.G.instFin1 c_j
  letI : Fintype (RMLevelIndex (P.t c_j) (U.G.e c_j) (U.G.r c₀ ^ U.G.i c_j * (U.G.r c₀ * U.G.r c₀ * 1))) :=
    U.G.instFin2 c_j
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI := orbitFuncFieldAlg U c₀
  exact crossOrbitHodgeIsoSpec (hr3 := U.G.hr3 c₀) (U.G.hpad c₀) (U.G.isUnit_card_base c₀)
    (U.G.isUnit_card_base c_j) (U.G.X c₀) (U.G.X c_j)
    (specFunctionFieldIso (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme)
    (orbToAbelian₀ U o) (orbToAbelian U.G 𝔫 o (1, q)) (yOrbTauμ U.G 𝔫 c₀)
    (classCrossMat_mem_GL2Plus P p 𝔫 c) (classCrossIdeal_ne_bot P p 𝔫 c)
    (isUnit_absNorm_classCrossIdeal P p 𝔫 c ((yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yOrbBaseμ U.G 𝔫 c₀))
    (classCrossMat_lat P p 𝔫 c) (orbToAbelian₀_genericPt U o) (by
      rw [orbitGenericComplexPt_eq U c₀, yOrbAbelianPtμ_comp_orbToAbelian, classCrossMat_smul])

/-- Orbit-level Hodge bundle identification on `(yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme` for class `c`,
including the `Ideal.absNorm (classCrossIdeal P p 𝔫 c)` normalization factor. -/
def eω_orb_trueSetup (c : NarrowClassGroup F) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q := orbitQOfClass 𝔫 c
    let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ q; let g := Module.finrank ℚ F
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c_j)).toOver.hom := (U.G.X c_j).relDim
    (InvertibleSheaf.pullback ((yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv ≫
        (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι)).obj (trueCoverGluedHodgeSheaf P p 𝔫) ≅
      (InvertibleSheaf.pullback (orbToAbelian U.G 𝔫 o (1, q))).obj
        (globalHodgeLine (U.G.X c_j).U_ab.toScheme (rmAbelianScheme (U.G.X c_j)) g) := by
  let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q := orbitQOfClass 𝔫 c
  let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ q; let g := Module.finrank ℚ F
  haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c_j)).toOver.hom := (U.G.X c_j).relDim
  haveI : SmoothOfRelativeDimension g ((rmAbelianScheme (U.G.X c_j)).baseChange (orbToAbelian U.G 𝔫 o (1, q))).toOver.hom :=
    smooth_baseChange _ g _
  let W := (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme
  let e_glue := mkTrueCoverGluedPullbackIsoExplicitBundle
    (yTrueSubOpenμ U.G 𝔫) (pairwise_disjoint_yTrueSubOpenμ U.G 𝔫) (iSup_yTrueSubOpenμ U.G 𝔫)
    (fun o' ↦ (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o')).toScheme)
    (yTrueSubOpenIsoμ U.G 𝔫) (orbitω₀ U) o q
  let u_𝔞 : Γ(W, ⊤)ˣ :=
    (isUnit_absNorm_classCrossIdeal P p 𝔫 c ((yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yOrbBaseμ U.G 𝔫 c₀)).unit
  exact e_glue ≪≫ globalSectionsSmulIso (orbitω₀ U o) u_𝔞 ≪≫ (classCrossIso P p 𝔫 c).symm ≪≫
    (globalHodgeLineBaseChangeIso (orbToAbelian U.G 𝔫 o (1, q)) (rmAbelianScheme (U.G.X c_j)) g).symm

/-- Explicit Hodge bundle identification `eω_glob` for `GlobalComplexHodgeEvalData`. -/
def eω_glob_trueSetup (c : NarrowClassGroup F) :
    (InvertibleSheaf.pullback ((fam_trueSetup P p 𝔫 c).U.ι ≫ q_glob_trueSetup P p 𝔫 c)).obj
        (trueCoverGluedHodgeSheaf P p 𝔫) ≅
      (InvertibleSheaf.pullback (fam_trueSetup P p 𝔫 c).p_U).obj
        (globalHodgeLine (fam_trueSetup P p 𝔫 c).S (fam_trueSetup P p 𝔫 c).A
          (fam_trueSetup P p 𝔫 c).g) := by
  let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q := orbitQOfClass 𝔫 c
  let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ q; let g := Module.finrank ℚ F
  haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c_j)).toOver.hom := (U.G.X c_j).relDim
  haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c)).toOver.hom := (U.G.X c).relDim
  let f_top : (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).toScheme ⟶ (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme :=
    (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι ≫ yOrbComplexProj U.G 𝔫 o
  let e1 : (InvertibleSheaf.pullback ((fam_trueSetup P p 𝔫 c).U.ι ≫ q_glob_trueSetup P p 𝔫 c)).obj
        (trueCoverGluedHodgeSheaf P p 𝔫) ≅
      (InvertibleSheaf.pullback f_top).obj
        ((InvertibleSheaf.pullback ((yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv ≫
          (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι)).obj (trueCoverGluedHodgeSheaf P p 𝔫)) :=
    eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj _) (by
      change (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι ≫ yOrbComplexProj U.G 𝔫 o ≫
          (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι =
        f_top ≫ (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι
      simp only [f_top, Category.assoc])) ≪≫
      (InvertibleSheaf.pullbackComp f_top _).symm.app (trueCoverGluedHodgeSheaf P p 𝔫)
  have hp_eq : (f_top ≫ orbToAbelian U.G 𝔫 o (1, q)) ≫
      eqToHom (congrArg (fun c' ↦ (U.G.X c').U_ab.toScheme) (orbitClass_orbitIdx_orbitQ 𝔫 c)) =
      classPU P p 𝔫 c := by simp only [f_top, classPU, Category.assoc]; rfl
  exact e1 ≪≫ (InvertibleSheaf.pullback f_top).mapIso (eω_orb_trueSetup P p 𝔫 c) ≪≫
    (InvertibleSheaf.pullbackComp f_top (orbToAbelian U.G 𝔫 o (1, q))).app
      (globalHodgeLine (U.G.X c_j).U_ab.toScheme (rmAbelianScheme (U.G.X c_j)) g) ≪≫
    pullback_globalHodgeLine_eqToHom P p 𝔫 (orbitClass_orbitIdx_orbitQ 𝔫 c)
      (f_top ≫ orbToAbelian U.G 𝔫 o (1, q)) ≪≫
    eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
      (globalHodgeLine (U.G.X c).U_ab.toScheme (rmAbelianScheme (U.G.X c)) g)) hp_eq)

end ComplexMapConstructions

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
