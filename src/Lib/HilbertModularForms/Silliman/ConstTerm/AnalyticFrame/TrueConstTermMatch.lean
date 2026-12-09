module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.NormalizedBdryTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.AutCTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.AnalyticFrameBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.AnalyticFrameEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSectionsPullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.TateConstTermNorm
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Constant-Term Match `hconstTerm_cusp` via `htate_norm_constTermMap_bOnly`

1. `bdryEvalO_diamond`: `NarrowRayClassGroup 𝔫`-equivariance of `bdryEvalO D hpos htrivO q r`.
2. `mem_C_pkSpace_map`: ring-hom pushforward `φO ∘ v.1 ∈ C_pkSpace p k 𝔫 ℂ`.
3. `hconstTerm_cusp_of_orbitRep`: reduces `hconstTerm_cusp` on all of `GL₂(𝔸ᶠ)` for any
   `S7OLevelBoundaryData P L Q` to orbit representatives `g₀ = cuspRepToGL pkg.P' (pkg.rep q_orb)`
   using `htate_norm_constTermMap_bOnly`, `constTermMap_diamond`, `anOOfLift_dia`,
   `bdryEvalO_diamond`, and `eq_of_C_pkSpace_of_cuspRep` (all `p`, including `p = 2`).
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
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame

/-! ### 1. `NarrowRayClassGroup 𝔫`-Equivariance of `bdryEvalO` & `C_pkSpace` Pushforward -/

section BdryEvalDiamond

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Ring-hom pushforward preserves `C_pkSpace p k 𝔫`. -/
theorem mem_C_pkSpace_map {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {O S : Type} [CommRing O]
    [CommRing S] (φ : O →+* S) {v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O} (hv : v ∈ C_pkSpace p k 𝔫 O) :
    φ ∘ v ∈ C_pkSpace p k 𝔫 S := by
  refine ⟨fun g hg ↦ by simp [hv.1 g hg], fun g u hu ↦ by simp [hv.2.1 g u hu], fun g b hb ↦ ?_⟩
  simp only [Function.comp_apply, hv.2.2 g b hb, map_mul]
  congr 1
  unfold borelSign
  split_ifs <;> simp

private lemma sectionsFunctor_map_comp_apply {Y : Scheme.{0}} {M N P : Y.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (x : Γ(M, ⊤)) :
    ((sectionsFunctor ⊤).map (f ≫ g)).hom x =
      ((sectionsFunctor ⊤).map g).hom (((sectionsFunctor ⊤).map f).hom x) := by
  rw [Functor.map_comp]; rfl

private lemma pushforward_map_app_top' {Z Y : Scheme.{0}} (i : Z ⟶ Y) {M N : Z.Modules}
    (f : M ⟶ N) (x : Γ((Scheme.Modules.pushforward i).obj M, ⊤)) :
    (((sectionsFunctor ⊤).map ((Scheme.Modules.pushforward i).map f)).hom) x =
      f.app ⊤ (x : Γ(M, ⊤)) := rfl

private lemma tilde_isoTop_inv_naturality {A : Type} [CommRing A] {M N : ModuleCat A}
    (f : M ⟶ N) (y : Γ(tilde (R := .of A) M, ⊤)) :
    (tilde.isoTop (R := CommRingCat.of A) N).inv.hom
        ((((tilde.functor (CommRingCat.of A)).map f).app ⊤) y) =
      f.hom ((tilde.isoTop (R := CommRingCat.of A) M).inv.hom y) :=
  ConcreteCategory.congr_hom ((tilde.toTildeΓNatIso (R := CommRingCat.of A)).inv.naturality f) y

omit [NumberField.IsTotallyReal F] in
/-- Generic `NarrowRayClassGroup 𝔫`-equivariance of `bdryEvalO_gen` on abstract `(Y_O, i_O, σ_O)`. -/
theorem bdryEvalO_gen_diamond {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {O A_O : Type}
    [CommRing O] [CommRing A_O] [Algebra O A_O]
    {Y_O : Scheme.{0}} (s_O : Y_O ⟶ Spec (.of O))
    (ℒ_O : InvertibleSheaf Y_O) (ℰ_O : Y_O.Modules)
    (i_O : Spec (.of A_O) ⟶ Y_O) (hi_O : i_O ≫ s_O = Spec.map (CommRingCat.ofHom (algebraMap O A_O)))
    (σ_O : A_O →ₐ[O] (CuspPUnramFin p 𝔫 → O))
    (hσ_O_dia : ∀ (a : A_O) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      σ_O a ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
        σ_O a ⟨mkAdelicCusp 𝔫 g, hg⟩)
    (k : ℤ)
    (φ_O : ℰ_O ⟶ (letI := cuspBdryModule k σ_O; cuspSkyscraperSheaf i_O (C_pkSpace p k 𝔫 O)))
    (ρℰ : NarrowRayClassGroup 𝔫 →* End ℰ_O)
    (hφ_O : letI := cuspBdryModule k σ_O
      SheafEquivariant ρℰ (cuspSkyscraperAction i_O (cuspBdryDiamondAction k σ_O hσ_O_dia)) φ_O)
    (htrivO : (InvertibleSheaf.pullback i_O).obj ℒ_O ≅ InvertibleSheaf.trivial _)
    (q : ℕ) (g : NarrowRayClassGroup 𝔫)
    (s₀ : Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤)) :
    bdryEvalO_gen s_O ℒ_O ℰ_O i_O hi_O σ_O k φ_O htrivO q
        (sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow ℒ_O q).obj ρℰ) g s₀) =
      diamondCuspAction p k 𝔫 O g (bdryEvalO_gen s_O ℒ_O ℰ_O i_O hi_O σ_O k φ_O htrivO q s₀) := by
  let _ := cuspBdryModule k σ_O
  let M_O := ModuleCat.of A_O (C_pkSpace p k 𝔫 O)
  let N := tilde (R := .of A_O) M_O
  let φ_O' : ℰ_O ⟶ (Scheme.Modules.pushforward i_O).obj N := φ_O
  let fM : M_O ⟶ M_O := ModuleCat.ofHom (cuspBdryDiamondAction k σ_O hσ_O_dia g)
  let fN : N ⟶ N := (tilde.functor (CommRingCat.of A_O)).map fM
  let fE : ℰ_O ⟶ ℰ_O := (ρℰ g).asHom
  have h1 : (tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map fE ≫
        (tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map φ_O' =
      (tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map φ_O' ≫
        (tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map
          ((Scheme.Modules.pushforward i_O).map fN) := by
    have hφg : fE ≫ φ_O' = φ_O' ≫ (Scheme.Modules.pushforward i_O).map fN := hφ_O g
    rw [← Functor.map_comp, ← Functor.map_comp, hφg]
  let ψ := (tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map φ_O' ≫
    (tensorPowPushforwardIso i_O ℒ_O htrivO q).hom.app N
  have hcomp : (tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map fE ≫ ψ =
      ψ ≫ (Scheme.Modules.pushforward i_O).map fN := by
    dsimp only [ψ]
    rw [← Category.assoc, h1, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) ((tensorPowPushforwardIso i_O ℒ_O htrivO q).hom.naturality fN)
  have hfun : ((sectionsFunctor ⊤).map ψ).hom
        (((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map fE)).hom s₀) =
      ((sectionsFunctor ⊤).map ((Scheme.Modules.pushforward i_O).map fN)).hom
        (((sectionsFunctor ⊤).map ψ).hom s₀) :=
    (sectionsFunctor_map_comp_apply ((tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map fE) ψ s₀).symm.trans
      ((congrArg (fun mor ↦ ((sectionsFunctor ⊤).map mor).hom s₀) hcomp).trans
        (sectionsFunctor_map_comp_apply ψ ((Scheme.Modules.pushforward i_O).map fN) s₀))
  have hsec_eq : (((sectionsFunctor ⊤).map ψ).hom
        (((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map fE)).hom s₀) : Γ(N, ⊤)) =
      (fN.app ⊤) (((sectionsFunctor ⊤).map ψ).hom s₀ : Γ(N, ⊤)) :=
    hfun.trans (pushforward_map_app_top' i_O fN _)
  have hev : ∀ x : Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤),
      bdryEvalO_gen s_O ℒ_O ℰ_O i_O hi_O σ_O k φ_O htrivO q x =
        (tilde.isoTop (R := CommRingCat.of A_O) M_O).inv.hom (((sectionsFunctor ⊤).map ψ).hom x) :=
    fun _ ↦ rfl
  rw [hev, hev]
  exact (congrArg (tilde.isoTop (R := CommRingCat.of A_O) M_O).inv.hom hsec_eq).trans
    (tilde_isoTop_inv_naturality fM _)

private lemma bdryEvalO_eq_gen {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (hpos : HPosProp F p 𝔫)
    (htrivO : (InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _)
    (q : ℕ) (r : Fin D.hodge.m) :
    bdryEvalO D hpos htrivO q r =
      @bdryEvalO_gen F _ _ p 𝔫 L.E.O' D.closedBoundary.A_O _ _ _
        (quotient L.σY') Q.sBase Q.ℒ_even (D.hodge.ℰ_O r) D.closedBoundary.iBdry_O
        D.closedBoundary.hiBdry_O D.closedBoundary.σ_O (2 * r.1 + 1 : ℤ)
        (D.cuspMap.φ_O hpos r) htrivO q := rfl

private lemma bdryEvalO_CB_diamond {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of L.E.O') ⟶ quotient L.σY')}
    (CB : S7ClosedBoundaryO L.E.O' Q.sBase p 𝔫 sec) (H : S7HodgeSheafOData L Q)
    (CM : S7CuspMapOInput CB H) (hpos : HPosProp F p 𝔫)
    (htrivO : (InvertibleSheaf.pullback CB.iBdry_O).obj Q.ℒ_even ≅ InvertibleSheaf.trivial _)
    (q : ℕ) (r : Fin H.m) (g : NarrowRayClassGroup 𝔫)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤)) :
    (@bdryEvalO_gen F _ _ p 𝔫 L.E.O' CB.A_O _ _ _ (quotient L.σY') Q.sBase Q.ℒ_even (H.ℰ_O r)
        CB.iBdry_O CB.hiBdry_O CB.σ_O (2 * r.1 + 1 : ℤ) (CM.φ_O hpos r) htrivO q)
        (sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow Q.ℒ_even q).obj (H.ρℰ_O r)) g s₀) =
      diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 L.E.O' g
        ((@bdryEvalO_gen F _ _ p 𝔫 L.E.O' CB.A_O _ _ _ (quotient L.σY') Q.sBase Q.ℒ_even (H.ℰ_O r)
          CB.iBdry_O CB.hiBdry_O CB.σ_O (2 * r.1 + 1 : ℤ) (CM.φ_O hpos r) htrivO q) s₀) :=
  @bdryEvalO_gen_diamond F _ _ p 𝔫 L.E.O' CB.A_O _ _ _ (quotient L.σY') Q.sBase Q.ℒ_even (H.ℰ_O r)
    CB.iBdry_O CB.hiBdry_O CB.σ_O CB.hσ_O_dia (2 * r.1 + 1 : ℤ)
    (CM.φ_O hpos r) (H.ρℰ_O r) (CM.hφ_O hpos r) htrivO q g s₀

/-- **`NarrowRayClassGroup 𝔫`-Equivariance of `bdryEvalO`.** -/
theorem bdryEvalO_diamond {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (hpos : HPosProp F p 𝔫)
    (htrivO : (InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _)
    (q : ℕ) (r : Fin D.hodge.m) (g : NarrowRayClassGroup 𝔫)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)) :
    bdryEvalO D hpos htrivO q r
        (sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow Q.ℒ_even q).obj (D.hodge.ρℰ_O r)) g s₀) =
      diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 L.E.O' g (bdryEvalO D hpos htrivO q r s₀) := by
  rw [bdryEvalO_eq_gen]
  exact bdryEvalO_CB_diamond D.closedBoundary D.hodge D.cuspMap hpos htrivO q r g s₀

end BdryEvalDiamond

/-! ### 2. `hconstTerm_cusp` via `htate_norm_constTermMap_bOnly` & `G_dia`-Orbit Propagation -/

section ConstTermMatch

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime]

/-- **`D` Main Theorem (`hconstTerm_cusp_of_orbitRep`):** proves `hconstTerm_cusp` on ALL of
`GL₂(𝔸ᶠ)` for any `S7OLevelBoundaryData P L Q` from ONLY orbit-representative matches at
`g₀ = cuspRepToGL pkg.P' (pkg.rep q_orb)`, using `htate_norm_constTermMap_bOnly`,
`constTermMap_diamond`, `anOOfLift_dia`, `bdryEvalO_diamond`, and `eq_of_C_pkSpace_of_cuspRep`. -/
theorem hconstTerm_cusp_of_orbitRep (hg : 2 ≤ Module.finrank ℚ F) {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (pkg : PrimeToPCuspPackage F p 𝔫)
    (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY')
    (eℒ : (InvertibleSheaf.pullback (hodgeOpenProj D.hodge)).obj Q.ℒ_even ≅
      TauCeti.tensorPow D.hodge.ω (2 * D.hodge.m))
    (heℒ : LinearizationEquiv
      (pureDeckLinearization (restrictAction L.σY' D.hodge.hU'_inv)
        (hodgeOpenProj D.hodge) (hodgeOpenProj_inv D.hodge) Q.ℒ_even.obj)
      (D.hodge.linω.tensorPow (2 * D.hodge.m)) eℒ.hom.hom)
    (hpos : HPosProp F p 𝔫)
    (htrivO₀ : (InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _)
    {φO : L.E.O' →+* ℂ} (C : ComplexHodgeEvalData P L Q D.hodge φO)
    (q : ℕ) (r : Fin D.hodge.m)
    (tateCT : Quotient (cuspDiaSetoid p 𝔫) →
      Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) → L.E.O')
    (hraw_orb : ∀ (q_orb : Quotient (cuspDiaSetoid p 𝔫))
      (s : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)),
      normFactor pkg.P' (2 * (D.hodge.m * q + r.1) + 1 : ℤ) (pkg.rep q_orb).cl *
          rawConstTerm 𝔫 (ofComponents P (2 * (D.hodge.m * q + r.1) + 1 : ℤ) 𝔫
            (anOOfLift D.hodge hπ_over eℒ C q r s))
            (cuspRepToGL pkg.P' (pkg.rep q_orb)) =
        φO (tateCT q_orb s))
    (hbdry_orb : ∀ (q_orb : Quotient (cuspDiaSetoid p 𝔫))
      (s : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)),
      (bdryEvalO D hpos htrivO₀ q r s).1 (cuspRepToGL pkg.P' (pkg.rep q_orb)) =
        (tateBOnlyBaseU₀ pkg (2 * r.1 + 1) L.E.O' (Quotient.out q_orb) : L.E.O') *
          tateCT q_orb s)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)) :
    constTermMap P p (2 * (D.hodge.m * q + r.1) + 1 : ℤ) 𝔫
        (ofComponents P (2 * (D.hodge.m * q + r.1) + 1 : ℤ) 𝔫
          (anOOfLift D.hodge hπ_over eℒ C q r s₀)) =
      φO ∘ (cuspPointwiseAct (2 * r.1 + 1 : ℤ)
        (fun c ↦ ((tateBOnlyU₀ pkg D.hodge.m L.E.O' c : L.E.O'ˣ) : L.E.O') ^ q)
        (bdryEvalO D hpos htrivO₀ q r s₀)).1 := by
  let k : ℤ := 2 * (D.hodge.m * q + r.1) + 1
  let uStep : CuspPUnramFin p 𝔫 → L.E.O' :=
    fun c ↦ ((tateBOnlyU₀ pkg D.hodge.m L.E.O' c : L.E.O'ˣ) : L.E.O') ^ q
  let actSec (g : NarrowRayClassGroup 𝔫)
      (s : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)) :=
    sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow Q.ℒ_even q).obj (D.hodge.ρℰ_O r)) g s
  let F_mod (s : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)) : AdelicFn F :=
    ofComponents P k 𝔫 (anOOfLift D.hodge hπ_over eℒ C q r s)
  have hF_mod : ∀ s, F_mod s ∈ ModularForms k (K1 𝔫) := fun s ↦
    ofComponents_mem_ModularForms P
      (anOOfLift_gamma D.hodge hπ_over eℒ heℒ C q r s)
      (anOOfLift_holo D.hodge hπ_over eℒ C q r s)
      fun c ↦ koecher_isBigO_slash_of_Gamma hg P (anOOfLift_holo D.hodge hπ_over eℒ C q r s c)
        (anOOfLift_gamma D.hodge hπ_over eℒ heℒ C q r s c)
  have hF_dia (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (s) :
      diamond 𝔫 𝔞 (F_mod s) = F_mod (actSec (rayClassMk (narrowRayModulus 𝔫) 𝔞) s) :=
    anOOfLift_dia D.hodge hπ_over eℒ heℒ C q r s 𝔞
  let LHS (s : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)) :=
    constTermMap P p k 𝔫 (F_mod s)
  let RHS (s : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)) :
      GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ :=
    φO ∘ (cuspPointwiseAct (2 * r.1 + 1 : ℤ) uStep (bdryEvalO D hpos htrivO₀ q r s)).1
  have hLHS_mem : ∀ s, LHS s ∈ C_pkSpace p k 𝔫 ℂ := fun s ↦ constTermMap_mem_C_pkSpace P p (hF_mod s)
  have hRHS_mem : ∀ s, RHS s ∈ C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 ℂ := fun s ↦
    mem_C_pkSpace_map φO (cuspPointwiseAct (2 * r.1 + 1 : ℤ) uStep (bdryEvalO D hpos htrivO₀ q r s)).2
  have heq_of_cusp : ∀ c : CuspPUnramFin p 𝔫,
      (∀ s, ∃ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], mkAdelicCusp 𝔫 g = c.1 ∧ LHS s g = RHS s g) →
      ∀ (s : _) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]), mkAdelicCusp 𝔫 g = c.1 → LHS s g = RHS s g := by
    intro c hEx s g hg; obtain ⟨g₁, hg₁, heq₁⟩ := hEx s
    obtain ⟨b, hb, u, hu, hmul⟩ := Quotient.exact (hg.trans hg₁.symm).symm
    have hsign : borelSign k ℂ b = borelSign (2 * r.1 + 1 : ℤ) ℂ b := by
      unfold borelSign
      simp only [show Even k ↔ Even (2 * (r.1 : ℤ) + 1) by simp only [Int.even_iff]; omega]
    rw [hmul, (hLHS_mem s).2.1 _ u hu, (hRHS_mem s).2.1 _ u hu,
      (hLHS_mem s).2.2 _ b hb, (hRHS_mem s).2.2 _ b hb, hsign, heq₁]
  have hLHS_dia (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (s) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
      LHS s (g * scalarGL (primeToIdele 𝔫 𝔞)) = LHS (actSec (rayClassMk (narrowRayModulus 𝔫) 𝔞) s) g := by
    have h1 := congrFun (constTermMap_diamond P p 𝔞 (hF_mod s)) g
    rw [hF_dia 𝔞 s] at h1; exact h1.symm
  have hRHS_dia (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (s) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
      RHS s (g * scalarGL (primeToIdele 𝔫 𝔞)) = RHS (actSec (rayClassMk (narrowRayModulus 𝔫) 𝔞) s) g := by
    by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
    · have hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫 :=
        (mem_CuspPUnram_mul_scalarGL_iff p 𝔫 (primeToIdele 𝔫 𝔞) g).mpr hg
      have hu_eq : uStep ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
          uStep ⟨mkAdelicCusp 𝔫 g, hg⟩ := by
        have hrel : (cuspDiaSetoid p 𝔫).r ⟨mkAdelicCusp 𝔫 g, hg⟩
            ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ :=
          Relation.EqvGen.rel _ _ ⟨𝔞, g, rfl, rfl⟩
        exact congrArg (fun u : L.E.O'ˣ ↦ (u : L.E.O') ^ q)
          (trueCuspBdryUnit_diaSetoid pkg D.hodge.m L.E.O' hrel).symm
      have hbd := congrFun (congrArg Subtype.val
        (bdryEvalO_diamond D hpos htrivO₀ q r (rayClassMk (narrowRayModulus 𝔫) 𝔞) s)) g
      rw [diamondCuspAction_rayClassMk] at hbd
      change (bdryEvalO D hpos htrivO₀ q r (actSec (rayClassMk (narrowRayModulus 𝔫) 𝔞) s)).1 g =
        (bdryEvalO D hpos htrivO₀ q r s).1 (g * scalarGL (primeToIdele 𝔫 𝔞)) at hbd
      change φO (if h : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫
          then uStep ⟨_, h⟩ * (bdryEvalO D hpos htrivO₀ q r s).1 (g * scalarGL (primeToIdele 𝔫 𝔞))
          else 0) =
        φO (if h : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
          then uStep ⟨_, h⟩ * (bdryEvalO D hpos htrivO₀ q r (actSec _ s)).1 g else 0)
      simp only [hg, hg', ↓reduceDIte, hu_eq, hbd]
    · have hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∉ CuspPUnram p 𝔫 :=
        mt (mem_CuspPUnram_mul_scalarGL_iff p 𝔫 (primeToIdele 𝔫 𝔞) g).mp hg
      rw [(hRHS_mem s).1 _ hg', (hRHS_mem _).1 _ hg]
  have hbase_orb (q_orb : Quotient (cuspDiaSetoid p 𝔫)) :
      ∀ s, LHS s (cuspRepToGL pkg.P' (pkg.rep q_orb)) =
        RHS s (cuspRepToGL pkg.P' (pkg.rep q_orb)) := by
    intro s
    let c₀ := Quotient.out q_orb
    let 𝒜 := pkg.rep q_orb
    let g₀ := cuspRepToGL pkg.P' 𝒜
    have hq_c₀ : (⟦c₀⟧ : Quotient (cuspDiaSetoid p 𝔫)) = q_orb := Quotient.out_eq q_orb
    have hmem_g₀ : mkAdelicCusp 𝔫 g₀ ∈ CuspPUnram p 𝔫 := by
      change 𝒜.toCusp pkg.P' 𝔫 ∈ CuspPUnram p 𝔫
      rw [pkg.hrep_cusp q_orb]; exact c₀.2
    have hmk_g₀ : (⟨mkAdelicCusp 𝔫 g₀, hmem_g₀⟩ : CuspPUnramFin p 𝔫) = c₀ :=
      Subtype.ext (pkg.hrep_cusp q_orb)
    have hk_eq : k = 2 * (D.hodge.m : ℤ) * q + ((2 * r.1 + 1 : ℕ) : ℤ) := by
      dsimp only [k]; push_cast; ring
    have hf' : F_mod s ∈ ModularForms (2 * (D.hodge.m : ℤ) * q + ((2 * r.1 + 1 : ℕ) : ℤ)) (K1 𝔫) :=
      hk_eq ▸ hF_mod s
    have hnorm := htate_norm_constTermMap_bOnly (P := P) (O := L.E.O') pkg φO D.hodge.m q
      (2 * r.1 + 1) hf' c₀
    dsimp only at hnorm; rw [hq_c₀] at hnorm
    have hLHS_eq : LHS s g₀ =
        φO ((tateBOnlyU₀ pkg D.hodge.m L.E.O' c₀ ^ q : L.E.O'ˣ) : L.E.O') *
          φO ((tateBOnlyBaseU₀ pkg (2 * r.1 + 1) L.E.O' c₀ : L.E.O'ˣ) : L.E.O') *
          (normFactor pkg.P' k 𝒜.cl * rawConstTerm 𝔫 (F_mod s) g₀) := by
      simpa only [LHS, ← hk_eq] using hnorm
    rw [hLHS_eq, hraw_orb q_orb s]
    have hRHS_eq : RHS s g₀ = φO (uStep c₀ * (bdryEvalO D hpos htrivO₀ q r s).1 g₀) := by
      change φO (if h : mkAdelicCusp 𝔫 g₀ ∈ CuspPUnram p 𝔫
          then uStep ⟨mkAdelicCusp 𝔫 g₀, h⟩ * (bdryEvalO D hpos htrivO₀ q r s).1 g₀ else 0) = _
      simp only [hmem_g₀, ↓reduceDIte, hmk_g₀]
    rw [hRHS_eq, hbdry_orb q_orb s]
    simp only [uStep, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_assoc]; rfl
  have hstep_prop : ∀ {c₁ c₂ : CuspPUnramFin p 𝔫}, (cuspDiaSetoid p 𝔫).r c₁ c₂ →
      ((∀ s g, mkAdelicCusp 𝔫 g = c₁.1 → LHS s g = RHS s g) ↔
        (∀ s g, mkAdelicCusp 𝔫 g = c₂.1 → LHS s g = RHS s g)) := by
    intro c₁ c₂ hrel; change Relation.EqvGen (cuspDiaStep p 𝔫) c₁ c₂ at hrel
    induction hrel with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | rel x y hxy =>
      rcases hxy with ⟨𝔞, g₁, hx, hy⟩
      refine ⟨fun hx_all ↦ heq_of_cusp y fun s ↦ ⟨g₁ * scalarGL (primeToIdele 𝔫 𝔞), hy.symm, by
          rw [hLHS_dia 𝔞 s g₁, hRHS_dia 𝔞 s g₁]; exact hx_all _ g₁ hx.symm⟩,
        fun hy_all ↦ ?_⟩
      obtain ⟨𝔞_inv, h𝔞_inv⟩ := rayClassMk_surjective (narrowRayModulus 𝔫)
        (rayClassMk (narrowRayModulus 𝔫) 𝔞)⁻¹
      refine heq_of_cusp x fun s ↦ ⟨g₁, hx.symm, ?_⟩
      have hact_cancel : actSec (rayClassMk (narrowRayModulus 𝔫) 𝔞)
          (actSec (rayClassMk (narrowRayModulus 𝔫) 𝔞_inv) s) = s := by
        dsimp only [actSec]
        change ((sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow Q.ℒ_even q).obj
            (D.hodge.ρℰ_O r)) (rayClassMk (narrowRayModulus 𝔫) 𝔞) *
          sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow Q.ℒ_even q).obj
            (D.hodge.ρℰ_O r)) (rayClassMk (narrowRayModulus 𝔫) 𝔞_inv))) s = s
        rw [← map_mul, h𝔞_inv, mul_inv_cancel, map_one]; rfl
      have h1 := hy_all (actSec (rayClassMk (narrowRayModulus 𝔫) 𝔞_inv) s)
        (g₁ * scalarGL (primeToIdele 𝔫 𝔞)) hy.symm
      rw [hLHS_dia 𝔞 _ g₁, hRHS_dia 𝔞 _ g₁, hact_cancel] at h1; exact h1
  refine eq_of_C_pkSpace_of_cuspRep (by simp only [k, Int.even_iff]; omega)
    (hLHS_mem s₀) (hRHS_mem s₀) fun c ↦ ?_
  have hc_all := (hstep_prop (Quotient.exact (Quotient.out_eq (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))))).mp
    (heq_of_cusp (Quotient.out ⟦c⟧) fun s ↦
      ⟨cuspRepToGL pkg.P' (pkg.rep ⟦c⟧), pkg.hrep_cusp ⟦c⟧, hbase_orb ⟦c⟧ s⟩)
  exact ⟨c.1.out, Quotient.out_eq c.1, hc_all s₀ c.1.out (Quotient.out_eq c.1)⟩

end ConstTermMatch

end Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
