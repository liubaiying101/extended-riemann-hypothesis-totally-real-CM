module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrameInput
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalSectionsPullback
import Mathlib.Tactic.HaveI

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] instAlgebra_O'_extRing instAlgebra_R'_bdryExtRing

lemma cuspBdryEquiv_symm_eq_uScale_symm {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {R' : Type} [CommRing R'] [IsNoetherianRing R']
    (B : S7BaseChangeInput p 𝔫 R') (r : Fin B.m)
    (uScale : ℕ → C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R' ≃ₗ[R'] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R')
    (hu1 : ∀ q g x, uScale q (diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 R' g x) =
      diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 R' g (uScale q x))
    (hu2 : ∀ q a x, uScale q (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp a) x) =
      cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp a) (uScale q x))
    (q : ℕ) (y : Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ cuspSkyscraperSheaf B.iBdry (B.M_bdry r), ⊤))
    (w : C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R')
    (hw : ((cuspBdryEquiv B r (fun _ ↦ LinearEquiv.refl R' _)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) q).symm y).1 = w.1) :
    ((cuspBdryEquiv B r uScale hu1 hu2 q).symm y).1 = ((uScale q).symm w).1 := by
  have h1 := cuspBdryEquivExplicit_symm_apply r B.iBdry B.ℒ B.htrivBdry
    (B.eM_bdry r) B.σ_cusp (B.heM_bdry_A r) uScale hu2 q y
  have h2 := cuspBdryEquivExplicit_symm_apply r B.iBdry B.ℒ B.htrivBdry
    (B.eM_bdry r) B.σ_cusp (B.heM_bdry_A r)
    (fun _ ↦ LinearEquiv.refl R' _) (fun _ _ _ ↦ rfl) q y
  have hw' : B.eM_bdry r ((tilde.isoTop _).inv (((sectionsFunctor ⊤).map
      ((tensorPowPushforwardIso B.iBdry B.ℒ B.htrivBdry.some q).hom.app _)).hom y)) = w :=
    Subtype.ext (h2.symm.trans hw)
  change ((cuspBdryEquivExplicit r B.iBdry B.ℒ B.htrivBdry
    (B.eM_bdry r) B.σ_cusp (B.heM_bdry_A r) uScale hu2 q).symm y).1 = _
  rw [h1, hw']

lemma cuspBdryEquiv_tmul_induction {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {O R' : Type} [CommRing O] [CommRing R'] [IsNoetherianRing R'] [Algebra O R']
    (B : S7BaseChangeInput p 𝔫 R') (r : Fin B.m)
    (uScale : ℕ → C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R' ≃ₗ[R'] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R')
    (hu1 : ∀ q g x, uScale q (diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 R' g x) =
      diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 R' g (uScale q x))
    (hu2 : ∀ q a x, uScale q (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp a) x) =
      cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp a) (uScale q x))
    (q : ℕ) {M_O M_R : Type*} [AddCommGroup M_O] [Module O M_O] [AddCommGroup M_R]
    (e : R' ⊗[O] M_O → M_R) (he_add : ∀ x y, e (x + y) = e x + e y)
    (φ_hom : M_R → ↑Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ cuspSkyscraperSheaf B.iBdry (B.M_bdry r), ⊤))
    (hφ_add : ∀ x y, φ_hom (e x + e y) = φ_hom (e x) + φ_hom (e y))
    (bM : R' ⊗[O] M_O →ₗ[R'] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R')
    (hbase : ∀ (c₀ : R') (s₀ : M_O),
      ((cuspBdryEquiv B r uScale hu1 hu2 q).symm (φ_hom (e (c₀ ⊗ₜ[O] s₀)))).1 =
        (bM (c₀ ⊗ₜ[O] s₀)).1)
    (u : R' ⊗[O] M_O) :
    ((cuspBdryEquiv B r uScale hu1 hu2 q).symm (φ_hom (e u))).1 = (bM u).1 := by
  let eBdry := cuspBdryEquiv B r uScale hu1 hu2 q
  induction u using TensorProduct.inductionOn with
  | tmul c₀ s₀ => exact hbase c₀ s₀
  | add x y hx hy =>
    have h1 : (eBdry.symm (φ_hom (e (x + y)))).1 =
        (eBdry.symm (φ_hom (e x) + φ_hom (e y))).1 := by
      rw [he_add, hφ_add]
    have h2 : (eBdry.symm (φ_hom (e x) + φ_hom (e y))).1 =
        (eBdry.symm (φ_hom (e x))).1 + (eBdry.symm (φ_hom (e y))).1 :=
      congrArg Subtype.val (eBdry.symm.map_add (φ_hom (e x)) (φ_hom (e y)))
    exact (h1.trans h2).trans ((congrArg₂ (· + ·) hx hy).trans
      (congrArg Subtype.val (bM.map_add x y)).symm)

lemma uNormOfFrame_K1 {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {D : S7OLevelBoundaryData P L Q} (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin D.hodge.m) (g w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hw : w ∈ K1 𝔫) :
    uNormOfFrame F_an R hpos r (g * w) = uNormOfFrame F_an R hpos r g :=
  uNormOfBdryAlgUnit_K1 _ _ g w hw

lemma uNormOfFrame_borel {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {D : S7OLevelBoundaryData P L Q} (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin D.hodge.m) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (b : GL (Fin 2) F) (hb : b ∈ BorelPlus F) :
    uNormOfFrame F_an R hpos r (diagEmb b * g) = uNormOfFrame F_an R hpos r g :=
  uNormOfBdryAlgUnit_borel _ _ g b hb

lemma uNormOfFrame_dia {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {D : S7OLevelBoundaryData P L Q} (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin D.hodge.m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    uNormOfFrame F_an R hpos r (g * scalarGL (primeToIdele 𝔫 𝔞)) = uNormOfFrame F_an R hpos r g :=
  uNormOfBdryAlgUnit_dia _ _ 𝔞 g

lemma uScaleFrame_symm_pointwise {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (q : ℕ) (r : Fin D.hodge.m)
    (hu1 : ∀ g w, w ∈ K1 𝔫 →
      uNormOfFrame F_an R hpos r (g * w) ^ q = uNormOfFrame F_an R hpos r g ^ q)
    (hu2 : ∀ g b, b ∈ BorelPlus F →
      uNormOfFrame F_an R hpos r (diagEmb b * g) ^ q = uNormOfFrame F_an R hpos r g ^ q)
    (φ : C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 (extRing L.E R)) :
    let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
    ((cuspUnitMulEquiv (fun g ↦ uNormOfFrame F_an R hpos r g ^ q) hu1 hu2).symm
      (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp ((bdryTrivUnit D R hpos F_an.htrivO).1 ^ q))
        φ)).1 = φ.1 := by
  intro B
  have hunit := cuspUnitMulEquiv_uNormOfBdryAlgUnit (2 * r.1 + 1 : ℤ) B
    (bdryTrivUnit D R hpos F_an.htrivO) q φ
  exact congrArg Subtype.val ((cuspUnitMulEquiv (fun g ↦ uNormOfFrame F_an R hpos r g ^ q) hu1 hu2).symm_apply_eq.mpr hunit.symm)

theorem bdry_comp_pullback_eq_section {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (q : ℕ) (r : Fin D.hodge.m)
    (uScale : ℕ → C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 (extRing L.E R) ≃ₗ[extRing L.E R]
      C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 (extRing L.E R))
    (hu1 : ∀ q' g x, uScale q' (diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 (extRing L.E R) g x) =
      diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 (extRing L.E R) g (uScale q' x))
    (hu2 : ∀ q' a x,
      let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
      uScale q' (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp a) x) =
        cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp a) (uScale q' x))
    (hunit : ∀ φ : C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 (extRing L.E R),
      let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
      ((uScale q).symm (cuspPointwiseAct (2 * r.1 + 1 : ℤ)
        (B.σ_cusp ((bdryTrivUnit D R hpos F_an.htrivO).1 ^ q)) φ)).1 = φ.1)
    (s : let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
      ↑Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤)) :
    let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
    ((cuspBdryEquiv B r uScale hu1 hu2 q).symm
      (((sectionsFunctor ⊤).map
        ((tensorLeft (TauCeti.tensorPow B.ℒ q).obj).map (B.φ r))).hom s)).1 =
      (letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
       letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
         Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
       bdryEvalTensorMap D F_an R hpos q r ((hodgeSectionsPullbackEquiv D R hpos q r).symm s)).1 := by
  intro B
  let R' := extRing L.E R
  let : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  let : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  let e := hodgeSectionsPullbackEquiv D R hpos q r
  let φ_hom := (((sectionsFunctor ⊤).map
      ((tensorLeft (TauCeti.tensorPow B.ℒ q).obj).map (B.φ r))).hom)
  conv_lhs => rw [← e.apply_symm_apply s]
  refine cuspBdryEquiv_tmul_induction B r uScale hu1 hu2 q
    e (fun x y ↦ e.map_add x y) φ_hom (fun x y ↦ φ_hom.map_add (e x) (e y))
    (bdryEvalTensorMap D F_an R hpos q r) (fun c₀ s₀ ↦ ?_) (e.symm s)
  let w : C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R' :=
    cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp ((bdryTrivUnit D R hpos F_an.htrivO).1 ^ q))
      (c₀ • C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap L.E.O' R')
        (bdryEvalO D hpos F_an.htrivO q r s₀))
  have hcompat := cuspBdryEquiv_comp_φ_compat D R hpos F_an.htrivO q r c₀ s₀
  have hsub := cuspBdryEquiv_symm_eq_uScale_symm B r uScale hu1 hu2 q _ w hcompat
  have hu := hunit (c₀ • C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap L.E.O' R')
    (bdryEvalO D hpos F_an.htrivO q r s₀))
  have hbM : (bdryEvalTensorMap D F_an R hpos q r (c₀ ⊗ₜ[L.E.O'] s₀)).1 =
      (c₀ • C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap L.E.O' R')
        (bdryEvalO D hpos F_an.htrivO q r s₀)).1 :=
    congrArg Subtype.val (bdryEvalTensorMap_tmul D F_an R hpos q r c₀ s₀)
  exact (hsub.trans hu).trans hbM.symm

end Lib.HilbertModularForms.Silliman.ConstTerm
