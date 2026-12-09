module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ConstTermTraceDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeomInput
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormBundlePullbackBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OddWeightEquivSurj
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitSegreQuotient
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
import Lib.HilbertModularForms.Silliman.ConstTerm.NormBundlePullback
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Proof of `RouteCppConstTermLiftProp` (`g ≥ 2`) from `S7GeomInput`

Assembles the odd-weight constant-term lifting proof (without assuming `|Γ̃| ∈ O_unrˣ`):
1. `S7LevelCoverInput.exists_quotient_and_normPullback`: applies `OrbitSegreQuotient` and
   `NormBundlePullback` to produce `Y_base := Y'/G`, finite `π`, ample `ℒ_base`, and the exact
   norm-bundle pullback identity.
2. `nonempty_oddLiftData_of_s7GeomInput`: constructs `RouteCppOddLiftData` over `R' := extRing E R`
   using `CuspBoundarySheaf` and `CompletedStalkSplitO`.
3. `routeCppConstTermLift_of_s7GeomInput`: proves the odd-weight constant-term lifting statement
   for any `p, F, P, 𝔫, R, ψ₀` (including `p = 2`, trivial `R`, and arbitrary finite flat reduced
   `ℤ_[p]`-algebras `R`) from `S7GeomInput p F P 𝔫` via
   `CuspStabilizerInvariants.norm_pos_of_isAdmissibleWeight_odd`,
   `OddWeightEquivSurj.exists_odd_constTermLift_of_oddLiftData`, and
   `ConstTermTraceDescent.exists_constTermLift_descent_of_extRing`.
4. `routeCppConstTermLiftProp_of_geomInput_and_rankOne`: proves `RouteCppConstTermLiftProp` from
   `S7GeomInput` (`1 < finrank ℚ F`) plus the `[F : ℚ] = 1` Hilbert modular curve case.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory MvPolynomial NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
  Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section LevelCoverQuotient

attribute [local instance] MvPolynomial.gradedAlgebra funLeftMulAction

/-- From `S7LevelCoverInput`, automatically produces the finite-group quotient `Y_base = Y'/G`,
finite projection `π`, finite descended `qDesc`, ample norm bundle `ℒ_base`, and the exact
norm-bundle pullback identity (NO `|G| ∈ E.O'ˣ`). -/
theorem S7LevelCoverInput.exists_quotient_and_normPullback
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {𝔫 : (Ideal (𝓞 F))⁰} (L : S7LevelCoverInput p F 𝔫) :
    ∃ (vg : GradedVeroneseData L.E.O' (L.G → L.σ) L.G)
      (hσ : HasInvariantAffineCover L.σY')
      (qDesc : quotient L.σY' ⟶ Proj (homogeneousSubmodule vg.T L.E.O')),
      IsReduced (quotient L.σY') ∧
      IsFinite (projection L.σY' hσ) ∧
      IsFinite qDesc ∧
      letI := vg.fintypeT
      let ℒ_base : InvertibleSheaf (quotient L.σY') :=
        (InvertibleSheaf.pullback (qDesc ≫ (projSpaceProdSpecIsoProjMvPoly L.E.O' vg.T).inv ≫
          Limits.prod.fst)).obj (projSpaceTwistingSheafOne vg.T)
      LineBundleClass.pullback (projection L.σY' hσ) (LineBundleClass.mk ℒ_base) =
        (∏ g : L.G, LineBundleClass.pullback ((L.σY' g⁻¹).asIso.hom ≫ L.f_theta)
          (LineBundleClass.mk (mvProjTwistingOne L.E.O' L.σ))) ^ vg.D := by
  classical
  obtain ⟨vg, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    exists_quotient_ample_bundle_and_projSym L.E.O' L.G L.σ L.σY' L.hσY'_over L.f_theta L.hf_over
  let ν := orbitSegreHom L.E.O' L.G L.σ L.σY' L.hσY'_over L.f_theta L.hf_over
  have hν_eq := orbitSegreHom_equivariant L.E.O' L.G L.σ L.σY' L.hσY'_over L.f_theta L.hf_over
  have : IsFinite ν := isFinite_orbitSegreHom L.E.O' L.G L.σ L.σY' L.hσY'_over L.f_theta L.hf_over
  let _ := vg.fintypeT
  let hσ := hasInvariantAffineCover_of_veronese L.E.O' (L.G → L.σ) L.G L.σY' vg ν hν_eq
  let qDesc := quotProjDesc L.E.O' (L.G → L.σ) L.G L.σY' vg ν hν_eq
  have hcomm : projection L.σY' hσ ≫ qDesc = ν ≫ projToVeronese L.E.O' (L.G → L.σ) L.G vg :=
    projection_quotProjDesc L.E.O' (L.G → L.σ) L.G L.σY' vg ν hν_eq
  have hfin_π : IsFinite (projection L.σY' hσ) := by
    have : IsFinite (projection L.σY' hσ ≫ qDesc) := by rw [hcomm]; infer_instance
    exact IsFinite.of_comp (projection L.σY' hσ) qDesc
  exact ⟨vg, hσ, qDesc, isReduced_quotient L.G L.σY' hσ, hfin_π, inferInstance,
    pullback_projection_ℒ_base_eq L.E.O' L.G L.σ L.σY' L.hσY'_over L.f_theta L.hf_over vg⟩

end LevelCoverQuotient

section OddLiftAssembly

/-- Transport of twisted sheaf sections across equal index pairs `(q₁, r₁) = (q₂, r₂)`. -/
def secTransport {Y : Scheme.{0}} (ℒ : InvertibleSheaf Y) {m : ℕ} (ℰ : Fin m → Y.Modules)
    {q₁ q₂ : ℕ} {r₁ r₂ : Fin m} (hq : q₁ = q₂) (hr : r₁ = r₂) :
    Γ((TauCeti.tensorPow ℒ q₁).obj ⊗ ℰ r₁, ⊤) ≃ₗ[Γ(Y, ⊤)]
      Γ((TauCeti.tensorPow ℒ q₂).obj ⊗ ℰ r₂, ⊤) := by
  subst hq; subst hr; exact LinearEquiv.refl _ _

/-- `secTransport` commutes with `sectionsAction`. -/
lemma secTransport_sectionsAction {Y : Scheme.{0}} {G : Type*} [Monoid G]
    (ℒ : InvertibleSheaf Y) {m : ℕ} (ℰ : Fin m → Y.Modules)
    (ρℰ : ∀ r, G →* CategoryTheory.End (ℰ r))
    {q₁ q₂ : ℕ} {r₁ r₂ : Fin m} (hq : q₁ = q₂) (hr : r₁ = r₂) (g : G)
    (x : Γ((TauCeti.tensorPow ℒ q₁).obj ⊗ ℰ r₁, ⊤)) :
    secTransport ℒ ℰ hq hr (sectionsAction ⊤ (tensorLeftAction _ (ρℰ r₁)) g x) =
      sectionsAction ⊤ (tensorLeftAction _ (ρℰ r₂)) g (secTransport ℒ ℰ hq hr x) := by
  subst hq; subst hr; rfl

private lemma hcomm_helper {Y : Scheme.{0}} (ℒ : InvertibleSheaf Y) {m : ℕ}
    (ℰ 𝒬 : Fin m → Y.Modules) (φ : ∀ r, ℰ r ⟶ 𝒬 r)
    (B_sp : ℕ → Type) [∀ k, AddCommGroup (B_sp k)] [∀ k, Module Γ(Y, ⊤) (B_sp k)]
    (eB : ∀ (q : ℕ) (r : Fin m),
      B_sp (2 * (m * q + r.1) + 1) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ 𝒬 r, ⊤))
    (eEq : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → B_sp k₁ ≃ₗ[Γ(Y, ⊤)] B_sp k₂)
    (heEq_refl : ∀ {k : ℕ} (h : k = k) (y : B_sp k), eEq h y = y)
    {q₁ q₂ : ℕ} {r₁ r₂ : Fin m} (hq : q₁ = q₂) (hr : r₁ = r₂)
    (hkeq : 2 * (m * q₁ + r₁.1) + 1 = 2 * (m * q₂ + r₂.1) + 1)
    (x : Γ((TauCeti.tensorPow ℒ q₁).obj ⊗ ℰ r₁, ⊤)) :
    eB q₂ r₂ (eEq hkeq ((eB q₁ r₁).symm
      (((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ q₁).obj).map (φ r₁))).hom x))) =
      ((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ q₂).obj).map (φ r₂))).hom
        (secTransport ℒ ℰ hq hr x) := by
  subst hq; subst hr
  rw [heEq_refl]
  erw [(eB q₁ r₁).apply_symm_apply]
  rfl

/-- Construct `RouteCppOddLiftData` over `R' := extRing inp.levelCover.E R` from `S7GeomInput`. -/
theorem nonempty_oddLiftData_of_s7GeomInput {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [NumberField F] [NumberField.IsTotallyReal F] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    (inp : S7GeomInput p F P 𝔫)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ) :
    let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
      ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
    let ψ' : NarrowRayClassGroup 𝔫 →* (extRing inp.levelCover.E R)ˣ :=
      (Units.map (algebraMap R (extRing inp.levelCover.E R)).toMonoidHom).comp ψ
    Nonempty (RouteCppOddLiftData p P 𝔫 (extRing inp.levelCover.E R) ψ') := by
  let E := inp.levelCover.E
  let R' := extRing E R
  let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
    ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
  let ψ' : NarrowRayClassGroup 𝔫 →* R'ˣ :=
    (Units.map (algebraMap R R').toMonoidHom).comp ψ
  let B := inp.baseChange R hpos
  let AB := inp.analyticBridge R hpos ψ₀
  let _ : ∀ k : ℤ, Module Γ(B.Y, ⊤) (C_pkSpace p k 𝔫 R') :=
    fun k ↦ cuspGlobalModule k B.iBdry B.σ_cusp
  let ρB_fn (k : ℕ) : NarrowRayClassGroup 𝔫 →* Module.End Γ(B.Y, ⊤) (C_pkSpace p (k : ℤ) 𝔫 R') :=
    { toFun := fun g ↦
        { toFun := diamondCuspAction p (k : ℤ) 𝔫 R' g
          map_add' := map_add _
          map_smul' := fun a x ↦
            (cuspPointwiseAct_diamond (k : ℤ) (B.σ_cusp (iBdryGlobalToA B.iBdry a))
              (B.hσ_cusp_dia (iBdryGlobalToA B.iBdry a)) g x).symm }
      map_one' := by ext x; simp
      map_mul' := fun g₁ g₂ ↦ by
        apply LinearMap.ext; intro x
        change diamondCuspAction p (k : ℤ) 𝔫 R' (g₁ * g₂) x =
          diamondCuspAction p (k : ℤ) 𝔫 R' g₁ (diamondCuspAction p (k : ℤ) 𝔫 R' g₂ x)
        rw [map_mul]; rfl }
  let eB_qr (q : ℕ) (r : Fin B.m) :
      C_pkSpace p (2 * (B.m * q + r.1) + 1 : ℤ) 𝔫 R' ≃ₗ[Γ(B.Y, ⊤)]
        Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ cuspSkyscraperSheaf B.iBdry (B.M_bdry r), ⊤) :=
    cuspBdryEquiv B r (AB.uScale r) (AB.huScale_eq r) (AB.huScale_A r) q
  have heB_qr (q : ℕ) (r : Fin B.m) :
      IsEquivariant (ρB_fn (2 * (B.m * q + r.1) + 1))
        (sectionsAction ⊤ (tensorLeftAction _ (cuspSkyscraperAction B.iBdry (B.ρM_bdry r))))
        (eB_qr q r).toLinearMap :=
    cuspBdryEquivExplicit_equivariant r B.iBdry B.ℒ B.htrivBdry
      (B.ρM_bdry r) (B.eM_bdry r) (B.heM_bdry r) B.σ_cusp B.hσ_cusp_dia
      (B.heM_bdry_A r) (AB.uScale r) (AB.huScale_eq r) (AB.huScale_A r) q
  let A_fn (k : ℕ) : Type :=
    Γ((TauCeti.tensorPow B.ℒ ((k / 2) / B.m)).obj ⊗
      B.ℰ ⟨(k / 2) % B.m, Nat.mod_lt _ B.hm⟩, ⊤)
  let ρA_fn (k : ℕ) : NarrowRayClassGroup 𝔫 →* Module.End Γ(B.Y, ⊤) (A_fn k) :=
    sectionsAction ⊤ (tensorLeftAction _ (B.ρℰ ⟨(k / 2) % B.m, Nat.mod_lt _ B.hm⟩))
  have hodd_cast (k : ℕ) (hk : k % 2 = 1) :
      2 * (B.m * ((k / 2) / B.m) + (k / 2) % B.m) + 1 = k := by
    have h1 := Nat.div_add_mod (k / 2) B.m
    omega
  let eCpkEq {k₁ k₂ : ℕ} (h : k₁ = k₂) :
      C_pkSpace p (k₁ : ℤ) 𝔫 R' ≃ₗ[Γ(B.Y, ⊤)] C_pkSpace p (k₂ : ℤ) 𝔫 R' :=
    { LinearEquiv.ofEq _ _ (congrArg (fun k : ℕ ↦ C_pkSpace p (k : ℤ) 𝔫 R') h) with
      map_smul' := fun a x ↦ Subtype.ext <| by subst h; rfl }
  let res_fn (k : ℕ) : A_fn k →ₗ[Γ(B.Y, ⊤)] C_pkSpace p (k : ℤ) 𝔫 R' :=
    if hk : k % 2 = 1 then
      let q := (k / 2) / B.m
      let r : Fin B.m := ⟨(k / 2) % B.m, Nat.mod_lt _ B.hm⟩
      (eCpkEq (hodd_cast k hk)).toLinearMap ∘ₗ (eB_qr q r).symm.toLinearMap ∘ₗ
        ((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow B.ℒ q).obj).map (B.φ r))).hom
    else 0
  have hres_fn (k : ℕ) : IsEquivariant (ρA_fn k) (ρB_fn k) (res_fn k) := by
    intro g
    obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) g
    dsimp only [res_fn]
    split_ifs with hk
    · let q := (k / 2) / B.m
      let r : Fin B.m := ⟨(k / 2) % B.m, Nat.mod_lt _ B.hm⟩
      apply LinearMap.ext; intro s
      have hφ_sec := LinearMap.congr_fun
        (sections_isEquivariant ⊤ (tensorLeft_sheafEquivariant (TauCeti.tensorPow B.ℒ q).obj
          (B.hφ r)) (rayClassMk (narrowRayModulus 𝔫) 𝔞)) s
      have heB_symm : ∀ y, (eB_qr q r).symm
          (sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow B.ℒ q).obj
            (cuspSkyscraperAction B.iBdry (B.ρM_bdry r)))
            (rayClassMk (narrowRayModulus 𝔫) 𝔞) y) =
          ρB_fn (2 * (B.m * q + r.1) + 1) (rayClassMk (narrowRayModulus 𝔫) 𝔞)
            ((eB_qr q r).symm y) := fun y ↦
        (eB_qr q r).injective <| by
          have h := LinearMap.congr_fun (heB_qr q r (rayClassMk (narrowRayModulus 𝔫) 𝔞))
            ((eB_qr q r).symm y)
          rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            (eB_qr q r).apply_symm_apply] at h
          exact ((eB_qr q r).apply_symm_apply _).trans h.symm
      have h_lhs : (eB_qr q r).symm (((sectionsFunctor ⊤).map
            ((tensorLeft (TauCeti.tensorPow B.ℒ q).obj).map (B.φ r))).hom
            (ρA_fn k (rayClassMk (narrowRayModulus 𝔫) 𝔞) s)) =
          ρB_fn (2 * (B.m * q + r.1) + 1) (rayClassMk (narrowRayModulus 𝔫) 𝔞)
            ((eB_qr q r).symm (((sectionsFunctor ⊤).map
              ((tensorLeft (TauCeti.tensorPow B.ℒ q).obj).map (B.φ r))).hom s)) :=
        (congrArg (eB_qr q r).symm hφ_sec).trans (heB_symm _)
      apply Subtype.ext
      change ((eB_qr q r).symm (((sectionsFunctor ⊤).map
        ((tensorLeft (TauCeti.tensorPow B.ℒ q).obj).map (B.φ r))).hom
        (ρA_fn k (rayClassMk (narrowRayModulus 𝔫) 𝔞) s))).1 =
        (diamondCuspAction p (k : ℤ) 𝔫 R' (rayClassMk (narrowRayModulus 𝔫) 𝔞)
          ((eCpkEq (hodd_cast k hk)) ((eB_qr q r).symm (((sectionsFunctor ⊤).map
            ((tensorLeft (TauCeti.tensorPow B.ℒ q).obj).map (B.φ r))).hom s)))).1
      rw [h_lhs]
      change (diamondCuspAction p (2 * (B.m * q + r.1) + 1 : ℤ) 𝔫 R'
        (rayClassMk (narrowRayModulus 𝔫) 𝔞) _).1 = _
      rw [diamondCuspAction_rayClassMk, diamondCuspAction_rayClassMk]
      rfl
    · apply LinearMap.ext; intro _; simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
  have hqr_eq (q : ℕ) (r : Fin B.m) :
      (2 * (B.m * q + r.1) + 1) % 2 = 1 ∧
      ((2 * (B.m * q + r.1) + 1) / 2) / B.m = q ∧
      ((2 * (B.m * q + r.1) + 1) / 2) % B.m = r.1 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [show (2 * (B.m * q + r.1) + 1) / 2 = B.m * q + r.1 by omega,
        Nat.mul_add_div B.hm, Nat.div_eq_of_lt r.2, add_zero]
    · rw [show (2 * (B.m * q + r.1) + 1) / 2 = B.m * q + r.1 by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  let eA_qr (q : ℕ) (r : Fin B.m) :
      A_fn (2 * (B.m * q + r.1) + 1) ≃ₗ[Γ(B.Y, ⊤)]
        Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤) :=
    secTransport B.ℒ B.ℰ (hqr_eq q r).2.1 (Fin.ext (hqr_eq q r).2.2)
  let qExpA_fn (k : ℕ) (a : A_fn k) : QExpansion F R' :=
    AB.qExpSec ((k / 2) / B.m) ⟨(k / 2) % B.m, Nat.mod_lt _ B.hm⟩ a
  have hMB_ft : ∀ r : Fin B.m,
      (tilde (R := .of B.A_bdry) (ModuleCat.of B.A_bdry (B.M_bdry r))).IsFiniteType :=
    fun r ↦ @ModuleCat.isFiniteType_tilde (.of B.A_bdry) _ (B.instFinMB r)
  refine ⟨{
    M := B.M
    Y := B.Y
    j := B.j
    eR' := B.eR'
    ℒ := B.ℒ
    d := B.d
    hd := B.hd
    hℒ := B.hℒ
    Z := Spec (.of B.A_bdry)
    iBdry := B.iBdry
    m := B.m
    hm := B.hm
    A := A_fn
    B := fun k ↦ C_pkSpace p (k : ℤ) 𝔫 R'
    ρA := ρA_fn
    ρB := ρB_fn
    res := res_fn
    hres := hres_fn
    ℰ := B.ℰ
    MBdry := fun r ↦ tilde (R := .of B.A_bdry) (ModuleCat.of B.A_bdry (B.M_bdry r))
    instQcohMBdry := fun _ ↦ inferInstance
    instFTMBdry := hMB_ft
    ρℰ := B.ρℰ
    ρMBdry := fun r ↦ tildeAction (B.ρM_bdry r)
    φ := B.φ
    hφ := B.hφ
    hsplit_cusp := fun r y hy ↦ inp.cuspSplit R hpos r y hy
    eA := eA_qr
    eB := eB_qr
    heA := fun q r g ↦ LinearMap.ext fun x ↦
      secTransport_sectionsAction B.ℒ B.ℰ B.ρℰ (hqr_eq q r).2.1 (Fin.ext (hqr_eq q r).2.2) g x
    heB := heB_qr
    hcomm := fun q r ↦ by
      have h := hqr_eq q r
      apply LinearMap.ext; intro x
      change eB_qr q r (res_fn (2 * (B.m * q + r.1) + 1) x) = _
      dsimp only [res_fn, eA_qr]
      simp only [h.1, ↓reduceDIte]
      exact hcomm_helper B.ℒ B.ℰ (fun i ↦ cuspSkyscraperSheaf B.iBdry (B.M_bdry i)) B.φ
        (fun k ↦ C_pkSpace p (k : ℤ) 𝔫 R') eB_qr (fun h' ↦ eCpkEq h')
        (fun _ _ ↦ rfl) h.2.1 (Fin.ext h.2.2) (hodd_cast _ h.1) x
    qExpA := qExpA_fn
    hqExpA_mem := fun k a hk2 hk ha_eig ↦ by
      let q := (k / 2) / B.m
      let r : Fin B.m := ⟨(k / 2) % B.m, Nat.mod_lt _ B.hm⟩
      have hkeqN : 2 * (B.m * q + r.1) + 1 = k := hodd_cast k hk
      have hkeq : (2 * (B.m * q + r.1) + 1 : ℤ) = (k : ℤ) := by exact_mod_cast hkeqN
      rw [← hkeq]
      exact AB.hqExpSec_mem q r a (hkeqN.symm ▸ hk2) ha_eig
    eB_cusp := fun _ ↦ Equiv.refl _
    eB_smul := fun k c b ↦ by
      change cuspPointwiseAct (k : ℤ) (B.σ_cusp (iBdryGlobalToA B.iBdry (B.eR' c))) b = c • b
      have hc : iBdryGlobalToA B.iBdry (B.eR' c) = algebraMap R' B.A_bdry c := by
        change (Scheme.ΓSpecIso (.of B.A_bdry)).hom (B.iBdry.appTop (B.eR' c)) = _
        rw [B.h_eR'_iBdry c]
        exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of B.A_bdry)).inv_hom_id _
      rw [hc, AlgHom.commutes, (cuspPointwiseAct (F := F) (p := p) (𝔫 := 𝔫) (k : ℤ)).commutes c]; rfl
    eB_diamond := fun _ 𝔞 b ↦ diamondCuspAction_rayClassMk 𝔞 b
    hcompat := fun k a hk2 hk ha_eig φ' f hf hq ↦ by
      let q := (k / 2) / B.m
      let r : Fin B.m := ⟨(k / 2) % B.m, Nat.mod_lt _ B.hm⟩
      have hkeqN : 2 * (B.m * q + r.1) + 1 = k := hodd_cast k hk
      have hkeq : (2 * (B.m * q + r.1) + 1 : ℤ) = (k : ℤ) := by exact_mod_cast hkeqN
      have hcomp := AB.hconstSec q r a (hkeqN.symm ▸ hk2) ha_eig φ' f (by rwa [hkeq]) (by rwa [hkeq])
      have hlhs : constTermMap P p (k : ℤ) 𝔫 f =
          constTermMap P p (2 * (B.m * q + r.1) + 1 : ℤ) 𝔫 f := by rw [hkeq]
      rw [hlhs, hcomp]
      dsimp only [res_fn]
      simp only [hk, ↓reduceDIte]
      rfl }⟩

end OddLiftAssembly

section MainTheorem

/-- **Main S7 Part 1 Theorem (`g ≥ 2` odd-weight constant-term lifting from `S7GeomInput`):**
for ANY prime `p` (including `p = 2`), totally real `F`, polarization `P`, level `𝔫`, finite flat
reduced `ℤ_[p]`-algebra `R`, and character `ψ₀` on `NarrowRayClassGroup (pPartIdeal p 𝔫)`,
`S7GeomInput p F P 𝔫` implies the full `RouteCppConstTermLiftProp` conclusion for `(p, F, P, 𝔫, R, ψ₀)`. -/
theorem routeCppConstTermLift_of_s7GeomInput
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (inp : S7GeomInput p F P 𝔫)
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ) :
    ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
      IsAdmissibleWeight p k 𝔫 R →
      let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
        ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
      ∀ (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R), v ∈ C_pkChar p k 𝔫 R ψ →
        ∃ G_k ∈ formsOverChar P k 𝔫 R ψ,
          ∀ (φ : R →+* ℂ) (f : AdelicFn F),
            f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
            qExp P k f = QExpansion.map φ G_k →
            constTermMap P p k 𝔫 f = φ ∘ v := by
  by_cases hnt : Nontrivial R
  · by_cases hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
        0 < Algebra.norm ℚ ((u : 𝓞 F) : F)
    · let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
        ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
      refine exists_constTermLift_descent_of_extRing inp.levelCover.E P 𝔫 R ψ ?_
      obtain ⟨D⟩ := nonempty_oddLiftData_of_s7GeomInput inp R hpos ψ₀
      obtain ⟨K₀, hK₀⟩ := exists_odd_constTermLift_of_oddLiftData D
      exact ⟨K₀, fun k hk hkodd _ v' hv' ↦ hK₀ k hk hkodd v' hv'⟩
    · refine ⟨0, fun k _ hkodd hadm ↦ absurd (norm_pos_of_isAdmissibleWeight_odd hkodd 𝔫 hadm) hpos⟩
  · have hsub : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨0, fun k _ _ _ v _ ↦ ⟨0, (formsOverChar P k 𝔫 R _).zero_mem, fun φ _ _ _ ↦ ?_⟩⟩
    have h01 : (0 : ℂ) = 1 := by
      rw [← map_zero φ, ← map_one φ, Subsingleton.elim (0 : R) 1]
    exact absurd h01 zero_ne_one

/-- Full `RouteCppConstTermLiftProp` assembled from `S7GeomInput` (`1 < finrank ℚ F`) plus the
rank-1 (`F = ℚ`) curve case (`rc-s4`). -/
theorem routeCppConstTermLiftProp_of_geomInput_and_rankOne
    (hge2 : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰),
      PrimeToPSquarefreeProp F p 𝔫 → 1 < Module.finrank ℚ F → Nonempty (S7GeomInput p F P 𝔫))
    (hrank1 : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
      (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ),
      Module.finrank ℚ F = 1 →
      ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
        IsAdmissibleWeight p k 𝔫 R →
        let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
          ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
        ∀ (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R), v ∈ C_pkChar p k 𝔫 R ψ →
          ∃ G_k ∈ formsOverChar P k 𝔫 R ψ,
            ∀ (φ : R →+* ℂ) (f : AdelicFn F),
              f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
              qExp P k f = QExpansion.map φ G_k →
              constTermMap P p k 𝔫 f = φ ∘ v) :
    RouteCppConstTermLiftProp := by
  intro p _ F _ _ _ P 𝔫 hsqf R _ _ _ _ _ ψ₀
  have h1 : 1 ≤ Module.finrank ℚ F := Nat.succ_le_iff.mpr Module.finrank_pos
  rcases eq_or_lt_of_le h1 with h1 | h2
  · exact hrank1 p P 𝔫 R ψ₀ h1.symm
  · exact routeCppConstTermLift_of_s7GeomInput P 𝔫 (hge2 p P 𝔫 hsqf h2).some R ψ₀

end MainTheorem

end Lib.HilbertModularForms.Silliman.ConstTerm
