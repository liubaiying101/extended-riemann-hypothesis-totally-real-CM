module

public import Lib.HilbertModularForms.Geometry.Engine.CuspSkyscraperSheaf
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspPointwiseAct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-!
# Cusp Boundary Skyscraper Sheaf `𝒬_r` and Unit-Scaled `C_pkSpace` Identification

Constructs the boundary skyscraper sheaf `𝒬 := (iBdry)_* (M^~)` supported on `Spec A ↪ Y_base`
for a boundary `A`-module `M ≃ₗ[R] C_pkSpace p (2*r+1) 𝔫 R` carrying the diamond action, and
proves:
1. `cuspSkyscraper_isQuasicoherent_and_isFiniteType`: `𝒬` is quasi-coherent and finite-type.
2. `exists_equivariant_eB_with_unitScale`: given `iBdry^* ℒ ≅ 𝒪_Z` and a `G_dia`-equivariant
   automorphism family `uScale : ℕ → C_pkSpace p (2*r+1) 𝔫 R ≃ₗ[R] C_pkSpace p (2*r+1) 𝔫 R`
   (absorbing the cusp unit factor `u(c')^q ∈ O_unrˣ` from `Norm(φ_K)`), produces `Γ(Y, ⊤)`-linear
   `NarrowRayClassGroup 𝔫`-equivariant equivalences
   `eB q : C_pkSpace p (2*(m*q+r)+1) 𝔫 R ≃ₗ[Γ(Y, ⊤)] Γ(ℒ^{⊗ q} ⊗ 𝒬, ⊤)`
   compatible with `diamondCusp` and `R`-scalar action (`eB_smul`, `eB_diamond`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields Lib.HilbertModularForms
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section CuspBoundary

variable {F : Type} [Field F] [NumberField F]

/-- Boundary skyscraper sheaf `𝒬 := (iBdry)_* (M^~)` on `Y` along `iBdry : Spec (.of A) ⟶ Y`. -/
def cuspSkyscraperSheaf {A : Type} [CommRing A] {Y : Scheme.{0}}
    (iBdry : Spec (.of A) ⟶ Y) (M : Type) [AddCommGroup M] [Module A M] : Y.Modules :=
  (pushforward iBdry).obj (tilde (R := .of A) (ModuleCat.of A M))

/-- `NarrowRayClassGroup 𝔫`-action on `cuspSkyscraperSheaf iBdry M` induced by `ρM`. -/
def cuspSkyscraperAction {A : Type} [CommRing A] {Y : Scheme.{0}}
    (iBdry : Spec (.of A) ⟶ Y) {M : Type} [AddCommGroup M] [Module A M]
    {G : Type*} [Monoid G] (ρM : G →* Module.End A M) :
    G →* CategoryTheory.End (cuspSkyscraperSheaf iBdry M) :=
  pushforwardAction iBdry (tildeAction ρM)

/-- `cuspSkyscraperSheaf iBdry M` is quasi-coherent and finite-type whenever `Y` is locally
Noetherian, `A` is Noetherian, `iBdry` is a closed immersion, and `M` is finite over `A`. -/
theorem cuspSkyscraper_isQuasicoherent_and_isFiniteType
    {A : Type} [CommRing A] [IsNoetherianRing A] {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    (iBdry : Spec (.of A) ⟶ Y) [IsClosedImmersion iBdry]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    (cuspSkyscraperSheaf iBdry M).IsQuasicoherent ∧ (cuspSkyscraperSheaf iBdry M).IsFiniteType := by
  have : (tilde (R := .of A) (ModuleCat.of A M)).IsFiniteType :=
    @ModuleCat.isFiniteType_tilde (.of A) _ inferInstance
  exact isQuasicoherent_and_isFiniteType_closedPushforward iBdry
    (tilde (R := .of A) (ModuleCat.of A M))

@[irreducible]
def cuspBdryEquivAux
    {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {m : ℕ} (r : Fin m)
    {R A M : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    {Y : Scheme.{0}} (iBdry : Spec (.of A) ⟶ Y)
    (eM : M ≃ₗ[R] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R)
    (σ_cusp : A →ₐ[R] (CuspPUnramFin p 𝔫 → R))
    (heM_A : ∀ (a : A) (x : M),
      eM (a • x) = cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) (eM x))
    (uScale : ℕ → C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R ≃ₗ[R] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R)
    (huScale_A : ∀ q (a : A) x,
      uScale q (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) x) =
        cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) (uScale q x))
    (q : ℕ) {Q : Y.Modules}
    (iso : (sectionsFunctor ⊤).obj ((pushforward iBdry).obj (tilde (R := .of A) (ModuleCat.of A M))) ≅
      (sectionsFunctor ⊤).obj Q) :
    letI : Module Γ(Y, ⊤) (C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R) :=
      cuspGlobalModule (2 * (m * q + r.1) + 1 : ℤ) iBdry σ_cusp
    C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R ≃ₗ[Γ(Y, ⊤)] Γ(Q, ⊤) :=
  let _ : Module Γ(Y, ⊤) (C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R) :=
    cuspGlobalModule (2 * (m * q + r.1) + 1 : ℤ) iBdry σ_cusp
  have hodd1 : ¬ Even (2 * (m * q + r.1) + 1 : ℤ) := by rintro ⟨t, ht⟩; omega
  have hodd2 : ¬ Even (2 * r.1 + 1 : ℤ) := by rintro ⟨t, ht⟩; omega
  let N := tilde (R := .of A) (ModuleCat.of A M)
  let e_top := tilde.isoTop (R := CommRingCat.of A) (ModuleCat.of A M)
  let e_odd := C_pkSpace_odd_linearEquiv p hodd1 hodd2 𝔫 R
  let e_pf_symm : Γ(N, ⊤) ≃+ Γ((pushforward iBdry).obj N, ⊤) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl }
  let e_M_top : M ≃+ Γ(N, ⊤) :=
    { toFun := e_top.hom.hom, invFun := e_top.inv.hom,
      left_inv := ConcreteCategory.congr_hom e_top.hom_inv_id,
      right_inv := ConcreteCategory.congr_hom e_top.inv_hom_id,
      map_add' := map_add e_top.hom.hom }
  let e_proj : Γ((pushforward iBdry).obj N, ⊤) ≃+ Γ(Q, ⊤) :=
    { toFun := iso.hom.hom, invFun := iso.inv.hom,
      left_inv := ConcreteCategory.congr_hom iso.hom_inv_id,
      right_inv := ConcreteCategory.congr_hom iso.inv_hom_id,
      map_add' := map_add iso.hom.hom }
  let e_all : C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R ≃+ Γ(Q, ⊤) :=
    ((e_odd.trans (uScale q)).trans eM.symm).toAddEquiv.trans
      (e_M_top.trans (e_pf_symm.trans e_proj))
  { e_all with
    map_smul' := fun a x ↦ by
      set aA : A := iBdryGlobalToA iBdry a
      have hsm : ((e_odd.trans (uScale q)).trans eM.symm) (a • x) =
          aA • ((e_odd.trans (uScale q)).trans eM.symm) x := by
        apply eM.injective
        rw [heM_A aA, LinearEquiv.trans_apply, LinearEquiv.trans_apply, eM.apply_symm_apply,
          LinearEquiv.trans_apply, LinearEquiv.trans_apply, eM.apply_symm_apply]
        change uScale q (e_odd (cuspPointwiseAct (2 * (m * q + r.1) + 1 : ℤ) (σ_cusp aA) x)) =
          cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp aA) (uScale q (e_odd x))
        rw [← huScale_A q aA (e_odd x)]; congr 1
      have hid : (Spec (.of A)).presheaf.map (⊤ : (Spec (.of A)).Opens).leTop.op = 𝟙 _ := by
        rw [show (⊤ : (Spec (.of A)).Opens).leTop.op = 𝟙 _ from Subsingleton.elim _ _]
        exact (Spec (.of A)).presheaf.map_id _
      have haA_inv : (Scheme.ΓSpecIso (.of A)).inv aA = iBdry.appTop a :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of A)).hom_inv_id (iBdry.appTop a)
      let y₀ : Γ(N, ⊤) := e_M_top (((e_odd.trans (uScale q)).trans eM.symm) x)
      have hsm' := Scheme.Modules.smul_Spec_def (M := N) (U := ⊤) aA y₀
      rw [hid, CategoryTheory.id_apply, haA_inv] at hsm'
      have hsm'' : e_M_top (((e_odd.trans (uScale q)).trans eM.symm) (a • x)) =
          iBdry.appTop a • y₀ := by
        change e_top.hom.hom (((e_odd.trans (uScale q)).trans eM.symm) (a • x)) = _
        rw [hsm, e_top.hom.hom.map_smul aA]
        exact hsm'
      dsimp only [e_all, AddEquiv.toFun_eq_coe, RingHom.id_apply]
      change iso.hom.hom (e_pf_symm (e_M_top (((e_odd.trans (uScale q)).trans eM.symm) (a • x)))) =
        a • iso.hom.hom (e_pf_symm y₀)
      rw [hsm'']
      have h_pf_sm : e_pf_symm (iBdry.appTop a • y₀) = a • e_pf_symm y₀ := rfl
      rw [h_pf_sm]
      exact iso.hom.hom.map_smul a _ }

/-- Explicit `Γ(Y, ⊤)`-linear equivalence
`C_pkSpace p (2*(m*q+r)+1) 𝔫 R ≃ₗ[Γ(Y, ⊤)] Γ(ℒ^{⊗ q} ⊗ 𝒬, ⊤)` built via
`tensorPowPushforwardIso`, `tilde.isoTop`, `eM.symm`, `uScale q`, and
`C_pkSpace_odd_linearEquiv`. -/
@[irreducible]
def cuspBdryEquivExplicit
    {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {m : ℕ} (r : Fin m) {R A M : Type} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M] {Y : Scheme.{0}}
    (iBdry : Spec (.of A) ⟶ Y) [IsClosedImmersion iBdry] (ℒ : InvertibleSheaf Y)
    (htriv : Nonempty ((InvertibleSheaf.pullback iBdry).obj ℒ ≅ InvertibleSheaf.trivial _))
    (eM : M ≃ₗ[R] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R) (σ_cusp : A →ₐ[R] (CuspPUnramFin p 𝔫 → R))
    (heM_A : ∀ (a : A) (x : M), eM (a • x) = cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) (eM x))
    (uScale : ℕ → C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R ≃ₗ[R] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R)
    (huScale_A : ∀ q (a : A) x, uScale q (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) x) =
      cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) (uScale q x)) (q : ℕ) :
    letI : Module Γ(Y, ⊤) (C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R) :=
      cuspGlobalModule (2 * (m * q + r.1) + 1 : ℤ) iBdry σ_cusp
    C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R ≃ₗ[Γ(Y, ⊤)]
      Γ((TauCeti.tensorPow ℒ q).obj ⊗ cuspSkyscraperSheaf iBdry M, ⊤) :=
  cuspBdryEquivAux r iBdry eM σ_cusp heM_A uScale huScale_A q
    ((sectionsFunctor ⊤).mapIso ((tensorPowPushforwardIso iBdry ℒ htriv.some q).symm.app
      (tilde (R := .of A) (ModuleCat.of A M))))

theorem cuspBdryEquivExplicit_symm_apply
    {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {m : ℕ} (r : Fin m) {R A M : Type} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M] {Y : Scheme.{0}}
    (iBdry : Spec (.of A) ⟶ Y) [IsClosedImmersion iBdry] (ℒ : InvertibleSheaf Y)
    (htriv : Nonempty ((InvertibleSheaf.pullback iBdry).obj ℒ ≅ InvertibleSheaf.trivial _))
    (eM : M ≃ₗ[R] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R) (σ_cusp : A →ₐ[R] (CuspPUnramFin p 𝔫 → R))
    (heM_A : ∀ (a : A) (x : M), eM (a • x) = cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) (eM x))
    (uScale : ℕ → C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R ≃ₗ[R] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R)
    (huScale_A : ∀ q (a : A) x, uScale q (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) x) =
      cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) (uScale q x))
    (q : ℕ) (y : Γ((TauCeti.tensorPow ℒ q).obj ⊗ cuspSkyscraperSheaf iBdry M, ⊤)) :
    ((cuspBdryEquivExplicit r iBdry ℒ htriv eM σ_cusp heM_A uScale huScale_A q).symm y).1 =
      ((uScale q).symm (eM ((tilde.isoTop (R := CommRingCat.of A) (ModuleCat.of A M)).inv.hom
        (((sectionsFunctor ⊤).map
          ((tensorPowPushforwardIso iBdry ℒ htriv.some q).hom.app
            (tilde (R := .of A) (ModuleCat.of A M)))).hom y)))).1 := by
  unfold cuspBdryEquivExplicit cuspBdryEquivAux
  rfl

private lemma cuspBdryEquivAux_equivariant
    {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {m : ℕ} (r : Fin m) {R A M : Type} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M] {Y : Scheme.{0}}
    (iBdry : Spec (.of A) ⟶ Y) (ℒ : InvertibleSheaf Y) (ρM : NarrowRayClassGroup 𝔫 →* Module.End A M)
    (eM : M ≃ₗ[R] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R)
    (heM : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (x : M),
      (eM (ρM (rayClassMk (narrowRayModulus 𝔫) 𝔞) x)).1 = diamondCusp 𝔫 𝔞 R (eM x).1)
    (σ_cusp : A →ₐ[R] (CuspPUnramFin p 𝔫 → R))
    (hσ_cusp_dia : ∀ (a : A) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      σ_cusp a ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ = σ_cusp a ⟨mkAdelicCusp 𝔫 g, hg⟩)
    (heM_A : ∀ (a : A) (x : M), eM (a • x) = cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) (eM x))
    (uScale : ℕ → C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R ≃ₗ[R] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R)
    (huScale_eq : ∀ q (g : NarrowRayClassGroup 𝔫) x, uScale q (diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 R g x) =
      diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 R g (uScale q x))
    (huScale_A : ∀ q (a : A) x, uScale q (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) x) =
      cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) (uScale q x)) (q : ℕ)
    (α : pushforward iBdry ⋙ tensorLeft (TauCeti.tensorPow ℒ q).obj ≅ pushforward iBdry) :
    letI : Module Γ(Y, ⊤) (C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R) :=
      cuspGlobalModule (2 * (m * q + r.1) + 1 : ℤ) iBdry σ_cusp
    let ρB : NarrowRayClassGroup 𝔫 →* Module.End Γ(Y, ⊤) (C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R) :=
      { toFun := fun g ↦
          { toFun := diamondCuspAction p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R g, map_add' := map_add _,
            map_smul' := fun a x ↦ (cuspPointwiseAct_diamond (2 * (m * q + r.1) + 1 : ℤ)
              (σ_cusp (iBdryGlobalToA iBdry a)) (hσ_cusp_dia (iBdryGlobalToA iBdry a)) g x).symm },
        map_one' := by ext x; simp,
        map_mul' := fun g₁ g₂ ↦ by
          apply LinearMap.ext; intro x
          change diamondCuspAction p _ 𝔫 R (g₁ * g₂) x = diamondCuspAction p _ 𝔫 R g₁ (diamondCuspAction p _ 𝔫 R g₂ x)
          rw [map_mul]; rfl }
    IsEquivariant ρB (sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow ℒ q).obj (cuspSkyscraperAction iBdry ρM)))
      (cuspBdryEquivAux r iBdry eM σ_cusp heM_A uScale huScale_A q
        ((sectionsFunctor ⊤).mapIso (α.symm.app (tilde (R := .of A) (ModuleCat.of A M))))).toLinearMap := by
  let _ : Module Γ(Y, ⊤) (C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R) :=
    cuspGlobalModule (2 * (m * q + r.1) + 1 : ℤ) iBdry σ_cusp
  have hodd1 : ¬ Even (2 * (m * q + r.1) + 1 : ℤ) := by rintro ⟨t, ht⟩; omega
  have hodd2 : ¬ Even (2 * r.1 + 1 : ℤ) := by rintro ⟨t, ht⟩; omega
  let N := tilde (R := .of A) (ModuleCat.of A M)
  let e_top := tilde.isoTop (R := CommRingCat.of A) (ModuleCat.of A M)
  let e_odd := C_pkSpace_odd_linearEquiv p hodd1 hodd2 𝔫 R
  have heM_eq : ∀ (g : NarrowRayClassGroup 𝔫) (y : C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R),
      eM.symm (diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 R g y) = ρM g (eM.symm y) := by
    intro g y
    obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) g
    apply eM.injective; apply Subtype.ext
    rw [eM.apply_symm_apply, diamondCuspAction_rayClassMk, heM 𝔞 (eM.symm y), eM.apply_symm_apply]
  have he₀_eq : ∀ (g : NarrowRayClassGroup 𝔫)
      (x : C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R),
      e_top.hom.hom (((e_odd.trans (uScale q)).trans eM.symm)
        (diamondCuspAction p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R g x)) =
        ((sectionsFunctor ⊤).map ((tildeAction ρM g).asHom)).hom
          (e_top.hom.hom (((e_odd.trans (uScale q)).trans eM.symm) x)) := by
    intro g x
    have h1 : ((e_odd.trans (uScale q)).trans eM.symm)
        (diamondCuspAction p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R g x) =
        ρM g (((e_odd.trans (uScale q)).trans eM.symm) x) := by
      change eM.symm (uScale q (e_odd (diamondCuspAction _ _ _ _ g x))) = _
      rw [C_pkSpace_odd_linearEquiv_diamond, huScale_eq, heM_eq]; rfl
    change e_top.hom.hom (((e_odd.trans (uScale q)).trans eM.symm)
        (diamondCuspAction _ _ _ _ g x)) =
      ((tilde.map (R := .of A) (ModuleCat.ofHom (ρM g))).val.app (.op ⊤))
        (e_top.hom.hom (((e_odd.trans (uScale q)).trans eM.symm) x))
    rw [h1]
    have h2 (m : M) : e_top.hom.hom m = tilde.toOpen (R := .of A) (ModuleCat.of A M) ⊤ m :=
      ConcreteCategory.congr_hom (tilde.isoTop_hom (R := .of A) (ModuleCat.of A M)) m
    rw [h2, h2]; exact (tilde_map_val_app_toOpen (R := .of A) (ModuleCat.ofHom (ρM g)) ⊤ _).symm
  let e_pf_symm : Γ(N, ⊤) ≃+ Γ((pushforward iBdry).obj N, ⊤) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl }
  have hα_eq : IsEquivariant (sectionsAction ⊤ (cuspSkyscraperAction iBdry ρM))
      (sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow ℒ q).obj (cuspSkyscraperAction iBdry ρM)))
      ((sectionsFunctor ⊤).map (α.symm.app N).hom).hom :=
    sections_isEquivariant
      (𝒬 := (TauCeti.tensorPow ℒ q).obj ⊗ cuspSkyscraperSheaf iBdry M)
      (ρ𝒬 := tensorLeftAction (TauCeti.tensorPow ℒ q).obj (cuspSkyscraperAction iBdry ρM)) ⊤
      fun g ↦ α.symm.hom.naturality ((tildeAction ρM g).asHom)
  intro ρB g; apply LinearMap.ext; intro x
  have h0 : e_pf_symm (e_top.hom.hom
        (((e_odd.trans (uScale q)).trans eM.symm) (diamondCuspAction _ _ _ _ g x))) =
      ((sectionsFunctor ⊤).map ((pushforward iBdry).map ((tildeAction ρM g).asHom))).hom
        (e_pf_symm (e_top.hom.hom (((e_odd.trans (uScale q)).trans eM.symm) x))) :=
    congrArg e_pf_symm (he₀_eq g x)
  unfold cuspBdryEquivAux
  change ((sectionsFunctor ⊤).map (α.symm.app N).hom).hom (e_pf_symm (e_top.hom.hom
    (((e_odd.trans (uScale q)).trans eM.symm) (diamondCuspAction _ _ _ _ g x)))) =
    sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow ℒ q).obj (cuspSkyscraperAction iBdry ρM)) g
      (((sectionsFunctor ⊤).map (α.symm.app N).hom).hom
        (e_pf_symm (e_top.hom.hom (((e_odd.trans (uScale q)).trans eM.symm) x))))
  rw [h0]
  let y : Γ((pushforward iBdry).obj N, ⊤) :=
    e_pf_symm (e_top.hom.hom (((e_odd.trans (uScale q)).trans eM.symm) x))
  exact LinearMap.congr_fun (hα_eq g) y

theorem cuspBdryEquivExplicit_equivariant
    {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {m : ℕ} (r : Fin m) {R A M : Type} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M] {Y : Scheme.{0}}
    (iBdry : Spec (.of A) ⟶ Y) [IsClosedImmersion iBdry] (ℒ : InvertibleSheaf Y)
    (htriv : Nonempty ((InvertibleSheaf.pullback iBdry).obj ℒ ≅ InvertibleSheaf.trivial _))
    (ρM : NarrowRayClassGroup 𝔫 →* Module.End A M) (eM : M ≃ₗ[R] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R)
    (heM : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (x : M),
      (eM (ρM (rayClassMk (narrowRayModulus 𝔫) 𝔞) x)).1 = diamondCusp 𝔫 𝔞 R (eM x).1)
    (σ_cusp : A →ₐ[R] (CuspPUnramFin p 𝔫 → R))
    (hσ_cusp_dia : ∀ (a : A) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      σ_cusp a ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ = σ_cusp a ⟨mkAdelicCusp 𝔫 g, hg⟩)
    (heM_A : ∀ (a : A) (x : M), eM (a • x) = cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) (eM x))
    (uScale : ℕ → C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R ≃ₗ[R] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R)
    (huScale_eq : ∀ q (g : NarrowRayClassGroup 𝔫) x, uScale q (diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 R g x) =
      diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 R g (uScale q x))
    (huScale_A : ∀ q (a : A) x, uScale q (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) x) =
      cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) (uScale q x)) (q : ℕ) :
    letI : Module Γ(Y, ⊤) (C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R) :=
      cuspGlobalModule (2 * (m * q + r.1) + 1 : ℤ) iBdry σ_cusp
    let ρB : NarrowRayClassGroup 𝔫 →* Module.End Γ(Y, ⊤) (C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R) :=
      { toFun := fun g ↦
          { toFun := diamondCuspAction p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R g, map_add' := map_add _,
            map_smul' := fun a x ↦ (cuspPointwiseAct_diamond (2 * (m * q + r.1) + 1 : ℤ)
              (σ_cusp (iBdryGlobalToA iBdry a)) (hσ_cusp_dia (iBdryGlobalToA iBdry a)) g x).symm },
        map_one' := by ext x; simp,
        map_mul' := fun g₁ g₂ ↦ by
          apply LinearMap.ext; intro x
          change diamondCuspAction p _ 𝔫 R (g₁ * g₂) x = diamondCuspAction p _ 𝔫 R g₁ (diamondCuspAction p _ 𝔫 R g₂ x)
          rw [map_mul]; rfl }
    IsEquivariant ρB (sectionsAction ⊤ (tensorLeftAction _ (cuspSkyscraperAction iBdry ρM)))
      (cuspBdryEquivExplicit r iBdry ℒ htriv eM σ_cusp heM_A uScale huScale_A q).toLinearMap := by
  unfold cuspBdryEquivExplicit
  exact cuspBdryEquivAux_equivariant r iBdry ℒ ρM eM heM σ_cusp hσ_cusp_dia heM_A uScale huScale_eq
    huScale_A q (tensorPowPushforwardIso iBdry ℒ htriv.some q)

theorem cuspBdryEquivExplicit_smul
    {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {m : ℕ} (r : Fin m)
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {Y : Scheme.{0}} (iBdry : Spec (.of A) ⟶ Y)
    (eR : R →+* Γ(Y, ⊤))
    (h_eR_iBdry : ∀ c : R, iBdry.appTop (eR c) = (Scheme.ΓSpecIso (.of A)).inv (algebraMap R A c))
    (σ_cusp : A →ₐ[R] (CuspPUnramFin p 𝔫 → R)) (q : ℕ)
    (c : R) (x : C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R) :
    letI : Module Γ(Y, ⊤) (C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R) :=
      cuspGlobalModule (2 * (m * q + r.1) + 1 : ℤ) iBdry σ_cusp
    eR c • x = c • x := by
  change cuspPointwiseAct (2 * (m * q + r.1) + 1 : ℤ) (σ_cusp (iBdryGlobalToA iBdry (eR c))) x =
    c • x
  have hc : iBdryGlobalToA iBdry (eR c) = algebraMap R A c := by
    change (Scheme.ΓSpecIso (.of A)).hom (iBdry.appTop (eR c)) = algebraMap R A c
    rw [h_eR_iBdry c]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of A)).inv_hom_id (algebraMap R A c)
  rw [hc, AlgHom.commutes, (cuspPointwiseAct (F := F) (p := p) (𝔫 := 𝔫)
    (2 * (m * q + r.1) + 1 : ℤ)).commutes c]
  rfl

/-- Builds `Γ(Y, ⊤)`-linear `NarrowRayClassGroup 𝔫`-equivariant equivalences
`eB q : C_pkSpace p (2*(m*q+r)+1) 𝔫 R ≃ₗ[Γ(Y, ⊤)] Γ(ℒ^{⊗ q} ⊗ 𝒬, ⊤)` absorbing `uScale`,
using the exact boundary action `iBdryGlobalToA iBdry` and `σ_cusp` (handles disconnected `Y_base`). -/
theorem exists_equivariant_eB_with_unitScale
    {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {m : ℕ} (r : Fin m)
    {R A M : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    {Y : Scheme.{0}} (iBdry : Spec (.of A) ⟶ Y) [IsClosedImmersion iBdry]
    (ℒ : InvertibleSheaf Y)
    (htriv : Nonempty ((InvertibleSheaf.pullback iBdry).obj ℒ ≅ InvertibleSheaf.trivial _))
    (ρM : NarrowRayClassGroup 𝔫 →* Module.End A M)
    (eM : M ≃ₗ[R] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R)
    (heM : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (x : M),
      (eM (ρM (rayClassMk (narrowRayModulus 𝔫) 𝔞) x)).1 = diamondCusp 𝔫 𝔞 R (eM x).1)
    (eR : R →+* Γ(Y, ⊤))
    (h_eR_iBdry : ∀ c : R, iBdry.appTop (eR c) = (Scheme.ΓSpecIso (.of A)).inv (algebraMap R A c))
    (σ_cusp : A →ₐ[R] (CuspPUnramFin p 𝔫 → R))
    (hσ_cusp_dia : ∀ (a : A) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      σ_cusp a ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
        σ_cusp a ⟨mkAdelicCusp 𝔫 g, hg⟩)
    (heM_A : ∀ (a : A) (x : M),
      eM (a • x) = cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) (eM x))
    (uScale : ℕ → C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R ≃ₗ[R] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R)
    (huScale_eq : ∀ q (g : NarrowRayClassGroup 𝔫) x,
      uScale q (diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 R g x) =
        diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 R g (uScale q x))
    (huScale_A : ∀ q (a : A) x,
      uScale q (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) x) =
        cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) (uScale q x))
    (q : ℕ) :
    letI : Module Γ(Y, ⊤) (C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R) :=
      cuspGlobalModule (2 * (m * q + r.1) + 1 : ℤ) iBdry σ_cusp
    let ρB : NarrowRayClassGroup 𝔫 →*
        Module.End Γ(Y, ⊤) (C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R) :=
      { toFun := fun g ↦
          { toFun := diamondCuspAction p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R g
            map_add' := map_add _
            map_smul' := fun a x ↦
              (cuspPointwiseAct_diamond (2 * (m * q + r.1) + 1 : ℤ)
                (σ_cusp (iBdryGlobalToA iBdry a)) (hσ_cusp_dia (iBdryGlobalToA iBdry a)) g x).symm }
        map_one' := by ext x; simp
        map_mul' := fun g₁ g₂ ↦ by
          apply LinearMap.ext; intro x
          change diamondCuspAction p _ 𝔫 R (g₁ * g₂) x =
            diamondCuspAction p _ 𝔫 R g₁ (diamondCuspAction p _ 𝔫 R g₂ x)
          rw [map_mul]; rfl }
    ∃ eB : C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R ≃ₗ[Γ(Y, ⊤)]
        Γ((TauCeti.tensorPow ℒ q).obj ⊗ cuspSkyscraperSheaf iBdry M, ⊤),
      IsEquivariant ρB
        (sectionsAction ⊤ (tensorLeftAction _ (cuspSkyscraperAction iBdry ρM)))
        eB.toLinearMap ∧
      (∀ (c : R) (x : C_pkSpace p (2 * (m * q + r.1) + 1 : ℤ) 𝔫 R), eR c • x = c • x) :=
  ⟨cuspBdryEquivExplicit r iBdry ℒ htriv eM σ_cusp heM_A uScale huScale_A q,
    cuspBdryEquivExplicit_equivariant r iBdry ℒ htriv ρM eM heM σ_cusp hσ_cusp_dia heM_A
      uScale huScale_eq huScale_A q,
    cuspBdryEquivExplicit_smul r iBdry eR h_eR_iBdry σ_cusp q⟩

end CuspBoundary

end Lib.HilbertModularForms.Silliman.ConstTerm
