module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolChernExposed
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior-Power Base Change and Chern Invariance

1. `exteriorPowerBaseChangeSemilinear`: `f`-semilinear map `⋀[R]^n M →ₛₗ[f] ⋀[R']^n N` induced
   by `φ : M →ₛₗ[f] N`.
2. `exteriorPowerRingEquiv`: base-ring change isomorphism on exterior powers across a ring
   equivalence `σ : A ≃+* B` acting compatibly on `M`.
3. `exposedPolChern_congr`: invariance of `exposedPolChern` under isomorphisms of line bundles.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

universe u

section ExteriorPowerRing

@[nolint unusedArguments]
def SemilinearExtBox {R R' : Type*} [CommRing R] [CommRing R'] (_f : R →+* R') (Q : Type*) :=
  Q

instance {R R' Q : Type*} [CommRing R] [CommRing R'] (f : R →+* R') [I : AddCommGroup Q] :
    AddCommGroup (SemilinearExtBox f Q) := I

instance {R R' Q : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    [AddCommGroup Q] [Module R' Q] : Module R (SemilinearExtBox f Q) :=
  Module.compHom Q f

def SemilinearExtBox.of {R R' Q : Type*} [CommRing R] [CommRing R'] (_f : R →+* R') (q : Q) :
    SemilinearExtBox _f Q :=
  q

def SemilinearExtBox.unbox {R R' Q : Type*} [CommRing R] [CommRing R'] (_f : R →+* R')
    (q : SemilinearExtBox _f Q) : Q :=
  q

lemma SemilinearExtBox.of_add {R R' Q : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    [AddCommGroup Q] (x y : Q) :
    SemilinearExtBox.of f x + SemilinearExtBox.of f y = SemilinearExtBox.of f (x + y) :=
  rfl

lemma SemilinearExtBox.of_smul {R R' Q : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    [AddCommGroup Q] [Module R' Q] (r : R) (q : Q) :
    r • SemilinearExtBox.of f q = SemilinearExtBox.of f (f r • q) :=
  rfl

lemma SemilinearExtBox.unbox_add {R R' Q : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    [AddCommGroup Q] (x y : SemilinearExtBox f Q) :
    SemilinearExtBox.unbox f (x + y) = SemilinearExtBox.unbox f x + SemilinearExtBox.unbox f y :=
  rfl

lemma SemilinearExtBox.unbox_smul {R R' Q : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    [AddCommGroup Q] [Module R' Q] (r : R) (x : SemilinearExtBox f Q) :
    SemilinearExtBox.unbox f (r • x) = f r • SemilinearExtBox.unbox f x :=
  rfl

def exteriorPowerBaseChangeAlt {R R' M N : Type*} [CommRing R] [CommRing R']
    (f : R →+* R') [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R' N]
    (φ : M →ₛₗ[f] N) (n : ℕ) : AlternatingMap R M (SemilinearExtBox f (⋀[R']^n N)) (Fin n) where
  toFun m := SemilinearExtBox.of f (exteriorPower.ιMulti R' n (fun i ↦ φ (m i)))
  map_update_add' m i x y := by
    rw [SemilinearExtBox.of_add]
    apply congrArg (SemilinearExtBox.of f)
    simp [Function.apply_update (fun _ ↦ φ), AlternatingMap.map_update_add]
  map_update_smul' m i r x := by
    rw [RingHom.id_apply, SemilinearExtBox.of_smul]
    apply congrArg (SemilinearExtBox.of f)
    simp [Function.apply_update (fun _ ↦ φ), φ.map_smulₛₗ, AlternatingMap.map_update_smul]
  map_eq_zero_of_eq' m i j h hij := congrArg (SemilinearExtBox.of f)
    ((exteriorPower.ιMulti R' n).map_eq_zero_of_eq _ (congrArg φ h) hij)

/-- Semilinear exterior power map induced by an `f`-semilinear map `φ : M →ₛₗ[f] N`. -/
def exteriorPowerBaseChangeSemilinear {R R' M N : Type*} [CommRing R] [CommRing R']
    (f : R →+* R') [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R' N]
    (φ : M →ₛₗ[f] N) (n : ℕ) : ⋀[R]^n M →ₛₗ[f] ⋀[R']^n N :=
  let F : ⋀[R]^n M →ₗ[R] SemilinearExtBox f (⋀[R']^n N) :=
    exteriorPower.alternatingMapLinearEquiv (exteriorPowerBaseChangeAlt f φ n)
  { toFun := fun x ↦ SemilinearExtBox.unbox f (F x)
    map_add' := fun x y ↦ by rw [map_add, SemilinearExtBox.unbox_add]
    map_smul' := fun r x ↦ by rw [LinearMap.map_smul, SemilinearExtBox.unbox_smul] }

@[simp]
lemma exteriorPowerBaseChangeSemilinear_ιMulti {R R' M N : Type*} [CommRing R] [CommRing R']
    (f : R →+* R') [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R' N]
    (φ : M →ₛₗ[f] N) (n : ℕ) (m : Fin n → M) :
    exteriorPowerBaseChangeSemilinear f φ n (exteriorPower.ιMulti R n m) =
      exteriorPower.ιMulti R' n (fun i ↦ φ (m i)) :=
  congrArg (SemilinearExtBox.unbox f)
    (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (exteriorPowerBaseChangeAlt f φ n) m)

/-- Exterior power additive equivalence across a ring isomorphism `σ : A ≃+* B` whose actions on
`M` agree via `σ`. -/
def exteriorPowerRingEquiv {A B : Type u} [CommRing A] [CommRing B] (σ : A ≃+* B)
    (M : Type u) [AddCommGroup M] [Module A M] [Module B M]
    (hsmul : ∀ (a : A) (m : M), σ a • m = a • m) (n : ℕ) :
    ⋀[A]^n M ≃+ ⋀[B]^n M :=
  let φ : M →ₛₗ[(σ : A →+* B)] M :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a m ↦ (hsmul a m).symm }
  let ψ : M →ₛₗ[(σ.symm : B →+* A)] M :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun b m ↦ by simpa using hsmul (σ.symm b) m }
  let F := exteriorPowerBaseChangeSemilinear (σ : A →+* B) φ n
  let G := exteriorPowerBaseChangeSemilinear (σ.symm : B →+* A) ψ n
  { toFun := F
    invFun := G
    map_add' := F.map_add
    left_inv := fun x ↦ by
      induction exteriorPower.mem_span_ιMulti x using Submodule.span_induction with
      | zero => simp [F, G]
      | add x y _ _ hx hy => simp only [_root_.map_add] at hx hy ⊢; rw [hx, hy]
      | smul a x _ hx =>
        change G (F (a • x)) = a • x
        rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
        change σ.symm (σ a) • G (F x) = a • x
        rw [RingEquiv.symm_apply_apply, hx]
      | mem x hx =>
        obtain ⟨m, rfl⟩ := hx
        dsimp [F, G, φ, ψ]
        rw [exteriorPowerBaseChangeSemilinear_ιMulti, exteriorPowerBaseChangeSemilinear_ιMulti]
        rfl
    right_inv := fun y ↦ by
      induction exteriorPower.mem_span_ιMulti y using Submodule.span_induction with
      | zero => simp [F, G]
      | add x y _ _ hx hy => simp only [_root_.map_add] at hx hy ⊢; rw [hx, hy]
      | smul b y _ hy =>
        change F (G (b • y)) = b • y
        rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
        change σ (σ.symm b) • F (G y) = b • y
        rw [RingEquiv.apply_symm_apply, hy]
      | mem y hy =>
        obtain ⟨m, rfl⟩ := hy
        dsimp [F, G, φ, ψ]
        rw [exteriorPowerBaseChangeSemilinear_ιMulti, exteriorPowerBaseChangeSemilinear_ιMulti]
        rfl }

@[simp]
lemma exteriorPowerRingEquiv_map_smul {A B : Type u} [CommRing A] [CommRing B] (σ : A ≃+* B)
    (M : Type u) [AddCommGroup M] [Module A M] [Module B M]
    (hsmul : ∀ (a : A) (m : M), σ a • m = a • m) (n : ℕ) (a : A) (x : ⋀[A]^n M) :
    exteriorPowerRingEquiv σ M hsmul n (a • x) =
      σ a • exteriorPowerRingEquiv σ M hsmul n x :=
  LinearMap.map_smulₛₗ (exteriorPowerBaseChangeSemilinear (σ : A →+* B)
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun c m ↦ (hsmul c m).symm } n) a x

@[simp]
lemma exteriorPowerRingEquiv_ιMulti {A B : Type u} [CommRing A] [CommRing B] (σ : A ≃+* B)
    (M : Type u) [AddCommGroup M] [Module A M] [Module B M]
    (hsmul : ∀ (a : A) (m : M), σ a • m = a • m) (n : ℕ) (m : Fin n → M) :
    exteriorPowerRingEquiv σ M hsmul n (exteriorPower.ιMulti A n m) =
      exteriorPower.ιMulti B n m :=
  exteriorPowerBaseChangeSemilinear_ιMulti (σ : A →+* B) _ n m

@[simp]
lemma exteriorPowerRingEquiv_symm_ιMulti {A B : Type u} [CommRing A] [CommRing B] (σ : A ≃+* B)
    (M : Type u) [AddCommGroup M] [Module A M] [Module B M]
    (hsmul : ∀ (a : A) (m : M), σ a • m = a • m) (n : ℕ) (m : Fin n → M) :
    (exteriorPowerRingEquiv σ M hsmul n).symm (exteriorPower.ιMulti B n m) =
      exteriorPower.ιMulti A n m :=
  exteriorPowerBaseChangeSemilinear_ιMulti (σ.symm : B →+* A) _ n m

end ExteriorPowerRing

section ExposedPolChernCongr

/-- `exposedPolChern` is invariant under isomorphisms of invertible sheaves. -/
theorem exposedPolChern_congr (R : Type) [CommRing R] (X : Scheme.{0}) [X.Over (Spec (.of R))]
    [CompactSpace X] [IsSeparated (X ↘ Spec (.of R))] {M₁ M₂ : X.Modules}
    [SheafOfModules.isInvertible X M₁] [SheafOfModules.isInvertible X M₂] (e : M₁ ≅ M₂)
    (D : PolDer R X) :
    exposedPolChern R X M₁ D = exposedPolChern R X M₂ D := by
  obtain ⟨𝔗⟩ := nonempty_polTrivAtlas R X M₁
  let 𝔄₁ := 𝔗.toAtlas
  let F₂ : PolFrames M₂ 𝔄₁.U :=
    { s := fun i ↦ e.hom.app (𝔄₁.U i) (𝔄₁.F.s i)
      bij := fun i W h ↦ by
        have hnat : (e.hom.app (𝔄₁.U i) ≫ M₂.presheaf.map (homOfLE h).op) (𝔄₁.F.s i) =
            e.hom.app W (M₁.presheaf.map (homOfLE h).op (𝔄₁.F.s i)) :=
          (ConcreteCategory.congr_hom (e.hom.val.naturality (homOfLE h).op).symm (𝔄₁.F.s i))
        have h1 : (fun r : Γ(X, W) ↦
              r • M₂.presheaf.map (homOfLE h).op (e.hom.app (𝔄₁.U i) (𝔄₁.F.s i))) =
            (e.hom.app W) ∘ (fun r : Γ(X, W) ↦ r • 𝔄₁.F.sec i W h) := by
          funext r
          change r • (e.hom.app (𝔄₁.U i) ≫ M₂.presheaf.map (homOfLE h).op) (𝔄₁.F.s i) =
            e.hom.app W (r • M₁.presheaf.map (homOfLE h).op (𝔄₁.F.s i))
          rw [hnat, Scheme.Modules.Hom.app_smul]
        rw [h1]
        have : IsIso (e.hom.app W) := inferInstance
        exact (ConcreteCategory.bijective_of_isIso (e.hom.app W)).comp (𝔄₁.F.bij i W h) }
  have hcoc : F₂.cocycle = 𝔄₁.F.cocycle := by
    refine UnitCocycle.ext' fun W i j hi hj ↦ (F₂.unit_unique W i j hi hj _ ?_).symm
    change (𝔄₁.F.unit W i j hi hj : Γ(X, W)) • F₂.sec i W hi = F₂.sec j W hj
    have hsec (k) (hk : W ≤ 𝔄₁.U k) : F₂.sec k W hk = e.hom.app W (𝔄₁.F.sec k W hk) :=
      ConcreteCategory.congr_hom (e.hom.val.naturality (homOfLE hk).op).symm (𝔄₁.F.s k)
    rw [hsec i hi, hsec j hj, ← Scheme.Modules.Hom.app_smul, 𝔄₁.F.unit_smul]
  let 𝔄₂ : PolAtlas M₂ := ⟨𝔄₁.ι, 𝔄₁.U, 𝔄₁.hU, 𝔄₁.hcov, F₂⟩
  rw [exposedPolChern_eq R 𝔄₁, exposedPolChern_eq R 𝔄₂]
  change exposedCechEquiv R X 𝔄₁.U 𝔄₁.hU 𝔄₁.hcov 1 (dlogClass R 𝔄₁.F.cocycle D) =
    exposedCechEquiv R X 𝔄₁.U 𝔄₁.hU 𝔄₁.hcov 1 (dlogClass R F₂.cocycle D)
  rw [hcoc]

end ExposedPolChernCongr

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
