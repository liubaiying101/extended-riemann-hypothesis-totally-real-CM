module

public import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelDef
import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelPoints
import Mathlib.Tactic.Lemma

/-!
# Functoriality and Base Change of `dpLocalModel`

Establishes:
* `exists_iso_dpLocalModel_of_algEquiv`: invariance under `R`-algebra equivalences `A ≃ₐ[R] A'`;
* `exists_isPullback_dpLocalModel_baseChange`: compatibility with arbitrary base change `R → R'`;
and re-exports `exists_iso_dpLocalModel_prod` from `LocalModelProd`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

private lemma dpPointToHom_toSpec {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {g : ℕ}
    {B : Type u} [CommRing B] [Algebra R B] (P : DPPoint R A g B) :
    dpPointToHom P ≫ dpLocalModelToSpec R A g =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) :=
  (Module.Grassmannian.schemeIdealLocusHomEquiv
    (dpPointIdeal (R := R) (A := A) (g := g)) dpPointIdeal_map B P).property

private lemma dpPointToHom_map {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {g : ℕ}
    {B C : Type u} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    (f : B →ₐ[R] C) (P : DPPoint R A g B) :
    dpPointToHom (R := R) (A := A) (g := g)
        ⟨Module.Grassmannian.map f P.1, by rw [dpPointIdeal_map, P.2, Ideal.map_bot]⟩ =
      Spec.map (CommRingCat.ofHom (f : B →+* C)) ≫ dpPointToHom P := by
  refine (cancel_mono (dpLocalModelIdeal R A g).subschemeι).1 ?_
  dsimp only [dpPointToHom, dpLocalModelIdeal, dpLocalModel]
  rw [Category.assoc,
    Module.Grassmannian.schemeIdealLocusHomEquiv_apply_comp_subschemeι,
    Module.Grassmannian.schemeIdealLocusHomEquiv_apply_comp_subschemeι,
    Module.Grassmannian.toSchemeHom_map]

private lemma dpPointToHom_injective {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {g : ℕ} {B : Type u} [CommRing B] [Algebra R B] :
    Function.Injective (dpPointToHom (R := R) (A := A) (g := g) (B := B)) :=
  fun _ _ h ↦ (Module.Grassmannian.schemeIdealLocusHomEquiv
    (dpPointIdeal (R := R) (A := A) (g := g)) dpPointIdeal_map B).injective (Subtype.ext h)

private lemma exists_dpPointToHom_eq {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {g : ℕ} {B : Type u} [CommRing B] [Algebra R B] (h : Spec (.of B) ⟶ dpLocalModel R A g)
    (hh : h ≫ dpLocalModelToSpec R A g = Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    ∃ P : DPPoint R A g B, dpPointToHom P = h :=
  ⟨(Module.Grassmannian.schemeIdealLocusHomEquiv
      (dpPointIdeal (R := R) (A := A) (g := g)) dpPointIdeal_map B).symm ⟨h, hh⟩,
    congrArg Subtype.val ((Module.Grassmannian.schemeIdealLocusHomEquiv
      (dpPointIdeal (R := R) (A := A) (g := g)) dpPointIdeal_map B).apply_symm_apply ⟨h, hh⟩)⟩

private lemma bilinForm_baseChange_congr {R M M' B : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] [CommRing B] [Algebra R B]
    (e : M ≃ₗ[R] M') (ω : LinearMap.BilinForm R M) (ω' : LinearMap.BilinForm R M')
    (hω : ∀ x y, ω' (e x) (e y) = ω x y) (u v : B ⊗[R] M) :
    (ω'.baseChange B) ((e.baseChange R B M M') u) ((e.baseChange R B M M') v) =
      (ω.baseChange B) u v := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
  | tmul b₁ m₁ =>
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add]; rw [hx, hy]
    | tmul b₂ m₂ => simp [hω]

private lemma end_baseChange_congr {R M M' B : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] [CommRing B] [Algebra R B]
    (e : M ≃ₗ[R] M') (t : Module.End R M) (t' : Module.End R M')
    (ht : ∀ x, t' (e x) = e (t x)) (u : B ⊗[R] M) :
    (t'.baseChange B) ((e.baseChange R B M M') u) =
      (e.baseChange R B M M') ((t.baseChange B) u) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add]; rw [hx, hy]
  | tmul b m => simp [ht]

private def dpAlgEquivLinear {R A A' : Type u} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R A'] (e : A ≃ₐ[R] A') :
    (A × Module.Dual R A) ≃ₗ[R] (A' × Module.Dual R A') :=
  e.toLinearEquiv.prodCongr (Module.Dual.congr e.toLinearEquiv)

private lemma dpAlgEquivLinear_symm {R A A' : Type u} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R A'] (e : A ≃ₐ[R] A') :
    dpAlgEquivLinear e.symm = (dpAlgEquivLinear e).symm := by
  ext <;> rfl

private lemma dpPointIdeal_algEquiv_eq_bot_iff {R A A' B : Type u} [CommRing R] [CommRing A]
    [CommRing A'] [Algebra R A] [Algebra R A'] [CommRing B] [Algebra R B] {g : ℕ}
    (e : A ≃ₐ[R] A') (N : Module.Grassmannian B (B ⊗[R] (A × Module.Dual R A)) g) :
    dpPointIdeal (((dpAlgEquivLinear e).baseChange R B _ _).grassmannianCongr N) = ⊥ ↔
      dpPointIdeal N = ⊥ := by
  have hω : ∀ x y, canonicalSymplecticForm R A' (dpAlgEquivLinear e x) (dpAlgEquivLinear e y) =
      canonicalSymplecticForm R A x y := fun x y ↦ by
    simp [canonicalSymplecticForm, dpAlgEquivLinear]
  have ht : ∀ a x, algActionEnd R A' (e a) (dpAlgEquivLinear e x) =
      dpAlgEquivLinear e (algActionEnd R A a x) := fun a x ↦ by
    ext y <;> simp [algActionEnd, dpAlgEquivLinear]
  rw [dpPointIdeal_eq_bot_iff, dpPointIdeal_eq_bot_iff,
    le_orthogonal_grassmannianCongr _ _ _
      (bilinForm_baseChange_congr (dpAlgEquivLinear e) _ _ hω),
    e.surjective.forall]
  refine and_congr_right fun _ ↦ forall_congr' fun a ↦
    mem_invtSubmodule_grassmannianCongr _ _ _ (end_baseChange_congr _ _ _ (ht a)) _

private lemma exists_dpAlgEquivHom {R A A' : Type u} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R A'] (e : A ≃ₐ[R] A') (g : ℕ) :
    ∃ φ : dpLocalModel R A g ⟶ dpLocalModel R A' g,
      ∀ (B : Type u) [CommRing B] [Algebra R B] (P : DPPoint R A g B),
        dpPointToHom P ≫ φ = dpPointToHom
          ⟨((dpAlgEquivLinear e).baseChange R B _ _).grassmannianCongr P.1,
            (dpPointIdeal_algEquiv_eq_bot_iff e P.1).mpr P.2⟩ := by
  refine exists_dpHomOfPoints
    (fun B _ _ P ↦ dpPointToHom ⟨((dpAlgEquivLinear e).baseChange R B _ _).grassmannianCongr P.1,
      (dpPointIdeal_algEquiv_eq_bot_iff e P.1).mpr P.2⟩)
    fun B C _ _ _ _ f P ↦ ?_
  trans dpPointToHom (R := R) (A := A') (g := g)
      ⟨Module.Grassmannian.map f (((dpAlgEquivLinear e).baseChange R B _ _).grassmannianCongr P.1),
        by rw [dpPointIdeal_map, (dpPointIdeal_algEquiv_eq_bot_iff e P.1).mpr P.2, Ideal.map_bot]⟩
  · congr 1
    exact Subtype.ext (Module.Grassmannian.map_grassmannianCongr_baseChange
      (dpAlgEquivLinear e) f P.1).symm
  · exact dpPointToHom_map f ⟨((dpAlgEquivLinear e).baseChange R B _ _).grassmannianCongr P.1,
      (dpPointIdeal_algEquiv_eq_bot_iff e P.1).mpr P.2⟩

/-- Invariance of `dpLocalModel R A g` under `R`-algebra equivalences `A ≃ₐ[R] A'`. -/
theorem exists_iso_dpLocalModel_of_algEquiv {R A A' : Type u} [CommRing R] [CommRing A]
    [CommRing A'] [Algebra R A] [Algebra R A'] (e : A ≃ₐ[R] A') (g : ℕ) :
    ∃ iso : dpLocalModel R A g ≅ dpLocalModel R A' g,
      iso.hom ≫ dpLocalModelToSpec R A' g = dpLocalModelToSpec R A g := by
  obtain ⟨φ, hφ⟩ := exists_dpAlgEquivHom e g
  obtain ⟨ψ, hψ⟩ := exists_dpAlgEquivHom e.symm g
  have hhom : φ ≫ ψ = 𝟙 _ := dpHom_ext fun B _ _ P ↦ by
    rw [← Category.assoc, hφ, hψ, Category.comp_id]
    congr 1
    ext1
    simp [dpAlgEquivLinear_symm, LinearEquiv.baseChange_symm, ← LinearEquiv.grassmannianCongr_symm]
  have hinv : ψ ≫ φ = 𝟙 _ := dpHom_ext fun B _ _ P ↦ by
    rw [← Category.assoc, hψ, hφ, Category.comp_id]
    congr 1
    ext1
    simp [dpAlgEquivLinear_symm, LinearEquiv.baseChange_symm, ← LinearEquiv.grassmannianCongr_symm]
  refine ⟨⟨φ, ψ, hhom, hinv⟩, dpHom_ext fun B _ _ P ↦ ?_⟩
  rw [← Category.assoc, hφ, dpPointToHom_toSpec, dpPointToHom_toSpec]

private def dpBaseChangeLinear (R R' A B : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Free R A] [CommRing B]
    [Algebra R' B] [Algebra R B] [IsScalarTower R R' B] :
    (B ⊗[R'] ((R' ⊗[R] A) × Module.Dual R' (R' ⊗[R] A))) ≃ₗ[B]
      (B ⊗[R] (A × Module.Dual R A)) :=
  ((dpBaseChangeEquiv R R' A).baseChange R' B _ _).trans
    (AlgebraTensorModule.cancelBaseChange R R' B B (A × Module.Dual R A))

private lemma dpBaseChangeLinear_symm_tmul {R R' A B : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Free R A] [CommRing B]
    [Algebra R' B] [Algebra R B] [IsScalarTower R R' B] (b : B) (a : A) (φ : Module.Dual R A) :
    (dpBaseChangeLinear R R' A B).symm (b ⊗ₜ[R] (a, φ)) =
      b ⊗ₜ[R'] ((1 : R') ⊗ₜ[R] a, (TensorProduct.isBaseChange R A R').toDualBaseChange (1 ⊗ₜ[R] φ)) :=
  rfl

private lemma toDualBaseChange_one_tmul {R R' A : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Free R A] (φ : Module.Dual R A)
    (a : A) :
    (TensorProduct.isBaseChange R A R').toDualBaseChange (1 ⊗ₜ[R] φ) (1 ⊗ₜ[R] a) =
      algebraMap R R' (φ a) := by
  simpa using (TensorProduct.isBaseChange R A R').toDualBaseChange_tmul 1 φ a

private lemma dpBaseChangeLinear_bilinForm {R R' A B : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Free R A] [CommRing B]
    [Algebra R' B] [Algebra R B] [IsScalarTower R R' B]
    (x y : B ⊗[R'] ((R' ⊗[R] A) × Module.Dual R' (R' ⊗[R] A))) :
    ((canonicalSymplecticForm R A).baseChange B)
        (dpBaseChangeLinear R R' A B x) (dpBaseChangeLinear R R' A B y) =
      ((canonicalSymplecticForm R' (R' ⊗[R] A)).baseChange B) x y := by
  suffices h : ∀ u v : B ⊗[R] (A × Module.Dual R A),
      ((canonicalSymplecticForm R' (R' ⊗[R] A)).baseChange B)
          ((dpBaseChangeLinear R R' A B).symm u) ((dpBaseChangeLinear R R' A B).symm v) =
        ((canonicalSymplecticForm R A).baseChange B) u v by
    simpa using (h (dpBaseChangeLinear R R' A B x) (dpBaseChangeLinear R R' A B y)).symm
  intro u v
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]
  | tmul b₁ p₁ =>
    rcases p₁ with ⟨a₁, φ₁⟩
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
    | tmul b₂ p₂ =>
      rcases p₂ with ⟨a₂, φ₂⟩
      simp only [dpBaseChangeLinear_symm_tmul, LinearMap.BilinForm.baseChange_tmul,
        canonicalSymplecticForm, LinearMap.mk₂_apply, toDualBaseChange_one_tmul,
        Algebra.smul_def, map_sub, ← IsScalarTower.algebraMap_apply R R' B]

private lemma dpBaseChangeLinear_algActionEnd {R R' A B : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Free R A] [CommRing B]
    [Algebra R' B] [Algebra R B] [IsScalarTower R R' B] (a : A)
    (x : B ⊗[R'] ((R' ⊗[R] A) × Module.Dual R' (R' ⊗[R] A))) :
    ((algActionEnd R A a).baseChange B) (dpBaseChangeLinear R R' A B x) =
      dpBaseChangeLinear R R' A B
        (((algActionEnd R' (R' ⊗[R] A) ((1 : R') ⊗ₜ[R] a)).baseChange B) x) := by
  suffices h : ∀ u : B ⊗[R] (A × Module.Dual R A),
      (dpBaseChangeLinear R R' A B).symm (((algActionEnd R A a).baseChange B) u) =
        ((algActionEnd R' (R' ⊗[R] A) ((1 : R') ⊗ₜ[R] a)).baseChange B)
          ((dpBaseChangeLinear R R' A B).symm u) by
    have := congrArg (dpBaseChangeLinear R R' A B) (h (dpBaseChangeLinear R R' A B x))
    simpa using this
  intro u
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
  | tmul b p =>
    rcases p with ⟨x', φ⟩
    simp only [LinearMap.baseChange_tmul, algActionEnd, LinearMap.coe_mk, AddHom.coe_mk,
      dpBaseChangeLinear_symm_tmul]
    congr 1
    refine Prod.ext ?_ ?_
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · apply (TensorProduct.isBaseChange R A R').algHom_ext
      intro y
      simp [toDualBaseChange_one_tmul, Algebra.TensorProduct.tmul_mul_tmul]

private lemma invtSubmodule_algActionEnd_tensor {R R' A B : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] [CommRing A] [Algebra R A] [CommRing B] [Algebra R' B]
    (N : Submodule B (B ⊗[R'] ((R' ⊗[R] A) × Module.Dual R' (R' ⊗[R] A))))
    (h : ∀ a : A, N ∈ Module.End.invtSubmodule
      ((algActionEnd R' (R' ⊗[R] A) ((1 : R') ⊗ₜ[R] a)).baseChange B))
    (x : R' ⊗[R] A) :
    N ∈ Module.End.invtSubmodule ((algActionEnd R' (R' ⊗[R] A) x).baseChange B) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ =>
    rw [Module.End.mem_invtSubmodule] at hx₁ hx₂ ⊢
    intro v hv
    have hadd : algActionEnd R' (R' ⊗[R] A) (x₁ + x₂) =
        algActionEnd R' (R' ⊗[R] A) x₁ + algActionEnd R' (R' ⊗[R] A) x₂ := by
      refine LinearMap.ext fun p ↦ Prod.ext ?_ (LinearMap.ext fun y ↦ ?_)
      · simp [algActionEnd, add_mul]
      · simp [algActionEnd, add_mul]
    simp only [Submodule.mem_comap, hadd, LinearMap.baseChange_add, LinearMap.add_apply]
    exact N.add_mem (hx₁ hv) (hx₂ hv)
  | tmul r' a =>
    rw [Module.End.mem_invtSubmodule]
    intro v hv
    have hsmul : algActionEnd R' (R' ⊗[R] A) (r' ⊗ₜ[R] a) =
        r' • algActionEnd R' (R' ⊗[R] A) ((1 : R') ⊗ₜ[R] a) := by
      refine LinearMap.ext fun p ↦ Prod.ext ?_ (LinearMap.ext fun x ↦ ?_)
      · simp [algActionEnd, Algebra.smul_def, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
      · simp only [algActionEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
          Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', LinearMap.smul_apply, Prod.smul_snd]
        calc p.2 ((r' ⊗ₜ[R] a) * x)
            = p.2 (((r' • (1 : R')) ⊗ₜ[R] a) * x) := by simp
          _ = p.2 ((r' • ((1 : R') ⊗ₜ[R] a)) * x) := by rw [TensorProduct.smul_tmul']
          _ = r' * p.2 (((1 : R') ⊗ₜ[R] a) * x) := by
                rw [smul_mul_assoc, map_smul, smul_eq_mul]
    have hmem := (Module.End.mem_invtSubmodule _).mp (h a) hv
    simp only [Submodule.mem_comap, hsmul, LinearMap.baseChange_smul, LinearMap.smul_apply]
    rw [← algebraMap_smul B r']
    exact N.smul_mem _ hmem

private lemma dpPointIdeal_baseChange_eq_bot_iff {R R' A B : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Free R A] [CommRing B]
    [Algebra R' B] [Algebra R B] [IsScalarTower R R' B] {g : ℕ}
    (N : Module.Grassmannian B (B ⊗[R'] ((R' ⊗[R] A) × Module.Dual R' (R' ⊗[R] A))) g) :
    dpPointIdeal ((dpBaseChangeLinear R R' A B).grassmannianCongr N) = ⊥ ↔ dpPointIdeal N = ⊥ := by
  rw [dpPointIdeal_eq_bot_iff, dpPointIdeal_eq_bot_iff,
    le_orthogonal_grassmannianCongr _ _ _ (dpBaseChangeLinear_bilinForm)]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ invtSubmodule_algActionEnd_tensor N.toSubmodule
    (fun a ↦ (mem_invtSubmodule_grassmannianCongr _ _ _
      (dpBaseChangeLinear_algActionEnd a) N).mp (h a)) x,
    fun h a ↦ (mem_invtSubmodule_grassmannianCongr _ _ _
      (dpBaseChangeLinear_algActionEnd a) N).mpr (h ((1 : R') ⊗ₜ[R] a))⟩

/-- Base change of `dpLocalModel R A g` along `R → R'` for finite free `A`. -/
theorem exists_isPullback_dpLocalModel_baseChange {R R' A : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Free R A] (g : ℕ) :
    ∃ f : dpLocalModel R' (R' ⊗[R] A) g ⟶ dpLocalModel R A g,
      IsPullback f (dpLocalModelToSpec R' (R' ⊗[R] A) g) (dpLocalModelToSpec R A g)
        (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
  let F : ∀ (B : Type u) [CommRing B] [Algebra R' B],
      DPPoint R' (R' ⊗[R] A) g B → (Spec (.of B) ⟶ dpLocalModel R A g) := fun B _ _ P ↦
    let _ : Algebra R B := ((algebraMap R' B).comp (algebraMap R R')).toAlgebra
    have : IsScalarTower R R' B := .of_algebraMap_eq' rfl
    dpPointToHom ⟨(dpBaseChangeLinear R R' A B).grassmannianCongr P.1,
      (dpPointIdeal_baseChange_eq_bot_iff P.1).mpr P.2⟩
  have hF : ∀ (B C : Type u) [CommRing B] [Algebra R' B] [CommRing C] [Algebra R' C]
      (φ : B →ₐ[R'] C) (P : DPPoint R' (R' ⊗[R] A) g B),
      F C ⟨Module.Grassmannian.map φ P.1, by rw [dpPointIdeal_map, P.2, Ideal.map_bot]⟩ =
        Spec.map (CommRingCat.ofHom (φ : B →+* C)) ≫ F B P := by
    intro B C _ _ _ _ φ P
    let _ : Algebra R B := ((algebraMap R' B).comp (algebraMap R R')).toAlgebra
    have : IsScalarTower R R' B := .of_algebraMap_eq' rfl
    let _ : Algebra R C := ((algebraMap R' C).comp (algebraMap R R')).toAlgebra
    have : IsScalarTower R R' C := .of_algebraMap_eq' rfl
    have hcancel : ∀ {D : Type u} [CommRing D] [Algebra R' D] [Algebra R D] [IsScalarTower R R' D]
        (N : Module.Grassmannian D (D ⊗[R'] (R' ⊗[R] (A × Module.Dual R A))) g),
        (AlgebraTensorModule.cancelBaseChange R R' D D (A × Module.Dual R A)).grassmannianCongr N =
          Module.Grassmannian.baseChangeEquiv R' N := fun N ↦ by
      ext : 1
      rw [LinearEquiv.toSubmodule_grassmannianCongr_apply,
        Module.Grassmannian.toSubmodule_baseChangeEquiv]
    have hmap : (dpBaseChangeLinear R R' A C).grassmannianCongr (Module.Grassmannian.map φ P.1) =
        Module.Grassmannian.map (φ.restrictScalars R)
          ((dpBaseChangeLinear R R' A B).grassmannianCongr P.1) := by
      simp only [dpBaseChangeLinear, LinearEquiv.grassmannianCongr_trans, Equiv.trans_apply,
        hcancel]
      rw [← Module.Grassmannian.map_grassmannianCongr_baseChange,
        Module.Grassmannian.baseChangeEquiv_map]
    dsimp only [F]
    have h1 : dpPointToHom (R := R) (A := A) (g := g)
        ⟨(dpBaseChangeLinear R R' A C).grassmannianCongr (Module.Grassmannian.map φ P.1),
          (dpPointIdeal_baseChange_eq_bot_iff _).mpr
            (by rw [dpPointIdeal_map, P.2, Ideal.map_bot])⟩ =
        dpPointToHom (R := R) (A := A) (g := g)
          ⟨Module.Grassmannian.map (φ.restrictScalars R)
              ((dpBaseChangeLinear R R' A B).grassmannianCongr P.1),
            by rw [dpPointIdeal_map, (dpPointIdeal_baseChange_eq_bot_iff P.1).mpr P.2,
              Ideal.map_bot]⟩ := by
      congr 1; exact Subtype.ext hmap
    rw [h1, dpPointToHom_map (φ.restrictScalars R)
      ⟨(dpBaseChangeLinear R R' A B).grassmannianCongr P.1,
        (dpPointIdeal_baseChange_eq_bot_iff P.1).mpr P.2⟩, AlgHom.coe_restrictScalars]
  obtain ⟨f, hf⟩ := exists_dpHomOfPoints F hF
  have hw : f ≫ dpLocalModelToSpec R A g =
      dpLocalModelToSpec R' (R' ⊗[R] A) g ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')) :=
    dpHom_ext fun B _ _ P ↦ by
      let _ : Algebra R B := ((algebraMap R' B).comp (algebraMap R R')).toAlgebra
      have : IsScalarTower R R' B := .of_algebraMap_eq' rfl
      rw [← Category.assoc, hf B P, dpPointToHom_toSpec, ← Category.assoc, dpPointToHom_toSpec,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  refine ⟨f, Scheme.isPullback_of_forall_spec hw fun B a b hab ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective b
  let _ : Algebra R' B := φ.hom.toAlgebra
  let _ : Algebra R B := (φ.hom.comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' B := .of_algebraMap_eq' rfl
  have hφ : CommRingCat.ofHom (algebraMap R' B) = φ := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  obtain ⟨P, rfl⟩ := exists_dpPointToHom_eq a <| by
    rw [hab, IsScalarTower.algebraMap_eq R R' B, CommRingCat.ofHom_comp, hφ, Spec.map_comp]
  let Q : DPPoint R' (R' ⊗[R] A) g B :=
    ⟨(dpBaseChangeLinear R R' A B).grassmannianCongr.symm P.1,
      (dpPointIdeal_baseChange_eq_bot_iff _).mp (by
        rw [Equiv.apply_symm_apply]; exact P.2)⟩
  refine ⟨dpPointToHom Q, ⟨?_, (dpPointToHom_toSpec Q).trans (by rw [hφ])⟩, ?_⟩
  · rw [hf B Q]
    exact congrArg dpPointToHom (Subtype.ext (Equiv.apply_symm_apply
      (dpBaseChangeLinear R R' A B).grassmannianCongr P.1))
  · rintro c ⟨hc₁, hc₂⟩
    obtain ⟨Q', rfl⟩ := exists_dpPointToHom_eq c (hc₂.trans (by rw [hφ]))
    rw [hf B Q'] at hc₁
    have hP := congrArg Subtype.val (dpPointToHom_injective hc₁)
    have hQ : Q' = Q := Subtype.ext ((Equiv.eq_symm_apply _).mpr hP)
    rw [hQ]

end Lib.HilbertModularForms.Geometry.DelignePappas
