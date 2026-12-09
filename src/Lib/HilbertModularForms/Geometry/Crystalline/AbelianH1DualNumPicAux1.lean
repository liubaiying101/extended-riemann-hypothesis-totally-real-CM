module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.AlgebraicGeometry.Deformation.InfinitesimalAut.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.PicardGroup.Contraction

/-!
# Dual Number Deformation Picard Kernel Helpers (1/6)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Limits Opposite DualNumber TrivSqZeroExt
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

section Algebra

/-- The `R`-algebra endomorphism `a + b ε ↦ a + (c * b) ε` of the dual numbers `R[ε]`. -/
def dualNumberScale (R : Type*) [CommRing R] (c : R) : R[ε] →ₐ[R] R[ε] :=
  DualNumber.lift ⟨(Algebra.ofId R R[ε], c • ε),
    by simp [eps_mul_eps], fun _ ↦ Commute.all _ _⟩

@[simp] theorem dualNumberScale_fst {R : Type*} [CommRing R] (c : R) (x : R[ε]) :
    (dualNumberScale R c x).fst = x.fst := by
  rw [dualNumberScale, AlgHom.apply_dualNumber]; simp [Algebra.ofId_apply, algebraMap_eq_inl]

@[simp] theorem dualNumberScale_snd {R : Type*} [CommRing R] (c : R) (x : R[ε]) :
    (dualNumberScale R c x).snd = c * x.snd := by
  rw [dualNumberScale, AlgHom.apply_dualNumber]; simp [Algebra.ofId_apply, algebraMap_eq_inl, mul_comm]

@[simp] theorem dualNumberScale_eps {R : Type*} [CommRing R] (c : R) :
    dualNumberScale R c ε = c • ε := by ext <;> simp

@[simp] theorem dualNumberScale_inl {R : Type*} [CommRing R] (c a : R) :
    dualNumberScale R c (inl a) = inl a := by ext <;> simp

@[simp] theorem fstHom_comp_dualNumberScale {R : Type*} [CommRing R] (c : R) :
    (TrivSqZeroExt.fstHom R R R : R[ε] →+* R).comp (dualNumberScale R c).toRingHom =
      (TrivSqZeroExt.fstHom R R R : R[ε] →+* R) := by ext x <;> simp

theorem dualNumberScale_dualNumberUnit {R : Type*} [CommRing R] (c b : R) :
    Units.map (dualNumberScale R c : R[ε] →* R[ε]) (dualNumberUnit b) =
      dualNumberUnit (c * b) := by ext <;> simp [mul_comm]

theorem dualNumberUnit_of_fst_eq_one {R : Type*} [CommRing R] (u : R[ε]ˣ)
    (h : (u : R[ε]).fst = 1) : u = dualNumberUnit (u : R[ε]).snd :=
  Units.ext (by ext <;> simp [h])

lemma dualNumber_ringHom_ext {A B : Type*} [CommRing A] [CommRing B] {f g : A[ε] →+* B}
    (hinl : ∀ a, f (inl a) = g (inl a)) (heps : f ε = g ε) : f = g := RingHom.ext fun z ↦ by
  rw [← inl_fst_add_inr_snd_eq z, inr_eq_smul_eps, ← inl_mul_eq_smul]; simp [hinl, heps]

/-- For any commutative ring `R`, `Pic(R[ε]) → Pic(R)` is injective: an invertible `R[ε]`-module
whose reduction modulo `ε` is free over `R` is already free over `R[ε]`. -/
theorem module_free_dualNumber_of_pic_fst_eq_one (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R[ε] M] [Module.Invertible R[ε] M]
    (hM : CommRing.Pic.mapRingHom (TrivSqZeroExt.fstHom R R R : R[ε] →+* R)
      (CommRing.Pic.mk R[ε] M) = 1) : Module.Free R[ε] M := by
  let p : R[ε] →+* R := TrivSqZeroExt.fstHom R R R
  algebraize [p]
  change CommRing.Pic.mapRingHom p (CommRing.Pic.mk R[ε] M) = 1 at hM
  rw [← RingHom.algebraMap_toAlgebra p, CommRing.Pic.mapRingHom_algebraMap,
    CommRing.Pic.mapAlgebra_apply] at hM
  let eBase := LinearEquiv.baseChange R[ε] R _ M (CommRing.Pic.mk.linearEquiv R[ε] M)
  have hmk : CommRing.Pic.mk R (TensorProduct R[ε] R M) = 1 := by
    rw [← hM, CommRing.Pic.mk_eq_mk_iff]; exact ⟨eBase.symm⟩
  rw [CommRing.Pic.mk_eq_one_iff_free] at hmk
  have : Module.Invertible R (TensorProduct R[ε] R M) := Module.Invertible.congr eBase
  obtain ⟨e₀⟩ := (Module.Invertible.free_iff_linearEquiv (R := R)
    (M := TensorProduct R[ε] R M)).mp hmk
  let Q := M ⧸ LinearMap.range (LinearMap.lsmul R[ε] M (ε : R[ε]))
  have hsmul_Q (s : R[ε]) (m : M) :
      s • (Submodule.Quotient.mk m : Q) = (inl (p s) : R[ε]) • Submodule.Quotient.mk m := by
    rw [← sub_eq_zero, ← sub_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨(inl s.snd : R[ε]) • m, by
      have hs : s - inl (p s) = (ε : R[ε]) * inl s.snd := by ext <;> simp [p]
      rw [LinearMap.lsmul_apply, smul_smul, hs]⟩
  let qMap : TensorProduct R[ε] R M →ₗ[R[ε]] Q := TensorProduct.lift
    { toFun := fun r ↦
        { toFun := fun m ↦ (inl r : R[ε]) • Submodule.Quotient.mk m
          map_add' := fun x y ↦ by rw [Submodule.Quotient.mk_add, smul_add]
          map_smul' := fun s m ↦ by
            rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
              smul_comm (inl r) s, Submodule.Quotient.mk_smul] }
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun m ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, inl_add, add_smul, LinearMap.add_apply]; rfl
      map_smul' := fun s r ↦ LinearMap.ext fun m ↦ by
        change (inl (p s * r) : R[ε]) • (Submodule.Quotient.mk m : Q) =
          s • ((inl r : R[ε]) • Submodule.Quotient.mk m)
        rw [inl_mul, mul_smul, smul_comm (inl (p s)) (inl r), ← hsmul_Q s m, smul_comm] }
  have hker (m : M) (hm : (1 : R) ⊗ₜ[R[ε]] m = 0) : ∃ m' : M, (ε : R[ε]) • m' = m := by
    have hq := congrArg qMap hm
    simp only [qMap, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, inl_one, one_smul,
      map_zero] at hq
    rwa [Submodule.Quotient.mk_eq_zero] at hq
  have htmul_smul (s : R[ε]) (y : M) : (1 : R) ⊗ₜ[R[ε]] (s • y) = p s • ((1 : R) ⊗ₜ[R[ε]] y) := by
    rw [← TensorProduct.smul_tmul s (1 : R) y, Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hsurj_t : Function.Surjective (fun m : M ↦ (1 : R) ⊗ₜ[R[ε]] m) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul r m =>
      refine ⟨(inl r : R[ε]) • m, ?_⟩
      dsimp only; rw [htmul_smul]; change r • ((1 : R) ⊗ₜ[R[ε]] m) = r ⊗ₜ[R[ε]] m
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy => obtain ⟨m₁, rfl⟩ := hx; obtain ⟨m₂, rfl⟩ := hy; exact ⟨m₁ + m₂, TensorProduct.tmul_add _ _ _⟩
  obtain ⟨e, he⟩ := hsurj_t (e₀.symm 1)
  have he1 : e₀ ((1 : R) ⊗ₜ[R[ε]] e) = 1 := by dsimp only at he; rw [he, e₀.apply_symm_apply]
  have hsplit (m : M) : ∃ (r : R) (m' : M), m = (inl r : R[ε]) • e + (ε : R[ε]) • m' := by
    let r : R := e₀ ((1 : R) ⊗ₜ[R[ε]] m)
    obtain ⟨m', hm'⟩ := hker (m - (inl r : R[ε]) • e) (e₀.injective <| by
      rw [TensorProduct.tmul_sub, map_sub, map_zero, htmul_smul, show p (inl r) = r from rfl,
        LinearEquiv.map_smul, he1, smul_eq_mul, mul_one, sub_self])
    exact ⟨r, m', by rw [hm', add_comm, sub_add_cancel]⟩
  let φ : R[ε] →ₗ[R[ε]] M := LinearMap.toSpanSingleton R[ε] M e
  refine Module.Free.of_equiv (LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun s hs ↦ ?_,
    fun m ↦ ?_⟩)
  · have hfst : s.fst = 0 := by
      have h' := congrArg (fun x ↦ e₀ ((1 : R) ⊗ₜ[R[ε]] x)) hs
      rwa [LinearMap.toSpanSingleton_apply, htmul_smul, LinearEquiv.map_smul, he1, smul_eq_mul,
        mul_one, TensorProduct.tmul_zero, map_zero] at h'
    have hs_mul_ε : s * ε = 0 := by
      rw [show s = inr s.snd from by ext <;> simp [hfst], inr_eq_smul_eps, smul_mul_assoc,
        eps_mul_eps, smul_zero]
    obtain ⟨t, ht⟩ := Module.Invertible.exists_finset_sum_apply_eq_one (R := R[ε]) (M := M)
    calc s = s * ∑ q ∈ t, q.1 q.2 := by rw [ht, mul_one]
      _ = ∑ q ∈ t, s * q.1 q.2 := Finset.mul_sum _ _ _
      _ = 0 := Finset.sum_eq_zero fun q _ ↦ by
        obtain ⟨c, y, hq2⟩ := hsplit q.2
        have hse : s * q.1 e = 0 := by
          rw [← smul_eq_mul, ← LinearMap.map_smul]; change q.1 (φ s) = 0; rw [hs, map_zero]
        rw [hq2, map_add, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
          mul_add, mul_left_comm s (inl c), ← mul_assoc s ε, hs_mul_ε, zero_mul, add_zero, hse,
          mul_zero]
  · obtain ⟨r, m₁, hm₁⟩ := hsplit m; obtain ⟨r₁, m₂, hm₂⟩ := hsplit m₁
    refine ⟨inl r + inr r₁, ?_⟩
    have hε2 : (ε : R[ε]) • ((ε : R[ε]) • m₂) = 0 := by rw [smul_smul, eps_mul_eps, zero_smul]
    rw [LinearMap.toSpanSingleton_apply, add_smul, hm₁, hm₂, smul_add, hε2, add_zero, smul_smul,
      show (ε : R[ε]) * inl r₁ = inr r₁ from by ext <;> simp]

end Algebra

section Geometry

variable (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]

/-- The trivial first-order deformation scheme `X[ε] = X ×_{Spec K} Spec K[ε]`. -/
abbrev dualNumberDeformationScheme : Scheme.{u} :=
  (dualNumberDeformation (X ↘ Spec (.of K))).left

/-- The projection `X[ε] ⟶ X`. -/
abbrev dualNumberDeformationProj : dualNumberDeformationScheme K X ⟶ X :=
  pullback.fst (Over.mk (X ↘ Spec (.of K))).hom (Spec.map (CommRingCat.ofHom (algebraMap K K[ε])))

/-- The structure morphism `X[ε] ⟶ Spec K[ε]`. -/
abbrev dualNumberDeformationOver : dualNumberDeformationScheme K X ⟶ Spec (.of K[ε]) :=
  (dualNumberDeformation (X ↘ Spec (.of K))).hom

/-- The inclusion `X ⟶ X[ε]` over `ε ↦ 0`. -/
abbrev dualNumberIncl : X ⟶ dualNumberDeformationScheme K X :=
  dualNumberDeformationι (X ↘ Spec (.of K))

instance isAffineHom_dualNumberDeformationProj :
    IsAffineHom (dualNumberDeformationProj K X) :=
  MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (Over.mk (X ↘ Spec (.of K))).hom
      (Spec.map (CommRingCat.ofHom (algebraMap K K[ε])))).flip inferInstance

/-- The scaling endomorphism `X[ε] ⟶ X[ε]` induced by `dualNumberScale K c : K[ε] →ₐ[K] K[ε]`. -/
def dualNumberDeformationScale (c : K) :
    dualNumberDeformationScheme K X ⟶ dualNumberDeformationScheme K X :=
  pullback.lift (dualNumberDeformationProj K X)
    (dualNumberDeformationOver K X ≫ Spec.map (CommRingCat.ofHom (dualNumberScale K c).toRingHom))
    (by
      rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        show (dualNumberScale K c).toRingHom.comp (algebraMap K K[ε]) = algebraMap K K[ε] by
          ext r <;> simp]
      exact pullback.condition)

@[reassoc (attr := simp)] theorem dualNumberDeformationScale_proj (c : K) :
    dualNumberDeformationScale K X c ≫ dualNumberDeformationProj K X =
      dualNumberDeformationProj K X := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem dualNumberDeformationScale_over (c : K) :
    dualNumberDeformationScale K X c ≫ dualNumberDeformationOver K X =
      dualNumberDeformationOver K X ≫ Spec.map (CommRingCat.ofHom (dualNumberScale K c).toRingHom) :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)] theorem dualNumberIncl_comp_proj :
    dualNumberIncl K X ≫ dualNumberDeformationProj K X = 𝟙 X :=
  dualNumberDeformationι_fst (Over.mk (X ↘ Spec (.of K))).hom

@[reassoc (attr := simp)] theorem dualNumberIncl_comp_scale (c : K) :
    dualNumberIncl K X ≫ dualNumberDeformationScale K X c = dualNumberIncl K X := by
  refine pullback.hom_ext
    ((Category.assoc _ _ _).trans (congrArg (dualNumberIncl K X ≫ ·)
      (dualNumberDeformationScale_proj K X c))) ?_
  have hsnd : dualNumberIncl K X ≫ dualNumberDeformationOver K X =
      (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K)) :=
    dualNumberDeformationι_snd (Over.mk (X ↘ Spec (.of K))).hom
  exact (Category.assoc _ _ _).trans ((congrArg (dualNumberIncl K X ≫ ·)
    (dualNumberDeformationScale_over K X c)).trans ((Category.assoc _ _ _).symm.trans (by
      rw [hsnd, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        fstHom_comp_dualNumberScale, ← hsnd]; rfl)))

/-- The scaling action on `ker(Pic(X[ε]) → Pic(X))` induced by `dualNumberDeformationScale`. -/
def dualNumberPicKerScale (c : K) :
    (LineBundleClass.pullbackHom (dualNumberIncl K X)).ker →*
      (LineBundleClass.pullbackHom (dualNumberIncl K X)).ker where
  toFun x := ⟨LineBundleClass.pullback (dualNumberDeformationScale K X c) x.1, by
    have hx := x.2
    rw [MonoidHom.mem_ker, LineBundleClass.pullbackHom_apply] at hx ⊢
    rwa [LineBundleClass.pullback_comp, dualNumberIncl_comp_scale]⟩
  map_one' := Subtype.ext (LineBundleClass.pullback_one _)
  map_mul' x y := Subtype.ext (LineBundleClass.pullback_mul _ _ _)

@[simp]
theorem dualNumberPicKerScale_coe (c : K)
    (x : (LineBundleClass.pullbackHom (dualNumberIncl K X)).ker) :
    ((dualNumberPicKerScale K X c x : LineBundleClass (dualNumberDeformationScheme K X))) =
      LineBundleClass.pullback (dualNumberDeformationScale K X c) x.1 := by
  unfold dualNumberPicKerScale
  rfl

abbrev dualNumberOver : (dualNumberDeformationScheme K X).Over (Spec (.of K[ε])) :=
  ⟨dualNumberDeformationOver K X⟩

lemma app_baseRing_of_comp_specMap {R S : Type u} [CommRing R] [CommRing S]
    {Y Z : Scheme.{u}} [Y.Over (Spec (.of R))] [Z.Over (Spec (.of S))]
    (g : Y ⟶ Z) (φ : S →+* R)
    (hg : g ≫ (Z ↘ Spec (.of S)) = (Y ↘ Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom φ))
    (U : Z.Opens) (s : S) :
    (g.app U).hom (((Z.baseRingToStructurePresheaf S).app (op U)).hom s) =
      ((Y.baseRingToStructurePresheaf R).app (op (g ⁻¹ᵁ U))).hom (φ s) := by
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
    Scheme.baseRingToStructurePresheaf_app_eq_appLE, ← RingHom.comp_apply,
    ← CommRingCat.hom_comp, Category.assoc]
  have h1 : (Z ↘ Spec (.of S)).appLE ⊤ U (by simp) ≫ g.app U =
      (Spec.map (CommRingCat.ofHom φ)).app ⊤ ≫ (Y ↘ Spec (.of R)).appLE ⊤ (g ⁻¹ᵁ U) (by simp) := by
    have hL : (Z ↘ Spec (.of S)).appLE ⊤ U (by simp) ≫ g.app U =
        (g ≫ (Z ↘ Spec (.of S))).appLE ⊤ (g ⁻¹ᵁ U) (by simp) :=
      (congrArg (_ ≫ ·) (Scheme.Hom.appLE_eq_app g).symm).trans
        (Scheme.Hom.appLE_comp_appLE g (Z ↘ Spec (.of S)) ⊤ U (g ⁻¹ᵁ U) _ _)
    have hR : (Spec.map (CommRingCat.ofHom φ)).app ⊤ ≫
          (Y ↘ Spec (.of R)).appLE ⊤ (g ⁻¹ᵁ U) (by simp) =
        ((Y ↘ Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom φ)).appLE ⊤ (g ⁻¹ᵁ U) (by simp) :=
      (congrArg (· ≫ _) (Scheme.Hom.appLE_eq_app (Spec.map (CommRingCat.ofHom φ))
        (U := ⊤)).symm).trans (Scheme.Hom.appLE_comp_appLE (Y ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom φ)) ⊤ (Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ ⊤) (g ⁻¹ᵁ U)
          (by simp) (by simp))
    exact hL.trans ((Scheme.Hom.congr_appLE _ hg ⊤ (g ⁻¹ᵁ U) _ _).trans hR.symm)
  rw [h1]
  exact (congrArg (fun k ↦ k.hom s) (((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (Y ↘ Spec (.of R)).appLE ⊤ (g ⁻¹ᵁ U) (by simp))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)))).trans (Category.assoc _ _ _))).symm

/-- The canonical ring map `Γ(X, U)[ε] →+* Γ(X[ε], π⁻¹ U)` sending `a + b ε ↦ π^*(a) + π^*(b) ε`. -/
def dualNumberToSections (U : X.Opens) :
    (Γ(X, U))[ε] →+* Γ(dualNumberDeformationScheme K X, dualNumberDeformationProj K X ⁻¹ᵁ U) :=
  letI := dualNumberOver K X; let π := dualNumberDeformationProj K X
  letI : Algebra Γ(X, U) Γ(dualNumberDeformationScheme K X, π ⁻¹ᵁ U) := (π.app U).hom.toAlgebra
  (DualNumber.lift ⟨(Algebra.ofId Γ(X, U) _,
    ((dualNumberDeformationScheme K X).baseRingToStructurePresheaf K[ε] |>.app (op (π ⁻¹ᵁ U))).hom ε),
    by rw [← map_mul, eps_mul_eps, map_zero], fun _ ↦ Commute.all _ _⟩).toRingHom

lemma dualNumberToSections_inl (U : X.Opens) (a : Γ(X, U)) :
    dualNumberToSections K X U (inl a) = (dualNumberDeformationProj K X |>.app U).hom a := by
  simp [dualNumberToSections, Algebra.ofId_apply, RingHom.algebraMap_toAlgebra]

lemma dualNumberToSections_eps (U : X.Opens) :
    letI := dualNumberOver K X
    dualNumberToSections K X U ε =
      ((dualNumberDeformationScheme K X).baseRingToStructurePresheaf K[ε] |>.app
        (op (dualNumberDeformationProj K X ⁻¹ᵁ U))).hom ε := by
  simp [dualNumberToSections]

lemma dualNumberToSections_natural {U V : X.Opens} (i : V ⟶ U) :
    ((dualNumberDeformationScheme K X).presheaf.map
        ((TopologicalSpace.Opens.map (dualNumberDeformationProj K X).base).map i).op).hom.comp
        (dualNumberToSections K X U) =
      (dualNumberToSections K X V).comp
        (AlgHom.dualNumberMap (R := ℤ) (X.presheaf.map i.op).hom.toIntAlgHom).toRingHom := by
  let _ := dualNumberOver K X
  refine dualNumber_ringHom_ext (fun a ↦ ?_) ?_
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.dualNumberMap_inl, dualNumberToSections_inl]
    exact (ConcreteCategory.congr_hom ((dualNumberDeformationProj K X).c.naturality i.op) a).symm
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.dualNumberMap_eps, dualNumberToSections_eps]
    exact (ConcreteCategory.congr_hom (((dualNumberDeformationScheme K X).baseRingToStructurePresheaf
      K[ε]).naturality ((TopologicalSpace.Opens.map (dualNumberDeformationProj K X).base).map
        i).op) ε).symm

lemma appLE_incl_comp_dualNumberToSections (U : X.Opens)
    (hU_le : U ≤ dualNumberIncl K X ⁻¹ᵁ (dualNumberDeformationProj K X ⁻¹ᵁ U)) :
    ((dualNumberIncl K X).appLE (dualNumberDeformationProj K X ⁻¹ᵁ U) U hU_le).hom.comp
      (dualNumberToSections K X U) = (TrivSqZeroExt.fstHom ℤ Γ(X, U) Γ(X, U) : _ →+* _) := by
  let _ := dualNumberOver K X
  refine dualNumber_ringHom_ext (fun a ↦ ?_) ?_
  · simp only [RingHom.comp_apply, dualNumberToSections_inl, RingHom.coe_coe, fstHom_apply, fst_inl]
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp,
      ← Scheme.Hom.appLE_eq_app (dualNumberDeformationProj K X) (U := U),
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_eq_id_of_eq_id (dualNumberIncl_comp_proj K X)]
    rfl
  · simp only [RingHom.comp_apply, dualNumberToSections_eps, RingHom.coe_coe, fstHom_apply, fst_eps]
    have happ := app_baseRing_of_comp_specMap (dualNumberIncl K X)
      (TrivSqZeroExt.fstHom K K K : K[ε] →+* K)
      (dualNumberDeformationι_snd (Over.mk (X ↘ Spec (.of K))).hom)
      (dualNumberDeformationProj K X ⁻¹ᵁ U) ε
    change (X.presheaf.map (homOfLE hU_le).op).hom
      (((dualNumberIncl K X).app (dualNumberDeformationProj K X ⁻¹ᵁ U)).hom _) = 0
    rw [happ, show (TrivSqZeroExt.fstHom K K K : K[ε] →+* K) ε = 0 from by simp, map_zero, map_zero]


end Geometry

end Lib.HilbertModularForms.Geometry.Crystalline
