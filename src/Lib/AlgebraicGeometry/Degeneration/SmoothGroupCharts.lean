module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Lib.AlgebraicGeometry.Degeneration.SmoothGroupChartsBase
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma

/-!
# Local Group-Law Charts Around the Identity of a Smooth Commutative Group Scheme

Constructs a local affine chart around the identity `e0` of a smooth commutative group scheme
`A` over a field `K`:

* `Lib.AlgebraicGeometry.Degeneration.GroupChartAtOne`: bundles an affine open `W₀ ∋ e0` with
  standard-smooth sections of relative dimension `g`, the identity character `eps`, a basic open
  `W₁ = D(h) ∋ e0` with `Γ(A, W₁) ≃ₐ[K] Localization.Away h`, an element
  `F : Γ(A, W₀) ⊗[K] Γ(A, W₀)` with `(eps ⊗ eps)(F) ≠ 0`, `comul : Γ(A, W₀) →ₐ[K] Away F`,
  and `coinv : Γ(A, W₀) →ₐ[K] Away h`.
* `GroupChartAtOne.pointOfAlgHom`, `pointOfAlgHom_comp_eps`, `pointOfAlgHom_comul`,
  `pointOfAlgHom_coinv`: functoriality on `B`-points `Γ(A, W₀) →ₐ[K] B`.
* `Lib.AlgebraicGeometry.Degeneration.exists_groupChart_at_one`: existence inside any open
  neighborhood of `e0`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open scoped CategoryTheory.MonObj CategoryTheory.Obj MonoidalCategory

namespace Lib.AlgebraicGeometry.Degeneration

/-- Helper: `Spec.map (lift p q)` composed with `(pullbackSpecIso K R₀ R₀).inv` and `j₀ ⊗ₘ j₀`
equals the pullback lift of `Spec.map p ≫ W₀.fromSpec` and `Spec.map q ≫ W₀.fromSpec`. -/
private lemma specMap_lift_pullbackSpecIso {K B : Type} [Field K] [CommRing B] [Algebra K B]
    (A : Over (Spec (CommRingCat.of K))) {W₀ : A.left.Opens} (hW₀ : IsAffineOpen W₀)
    (p q : letI := A.hom.sectionsAlgebra W₀; Γ(A.left, W₀) →ₐ[K] B) :
    letI := A.hom.sectionsAlgebra W₀
    let j₀ : Over.mk (Spec.algebraMap K Γ(A.left, W₀)) ⟶ A :=
      Over.homMk hW₀.fromSpec (A.hom.fromSpec_toSpec hW₀)
    let pq := Algebra.TensorProduct.lift p q (fun _ _ ↦ Commute.all _ _)
    Spec.map (CommRingCat.ofHom pq.toRingHom) ≫
      (pullbackSpecIso K Γ(A.left, W₀) Γ(A.left, W₀)).inv ≫ (j₀ ⊗ₘ j₀).left =
      pullback.lift (Spec.map (CommRingCat.ofHom p.toRingHom) ≫ hW₀.fromSpec)
        (Spec.map (CommRingCat.ofHom q.toRingHom) ≫ hW₀.fromSpec) (by
          simp only [Category.assoc, A.hom.fromSpec_toSpec hW₀, ← Spec.map_comp,
            ← CommRingCat.ofHom_comp]; congr 2; ext x; exact (p.commutes x).trans (q.commutes x).symm) := by
  let := A.hom.sectionsAlgebra W₀
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, Category.assoc, Over.tensorHom_left_fst]
    change _ ≫ (pullbackSpecIso K _ _).inv ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.left, W₀))))
        (Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.left, W₀)))) ≫ hW₀.fromSpec = _
    rw [pullbackSpecIso_inv_fst_assoc, Limits.pullback.lift_fst, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp]
    congr 3; ext x; exact (Algebra.TensorProduct.lift_tmul p q (fun _ _ ↦ Commute.all _ _) x 1).trans (by simp)
  · rw [Category.assoc, Category.assoc, Over.tensorHom_left_snd]
    change _ ≫ (pullbackSpecIso K _ _).inv ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.left, W₀))))
        (Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.left, W₀)))) ≫ hW₀.fromSpec = _
    rw [pullbackSpecIso_inv_snd_assoc, Limits.pullback.lift_snd, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp]
    congr 3; ext x; exact (Algebra.TensorProduct.lift_tmul p q (fun _ _ ↦ Commute.all _ _) 1 x).trans (by simp)

/-- Helper: every point of `Spec (Localization.Away f)` maps into `PrimeSpectrum.basicOpen f`. -/
private lemma mem_basicOpen_localizationAway {R : Type} [CommRing R] (f : R)
    (x : Spec (.of (Localization.Away f))) :
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) x ∈
      PrimeSpectrum.basicOpen f := by
  have hx : Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) x ∈
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))).opensRange := ⟨x, rfl⟩
  rwa [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) f] at hx

/-- Helper: if `comap φ (closedPoint K) ∈ D(f)`, then `φ f ≠ 0`. -/
private lemma ringHom_apply_ne_zero_of_mem_basicOpen {K R : Type} [Field K] [CommRing R]
    (φ : R →+* K) (f : R)
    (hf : PrimeSpectrum.comap φ (IsLocalRing.closedPoint K) ∈ PrimeSpectrum.basicOpen f) :
    φ f ≠ 0 := by
  by_contra h0
  exact (PrimeSpectrum.mem_basicOpen f (PrimeSpectrum.comap φ (IsLocalRing.closedPoint K))).mp hf
    (by simp [h0])

/-- A local affine chart around the identity `e0` of a smooth group scheme `A` over `K`, carrying
an affine open `W₀ ∋ e0`, identity character `eps`, basic open `W₁ = D(h) ∋ e0` mapped into `W₀`
by inversion, and basic affine open `D(F) ⊆ W₀ ×_K W₀` mapped into `W₀` by multiplication. -/
structure GroupChartAtOne (g : ℕ) {K : Type} [Field K]
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] (W_init : A.left.Opens) where
  W₀ : A.left.Opens
  W₀_affine : IsAffineOpen W₀
  W₀_le : W₀ ≤ W_init
  e0_mem_W₀ : (MonObj.one (X := A)).left (IsLocalRing.closedPoint K) ∈ W₀
  W₀_smooth : (A.hom.appLE ⊤ W₀ le_top).hom.IsStandardSmoothOfRelativeDimension g
  h : Γ(A.left, W₀)
  W₁ : A.left.Opens
  W₁_eq : W₁ = A.left.basicOpen h
  W₁_le : W₁ ≤ W₀
  W₁_affine : IsAffineOpen W₁
  e0_mem_W₁ : (MonObj.one (X := A)).left (IsLocalRing.closedPoint K) ∈ W₁
  eps : letI := A.hom.sectionsAlgebra W₀; Γ(A.left, W₀) →ₐ[K] K
  res : letI := A.hom.sectionsAlgebra W₀; letI := A.hom.sectionsAlgebra W₁; Γ(A.left, W₀) →ₐ[K] Γ(A.left, W₁)
  W₁_algEquiv : letI := A.hom.sectionsAlgebra W₀; letI := A.hom.sectionsAlgebra W₁; Γ(A.left, W₁) ≃ₐ[K] Localization.Away h
  eps_h_ne_zero : eps h ≠ 0
  F : letI := A.hom.sectionsAlgebra W₀; Γ(A.left, W₀) ⊗[K] Γ(A.left, W₀)
  eps_F_ne_zero : letI := A.hom.sectionsAlgebra W₀; (Algebra.TensorProduct.lift eps eps (fun _ _ ↦ Commute.all _ _)) F ≠ 0
  comul : letI := A.hom.sectionsAlgebra W₀; Γ(A.left, W₀) →ₐ[K] Localization.Away F
  coinv : letI := A.hom.sectionsAlgebra W₀; Γ(A.left, W₀) →ₐ[K] Localization.Away h
  fromSpec_eps : letI := A.hom.sectionsAlgebra W₀
    Spec.map (CommRingCat.ofHom eps.toRingHom) ≫ W₀_affine.fromSpec = (MonObj.one (X := A)).left
  fromSpec_comul : letI := A.hom.sectionsAlgebra W₀
    let j₀ : Over.mk (Spec.algebraMap K Γ(A.left, W₀)) ⟶ A :=
      Over.homMk W₀_affine.fromSpec (A.hom.fromSpec_toSpec W₀_affine)
    Spec.map (CommRingCat.ofHom comul.toRingHom) ≫ W₀_affine.fromSpec =
      Spec.map (CommRingCat.ofHom (algebraMap (Γ(A.left, W₀) ⊗[K] Γ(A.left, W₀))
        (Localization.Away F))) ≫
        (pullbackSpecIso K Γ(A.left, W₀) Γ(A.left, W₀)).inv ≫ (j₀ ⊗ₘ j₀).left ≫ μ[A].left
  fromSpec_coinv : letI := A.hom.sectionsAlgebra W₀
    Spec.map (CommRingCat.ofHom coinv.toRingHom) ≫ W₀_affine.fromSpec =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(A.left, W₀) (Localization.Away h))) ≫
        W₀_affine.fromSpec ≫ ι[A].left

namespace GroupChartAtOne

/-- The `B`-point `Over.mk (Spec.algebraMap K B) ⟶ A` associated to a `K`-algebra homomorphism
`p : Γ(A.left, C.W₀) →ₐ[K] B`. -/
def pointOfAlgHom {g : ℕ} {K : Type} [Field K] {A : Over (Spec (CommRingCat.of K))}
    [GrpObj A] {W_init : A.left.Opens} (C : GroupChartAtOne g A W_init)
    {B : Type} [CommRing B] [Algebra K B]
    (p : letI := A.hom.sectionsAlgebra C.W₀; Γ(A.left, C.W₀) →ₐ[K] B) :
    Over.mk (Spec.algebraMap K B) ⟶ A := by
  letI := A.hom.sectionsAlgebra C.W₀
  refine Over.homMk (Spec.map (CommRingCat.ofHom p.toRingHom) ≫ C.W₀_affine.fromSpec) ?_
  rw [Category.assoc, A.hom.fromSpec_toSpec C.W₀_affine, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; ext x; exact p.commutes x

/-- `C.W₀` sections form a standard-smooth `K`-algebra of relative dimension `g`. -/
theorem isStandardSmooth {g : ℕ} {K : Type} [Field K] {A : Over (Spec (CommRingCat.of K))}
    [GrpObj A] {W_init : A.left.Opens} (C : GroupChartAtOne g A W_init) :
    letI := A.hom.sectionsAlgebra C.W₀
    Algebra.IsStandardSmoothOfRelativeDimension g K Γ(A.left, C.W₀) :=
  isStandardSmoothOfRelativeDimension_sectionsAlgebra A C.W₀ C.W₀_smooth

/-- The `B`-point induced by `eps` is the group identity in `A(B)`. -/
theorem pointOfAlgHom_comp_eps {g : ℕ} {K : Type} [Field K] {A : Over (Spec (CommRingCat.of K))}
    [GrpObj A] {W_init : A.left.Opens} (C : GroupChartAtOne g A W_init)
    {B : Type} [CommRing B] [Algebra K B] :
    letI := A.hom.sectionsAlgebra C.W₀
    C.pointOfAlgHom ((Algebra.ofId K B).comp C.eps) = (1 : Over.mk (Spec.algebraMap K B) ⟶ A) := by
  let := A.hom.sectionsAlgebra C.W₀
  ext1
  change Spec.map (CommRingCat.ofHom ((Algebra.ofId K B).toRingHom.comp C.eps.toRingHom)) ≫
    C.W₀_affine.fromSpec = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, C.fromSpec_eps]
  rfl

/-- Functoriality of multiplication: if `(p ⊗ q)(F)` is a unit in `B`, then the lift of `comul`
along `p ⊗ q` represents `p * q` in `A(B)`. -/
theorem pointOfAlgHom_comul {g : ℕ} {K : Type} [Field K] {A : Over (Spec (CommRingCat.of K))}
    [GrpObj A] {W_init : A.left.Opens} (C : GroupChartAtOne g A W_init)
    {B : Type} [CommRing B] [Algebra K B]
    (p q : letI := A.hom.sectionsAlgebra C.W₀; Γ(A.left, C.W₀) →ₐ[K] B)
    (hpq : letI := A.hom.sectionsAlgebra C.W₀
      IsUnit ((Algebra.TensorProduct.lift p q (fun _ _ ↦ Commute.all _ _)) C.F)) :
    letI := A.hom.sectionsAlgebra C.W₀
    C.pointOfAlgHom ((IsLocalization.Away.liftAlgHom C.F hpq).comp C.comul) =
      C.pointOfAlgHom p * C.pointOfAlgHom q := by
  let := A.hom.sectionsAlgebra C.W₀
  let pq := Algebra.TensorProduct.lift p q (fun _ _ ↦ Commute.all _ _)
  let pq_loc : Localization.Away C.F →ₐ[K] B := IsLocalization.Away.liftAlgHom C.F hpq
  have hcomp_loc : pq_loc.toRingHom.comp (algebraMap _ (Localization.Away C.F)) = pq.toRingHom := by
    rw [IsLocalization.Away.liftAlgHom_toRingHom]; exact IsLocalization.Away.lift_comp C.F hpq
  ext1
  rw [Hom.mul_def, Over.comp_left, Over.lift_left]
  change Spec.map (CommRingCat.ofHom (pq_loc.toRingHom.comp C.comul.toRingHom)) ≫
    C.W₀_affine.fromSpec = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, C.fromSpec_comul,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp_loc]
  simp only [← Category.assoc]
  exact congrArg (· ≫ μ[A].left) (specMap_lift_pullbackSpecIso A C.W₀_affine p q)

/-- Functoriality of inversion: if `p(h)` is a unit in `B`, then the lift of `coinv` along `p`
represents `p⁻¹` in `A(B)`. -/
theorem pointOfAlgHom_coinv {g : ℕ} {K : Type} [Field K] {A : Over (Spec (CommRingCat.of K))}
    [GrpObj A] {W_init : A.left.Opens} (C : GroupChartAtOne g A W_init)
    {B : Type} [CommRing B] [Algebra K B]
    (p : letI := A.hom.sectionsAlgebra C.W₀; Γ(A.left, C.W₀) →ₐ[K] B)
    (hp : letI := A.hom.sectionsAlgebra C.W₀; IsUnit (p C.h)) :
    letI := A.hom.sectionsAlgebra C.W₀
    C.pointOfAlgHom ((IsLocalization.Away.liftAlgHom C.h hp).comp C.coinv) =
      (C.pointOfAlgHom p)⁻¹ := by
  let := A.hom.sectionsAlgebra C.W₀
  let p_loc : Localization.Away C.h →ₐ[K] B := IsLocalization.Away.liftAlgHom C.h hp
  have hcomp_loc : p_loc.toRingHom.comp (algebraMap _ (Localization.Away C.h)) = p.toRingHom := by
    rw [IsLocalization.Away.liftAlgHom_toRingHom]; exact IsLocalization.Away.lift_comp C.h hp
  ext1
  rw [Hom.inv_def, Over.comp_left]
  change Spec.map (CommRingCat.ofHom (p_loc.toRingHom.comp C.coinv.toRingHom)) ≫
    C.W₀_affine.fromSpec = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    C.fromSpec_coinv, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp_loc]
  simp only [pointOfAlgHom, Over.homMk_left, Category.assoc]

end GroupChartAtOne

/-- Factor a morphism `f : Spec (.of B) ⟶ A.left` over `Spec (.of K)` whose range lies in `W₀`
into a `K`-algebra homomorphism `Γ(A.left, W₀) →ₐ[K] B`. -/
private def algHomOfRangeSubsetFromSpec {K B : Type} [Field K] [CommRing B] [Algebra K B]
    (A : Over (Spec (CommRingCat.of K))) {W₀ : A.left.Opens} (hW₀ : IsAffineOpen W₀)
    (f : Spec (.of B) ⟶ A.left) (hf_over : f ≫ A.hom = Spec.algebraMap K B)
    (hf_range : Set.range f ⊆ Set.range hW₀.fromSpec) :
    letI := A.hom.sectionsAlgebra W₀
    { φ : Γ(A.left, W₀) →ₐ[K] B //
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hW₀.fromSpec = f } := by
  letI := A.hom.sectionsAlgebra W₀
  let l := IsOpenImmersion.lift hW₀.fromSpec f hf_range
  have hl_fac : l ≫ hW₀.fromSpec = f := IsOpenImmersion.lift_fac hW₀.fromSpec f hf_range
  have hl_over : l ≫ Spec.algebraMap K Γ(A.left, W₀) = Spec.algebraMap K B := by
    change l ≫ Spec.map (CommRingCat.ofHom (@algebraMap K Γ(A.left, W₀) _ _
      (A.hom.sectionsAlgebra W₀))) = Spec.algebraMap K B
    rw [← A.hom.fromSpec_toSpec hW₀, ← Category.assoc, hl_fac, hf_over]
  refine ⟨Spec.homEquivAlgHom ⟨l, hl_over⟩, ?_⟩
  have hspec : Spec.map (CommRingCat.ofHom (Spec.homEquivAlgHom ⟨l, hl_over⟩).toRingHom) = l := by
    rw [← Spec.homEquivAlgHom_symm_apply_val, Equiv.symm_apply_apply]
  rw [hspec, hl_fac]

/-- Helper for the inversion neighborhood `W₁ = D(h) ∋ e0` and `coinv`. -/
private theorem exists_invChartAtOne {K : Type} [Field K] (A : Over (Spec (CommRingCat.of K)))
    [GrpObj A] {W₀ : A.left.Opens} (hW₀ : IsAffineOpen W₀)
    (he0_W₀ : (MonObj.one (X := A)).left (IsLocalRing.closedPoint K) ∈ W₀)
    (eps : letI := A.hom.sectionsAlgebra W₀; Γ(A.left, W₀) →ₐ[K] K)
    (heps_fac : letI := A.hom.sectionsAlgebra W₀
      Spec.map (CommRingCat.ofHom eps.toRingHom) ≫ hW₀.fromSpec = (MonObj.one (X := A)).left) :
    let := A.hom.sectionsAlgebra W₀
    ∃ (h : Γ(A.left, W₀)),
      (MonObj.one (X := A)).left (IsLocalRing.closedPoint K) ∈ A.left.basicOpen h ∧
      eps h ≠ 0 ∧
      ∃ (_ : letI := A.hom.sectionsAlgebra (A.left.basicOpen h)
          Γ(A.left, W₀) →ₐ[K] Γ(A.left, A.left.basicOpen h))
        (_ : letI := A.hom.sectionsAlgebra (A.left.basicOpen h)
          Γ(A.left, A.left.basicOpen h) ≃ₐ[K] Localization.Away h)
        (coinv : Γ(A.left, W₀) →ₐ[K] Localization.Away h),
        Spec.map (CommRingCat.ofHom coinv.toRingHom) ≫ hW₀.fromSpec =
          Spec.map (CommRingCat.ofHom (algebraMap Γ(A.left, W₀) (Localization.Away h))) ≫
            hW₀.fromSpec ≫ ι[A].left := by
  let e0 := (MonObj.one (X := A)).left (IsLocalRing.closedPoint K)
  have he0_inv : e0 ∈ ι[A].left ⁻¹ᵁ W₀ := by
    change ι[A].left e0 ∈ W₀
    have h1 := congrArg (fun f : 𝟙_ (Over (Spec (.of K))) ⟶ A ↦
      f.left (IsLocalRing.closedPoint K)) (GrpObj.one_inv (G := A))
    change ι[A].left e0 = e0 at h1
    exact h1.symm ▸ he0_W₀
  obtain ⟨h, hh_le, he0_h⟩ := hW₀.exists_basicOpen_le ⟨e0, he0_inv⟩ he0_W₀
  let := A.hom.sectionsAlgebra W₀; let W₁ := A.left.basicOpen h
  have hW₁_le : W₁ ≤ W₀ := A.left.basicOpen_le h
  let := A.hom.sectionsAlgebra W₁; let res : Γ(A.left, W₀) →ₐ[K] Γ(A.left, W₁) := A.hom.resₐ hW₁_le
  have hlocW₁ : IsLocalization.Away h Γ(A.left, W₁) := hW₀.isLocalization_basicOpen h
  let : Algebra Γ(A.left, W₀) Γ(A.left, W₁) :=
    (A.left.presheaf.map (homOfLE hW₁_le).op).hom.toAlgebra
  have halg : algebraMap Γ(A.left, W₀) Γ(A.left, W₁) = res.toRingHom :=
    (A.hom.resₐ_toRingHom hW₁_le).symm
  let : IsScalarTower K Γ(A.left, W₀) Γ(A.left, W₁) :=
    IsScalarTower.of_algebraMap_eq' (halg ▸ res.comp_algebraMap.symm)
  let W₁_equiv : Γ(A.left, W₁) ≃ₐ[K] Localization.Away h :=
    (IsLocalization.algEquiv (.powers h) Γ(A.left, W₁) (Localization.Away h)).restrictScalars K
  have heps_h : eps h ≠ 0 := by
    let ptK : Spec (.of K) := IsLocalRing.closedPoint K
    have hpt := congrArg (fun f : Spec (.of K) ⟶ A.left ↦ f ptK) heps_fac
    change hW₀.fromSpec (Spec.map (CommRingCat.ofHom eps.toRingHom) ptK) = e0 at hpt
    have hmem : Spec.map (CommRingCat.ofHom eps.toRingHom) ptK ∈
        hW₀.fromSpec ⁻¹ᵁ A.left.basicOpen h :=
      show hW₀.fromSpec _ ∈ A.left.basicOpen h from hpt.symm ▸ he0_h
    rw [hW₀.fromSpec_preimage_basicOpen] at hmem
    exact ringHom_apply_ne_zero_of_mem_basicOpen eps.toRingHom h hmem
  let ι_h : Spec (.of (Localization.Away h)) ⟶ A.left :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(A.left, W₀) (Localization.Away h))) ≫
      hW₀.fromSpec ≫ ι[A].left
  have hι_over : ι_h ≫ A.hom = Spec.algebraMap K (Localization.Away h) := by
    simp only [ι_h, Category.assoc, Over.w ι[A], A.hom.fromSpec_toSpec hW₀, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
  have hι_range : Set.range ι_h ⊆ Set.range hW₀.fromSpec := by
    rintro _ ⟨x, rfl⟩; rw [hW₀.range_fromSpec]; refine hh_le ?_
    change Spec.map (CommRingCat.ofHom (algebraMap Γ(A.left, W₀) (Localization.Away h))) x ∈
      hW₀.fromSpec ⁻¹ᵁ A.left.basicOpen h
    rw [hW₀.fromSpec_preimage_basicOpen]; exact mem_basicOpen_localizationAway h x
  obtain ⟨coinv, hcoinv_fac⟩ := algHomOfRangeSubsetFromSpec A hW₀ ι_h hι_over hι_range
  exact ⟨h, he0_h, heps_h, res, W₁_equiv, coinv, hcoinv_fac⟩

/-- Helper for the comultiplication neighborhood `D(F) ⊆ W₀ ×_K W₀` and `comul`. -/
private theorem exists_mulChartAtOne {K : Type} [Field K] (A : Over (Spec (CommRingCat.of K)))
    [GrpObj A] {W₀ : A.left.Opens} (hW₀ : IsAffineOpen W₀)
    (he0_W₀ : (MonObj.one (X := A)).left (IsLocalRing.closedPoint K) ∈ W₀)
    (eps : letI := A.hom.sectionsAlgebra W₀; Γ(A.left, W₀) →ₐ[K] K)
    (heps_fac : letI := A.hom.sectionsAlgebra W₀
      Spec.map (CommRingCat.ofHom eps.toRingHom) ≫ hW₀.fromSpec = (MonObj.one (X := A)).left) :
    let := A.hom.sectionsAlgebra W₀
    ∃ (F : Γ(A.left, W₀) ⊗[K] Γ(A.left, W₀)),
      (Algebra.TensorProduct.lift eps eps (fun _ _ ↦ Commute.all _ _)) F ≠ 0 ∧
      ∃ (comul : Γ(A.left, W₀) →ₐ[K] Localization.Away F),
        let φ := Spec.algebraMap K Γ(A.left, W₀)
        let j₀ : Over.mk φ ⟶ A := Over.homMk hW₀.fromSpec (A.hom.fromSpec_toSpec hW₀)
        Spec.map (CommRingCat.ofHom comul.toRingHom) ≫ hW₀.fromSpec =
          Spec.map (CommRingCat.ofHom (algebraMap (Γ(A.left, W₀) ⊗[K] Γ(A.left, W₀))
            (Localization.Away F))) ≫
            (pullbackSpecIso K Γ(A.left, W₀) Γ(A.left, W₀)).inv ≫ (j₀ ⊗ₘ j₀).left ≫ μ[A].left := by
  let := A.hom.sectionsAlgebra W₀
  let R₀ := Γ(A.left, W₀)
  let φ := Spec.algebraMap K R₀
  let j₀ : Over.mk φ ⟶ A := Over.homMk hW₀.fromSpec (A.hom.fromSpec_toSpec hW₀)
  let m_prod : Spec (.of (R₀ ⊗[K] R₀)) ⟶ A.left :=
    (pullbackSpecIso K R₀ R₀).inv ≫ (j₀ ⊗ₘ j₀).left ≫ μ[A].left
  have hm_over : m_prod ≫ A.hom = Spec.algebraMap K (R₀ ⊗[K] R₀) := by
    have hjμ : ((j₀ ⊗ₘ j₀).left ≫ μ[A].left) ≫ A.hom = pullback.fst φ φ ≫ φ := by
      rw [← Over.comp_left, Over.w ((j₀ ⊗ₘ j₀) ≫ μ[A])]
      rfl
    rw [show m_prod ≫ A.hom = (pullbackSpecIso K R₀ R₀).inv ≫
      (((j₀ ⊗ₘ j₀).left ≫ μ[A].left) ≫ A.hom) from by simp only [m_prod, Category.assoc], hjμ]
    change (pullbackSpecIso K R₀ R₀).inv ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K R₀)))
        (Spec.map (CommRingCat.ofHom (algebraMap K R₀))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K R₀)) = _
    rw [pullbackSpecIso_inv_fst_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let eps_prod := Algebra.TensorProduct.lift eps eps (fun _ _ ↦ Commute.all _ _)
  let ptK : Spec (.of K) := IsLocalRing.closedPoint K
  let x₀ : Spec (.of (R₀ ⊗[K] R₀)) := Spec.map (CommRingCat.ofHom eps_prod.toRingHom) ptK
  have hx₀_mem : x₀ ∈ m_prod ⁻¹ᵁ W₀ := by
    change m_prod x₀ ∈ W₀
    have hcomp_m : Spec.map (CommRingCat.ofHom eps_prod.toRingHom) ≫ m_prod =
        (MonObj.one (X := A)).left := by
      have hlift : Spec.map (CommRingCat.ofHom eps_prod.toRingHom) ≫
          (pullbackSpecIso K R₀ R₀).inv ≫ (j₀ ⊗ₘ j₀).left =
          (CartesianMonoidalCategory.lift η[A] η[A]).left := by
        refine (specMap_lift_pullbackSpecIso A hW₀ eps eps).trans ?_
        rw [Over.lift_left]
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst, Limits.pullback.lift_fst, heps_fac]
        · rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd, heps_fac]
      have hone_mul : CartesianMonoidalCategory.lift η[A] η[A] ≫ μ[A] = η[A] := by
        have hmul : (1 : 𝟙_ (Over (Spec (.of K))) ⟶ A) * 1 = 1 := mul_one 1
        have hunit : SemiCartesianMonoidalCategory.toUnit (𝟙_ (Over (Spec (.of K)))) = 𝟙 _ :=
          CartesianMonoidalCategory.toUnit_unique _ _
        rwa [Hom.mul_def, Hom.one_def, hunit, Category.id_comp] at hmul
      calc Spec.map (CommRingCat.ofHom eps_prod.toRingHom) ≫ m_prod
          = (Spec.map (CommRingCat.ofHom eps_prod.toRingHom) ≫
              (pullbackSpecIso K R₀ R₀).inv ≫ (j₀ ⊗ₘ j₀).left) ≫ μ[A].left := by
            simp only [m_prod, Category.assoc]
        _ = (CartesianMonoidalCategory.lift η[A] η[A] ≫ μ[A]).left := by rw [hlift, Over.comp_left]
        _ = η[A].left := congrArg Over.Hom.left hone_mul
    have hx₀_eq := congrArg (fun f : Spec (.of K) ⟶ A.left ↦ f ptK) hcomp_m
    change m_prod x₀ = (MonObj.one (X := A)).left ptK at hx₀_eq
    exact hx₀_eq ▸ he0_W₀
  obtain ⟨_, ⟨_, ⟨F, rfl⟩, rfl⟩, hx₀F, hFW₀⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx₀_mem (m_prod ⁻¹ᵁ W₀).isOpen
  have heps_F : eps_prod F ≠ 0 :=
    ringHom_apply_ne_zero_of_mem_basicOpen eps_prod.toRingHom F hx₀F
  let ι_F : Spec (.of (Localization.Away F)) ⟶ A.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (R₀ ⊗[K] R₀) (Localization.Away F))) ≫ m_prod
  have hιF_over : ι_F ≫ A.hom = Spec.algebraMap K (Localization.Away F) := by
    simp only [ι_F, Category.assoc, hm_over]
    unfold Spec.algebraMap
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hιF_range : Set.range ι_F ⊆ Set.range hW₀.fromSpec := by
    rintro _ ⟨x, rfl⟩; rw [hW₀.range_fromSpec]; exact hFW₀ (mem_basicOpen_localizationAway F x)
  obtain ⟨comul, hcomul_fac⟩ := algHomOfRangeSubsetFromSpec A hW₀ ι_F hιF_over hιF_range
  exact ⟨F, heps_F, comul, hcomul_fac⟩

/-- Existence of a local group-law chart around the identity `e0` of a smooth commutative group
scheme `A` over a field `K`, refining a given open neighborhood `W_init` of `e0`. -/
theorem exists_groupChart_at_one {g : ℕ} {K : Type} [Field K]
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A]
    [SmoothOfRelativeDimension g A.hom] (W_init : A.left.Opens)
    (he0 : (MonObj.one (X := A)).left (IsLocalRing.closedPoint K) ∈ W_init) :
    Nonempty (GroupChartAtOne g A W_init) := by
  obtain ⟨W₀, hW₀, hW₀_le, he0_W₀, hW₀_smooth⟩ :=
    exists_standardSmooth_affineOpen_le (g := g) A W_init he0
  let := A.hom.sectionsAlgebra W₀
  have he_range : Set.range (MonObj.one (X := A)).left ⊆ Set.range hW₀.fromSpec := by
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum K) p (IsLocalRing.closedPoint K), hW₀.range_fromSpec]
    exact he0_W₀
  have he_over : (MonObj.one (X := A)).left ≫ A.hom = Spec.algebraMap K K := by
    unfold Spec.algebraMap
    rw [Over.w η[A], Over.tensorUnit_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  obtain ⟨eps, heps_fac⟩ :=
    algHomOfRangeSubsetFromSpec A hW₀ (MonObj.one (X := A)).left he_over he_range
  obtain ⟨h, he0_h, heps_h, res, W₁_equiv, coinv, hcoinv_fac⟩ :=
    exists_invChartAtOne A hW₀ he0_W₀ eps heps_fac
  obtain ⟨F, heps_F, comul, hcomul_fac⟩ := exists_mulChartAtOne A hW₀ he0_W₀ eps heps_fac
  exact ⟨{ W₀, W₀_affine := hW₀, W₀_le := hW₀_le, e0_mem_W₀ := he0_W₀, W₀_smooth := hW₀_smooth
           h, W₁ := A.left.basicOpen h, W₁_eq := rfl, W₁_le := A.left.basicOpen_le h
           W₁_affine := hW₀.basicOpen h, e0_mem_W₁ := he0_h, eps, res, W₁_algEquiv := W₁_equiv
           eps_h_ne_zero := heps_h, F, eps_F_ne_zero := heps_F, comul, coinv
           fromSpec_eps := heps_fac, fromSpec_comul := hcomul_fac, fromSpec_coinv := hcoinv_fac }⟩

end Lib.AlgebraicGeometry.Degeneration
