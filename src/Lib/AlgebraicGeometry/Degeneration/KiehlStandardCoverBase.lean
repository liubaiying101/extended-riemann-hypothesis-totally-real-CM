module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Topology.Sheaves.Presheaf
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Comap
public import TauCeti.RingTheory.Affinoid.QuotientNorm
public import TauCeti.RingTheory.Affinoid.Subdomain.Laurent
import Lib.AlgebraicGeometry.Degeneration.StandardCoverCech
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Base Infrastructure for Kiehl Descent on Standard Rational Covers

Provides projective base-change/retract gluing, standard-cover pullback gluing,
`LaurentFraction` subdomain comparison (`laurentSubdomainEquiv_aux`), and `HasCocycleModule`
for `KiehlStandardCover`.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open TensorProduct TauCeti

universe u

section Helpers

private def stdTensorPiEquiv (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) :
    (S ⊗[R] (Fin n → R)) ≃ₗ[S] (Fin n → S) :=
  LinearEquiv.ofLinearMap
    (AlgebraTensorModule.lift
      { toFun := fun s ↦ ⟨⟨fun v i ↦ s * algebraMap R S (v i), fun _ _ ↦ funext fun _ ↦ by simp [mul_add]⟩,
          fun _ _ ↦ funext fun _ ↦ by simp [Algebra.smul_def]; ring⟩
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ add_mul _ _ _
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ mul_assoc _ _ _ })
    (Fintype.linearCombination S fun i : Fin n ↦ (1 : S) ⊗ₜ[R] Pi.single i (1 : R))
    (LinearMap.ext fun _ ↦ funext fun _ ↦ by classical simp [Fintype.linearCombination_apply, Pi.single_apply])
    (LinearMap.restrictScalars_injective R <| TensorProduct.ext' fun s v ↦ by
      classical
      change (∑ i : Fin n, (s * algebraMap R S (v i)) • ((1 : S) ⊗ₜ[R] Pi.single i (1 : R))) = s ⊗ₜ[R] v
      conv_rhs => rw [show v = ∑ i : Fin n, v i • Pi.single i (1 : R) by ext j; simp [Pi.single_apply]]
      rw [TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']; simp [Algebra.smul_def, mul_comm])

private lemma stdTensorPiEquiv_tmul (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (s : S) (v : Fin n → R) (i : Fin n) :
    stdTensorPiEquiv R S n (s ⊗ₜ[R] v) i = s * algebraMap R S (v i) := rfl

private lemma exists_retract_fin_of_finite_projective {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (ι : M →ₗ[R] (Fin n → R)) (π : (Fin n → R) →ₗ[R] M), π.comp ι = LinearMap.id := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  obtain ⟨ι, hι⟩ := Module.projective_lifting_property (Fintype.linearCombination R g) LinearMap.id
    ((span_range_eq_top_iff_surjective_fintypeLinearCombination R g).mp hg)
  exact ⟨n, ι, Fintype.linearCombination R g, hι⟩

theorem projective_baseChange {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    Module.Projective S (S ⊗[R] M) := by
  obtain ⟨n, ι, π, hπι⟩ := exists_retract_fin_of_finite_projective (R := R) (M := M)
  exact Module.Projective.of_split ((stdTensorPiEquiv R S n).toLinearMap.comp (ι.baseChange S))
    ((π.baseChange S).comp (stdTensorPiEquiv R S n).symm.toLinearMap) (LinearMap.ext fun z ↦ by
      change (π.baseChange S) ((stdTensorPiEquiv R S n).symm ((stdTensorPiEquiv R S n) (ι.baseChange S z))) = z
      rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hπι,
        LinearMap.baseChange_id, LinearMap.id_apply])

def baseChangeTriv {R S S' M : Type*} [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    [AddCommGroup M] [Module R M] (α : (S ⊗[R] M) ≃ₗ[S] S) : (S' ⊗[R] M) ≃ₗ[S'] S' :=
  (AlgebraTensorModule.cancelBaseChange R S S' S' M).symm.trans
    ((α.baseChange S S' _ _).trans (AlgebraTensorModule.rid S S' S'))

theorem baseChangeTriv_rTensor {R S S' M : Type*} [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    [AddCommGroup M] [Module R M] (α : (S ⊗[R] M) ≃ₗ[S] S) (z : S ⊗[R] M) :
    baseChangeTriv α ((IsScalarTower.toAlgHom R S S').toLinearMap.rTensor M z) = algebraMap S S' (α z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s m =>
    change baseChangeTriv α (algebraMap S S' s ⊗ₜ[R] m) = algebraMap S S' (α (s ⊗ₜ[R] m))
    rw [show algebraMap S S' s ⊗ₜ[R] m = algebraMap S S' s • ((1 : S') ⊗ₜ[R] m) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, smul_eq_mul, show s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, smul_eq_mul, map_mul]
    congr 1; simp [baseChangeTriv, Algebra.algebraMap_eq_smul_one]
  | add x y hx hy => simp only [map_add, hx, hy]

def pullbackTriv {R R' S S' M : Type*} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R R'] [Algebra R S] [Algebra S S'] [Algebra R' S'] [Algebra R S']
    [IsScalarTower R S S'] [IsScalarTower R R' S'] [AddCommGroup M] [Module R M]
    (α : (S ⊗[R] M) ≃ₗ[S] S) : (S' ⊗[R'] (R' ⊗[R] M)) ≃ₗ[S'] S' :=
  (AlgebraTensorModule.cancelBaseChange R R' S' S' M).trans (baseChangeTriv α)

@[simp]
theorem pullbackTriv_tmul {R R' S S' M : Type*} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R R'] [Algebra R S] [Algebra S S'] [Algebra R' S'] [Algebra R S']
    [IsScalarTower R S S'] [IsScalarTower R R' S'] [AddCommGroup M] [Module R M]
    (α : (S ⊗[R] M) ≃ₗ[S] S) (m : M) :
    pullbackTriv (R := R) (R' := R') (S := S) (S' := S') α (1 ⊗ₜ[R'] (1 ⊗ₜ[R] m)) =
      algebraMap S S' (α (1 ⊗ₜ[R] m)) := by
  simp [pullbackTriv, baseChangeTriv, Algebra.algebraMap_eq_smul_one]

def unitMulEquiv (R : Type*) [CommRing R] (u : Rˣ) : R ≃ₗ[R] R where
  toFun x := (u : R) * x
  invFun x := ((u⁻¹ : Rˣ) : R) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := by simp only [smul_eq_mul, RingHom.id_apply]; ring

@[simp]
theorem unitMulEquiv_apply (R : Type*) [CommRing R] (u : Rˣ) (x : R) : unitMulEquiv R u x = (u : R) * x := rfl

end Helpers

section ComapCover

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

def affinoidSubdomainRestrictAlg {R : Type u} [CommRing R] [Algebra K R]
    {V₁ V₂ : AffinoidSubdomain K R} (h : V₁ ≤ V₂) :
    letI : Algebra R V₂.sections := V₂.toSections.toRingHom.toAlgebra
    letI : Algebra R V₁.sections := V₁.toSections.toRingHom.toAlgebra
    V₂.sections →ₐ[R] V₁.sections :=
  letI : Algebra R V₂.sections := V₂.toSections.toRingHom.toAlgebra
  letI : Algebra R V₁.sections := V₁.toSections.toRingHom.toAlgebra
  { AffinoidSubdomain.restrict h with
    commutes' := fun r ↦ AffinoidSubdomain.restrict_toSections h r }

variable {A : Type u} [NormedCommRing A] [NormedAlgebra K A]
  [hA : Fact (IsAffinoidAlgebra K A)]
  {T : Finset A} (hT : T.Nonempty) (hspan : Ideal.span (T : Set A) = ⊤)
  (U : T → AffinoidSubdomain K A)
  (hU : ∀ t x, x ∈ U t ↔ pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t)

def cocyclePullback (g : ∀ t₁ t₂ : T, ((U t₁ ⊓ U t₂).sections)ˣ)
    {B : Type u} [CommRing B] [Algebra K B] [Fact (IsAffinoidAlgebra K B)]
    (φ : A →ₐ[K] B) (t₁ t₂ : T) :
    (((U t₁).comap φ ⊓ (U t₂).comap φ).sections)ˣ :=
  Units.map
    ((AffinoidSubdomain.restrict (le_of_eq (AffinoidSubdomain.comap_inf (U t₁) (U t₂) φ).symm)).comp
      ((U t₁ ⊓ U t₂).comapSections φ)).toMonoidHom
    (g t₁ t₂)

include hT hspan hU in
theorem existsUnique_gluing_of_comap_standardCover
    {B : Type u} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    [hB : Fact (IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B)
    (s : ∀ t : T, ((U t).comap φ).sections)
    (hs : ∀ t₁ t₂ : T,
      AffinoidSubdomain.restrict (inf_le_left : (U t₁).comap φ ⊓ (U t₂).comap φ ≤ (U t₁).comap φ) (s t₁) =
        AffinoidSubdomain.restrict (inf_le_right : (U t₁).comap φ ⊓ (U t₂).comap φ ≤ (U t₂).comap φ) (s t₂)) :
    ∃! b : B, ∀ t : T, ((U t).comap φ).toSections b = s t := by
  classical
  let TB : Finset B := T.image φ
  have hTB_ne : TB.Nonempty := hT.image φ
  have hTB_span : Ideal.span (TB : Set B) = ⊤ := by
    rw [Finset.coe_image, show (φ '' (T : Set A)) = φ.toRingHom '' (T : Set A) from rfl,
      ← Ideal.map_span φ.toRingHom (T : Set A), hspan, Ideal.map_top]
  let pickT : TB → T := fun b ↦
    ⟨(Finset.mem_image.mp b.2).choose, (Finset.mem_image.mp b.2).choose_spec.1⟩
  have hpickT (b : TB) : φ (pickT b).1 = b.1 := (Finset.mem_image.mp b.2).choose_spec.2
  let V : TB → AffinoidSubdomain K B := fun b ↦ (U (pickT b)).comap φ
  have hmem_comap (t : T) (x : MaximalSpectrum B) :
      x ∈ (U t).comap φ ↔ pointNorm K x (φ t.1) ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x (φ t') ≤ pointNorm K x (φ t.1) := by
    rw [AffinoidSubdomain.mem_comap, hU t]
    simp only [IsAffinoidAlgebra.pointNorm_maximalSpectrumComap]
  have hV : ∀ b x, x ∈ V b ↔ pointNorm K x b.1 ≠ 0 ∧ ∀ b' ∈ TB, pointNorm K x b' ≤ pointNorm K x b.1 := by
    intro b x; rw [show V b = (U (pickT b)).comap φ from rfl, hmem_comap, hpickT b]
    simp only [TB, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have hV_eq (t : T) : V ⟨φ t.1, Finset.mem_image_of_mem φ t.2⟩ = (U t).comap φ := by
    ext x; rw [hV, hmem_comap]
    simp only [TB, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  obtain ⟨b, hb_eq, hb_uniq⟩ := existsUnique_gluing_of_standardCover hTB_ne hTB_span V hV
    (fun b ↦ s (pickT b)) (fun b₁ b₂ ↦ hs (pickT b₁) (pickT b₂))
  refine ⟨b, fun t ↦ ?_, fun b' hb' ↦ hb_uniq b' fun c ↦ hb' (pickT c)⟩
  let bt : TB := ⟨φ t.1, Finset.mem_image_of_mem φ t.2⟩
  have hle : (U t).comap φ ≤ V bt ⊓ (U t).comap φ := le_inf (le_of_eq (hV_eq t).symm) le_rfl
  have hcomp := congrArg (AffinoidSubdomain.restrict hle) (hs (pickT bt) t)
  simp only [← AlgHom.comp_apply, AffinoidSubdomain.restrict_comp, AffinoidSubdomain.restrict_refl,
    AlgHom.id_apply] at hcomp
  rw [← hcomp, ← hb_eq bt, AffinoidSubdomain.restrict_toSections]

include hT hspan hU in
theorem existsUnique_module_gluing_of_comap_standardCover
    {B : Type u} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    [hB : Fact (IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B)
    {M : Type*} [AddCommGroup M] [Module B M] [Module.Finite B M] [Module.Projective B M]
    (z : ∀ t : T, letI : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
      ((U t).comap φ).sections ⊗[B] M)
    (hz : ∀ t₁ t₂ : T,
      letI : Algebra B ((U t₁).comap φ).sections := ((U t₁).comap φ).toSections.toRingHom.toAlgebra
      letI : Algebra B ((U t₂).comap φ).sections := ((U t₂).comap φ).toSections.toRingHom.toAlgebra
      letI : Algebra B ((U t₁).comap φ ⊓ (U t₂).comap φ).sections :=
        ((U t₁).comap φ ⊓ (U t₂).comap φ).toSections.toRingHom.toAlgebra
      (affinoidSubdomainRestrictAlg (inf_le_left : (U t₁).comap φ ⊓ (U t₂).comap φ ≤ (U t₁).comap φ)).toLinearMap.rTensor M (z t₁) =
        (affinoidSubdomainRestrictAlg (inf_le_right : (U t₁).comap φ ⊓ (U t₂).comap φ ≤ (U t₂).comap φ)).toLinearMap.rTensor M (z t₂)) :
    ∃! m : M, ∀ t : T,
      letI : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
      (1 : ((U t).comap φ).sections) ⊗ₜ[B] m = z t := by
  obtain ⟨n, ι, π, hπι⟩ := exists_retract_fin_of_finite_projective (R := B) (M := M)
  let coord (S : Type u) [CommRing S] [Algebra B S] : (S ⊗[B] M) →ₗ[S] (Fin n → S) :=
    (stdTensorPiEquiv B S n).toLinearMap.comp (ι.baseChange S)
  let retract (S : Type u) [CommRing S] [Algebra B S] : (Fin n → S) →ₗ[S] (S ⊗[B] M) :=
    (π.baseChange S).comp (stdTensorPiEquiv B S n).symm.toLinearMap
  have hret (S : Type u) [CommRing S] [Algebra B S] (w : S ⊗[B] M) : retract S (coord S w) = w := by
    change π.baseChange S ((stdTensorPiEquiv B S n).symm ((stdTensorPiEquiv B S n) (ι.baseChange S w))) = w
    rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hπι,
      LinearMap.baseChange_id, LinearMap.id_apply]
  have hcoord_tmul (S : Type u) [CommRing S] [Algebra B S] (m : M) (i : Fin n) :
      coord S ((1 : S) ⊗ₜ[B] m) i = algebraMap B S (ι m i) := by
    simp [coord, stdTensorPiEquiv_tmul]
  have hcoord_rTensor {S S' : Type u} [CommRing S] [CommRing S'] [Algebra B S] [Algebra B S']
      (r : S →ₐ[B] S') (w : S ⊗[B] M) (i : Fin n) :
      coord S' (r.toLinearMap.rTensor M w) i = r (coord S w i) := by
    induction w using TensorProduct.inductionOn with
    | tmul s m => simp [coord, stdTensorPiEquiv_tmul, r.commutes]
    | add _ _ hx hy => simp [hx, hy]
  have hgl : ∀ i : Fin n, ∃! c : B, ∀ t : T,
      letI : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
      ((U t).comap φ).toSections c = coord (((U t).comap φ).sections) (z t) i := by
    intro i
    refine existsUnique_gluing_of_comap_standardCover hT hspan U hU φ
      (fun t ↦ let : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
        coord (((U t).comap φ).sections) (z t) i) fun t₁ t₂ ↦ ?_
    let : Algebra B ((U t₁).comap φ).sections := ((U t₁).comap φ).toSections.toRingHom.toAlgebra
    let : Algebra B ((U t₂).comap φ).sections := ((U t₂).comap φ).toSections.toRingHom.toAlgebra
    let : Algebra B ((U t₁).comap φ ⊓ (U t₂).comap φ).sections :=
      ((U t₁).comap φ ⊓ (U t₂).comap φ).toSections.toRingHom.toAlgebra
    have heq := congrArg (fun w ↦ coord _ w i) (hz t₁ t₂)
    rw [hcoord_rTensor, hcoord_rTensor] at heq
    exact heq
  choose c hc hc_uniq using hgl
  refine ⟨π c, fun t ↦ ?_, fun m hm ↦ ?_⟩
  · let : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
    have hvec : (fun i ↦ ((U t).comap φ).toSections (c i)) = coord (((U t).comap φ).sections) (z t) :=
      funext fun i ↦ hc i t
    have hr := congrArg (retract (((U t).comap φ).sections)) hvec
    rw [hret] at hr; rw [← hr]
    have hinv : (stdTensorPiEquiv B (((U t).comap φ).sections) n).symm (fun i ↦ algebraMap B _ (c i)) =
        (1 : ((U t).comap φ).sections) ⊗ₜ[B] c :=
      (stdTensorPiEquiv B _ n).injective (funext fun i ↦ by simp [stdTensorPiEquiv_tmul])
    change (1 : ((U t).comap φ).sections) ⊗ₜ[B] (π c) =
      π.baseChange _ ((stdTensorPiEquiv B _ n).symm (fun i ↦ algebraMap B _ (c i)))
    rw [hinv]; rfl
  · have hci (i : Fin n) : ι m i = c i := hc_uniq i (ι m i) fun t ↦ by
      let : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
      change algebraMap B _ (ι m i) = _
      rw [← hcoord_tmul (((U t).comap φ).sections) m i, hm t]
    exact (LinearMap.congr_fun hπι m).symm.trans (congrArg π (funext hci))

include hT hspan hU in
def glueLinearMap_of_comap_standardCover
    {B : Type u} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    [hB : Fact (IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B)
    {N₁ N₂ : Type*} [AddCommGroup N₁] [Module B N₁] [AddCommGroup N₂] [Module B N₂]
    [Module.Finite B N₂] [Module.Projective B N₂]
    (β : ∀ t : T,
      letI : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
      (((U t).comap φ).sections ⊗[B] N₁) →ₗ[((U t).comap φ).sections] (((U t).comap φ).sections ⊗[B] N₂))
    (hβ : ∀ (t₁ t₂ : T) (x : N₁),
      letI : Algebra B ((U t₁).comap φ).sections := ((U t₁).comap φ).toSections.toRingHom.toAlgebra
      letI : Algebra B ((U t₂).comap φ).sections := ((U t₂).comap φ).toSections.toRingHom.toAlgebra
      letI : Algebra B ((U t₁).comap φ ⊓ (U t₂).comap φ).sections :=
        ((U t₁).comap φ ⊓ (U t₂).comap φ).toSections.toRingHom.toAlgebra
      (affinoidSubdomainRestrictAlg (inf_le_left : (U t₁).comap φ ⊓ (U t₂).comap φ ≤ (U t₁).comap φ)).toLinearMap.rTensor N₂ (β t₁ (1 ⊗ₜ[B] x)) =
        (affinoidSubdomainRestrictAlg (inf_le_right : (U t₁).comap φ ⊓ (U t₂).comap φ ≤ (U t₂).comap φ)).toLinearMap.rTensor N₂ (β t₂ (1 ⊗ₜ[B] x))) :
    {F : N₁ →ₗ[B] N₂ // ∀ (t : T) (x : N₁),
      letI : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
      (1 : ((U t).comap φ).sections) ⊗ₜ[B] (F x) = β t (1 ⊗ₜ[B] x)} := by
  choose F hF hF_uniq using fun x : N₁ ↦
    existsUnique_module_gluing_of_comap_standardCover hT hspan U hU φ (M := N₂)
      (fun t ↦ β t (let : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra; 1 ⊗ₜ[B] x))
      (fun t₁ t₂ ↦ hβ t₁ t₂ x)
  refine ⟨⟨⟨F, fun x₁ x₂ ↦ (hF_uniq (x₁ + x₂) (F x₁ + F x₂) fun t ↦ by
    let : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
    simp only [TensorProduct.tmul_add, map_add, hF]).symm⟩, fun b x ↦ (hF_uniq (b • x) (b • F x) fun t ↦ by
    let : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
    rw [TensorProduct.tmul_smul, hF, TensorProduct.tmul_smul, ← algebraMap_smul (((U t).comap φ).sections) b,
      ← map_smul, algebraMap_smul]).symm⟩, fun t x ↦ hF x t⟩

include hT hspan hU in
def glueLinearEquiv_of_comap_standardCover
    {B : Type u} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    [hB : Fact (IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B)
    {N₁ N₂ : Type*} [AddCommGroup N₁] [Module B N₁] [Module.Finite B N₁] [Module.Projective B N₁]
    [AddCommGroup N₂] [Module B N₂] [Module.Finite B N₂] [Module.Projective B N₂]
    (β : ∀ t : T,
      letI : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
      (((U t).comap φ).sections ⊗[B] N₁) ≃ₗ[((U t).comap φ).sections] (((U t).comap φ).sections ⊗[B] N₂))
    (hβ : ∀ (t₁ t₂ : T) (x : N₁),
      letI : Algebra B ((U t₁).comap φ).sections := ((U t₁).comap φ).toSections.toRingHom.toAlgebra
      letI : Algebra B ((U t₂).comap φ).sections := ((U t₂).comap φ).toSections.toRingHom.toAlgebra
      letI : Algebra B ((U t₁).comap φ ⊓ (U t₂).comap φ).sections :=
        ((U t₁).comap φ ⊓ (U t₂).comap φ).toSections.toRingHom.toAlgebra
      (affinoidSubdomainRestrictAlg (inf_le_left : (U t₁).comap φ ⊓ (U t₂).comap φ ≤ (U t₁).comap φ)).toLinearMap.rTensor N₂ (β t₁ (1 ⊗ₜ[B] x)) =
        (affinoidSubdomainRestrictAlg (inf_le_right : (U t₁).comap φ ⊓ (U t₂).comap φ ≤ (U t₂).comap φ)).toLinearMap.rTensor N₂ (β t₂ (1 ⊗ₜ[B] x)))
    (hβ_inv : ∀ (t₁ t₂ : T) (y : N₂),
      letI : Algebra B ((U t₁).comap φ).sections := ((U t₁).comap φ).toSections.toRingHom.toAlgebra
      letI : Algebra B ((U t₂).comap φ).sections := ((U t₂).comap φ).toSections.toRingHom.toAlgebra
      letI : Algebra B ((U t₁).comap φ ⊓ (U t₂).comap φ).sections :=
        ((U t₁).comap φ ⊓ (U t₂).comap φ).toSections.toRingHom.toAlgebra
      (affinoidSubdomainRestrictAlg (inf_le_left : (U t₁).comap φ ⊓ (U t₂).comap φ ≤ (U t₁).comap φ)).toLinearMap.rTensor N₁ ((β t₁).symm (1 ⊗ₜ[B] y)) =
        (affinoidSubdomainRestrictAlg (inf_le_right : (U t₁).comap φ ⊓ (U t₂).comap φ ≤ (U t₂).comap φ)).toLinearMap.rTensor N₁ ((β t₂).symm (1 ⊗ₜ[B] y))) :
    {e : N₁ ≃ₗ[B] N₂ // ∀ (t : T) (x : N₁),
      letI : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
      (1 : ((U t).comap φ).sections) ⊗ₜ[B] (e x) = β t (1 ⊗ₜ[B] x)} := by
  obtain ⟨F, hF⟩ := glueLinearMap_of_comap_standardCover hT hspan U hU φ (fun t ↦ (β t).toLinearMap) hβ
  obtain ⟨G, hG⟩ := glueLinearMap_of_comap_standardCover hT hspan U hU φ (fun t ↦ (β t).symm.toLinearMap) hβ_inv
  refine ⟨LinearEquiv.ofLinearMap F G (LinearMap.ext fun y ↦ ?_) (LinearMap.ext fun x ↦ ?_), hF⟩
  · refine (existsUnique_module_gluing_of_comap_standardCover hT hspan U hU φ (M := N₂)
      (fun t ↦ let : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
        (1 : ((U t).comap φ).sections) ⊗ₜ[B] y) (fun _ _ ↦ by simp)).unique (fun t ↦ by
      let : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
      change (1 : ((U t).comap φ).sections) ⊗ₜ[B] F (G y) = _
      rw [hF t (G y), show (1 : ((U t).comap φ).sections) ⊗ₜ[B] G y = (β t).symm (1 ⊗ₜ[B] y) from hG t y]
      exact (β t).apply_symm_apply _) (fun _ ↦ rfl)
  · refine (existsUnique_module_gluing_of_comap_standardCover hT hspan U hU φ (M := N₁)
      (fun t ↦ let : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
        (1 : ((U t).comap φ).sections) ⊗ₜ[B] x) (fun _ _ ↦ by simp)).unique (fun t ↦ by
      let : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
      change (1 : ((U t).comap φ).sections) ⊗ₜ[B] G (F x) = _
      rw [hG t (F x), show (1 : ((U t).comap φ).sections) ⊗ₜ[B] F x = (β t) (1 ⊗ₜ[B] x) from hF t x]
      exact (β t).symm_apply_apply _) (fun _ ↦ rfl)
end ComapCover
section BaseCases

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [NormedCommRing A] [NormedAlgebra K A] [hA : Fact (IsAffinoidAlgebra K A)]
  {T : Finset A} (U : T → AffinoidSubdomain K A)
  (g : ∀ t₁ t₂ : T, ((U t₁ ⊓ U t₂).sections)ˣ)

def HasCocycleModule
    (B : Type u) [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) : Prop :=
  letI : Fact (IsAffinoidAlgebra K B) := ⟨hB⟩
  ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module B M) (_ : Module.Finite B M) (_ : Module.Projective B M),
    (∀ p : PrimeSpectrum B, Module.rankAtStalk M p = 1) ∧
    ∃ α : ∀ t : T,
      letI : Algebra B ((U t).comap φ).sections := ((U t).comap φ).toSections.toRingHom.toAlgebra
      (((U t).comap φ).sections ⊗[B] M) ≃ₗ[((U t).comap φ).sections] ((U t).comap φ).sections,
      ∀ (t₁ t₂ : T) (m : M),
        AffinoidSubdomain.restrict (inf_le_left : (U t₁).comap φ ⊓ (U t₂).comap φ ≤ (U t₁).comap φ)
          (α t₁ (letI : Algebra B ((U t₁).comap φ).sections := ((U t₁).comap φ).toSections.toRingHom.toAlgebra
            1 ⊗ₜ[B] m)) =
        (cocyclePullback U g φ t₁ t₂ : ((U t₁).comap φ ⊓ (U t₂).comap φ).sections) *
          AffinoidSubdomain.restrict (inf_le_right : (U t₁).comap φ ⊓ (U t₂).comap φ ≤ (U t₂).comap φ)
            (α t₂ (letI : Algebra B ((U t₂).comap φ).sections := ((U t₂).comap φ).toSections.toRingHom.toAlgebra
              1 ⊗ₜ[B] m))

theorem laurentSubdomainEquiv_aux
    {B : Type u} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hB : IsAffinoidAlgebra K B) (V : AffinoidSubdomain K B)
    {r s : ℕ} (f_arr : Fin r → B) (g_arr : Fin s → B) :
    letI := V.isAffinoidAlgebra.residueNormedCommRing
    letI := V.isAffinoidAlgebra.residueNormedAlgebra
    letI := V.isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing
    letI := V.isAffinoidAlgebra.completeSpace_residueNormedCommRing
    letI : Fact (IsAffinoidAlgebra K B) := ⟨hB⟩
    letI : Fact (IsAffinoidAlgebra K (LaurentFraction f_arr g_arr)) :=
      ⟨LaurentFraction.isAffinoidAlgebra hB f_arr g_arr⟩
    ∃ e : LaurentFraction (V.toSections ∘ f_arr) (V.toSections ∘ g_arr) ≃ₐ[K]
        (V.comap (IsScalarTower.toAlgHom K B (LaurentFraction f_arr g_arr))).sections,
      (∀ b : B, e (algebraMap V.sections _ (V.toSections b)) =
        (V.comap (IsScalarTower.toAlgHom K B _)).toSections (IsScalarTower.toAlgHom K B _ b)) ∧
      IsAffinoidSubdomainMap
        ((IsScalarTower.toAlgHom K V.sections (LaurentFraction (V.toSections ∘ f_arr) (V.toSections ∘ g_arr))).comp V.toSections)
        ((V : Set (MaximalSpectrum B)) ∩ laurentDomain K f_arr g_arr) := by
  let := V.isAffinoidAlgebra.residueNormedCommRing; let := V.isAffinoidAlgebra.residueNormedAlgebra
  have := V.isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing; have := V.isAffinoidAlgebra.completeSpace_residueNormedCommRing
  let : Fact (IsAffinoidAlgebra K B) := ⟨hB⟩; let hLf := LaurentFraction.isAffinoidAlgebra hB f_arr g_arr
  let : Fact (IsAffinoidAlgebra K (LaurentFraction f_arr g_arr)) := ⟨hLf⟩
  let ι : B →ₐ[K] LaurentFraction f_arr g_arr := IsScalarTower.toAlgHom K B _
  have h1 : IsAffinoidSubdomainMap ((IsScalarTower.toAlgHom K V.sections (LaurentFraction (V.toSections ∘ f_arr) (V.toSections ∘ g_arr))).comp V.toSections)
      (V.isAffinoidAlgebra.maximalSpectrumComap V.toSections '' laurentDomain K (V.toSections ∘ f_arr) (V.toSections ∘ g_arr)) :=
    V.isAffinoidSubdomainMap.comp hB (LaurentFraction.isAffinoidSubdomainMap V.isAffinoidAlgebra)
  have hset1 : V.isAffinoidAlgebra.maximalSpectrumComap V.toSections '' laurentDomain K (V.toSections ∘ f_arr) (V.toSections ∘ g_arr) =
      (V : Set (MaximalSpectrum B)) ∩ laurentDomain K f_arr g_arr := by
    have hpre : laurentDomain K (V.toSections ∘ f_arr) (V.toSections ∘ g_arr) =
        V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ⁻¹' laurentDomain K f_arr g_arr := by
      ext z; simp [mem_laurentDomain, IsAffinoidAlgebra.pointNorm_maximalSpectrumComap]
    rw [hpre, Set.image_preimage_eq_inter_range, V.isAffinoidSubdomainMap.range_maximalSpectrumComap hB, Set.inter_comm]
  rw [hset1] at h1
  have h2 : IsAffinoidSubdomainMap ((V.comap ι).toSections.comp ι) ((V : Set (MaximalSpectrum B)) ∩ laurentDomain K f_arr g_arr) := by
    have hsub := (LaurentFraction.isAffinoidSubdomainMap hB (f := f_arr) (g := g_arr)).comp hB (V.comap ι).isAffinoidSubdomainMap
    have hset2 : hLf.maximalSpectrumComap ι '' ((V.comap ι : Set (MaximalSpectrum (LaurentFraction f_arr g_arr)))) =
        (V : Set (MaximalSpectrum B)) ∩ laurentDomain K f_arr g_arr := by
      rw [AffinoidSubdomain.coe_comap, Set.image_preimage_eq_inter_range,
        (LaurentFraction.isAffinoidSubdomainMap hB (f := f_arr) (g := g_arr)).range_maximalSpectrumComap hB]
    rwa [hset2] at hsub
  refine ⟨h1.algEquiv h2, fun b ↦ h1.algEquiv_apply h2 b, h1⟩
end BaseCases
end Lib.AlgebraicGeometry.Degeneration
