module

public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Tensor
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Tactic.Continuity
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Commutative Bialgebras, Hochschild Cocycle Vanishing, and Flat Kernel Identification

Base layer for square-zero rigidity of diagonalizable bialgebras:
`CommBialgData`, `monoidAlgebraBialgData`, `hochschild_cocycle_vanishing`,
and flatness identifications for square-zero kernels `I · A ≃ₗ[R] N →₀ I`.
-/

@[expose] public section

open TensorProduct

namespace Lib.AlgebraicGeometry.Degeneration

/-- Commutative bialgebra structure on an `R`-algebra `B`. -/
structure CommBialgData (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] where
  comul : B →ₐ[R] TensorProduct R B B
  counit : B →ₐ[R] R
  coassoc : (Algebra.TensorProduct.assoc R R R B B B).toAlgHom.comp ((Algebra.TensorProduct.map comul (AlgHom.id R B)).comp comul) =
    (Algebra.TensorProduct.map (AlgHom.id R B) comul).comp comul
  counit_left : (Algebra.TensorProduct.lid R B).toAlgHom.comp ((Algebra.TensorProduct.map counit (AlgHom.id R B)).comp comul) = AlgHom.id R B
  counit_right : (Algebra.TensorProduct.rid R R B).toAlgHom.comp ((Algebra.TensorProduct.map (AlgHom.id R B) counit).comp comul) = AlgHom.id R B

/-- An element `u : B` is group-like if `comul u = u ⊗ₜ u`. -/
def CommBialgData.IsGroupLike {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (H : CommBialgData R B) (u : B) : Prop :=
  H.comul u = u ⊗ₜ[R] u

lemma CommBialgData.isGroupLike_one {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (H : CommBialgData R B) : H.IsGroupLike 1 := by
  simp [IsGroupLike, Algebra.TensorProduct.one_def]

lemma CommBialgData.isGroupLike_mul {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (H : CommBialgData R B)
    {u v : B} (hu : H.IsGroupLike u) (hv : H.IsGroupLike v) : H.IsGroupLike (u * v) := by
  rw [IsGroupLike, map_mul, hu, hv, Algebra.TensorProduct.tmul_mul_tmul]

lemma CommBialgData.counit_eq_one_of_isUnit_of_isGroupLike {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (H : CommBialgData R B) {u : B} (hu_unit : IsUnit u) (hu : H.IsGroupLike u) : H.counit u = 1 := by
  have h1 := AlgHom.congr_fun H.counit_left u
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at h1; dsimp at h1
  rw [hu, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lid_tmul, Algebra.smul_def] at h1
  simpa using congrArg H.counit (hu_unit.mul_right_cancel (by simpa using h1 : algebraMap R B (H.counit u) * u = 1 * u))

/-- The canonical bialgebra structure on `MonoidAlgebra R M`. -/
noncomputable def monoidAlgebraBialgData (R M : Type*) [CommRing R] [CommMonoid M] : CommBialgData R (MonoidAlgebra R M) where
  comul := MonoidAlgebra.lift R (TensorProduct R (MonoidAlgebra R M) (MonoidAlgebra R M)) M
    { toFun := fun m ↦ MonoidAlgebra.single m (1 : R) ⊗ₜ[R] MonoidAlgebra.single m (1 : R)
      map_one' := by simp [Algebra.TensorProduct.one_def, MonoidAlgebra.one_def]
      map_mul' := fun m n ↦ by simp [MonoidAlgebra.single_mul_single] }
  counit := MonoidAlgebra.lift R R M 1
  coassoc := by apply (MonoidAlgebra.lift R _ M).symm.injective; ext m; simp
  counit_left := by apply (MonoidAlgebra.lift R _ M).symm.injective; ext m; simp
  counit_right := by apply (MonoidAlgebra.lift R _ M).symm.injective; ext m; simp

@[simp] lemma monoidAlgebraBialgData_comul_single {R M : Type*} [CommRing R] [CommMonoid M] (m : M) :
    (monoidAlgebraBialgData R M).comul (MonoidAlgebra.single m 1) = MonoidAlgebra.single m 1 ⊗ₜ[R] MonoidAlgebra.single m 1 := by
  simp [monoidAlgebraBialgData]

@[simp] lemma monoidAlgebraBialgData_counit_single {R M : Type*} [CommRing R] [CommMonoid M] (m : M) :
    (monoidAlgebraBialgData R M).counit (MonoidAlgebra.single m 1) = 1 := by simp [monoidAlgebraBialgData]

/-- Uniqueness (`H^1 = 0`) for the Hochschild coboundary on `M`. -/
theorem hochschild_coboundary_eq_zero {M N : Type*} [One M] [DecidableEq M] [AddCommGroup N]
    {b : M → N} (hb : ∀ m₁ m₂ : M, (if m₁ = m₂ then b m₁ else 0) - (if m₂ = 1 then b m₁ else 0) - (if m₁ = 1 then b m₂ else 0) = 0) :
    b = 0 := by
  ext m; by_cases hm : m = 1
  · subst hm; simpa using hb 1 1
  · simpa [hm] using hb m m

/-- Explicit 1-cochain `m ↦ if m = 1 then c 1 1 else -c m m` killing a Hochschild 2-cocycle. -/
lemma hochschild_coboundary_explicit {M N : Type*} [One M] [DecidableEq M] [AddCommGroup N]
    (c : M → M → N) (hc : ∀ m₁ m₂ m₃ : M, (if m₁ = m₂ then c m₁ m₃ else 0) + (if m₃ = 1 then c m₁ m₂ else 0) =
      (if m₂ = m₃ then c m₁ m₂ else 0) + (if m₁ = 1 then c m₂ m₃ else 0)) (m₁ m₂ : M) :
    let b : M → N := fun m ↦ if m = 1 then c 1 1 else -c m m
    c m₁ m₂ + (if m₁ = m₂ then b m₁ else 0) - (if m₂ = 1 then b m₁ else 0) - (if m₁ = 1 then b m₂ else 0) = 0 := by
  dsimp; by_cases h1 : m₁ = 1 <;> by_cases h2 : m₂ = 1
  · simp [h1, h2]
  · subst h1; have h := hc 1 m₂ m₂; simp only [ite_true, ite_false, h2, Ne.symm h2, add_zero, sub_zero, sub_neg_eq_add] at h ⊢; exact h.symm
  · subst h2; have h := hc m₁ m₁ 1; simp only [ite_true, ite_false, h1, add_zero, sub_zero, sub_neg_eq_add] at h ⊢; exact h
  · by_cases h12 : m₁ = m₂
    · simp only [h2, h12, ite_true, ite_false, sub_zero, add_neg_cancel]
    · have h := hc m₁ m₁ m₂; simp only [ite_true, ite_false, h1, h2, h12, add_zero] at h
      simp only [h1, h2, h12, ite_false, h, zero_add, sub_zero]

/-- Existence and uniqueness of a 1-cochain killing a Hochschild 2-cocycle on `M`. -/
theorem hochschild_cocycle_vanishing {M N : Type*} [One M] [DecidableEq M] [AddCommGroup N]
    (c : M → M → N) (hc : ∀ m₁ m₂ m₃ : M, (if m₁ = m₂ then c m₁ m₃ else 0) + (if m₃ = 1 then c m₁ m₂ else 0) =
      (if m₂ = m₃ then c m₁ m₂ else 0) + (if m₁ = 1 then c m₂ m₃ else 0)) :
    ∃! b : M → N, ∀ m₁ m₂ : M, c m₁ m₂ + (if m₁ = m₂ then b m₁ else 0) - (if m₂ = 1 then b m₁ else 0) - (if m₁ = 1 then b m₂ else 0) = 0 := by
  refine ⟨fun m ↦ if m = 1 then c 1 1 else -c m m, hochschild_coboundary_explicit c hc, fun b' hb' ↦ ?_⟩
  refine eq_of_sub_eq_zero (hochschild_coboundary_eq_zero fun m₁ m₂ ↦ ?_)
  have hdiff := congrArg₂ (· - ·) (hb' m₁ m₂) (hochschild_coboundary_explicit c hc m₁ m₂)
  simp only [sub_zero] at hdiff; convert hdiff using 1; simp only [Pi.sub_apply]; split_ifs <;> abel

/-- Ring homomorphism induced on a tensor product by quotienting out `I`. -/
noncomputable def quotientMap2 {R : Type*} [CommRing R] (I : Ideal R) (A C : Type*) [CommRing A] [Algebra R A] [CommRing C] [Algebra R C] :
    TensorProduct R A C →+* TensorProduct (R ⧸ I) (A ⧸ I.map (algebraMap R A)) (C ⧸ I.map (algebraMap R C)) :=
  Algebra.TensorProduct.mapRingHom (Ideal.Quotient.mk I) (Ideal.Quotient.mk (I.map (algebraMap R A))) (Ideal.Quotient.mk (I.map (algebraMap R C))) rfl rfl

@[simp] lemma quotientMap2_tmul {R : Type*} [CommRing R] (I : Ideal R) {A C : Type*} [CommRing A] [Algebra R A] [CommRing C] [Algebra R C] (a : A) (c : C) :
    quotientMap2 I A C (a ⊗ₜ[R] c) = Ideal.Quotient.mk (I.map (algebraMap R A)) a ⊗ₜ[R ⧸ I] Ideal.Quotient.mk (I.map (algebraMap R C)) c :=
  Algebra.TensorProduct.mapRingHom_tmul _ _ _ _ _ a c

/-- Lift a ring hom `A →+* S` compatible with `algebraMap (R ⧸ I) S` to an `(R ⧸ I)`-alg hom. -/
def liftIdealAlgHom {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S] (I : Ideal R)
    [Algebra (R ⧸ I) S] (f : A →+* S) (hc : ∀ r : R, f (algebraMap R A r) = algebraMap (R ⧸ I) S (Ideal.Quotient.mk I r)) :
    (A ⧸ I.map (algebraMap R A)) →ₐ[R ⧸ I] S :=
  have hker : I.map (algebraMap R A) ≤ RingHom.ker f := Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by
    change f (algebraMap R A r) = 0; rw [hc, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  { toRingHom := Ideal.Quotient.lift (I.map (algebraMap R A)) f hker
    commutes' := fun r₀ ↦ by obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r₀; exact hc r }

@[simp] lemma liftIdealAlgHom_mk {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S] (I : Ideal R)
    [Algebra (R ⧸ I) S] (f : A →+* S) (hc : ∀ r : R, f (algebraMap R A r) = algebraMap (R ⧸ I) S (Ideal.Quotient.mk I r)) (a : A) :
    liftIdealAlgHom I f hc (Ideal.Quotient.mk (I.map (algebraMap R A)) a) = f a := Ideal.Quotient.lift_mk _ _ _

/-- Reduced bialgebra structure on `B ⧸ I.map (algebraMap R B)` over `R ⧸ I`. -/
noncomputable def CommBialgData.quotient {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (I : Ideal R) (H : CommBialgData R B) : CommBialgData (R ⧸ I) (B ⧸ I.map (algebraMap R B)) := by
  let mkR := Ideal.Quotient.mk I; let mkB := Ideal.Quotient.mk (I.map (algebraMap R B))
  let R₀ := R ⧸ I; let B₀ := B ⧸ I.map (algebraMap R B); let map2 := quotientMap2 I B B
  let comul₀ : B₀ →ₐ[R₀] TensorProduct R₀ B₀ B₀ := liftIdealAlgHom I (map2.comp H.comul.toRingHom)
    fun r ↦ by change map2 (H.comul (algebraMap R B r)) = _; rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply, quotientMap2_tmul, map_one]; rfl
  let counit₀ : B₀ →ₐ[R₀] R₀ := liftIdealAlgHom I (mkR.comp H.counit.toRingHom)
    fun r ↦ by change mkR (H.counit (algebraMap R B r)) = mkR r; rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have hcomul : ∀ b, comul₀ (mkB b) = map2 (H.comul b) := fun _ ↦ liftIdealAlgHom_mk _ _ _ _
  have hcounit : ∀ b, counit₀ (mkB b) = mkR (H.counit b) := fun _ ↦ liftIdealAlgHom_mk _ _ _ _
  let map3 : TensorProduct R B (TensorProduct R B B) →+* TensorProduct R₀ B₀ (TensorProduct R₀ B₀ B₀) :=
    Algebra.TensorProduct.mapRingHom mkR mkB map2 rfl (RingHom.ext fun r ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply, quotientMap2_tmul, map_one, Algebra.TensorProduct.algebraMap_apply]; rfl)
  have hmap3 : ∀ a z, map3 (a ⊗ₜ[R] z) = mkB a ⊗ₜ[R₀] map2 z := fun _ _ ↦ Algebra.TensorProduct.mapRingHom_tmul _ _ _ _ _ _ _
  refine ⟨comul₀, counit₀, ?_, ?_, ?_⟩ <;> apply AlgHom.toRingHom_injective <;> apply Ideal.Quotient.ringHom_ext <;> refine RingHom.ext fun b ↦ ?_
  · have hL : ∀ z, (Algebra.TensorProduct.assoc R₀ R₀ R₀ B₀ B₀ B₀) ((Algebra.TensorProduct.map comul₀ (AlgHom.id R₀ B₀)) (map2 z)) =
        map3 ((Algebra.TensorProduct.assoc R R R B B B) ((Algebra.TensorProduct.map H.comul (AlgHom.id R B)) z)) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, map_add, hx, hy]
      | tmul b₁ b₂ =>
        rw [quotientMap2_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hcomul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        induction H.comul b₁ using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, add_tmul, map_add, hu, hv, add_tmul, map_add, map_add]
        | tmul a c => rw [quotientMap2_tmul, Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.assoc_tmul, hmap3, quotientMap2_tmul]
    have hR : ∀ z, (Algebra.TensorProduct.map (AlgHom.id R₀ B₀) comul₀) (map2 z) = map3 ((Algebra.TensorProduct.map (AlgHom.id R B) H.comul) z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      | tmul b₁ b₂ =>
        rw [quotientMap2_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hcomul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        induction H.comul b₂ using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, tmul_add, tmul_add, map_add, hu, hv]
        | tmul a c => rw [quotientMap2_tmul, hmap3, quotientMap2_tmul]
    change (Algebra.TensorProduct.assoc R₀ R₀ R₀ B₀ B₀ B₀) ((Algebra.TensorProduct.map comul₀ (AlgHom.id R₀ B₀)) (comul₀ (mkB b))) =
      (Algebra.TensorProduct.map (AlgHom.id R₀ B₀) comul₀) (comul₀ (mkB b))
    rw [hcomul, hL, hR]; exact congrArg map3 (AlgHom.congr_fun H.coassoc b)
  · have hL : ∀ z, (Algebra.TensorProduct.lid R₀ B₀) ((Algebra.TensorProduct.map counit₀ (AlgHom.id R₀ B₀)) (map2 z)) =
        mkB ((Algebra.TensorProduct.lid R B) ((Algebra.TensorProduct.map H.counit (AlgHom.id R B)) z)) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, map_add, hx, hy]
      | tmul b₁ b₂ => rw [quotientMap2_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lid_tmul, hcounit,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lid_tmul, Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
    change (Algebra.TensorProduct.lid R₀ B₀) ((Algebra.TensorProduct.map counit₀ (AlgHom.id R₀ B₀)) (comul₀ (mkB b))) = mkB b
    rw [hcomul, hL]; exact congrArg mkB (AlgHom.congr_fun H.counit_left b)
  · have hR : ∀ z, (Algebra.TensorProduct.rid R₀ R₀ B₀) ((Algebra.TensorProduct.map (AlgHom.id R₀ B₀) counit₀) (map2 z)) =
        mkB ((Algebra.TensorProduct.rid R R B) ((Algebra.TensorProduct.map (AlgHom.id R B) H.counit) z)) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, map_add, hx, hy]
      | tmul b₁ b₂ => rw [quotientMap2_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.rid_tmul, hcounit,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.rid_tmul, Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
    change (Algebra.TensorProduct.rid R₀ R₀ B₀) ((Algebra.TensorProduct.map (AlgHom.id R₀ B₀) counit₀) (comul₀ (mkB b))) = mkB b
    rw [hcomul, hR]; exact congrArg mkB (AlgHom.congr_fun H.counit_right b)

@[simp] lemma CommBialgData.quotient_comul_mk {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (I : Ideal R) (H : CommBialgData R B) (b : B) :
    (H.quotient I).comul (Ideal.Quotient.mk (I.map (algebraMap R B)) b) = quotientMap2 I B B (H.comul b) := by
  dsimp [CommBialgData.quotient]; exact liftIdealAlgHom_mk _ _ _ _

lemma mul_eq_zero_of_mem_map {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {I : Ideal R} (hI : I ^ 2 = ⊥) {x y : A} (hx : x ∈ I.map (algebraMap R A)) (hy : y ∈ I.map (algebraMap R A)) : x * y = 0 := by
  have hsq : (I.map (algebraMap R A)) ^ 2 = ⊥ := by rw [← Ideal.map_pow, hI, Ideal.map_bot]
  rw [← Ideal.mem_bot, ← hsq, pow_two]; exact Ideal.mul_mem_mul hx hy

lemma linearMap_mem_idealMap {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing C] [Algebra R C]
    {I : Ideal R} (L : A →ₗ[R] C) {x : A} (hx : x ∈ I.map (algebraMap R A)) : L x ∈ I.map (algebraMap R C) := by
  have hx' : x ∈ I • (⊤ : Submodule R A) := by rwa [Ideal.smul_top_eq_map]
  suffices h : L x ∈ I • (⊤ : Submodule R C) by rwa [Ideal.smul_top_eq_map] at h
  exact Submodule.smul_induction_on hx' (fun r hr y _ ↦ by rw [map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top)
    (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)

lemma smul_linearMap_eq_of_sub_mem {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing C] [Algebra R C]
    {I : Ideal R} (hI : I ^ 2 = ⊥) {r : R} (hr : r ∈ I) (L : A →ₗ[R] C) {x y : A} (hxy : x - y ∈ I.map (algebraMap R A)) : r • L x = r • L y := by
  rw [← sub_eq_zero, ← smul_sub, ← map_sub, Algebra.smul_def, mul_eq_zero_of_mem_map hI (Ideal.mem_map_of_mem _ hr) (linearMap_mem_idealMap L hxy)]

def sqZeroUnit {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {I : Ideal R} (hI : I ^ 2 = ⊥) {x : A} (hx : x ∈ I.map (algebraMap R A)) : Aˣ where
  val := 1 + x; inv := 1 - x
  val_inv := by rw [show (1 + x) * (1 - x) = 1 - x * x by ring, mul_eq_zero_of_mem_map hI hx hx, sub_zero]
  inv_val := by rw [show (1 - x) * (1 + x) = 1 - x * x by ring, mul_eq_zero_of_mem_map hI hx hx, sub_zero]

lemma exists_unit_lift_of_sqZero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {I : Ideal R} (hI : I ^ 2 = ⊥)
    (u₀ : (A ⧸ I.map (algebraMap R A))ˣ) : ∃ u : Aˣ, Ideal.Quotient.mk (I.map (algebraMap R A)) (u : A) = (u₀ : _) := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u₀ : A ⧸ I.map (algebraMap R A))
  exact ⟨((IsNilpotent.isUnit_quotient_mk_iff ⟨2, by rw [← Ideal.map_pow, hI, Ideal.map_bot, Ideal.zero_eq_bot]⟩).mp (hx ▸ u₀.isUnit)).unit, hx⟩

@[instance_reducible]
def sqZeroModuleQuotient {R : Type*} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥) : Module (R ⧸ I) I where
  smul r₀ x := Quotient.liftOn' r₀ (fun r ↦ r • x) fun a b hab ↦ Subtype.ext <| by
    change a * x.1 = b * x.1; rw [← sub_eq_zero, ← sub_mul, ← Ideal.mem_bot, ← hI, pow_two]; exact Ideal.mul_mem_mul ((Submodule.quotientRel_def I).mp hab) x.2
  one_smul := one_smul R; mul_smul r₁ r₂ x := Quotient.inductionOn₂' r₁ r₂ fun a b ↦ mul_smul a b x
  smul_zero r₀ := Quotient.inductionOn' r₀ fun a ↦ smul_zero a; smul_add r₀ x y := Quotient.inductionOn' r₀ fun a ↦ smul_add a x y
  add_smul r₁ r₂ x := Quotient.inductionOn₂' r₁ r₂ fun a b ↦ add_smul a b x; zero_smul := zero_smul R

lemma sqZeroIsScalarTower {R : Type*} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥) :
    letI := sqZeroModuleQuotient I hI; IsScalarTower R (R ⧸ I) I :=
  let _ := sqZeroModuleQuotient I hI; ⟨fun r s x ↦ Quotient.inductionOn' s fun a ↦ Subtype.ext (mul_assoc r a x.1)⟩

noncomputable def quotientTensorFwd {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing C] [Algebra R C] (I : Ideal R) :
    ((A ⊗[R] C) ⧸ I.map (algebraMap R (A ⊗[R] C))) →ₐ[R ⧸ I] TensorProduct (R ⧸ I) (A ⧸ I.map (algebraMap R A)) (C ⧸ I.map (algebraMap R C)) :=
  liftIdealAlgHom (A := A ⊗[R] C) (S := TensorProduct (R ⧸ I) _ _) I (quotientMap2 I A C) fun r ↦ by
    change quotientMap2 I A C (algebraMap R (A ⊗[R] C) r) = algebraMap (R ⧸ I) _ (Ideal.Quotient.mk I r)
    rw [Algebra.TensorProduct.algebraMap_apply, quotientMap2_tmul, map_one]; rfl

/-- Canonical isomorphism `(A ⊗[R] C) ⧸ I · (A ⊗[R] C) ≃ₐ[R ⧸ I] (A ⧸ I·A) ⊗[R ⧸ I] (C ⧸ I·C)`. -/
noncomputable def quotientTensorEquiv {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing C] [Algebra R C] (I : Ideal R) :
    ((A ⊗[R] C) ⧸ I.map (algebraMap R (A ⊗[R] C))) ≃ₐ[R ⧸ I] TensorProduct (R ⧸ I) (A ⧸ I.map (algebraMap R A)) (C ⧸ I.map (algebraMap R C)) := by
  let mkAC := Ideal.Quotient.mk (I.map (algebraMap R (A ⊗[R] C)))
  let leftA := liftIdealAlgHom (A := A) I (mkAC.comp Algebra.TensorProduct.includeLeftRingHom) fun r ↦ by
    rw [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply, ← Algebra.TensorProduct.algebraMap_apply]; rfl
  let rightC := liftIdealAlgHom (A := C) I (mkAC.comp Algebra.TensorProduct.includeRight.toRingHom) fun r ↦ by
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, ← Algebra.TensorProduct.algebraMap_apply']; rfl
  refine AlgEquiv.ofAlgHom (quotientTensorFwd I) (Algebra.TensorProduct.lift leftA rightC fun _ _ ↦ .all _ _) ?_ ?_
  · apply Algebra.TensorProduct.ext <;> apply AlgHom.ext <;> intro x <;> obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      exact (liftIdealAlgHom_mk _ _ _ _).trans (quotientMap2_tmul I x (1 : C))
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.id_apply, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      exact (liftIdealAlgHom_mk _ _ _ _).trans (quotientMap2_tmul I (1 : A) x)
  · apply AlgHom.ext; intro z; obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction z using TensorProduct.inductionOn with
    | tmul a c =>
      change Algebra.TensorProduct.lift leftA rightC (fun _ _ ↦ .all _ _) (quotientTensorFwd I (mkAC (a ⊗ₜ[R] c))) = _
      rw [show quotientTensorFwd I (mkAC (a ⊗ₜ[R] c)) = quotientMap2 I A C (a ⊗ₜ[R] c) from liftIdealAlgHom_mk _ _ _ _,
        quotientMap2_tmul, Algebra.TensorProduct.lift_tmul]
      change mkAC (a ⊗ₜ[R] 1) * mkAC (1 ⊗ₜ[R] c) = mkAC (a ⊗ₜ[R] c); rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add u v hu hv =>
      change Algebra.TensorProduct.lift leftA rightC (fun _ _ ↦ .all _ _) (quotientTensorFwd I (mkAC u + mkAC v)) = _
      rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) hu hv

@[simp] lemma quotientTensorEquiv_mk {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing C] [Algebra R C]
    (I : Ideal R) (z : TensorProduct R A C) : quotientTensorEquiv I (Ideal.Quotient.mk _ z) = quotientMap2 I A C z := by
  change quotientTensorFwd I (Ideal.Quotient.mk _ z) = _; exact liftIdealAlgHom_mk _ _ _ _

noncomputable def flatBaseChange {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {I : Ideal R} (hI : I ^ 2 = ⊥) :
    letI := sqZeroModuleQuotient I hI; haveI := sqZeroIsScalarTower I hI
    TensorProduct (R ⧸ I) I (A ⧸ I.map (algebraMap R A)) ≃ₗ[R ⧸ I] TensorProduct R I A :=
  letI := sqZeroModuleQuotient I hI; haveI := sqZeroIsScalarTower I hI
  (TensorProduct.AlgebraTensorModule.congr (.refl (R ⧸ I) I) (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).toLinearEquiv).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R (R ⧸ I) (R ⧸ I) I A)

/-- Flatness identification `I · A ≃ₗ[R] N →₀ I` when `I^2 = ⊥` and `A ⧸ I·A ≃ₗ[R ⧸ I] N →₀ (R ⧸ I)`. -/
noncomputable def flatIdealFinsuppEquiv {R A N : Type*} [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    {I : Ideal R} (hI : I ^ 2 = ⊥) [DecidableEq N] (e : (A ⧸ I.map (algebraMap R A)) ≃ₗ[R ⧸ I] (N →₀ (R ⧸ I))) :
    ((I.map (algebraMap R A) : Submodule A A).restrictScalars R) ≃ₗ[R] (N →₀ I) :=
  letI : Module (R ⧸ I) I := sqZeroModuleQuotient I hI; letI : IsScalarTower R (R ⧸ I) I := sqZeroIsScalarTower I hI
  let g : TensorProduct R I A →ₗ[R] A := (TensorProduct.lid R A).toLinearMap.comp (I.subtype.rTensor A)
  have hg_range : LinearMap.range g = (I.map (algebraMap R A) : Submodule A A).restrictScalars R := by rw [Ideal.subtype_rTensor_range, Ideal.smul_top_eq_map]
  ((LinearEquiv.ofInjective g ((TensorProduct.lid R A).injective.comp (Module.Flat.iff_rTensor_injective'.mp inferInstance I))).trans
    (LinearEquiv.ofEq _ _ hg_range)).symm.trans ((flatBaseChange hI).symm.restrictScalars R |>.trans
    (((TensorProduct.AlgebraTensorModule.congr (.refl (R ⧸ I) I) e).trans (TensorProduct.finsuppScalarRight (R ⧸ I) (R ⧸ I) I N)).restrictScalars R))

lemma flatIdealFinsuppEquiv_symm_single {R A N : Type*} [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    {I : Ideal R} (hI : I ^ 2 = ⊥) [DecidableEq N] (e : (A ⧸ I.map (algebraMap R A)) ≃ₗ[R ⧸ I] (N →₀ (R ⧸ I)))
    (n : N) (i : I) (a : A) (ha : Ideal.Quotient.mk (I.map (algebraMap R A)) a = e.symm (Finsupp.single n 1)) :
    ((flatIdealFinsuppEquiv hI e).symm (Finsupp.single n i) : A) = i.1 • a := by
  let _ := sqZeroModuleQuotient I hI; let _ := sqZeroIsScalarTower I hI
  let e3₀ := (TensorProduct.AlgebraTensorModule.congr (.refl (R ⧸ I) I) e).trans (TensorProduct.finsuppScalarRight (R ⧸ I) (R ⧸ I) I N)
  have h3 : e3₀.symm (Finsupp.single n i) = i ⊗ₜ[R ⧸ I] e.symm (Finsupp.single n 1) := by
    dsimp [e3₀]; rw [TensorProduct.finsuppScalarRight_symm_apply_single]
    change (TensorProduct.AlgebraTensorModule.congr (.refl (R ⧸ I) I) e).symm (i ⊗ₜ[R ⧸ I] Finsupp.single n 1) = _
    rw [← TensorProduct.AlgebraTensorModule.congr_symm, TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_symm, LinearEquiv.refl_apply]
  have h2 : flatBaseChange hI (i ⊗ₜ[R ⧸ I] Ideal.Quotient.mk (I.map (algebraMap R A)) a) = i ⊗ₜ[R] a := by dsimp [flatBaseChange]; rw [one_smul]
  change (TensorProduct.lid R A) ((I.subtype.rTensor A) (flatBaseChange hI (e3₀.symm (Finsupp.single n i)))) = _
  rw [h3, ← ha, h2, LinearMap.rTensor_tmul, Submodule.coe_subtype, TensorProduct.lid_tmul]

lemma coe_finset_sum_submodule {α R A : Type*} [CommRing R] [AddCommMonoid A] [Module R A]
    (p : Submodule R A) (s : Finset α) (f : α → p) : ((∑ a ∈ s, f a : p) : A) = ∑ a ∈ s, (f a : A) := by
  let _ := Classical.decEq α; induction s using Finset.induction with | empty => simp | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, ih]

lemma finsupp_finset_sum_apply {α β N : Type*} [AddCommMonoid N] (s : Finset α) (f : α → β →₀ N) (b : β) : (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  let _ := Classical.decEq α; induction s using Finset.induction with | empty => simp | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

lemma flatIdeal_eq_sum {R A N : Type*} [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    {I : Ideal R} (hI : I ^ 2 = ⊥) [DecidableEq N] (e : (A ⧸ I.map (algebraMap R A)) ≃ₗ[R ⧸ I] (N →₀ (R ⧸ I)))
    (a : N → A) (ha : ∀ n, Ideal.Quotient.mk (I.map (algebraMap R A)) (a n) = e.symm (Finsupp.single n 1)) {x : A} (hx : x ∈ I.map (algebraMap R A)) :
    x = ∑ n ∈ (flatIdealFinsuppEquiv hI e ⟨x, hx⟩).support, (flatIdealFinsuppEquiv hI e ⟨x, hx⟩ n).1 • a n := by
  have hd := congrArg (Subtype.val ∘ (flatIdealFinsuppEquiv hI e).symm) (Finsupp.sum_single (flatIdealFinsuppEquiv hI e ⟨x, hx⟩)).symm
  dsimp at hd; rw [Finsupp.sum, map_sum, coe_finset_sum_submodule] at hd; simpa [flatIdealFinsuppEquiv_symm_single hI e _ _ (a _) (ha _)] using hd

lemma sum_single_eq_ite {α β N : Type*} [DecidableEq β] [AddCommGroup N] (c : α →₀ N) (ι : α → β) (g : β → α) (P : β → Prop)
    [DecidablePred P] (hfg : ∀ b, P b → ι (g b) = b) (hP : ∀ a, P (ι a)) (hgf : ∀ a, g (ι a) = a) (b : β) :
    (∑ a ∈ c.support, Finsupp.single (ι a) (c a)) b = if P b then c (g b) else 0 := by
  rw [finsupp_finset_sum_apply]; by_cases hb : P b
  · simp only [hb, ite_true]; rw [Finset.sum_eq_single (g b)]
    · rw [hfg b hb, Finsupp.single_eq_same]
    · intro a _ ha; exact Finsupp.single_eq_of_ne (fun h ↦ ha ((hgf a).symm.trans (congrArg g h.symm)))
    · intro hg; simp [Finsupp.notMem_support_iff.mp hg]
  · simp only [hb, ite_false]; rw [Finset.sum_eq_zero]; intro a _; exact Finsupp.single_eq_of_ne (fun h ↦ hb (h ▸ hP a))

lemma map_left_inv {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing C] [Algebra R C]
    {f : C →ₐ[R] A} {g : A →ₐ[R] C} (h : ∀ x, f (g x) = x) (z : TensorProduct R A A) :
    Algebra.TensorProduct.map f f (Algebra.TensorProduct.map g g z) = z := by
  induction z using TensorProduct.inductionOn with | tmul => simp [h] | add u v hu hv => rw [map_add, map_add, hu, hv]

lemma isGroupLike_symm_single {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] (H : CommBialgData R A) [CommMonoid M]
    (e : A ≃ₐ[R] MonoidAlgebra R M) (he : (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp H.comul = (monoidAlgebraBialgData R M).comul.comp e.toAlgHom)
    (m : M) : H.IsGroupLike (e.symm (MonoidAlgebra.single m 1)) := by
  have h1 := AlgHom.congr_fun he (e.symm (MonoidAlgebra.single m 1))
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, monoidAlgebraBialgData_comul_single] at h1
  have h2 := congrArg (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom) h1
  rwa [map_left_inv e.symm_apply_apply, Algebra.TensorProduct.map_tmul] at h2

noncomputable def algEquivSingleUnit {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommGroup M]
    (e : A ≃ₐ[R] MonoidAlgebra R M) (m : M) : Aˣ :=
  ⟨e.symm (MonoidAlgebra.single m 1), e.symm (MonoidAlgebra.single m⁻¹ 1),
    by rw [← map_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one, ← MonoidAlgebra.one_def, map_one],
    by rw [← map_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def, map_one]⟩

end Lib.AlgebraicGeometry.Degeneration
