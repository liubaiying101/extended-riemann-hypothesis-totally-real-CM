module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.Topology.KrullDimension.Basic

/-!
# Auxiliary Lemmas for Transverse Slices of Algebraic Groups (`GroupQuotientSliceAux`)

Provides local-ring, fibre, dimension, and translation helpers used by `GroupQuotientSlice.lean`:
- `mulLeftIso`, `mulLeftIso_inv_one`, `mulLeftIso_action_eq`: left translations and equivariance;
- `opens_eq_of_closedPoints_iff`: Jacobson open equality on closed points;
- `isRegularLocalRing_quotient_initial`: quotienting a regular local ring by an initial segment of
  a regular system of parameters;
- `formallyUnramified_stalkMap_of_isField_fiber_stalk`: pointwise fibre criterion for formal
  unramifiedness at a `K`-rational point;
- `isoFiberMulSubgroup`, `isoFiberMulSubgroup_hom_snd`: fibre of `H × S₀ → G` over `1`;
- `ringKrullDim_stalk_tensor_eq_add`: stalk dimension formula for `H ×_K S₀`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace IsLocalRing TauCeti
open scoped MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

/-- Left translation isomorphism `(f * ·) : A ≅ A` on a group object `A`. -/
def mulLeftIso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A : C} [GrpObj A] (f : 𝟙_ C ⟶ A) : A ≅ A where
  hom := (toUnit A ≫ f) * 𝟙 A
  inv := (toUnit A ≫ f)⁻¹ * 𝟙 A
  hom_inv_id := by
    rw [MonObj.comp_mul, Category.comp_id, ← mul_assoc, show ((toUnit A ≫ f) * 𝟙 A) ≫
      (toUnit A ≫ f)⁻¹ = (toUnit A ≫ f)⁻¹ by rw [← GrpObj.comp_inv, ← Category.assoc,
        toUnit_unique (_ ≫ toUnit A) (toUnit A)], inv_mul_cancel, one_mul]
  inv_hom_id := by
    rw [MonObj.comp_mul, Category.comp_id, ← mul_assoc, show ((toUnit A ≫ f)⁻¹ * 𝟙 A) ≫
      (toUnit A ≫ f) = toUnit A ≫ f by rw [← Category.assoc,
        toUnit_unique (_ ≫ toUnit A) (toUnit A)], mul_inv_cancel, one_mul]

/-- Left translation by the identity is the identity. -/
lemma mulLeftIso_inv_one {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A : C} [GrpObj A] : (mulLeftIso (η[A] : 𝟙_ C ⟶ A)).inv = 𝟙 A := by
  change (toUnit A ≫ η[A])⁻¹ * 𝟙 A = 𝟙 A
  rw [show toUnit A ≫ η[A] = (1 : A ⟶ A) from rfl, inv_one, one_mul]

/-- Left `H`-equivariance of `(i ⊗ₘ j) ≫ μ[G] : H ⊗ S ⟶ G`. -/
lemma mulLeftIso_action_eq {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G H S : C} [GrpObj G] [GrpObj H] (i : H ⟶ G) [IsMonHom i] (j : S ⟶ G) (h : 𝟙_ C ⟶ H) :
    ((mulLeftIso h).hom ⊗ₘ 𝟙 S) ≫ (i ⊗ₘ j) ≫ μ[G] =
      ((i ⊗ₘ j) ≫ μ[G]) ≫ (mulLeftIso (h ≫ i)).hom := by
  have hact (a : H ⟶ G) : (a ⊗ₘ j) ≫ μ[G] = (fst H S ≫ a) * (snd H S ≫ j) := by
    rw [Hom.mul_def, ← lift_map_assoc, lift_fst_snd, Category.id_comp]
  rw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, hact, hact]
  simp only [mulLeftIso, MonObj.comp_mul, MonObj.mul_comp, Category.comp_id, ← Category.assoc,
    toUnit_unique (fst H S ≫ toUnit H) (toUnit (H ⊗ S)),
    toUnit_unique (((fst H S ≫ i) * (snd H S ≫ j)) ≫ toUnit G) (toUnit (H ⊗ S)), mul_assoc]

/-- Two opens of a Jacobson space with the same closed points are equal. -/
lemma opens_eq_of_closedPoints_iff {X : Type*} [TopologicalSpace X] [JacobsonSpace X]
    {U V : Opens X} (h : ∀ x ∈ closedPoints X, x ∈ U ↔ x ∈ V) : U = V := by
  have hle {A B : Opens X} (hAB : ∀ x ∈ closedPoints X, x ∈ A → x ∈ B) : A ≤ B := by
    intro x hxA; by_contra hxB
    obtain ⟨y, ⟨hyA, hyB⟩, hyc⟩ := nonempty_inter_closedPoints
      (show ((A : Set X) ∩ (B : Set X)ᶜ).Nonempty from ⟨x, hxA, hxB⟩)
      (A.isOpen.isLocallyClosed.inter B.isOpen.isClosed_compl.isLocallyClosed)
    exact hyB (hAB y hyc hyA)
  exact le_antisymm (hle fun x hx ↦ (h x hx).mp) (hle fun x hx ↦ (h x hx).mpr)

/-- Quotienting a regular local ring by an initial segment of a regular system of parameters of
size `n` gives a regular local ring of Krull dimension `n - k`. -/
lemma isRegularLocalRing_quotient_initial {R : Type} [CommRing R] [IsRegularLocalRing R]
    {n k : ℕ} (hk : k ≤ n) (g : Fin n → R) (hspan : Ideal.span (Set.range g) = maximalIdeal R)
    (hcard : (maximalIdeal R).spanFinrank = n) :
    let I := Ideal.span (g '' {j : Fin n | (j : ℕ) < k})
    ∃ (_ : IsRegularLocalRing (R ⧸ I)), ringKrullDim (R ⧸ I) = ((n - k : ℕ) : WithBot ℕ∞) := by
  classical
  induction k generalizing R n with
  | zero =>
    rw [show Ideal.span (g '' {j : Fin n | (j : ℕ) < 0}) = ⊥ by simp]
    let e := RingEquiv.quotientBot R
    have : IsRegularLocalRing (R ⧸ (⊥ : Ideal R)) := .of_ringEquiv e.symm
    exact ⟨this, by rw [ringKrullDim_eq_of_ringEquiv e, ← IsRegularLocalRing.spanFinrank_maximalIdeal,
      hcard, Nat.sub_zero]⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ m =>
      let x := g 0; let mk₁ := Ideal.Quotient.mk (Ideal.span {x})
      let g₁ : Fin m → R ⧸ Ideal.span {x} := fun j ↦ mk₁ (g j.succ)
      have hseg (t : ℕ) : (Ideal.span (g '' {j : Fin (m + 1) | (j : ℕ) < t + 1})).map mk₁ =
          Ideal.span (g₁ '' {j : Fin m | (j : ℕ) < t}) := by
        rw [Ideal.map_span]
        refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
        · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
          exact Fin.cases (fun _ ↦ by
            change mk₁ x ∈ _
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)]
            exact zero_mem _) (fun i hi ↦ Ideal.subset_span ⟨i, Nat.lt_of_succ_lt_succ hi, rfl⟩) j hj
        · rintro _ ⟨i, hi, rfl⟩
          exact Ideal.subset_span ⟨g i.succ, ⟨i.succ, Nat.succ_lt_succ hi, rfl⟩, rfl⟩
      have hsp₁ : (maximalIdeal R).map mk₁ = Ideal.span (Set.range g₁) := by
        have h1 := hseg m
        have ha : g '' {j : Fin (m + 1) | (j : ℕ) < m + 1} = Set.range g :=
          Set.ext fun y ↦ ⟨fun ⟨j, _, h⟩ ↦ ⟨j, h⟩, fun ⟨j, h⟩ ↦ ⟨j, j.isLt, h⟩⟩
        have hb : g₁ '' {j : Fin m | (j : ℕ) < m} = Set.range g₁ :=
          Set.ext fun y ↦ ⟨fun ⟨j, _, h⟩ ↦ ⟨j, h⟩, fun ⟨j, h⟩ ↦ ⟨j, j.isLt, h⟩⟩
        rwa [ha, hb, hspan] at h1
      have hx2 : x ∉ maximalIdeal R ^ 2 := fun hx2 ↦ by
        have heq := TauCeti.IsLocalRing.spanFinrank_map_maximalIdeal_quotient_of_le_sq
          (maximalIdeal R).fg_of_isNoetherianRing ((Ideal.span_singleton_le_iff_mem _).mpr hx2)
        have hle_m : (Ideal.span (Set.range g₁)).spanFinrank ≤ m :=
          (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range g₁)).trans <| by
            rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
            exact Finset.card_image_le.trans (by simp)
        rw [hsp₁] at heq; omega
      have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
        TauCeti.IsRegularLocalRing.quotient_span_singleton (hspan ▸ Ideal.subset_span ⟨0, rfl⟩) hx2
      have hcard₁ : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = m := by
        have := TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one
          (show x ≠ 0 from fun h ↦ hx2 (h ▸ zero_mem _)); omega
      obtain ⟨hreg, hdim₁⟩ := ih (Nat.le_of_succ_le_succ hk) g₁
        (by rw [← map_maximalIdeal_of_surjective mk₁ Ideal.Quotient.mk_surjective, hsp₁]) hcard₁
      set I := Ideal.span (g '' {j : Fin (m + 1) | (j : ℕ) < k + 1})
      have hxI : Ideal.span {x} ≤ I :=
        (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨0, Nat.zero_lt_succ k, rfl⟩)
      let e := (Ideal.quotientEquivAlgOfEq (R ⧸ Ideal.span {x}) (hseg k).symm).toRingEquiv.trans
        (DoubleQuot.quotQuotEquivQuotOfLE hxI)
      have : IsRegularLocalRing (R ⧸ I) := .of_ringEquiv e
      exact ⟨this, by rw [← ringKrullDim_eq_of_ringEquiv e, hdim₁, Nat.succ_sub_succ]⟩

/-- Fibrewise formal unramifiedness at a `K`-point: if the scheme-theoretic fibre of `f : X ⟶ Y`
over `f(sX)` has a field as its stalk at `sX`, then `f` has formally unramified stalk map at `sX`. -/
lemma formallyUnramified_stalkMap_of_isField_fiber_stalk {K : Type} [Field K]
    {X Y : Over (Spec (.of K))} (f : X ⟶ Y) [LocallyOfFiniteType f.left] [IsSeparated Y.hom]
    (sX : 𝟙_ (Over (Spec (.of K))) ⟶ X) (ptK : Spec (.of K))
    (hfield : IsField ((pullback f.left (sX ≫ f).left).presheaf.stalk
      (pullback.lift sX.left (𝟙 _) (by simp) ptK))) :
    (f.left.stalkMap (sX.left ptK)).hom.FormallyUnramified := by
  let sY := sX ≫ f; let x := sX.left ptK
  let z : (pullback f.left sY.left : Scheme.{0}) :=
    pullback.lift sX.left (𝟙 (Spec (.of K))) (by simp [sY]) ptK
  have hz_fst : pullback.fst f.left sY.left z = x := by
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
  have : IsClosedImmersion sY.left := sY.left.isClosedImmersion_of_comp_eq_id (Over.w sY)
  have : IsClosedImmersion (pullback.fst f.left sY.left) := inferInstance
  have hK_field : IsField ((Spec (.of K)).presheaf.stalk ptK) := by
    have : ptK.asIdeal.IsPrime := ptK.isPrime
    exact ((Spec.stalkIso (.of K) ptK).commRingCatIsoToRingEquiv.trans
      (IsLocalization.atUnits K ptK.asIdeal.primeCompl (S := Localization.AtPrime ptK.asIdeal)
        fun _ ha ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ ha (h0 ▸ zero_mem _)).symm.toRingEquiv).toMulEquiv.isField
      (Field.toIsField K)
  have hker_sY : sY.left.ker.stalkIdeal (f.left x) = maximalIdeal (Y.left.presheaf.stalk (f.left x)) := by
    have hfx : f.left x = sY.left ptK := by rw [← Scheme.Hom.comp_apply]; rfl
    rw [hfx, ← sY.left.ker_stalkMap_of_isClosedImmersion ptK]
    exact eq_maximalIdeal <| (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr <|
      (RingHom.quotientKerEquivOfSurjective (sY.left.stalkMap_surjective ptK)).toMulEquiv.isField
        hK_field
  have hmap : (maximalIdeal (Y.left.presheaf.stalk (f.left x))).map (f.left.stalkMap x).hom =
      maximalIdeal (X.left.presheaf.stalk x) := by
    have h1 := (pullback.fst f.left sY.left).ker_stalkMap_of_isClosedImmersion z
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
      Scheme.IdealSheafData.stalkIdeal_comap] at h1
    have hmax : (RingHom.ker ((pullback.fst f.left sY.left).stalkMap z).hom).IsMaximal :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr <|
        (RingHom.quotientKerEquivOfSurjective
          ((pullback.fst f.left sY.left).stalkMap_surjective z)).toMulEquiv.isField hfield
    have heq := (eq_maximalIdeal hmax).symm.trans h1
    revert hz_fst heq; generalize pullback.fst f.left sY.left z = y; rintro rfl heq
    exact hker_sY ▸ heq.symm
  have := LocallyOfFiniteType.stalkMap f.left x
  algebraize [(f.left.stalkMap x).hom]
  have : IsLocalHom (algebraMap (Y.left.presheaf.stalk (f.left x)) (X.left.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.left.stalkMap x).hom)
  have hsurj : Function.Surjective (algebraMap (ResidueField (Y.left.presheaf.stalk (f.left x)))
      (ResidueField (X.left.presheaf.stalk x))) := by
    have : IsIso ((sX.left ≫ X.hom).stalkMap ptK) := by
      have hw : sX.left ≫ X.hom = 𝟙 (Spec (.of K)) := Over.w sX
      rw [hw]; simp; infer_instance
    have hbij : Function.Bijective (ResidueField.map ((sX.left ≫ X.hom).stalkMap ptK).hom) :=
      (ResidueField.mapEquiv (asIso ((sX.left ≫ X.hom).stalkMap ptK)).commRingCatIsoToRingEquiv).bijective
    have hcomp_eq : ResidueField.map ((sX.left ≫ X.hom).stalkMap ptK).hom =
        (ResidueField.map (sX.left.stalkMap ptK).hom).comp
          (ResidueField.map (X.hom.stalkMap x).hom) := by
      ext a; obtain ⟨r, rfl⟩ := residue_surjective a
      simp only [Scheme.Hom.stalkMap_comp, ResidueField.map_residue]; rfl
    rw [hcomp_eq] at hbij
    have hXsurj : Function.Surjective (ResidueField.map ((f.left ≫ Y.hom).stalkMap x).hom) := by
      rw [Over.w f]; intro a
      obtain ⟨b, hb⟩ := hbij.2 (ResidueField.map (sX.left.stalkMap ptK).hom a)
      exact ⟨b, (ResidueField.map (sX.left.stalkMap ptK).hom).injective hb⟩
    have hfac : ResidueField.map ((f.left ≫ Y.hom).stalkMap x).hom =
        (ResidueField.map (f.left.stalkMap x).hom).comp
          (ResidueField.map (Y.hom.stalkMap (f.left x)).hom) := by
      ext a; obtain ⟨r, rfl⟩ := residue_surjective a
      simp only [Scheme.Hom.stalkMap_comp, ResidueField.map_residue]; rfl
    intro a; obtain ⟨b, rfl⟩ := hXsurj a
    exact ⟨ResidueField.map (Y.hom.stalkMap (f.left x)).hom b, by rw [hfac]; rfl⟩
  have : Algebra.IsSeparable (ResidueField (Y.left.presheaf.stalk (f.left x)))
      (ResidueField (X.left.presheaf.stalk x)) :=
    ⟨fun a ↦ by obtain ⟨b, rfl⟩ := hsurj a; exact isSeparable_algebraMap b⟩
  exact Algebra.FormallyUnramified.of_map_maximalIdeal hmap

/-- Fibre isomorphism `pullback ((i ⊗ₘ j₀) ≫ μ[G]).left η[G].left ≅ pullback i.left j₀.left`
induced by `(h, s) ↦ (h⁻¹, s)`. -/
def isoFiberMulSubgroup {S : Scheme.{0}} {G H S₀ : Over S}
    [GrpObj G] [GrpObj H] (i : H ⟶ G) [IsMonHom i] (j₀ : S₀ ⟶ G) :
    pullback ((i ⊗ₘ j₀) ≫ μ[G]).left η[G].left ≅ pullback i.left j₀.left := by
  let μS : H ⊗ S₀ ⟶ G := (i ⊗ₘ j₀) ≫ μ[G]
  let pH : Over.mk (pullback.snd μS.left η[G].left) ⟶ H :=
    Over.homMk (pullback.fst μS.left η[G].left ≫ (fst H S₀).left) (by
      rw [Category.assoc, Over.w (fst H S₀), ← Over.w μS, ← Category.assoc,
        pullback.condition, Category.assoc, Over.w η[G], Over.tensorUnit_hom]; exact Category.comp_id _)
  let pS : Over.mk (pullback.snd μS.left η[G].left) ⟶ S₀ :=
    Over.homMk (pullback.fst μS.left η[G].left ≫ (snd H S₀).left) (by
      rw [Category.assoc, Over.w (snd H S₀), ← Over.w μS, ← Category.assoc,
        pullback.condition, Category.assoc, Over.w η[G], Over.tensorUnit_hom]; exact Category.comp_id _)
  have hinv_eq : (pH⁻¹ ≫ i).left = (pS ≫ j₀).left := by
    have hmul1 : (pH ≫ i) * (pS ≫ j₀) = 1 := Over.OverMorphism.ext <| by
      rw [Hom.mul_def, ← lift_map_assoc]; change (lift pH pS ≫ μS).left = (1 : _ ⟶ G).left
      have hlift : (lift pH pS).left = pullback.fst μS.left η[G].left :=
        pullback.hom_ext (by simp [pH]) (by simp [pS])
      calc (lift pH pS ≫ μS).left = (lift pH pS).left ≫ μS.left := rfl
        _ = pullback.fst μS.left η[G].left ≫ μS.left := by rw [hlift]
        _ = pullback.snd μS.left η[G].left ≫ η[G].left := pullback.condition
        _ = (1 : Over.mk (pullback.snd μS.left η[G].left) ⟶ G).left := rfl
    exact congrArg Over.Hom.left (by
      rw [GrpObj.inv_comp, ← mul_one (pH ≫ i)⁻¹, ← hmul1, inv_mul_cancel_left])
  let qH' : Over.mk (pullback.fst i.left j₀.left ≫ H.hom) ⟶ H :=
    Over.homMk (pullback.fst i.left j₀.left) rfl
  let qS' : Over.mk (pullback.fst i.left j₀.left ≫ H.hom) ⟶ S₀ :=
    Over.homMk (pullback.snd i.left j₀.left) (by
      change pullback.snd i.left j₀.left ≫ S₀.hom = _
      rw [← Over.w j₀, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w i]; rfl)
  have hmul2 : (lift qH'⁻¹ qS' ≫ μS).left = (pullback.fst i.left j₀.left ≫ H.hom) ≫ η[G].left := by
    have h1 : lift qH'⁻¹ qS' ≫ μS = 1 := by
      dsimp only [μS]
      rw [lift_map_assoc, ← Hom.mul_def, GrpObj.inv_comp,
        show qH' ≫ i = qS' ≫ j₀ from Over.OverMorphism.ext pullback.condition, inv_mul_cancel]
    exact (congrArg Over.Hom.left h1).trans (by simp [Hom.one_def])
  exact {
    hom := pullback.lift (pH⁻¹).left pS.left hinv_eq
    inv := pullback.lift (lift qH'⁻¹ qS').left (pullback.fst i.left j₀.left ≫ H.hom) hmul2
    hom_inv_id := pullback.hom_ext (by
      rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine pullback.hom_ext ?_ ?_
      · change (pullback.lift _ _ _ ≫ (lift qH'⁻¹ qS').left) ≫ (fst H S₀).left = _
        rw [Category.assoc, ← Over.comp_left, lift_fst]
        change pullback.lift (pH⁻¹).left pS.left hinv_eq ≫ (pullback.fst i.left j₀.left ≫ ι[H].left) = _
        rw [pullback.lift_fst_assoc]; exact congrArg Over.Hom.left (inv_inv pH)
      · change (pullback.lift _ _ _ ≫ (lift qH'⁻¹ qS').left) ≫ (snd H S₀).left = _
        rw [Category.assoc, ← Over.comp_left, lift_snd]; exact pullback.lift_snd _ _ _) (by
      rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc,
        pullback.lift_fst, Over.w pH⁻¹]; rfl)
    inv_hom_id := pullback.hom_ext (by
      rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      change pullback.lift _ _ _ ≫ (pH.left ≫ ι[H].left) = _
      rw [← Category.assoc, show pullback.lift (lift qH'⁻¹ qS').left
          (pullback.fst i.left j₀.left ≫ H.hom) hmul2 ≫ pH.left = (qH'⁻¹).left by
        simp only [pH, Over.homMk_left, pullback.lift_fst_assoc, ← Over.comp_left, lift_fst]]
      exact congrArg Over.Hom.left (inv_inv qH')) (by
      rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      have hpS : pullback.lift (lift qH'⁻¹ qS').left
          (pullback.fst i.left j₀.left ≫ H.hom) hmul2 ≫ pS.left = (qS').left := by
        change pullback.lift _ _ _ ≫ pullback.fst μS.left η[G].left ≫ (snd H S₀).left = _
        rw [pullback.lift_fst_assoc, ← Over.comp_left, lift_snd]
      exact hpS) }

lemma isoFiberMulSubgroup_hom_snd {S : Scheme.{0}} {G H S₀ : Over S}
    [GrpObj G] [GrpObj H] (i : H ⟶ G) [IsMonHom i] (j₀ : S₀ ⟶ G) :
    (isoFiberMulSubgroup i j₀).hom ≫ pullback.snd i.left j₀.left =
      pullback.fst ((i ⊗ₘ j₀) ≫ μ[G]).left η[G].left ≫ (snd H S₀).left :=
  pullback.lift_snd _ _ _

/-- Stalk Krull dimension formula at a `K`-point of `H ×_K S₀` with `H` flat over `K`. -/
lemma ringKrullDim_stalk_tensor_eq_add {K : Type} [Field K]
    (H S₀ : Over (Spec (.of K))) [Flat H.hom] [LocallyOfFiniteType H.hom] [LocallyOfFiniteType S₀.hom]
    [IsSeparated S₀.hom] (ηH : 𝟙_ (Over (Spec (.of K))) ⟶ H) (ηS : 𝟙_ (Over (Spec (.of K))) ⟶ S₀)
    (ptK : Spec (.of K)) :
    ringKrullDim ((H ⊗ S₀).left.presheaf.stalk ((lift ηH ηS).left ptK)) =
      ringKrullDim (S₀.left.presheaf.stalk (ηS.left ptK)) +
        ringKrullDim (H.left.presheaf.stalk (ηH.left ptK)) := by
  let eHS := (lift ηH ηS).left ptK; let eS := ηS.left ptK; let eH := ηH.left ptK
  have : LocallyOfFiniteType (H ⊗ S₀).hom := by
    rw [Over.tensorObj_hom]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : IsLocallyNoetherian (H ⊗ S₀).left := LocallyOfFiniteType.isLocallyNoetherian (H ⊗ S₀).hom
  let p₂ : (H ⊗ S₀).left ⟶ S₀.left := (snd H S₀).left
  have : Flat p₂ := inferInstanceAs (Flat (pullback.snd H.hom S₀.hom))
  have hp₂e : p₂ eHS = eS := by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
  let ιH : H.left ⟶ (H ⊗ S₀).left := (lift (𝟙 H) (toUnit H ≫ ηS)).left
  have hpb_H : IsPullback ιH H.hom p₂ ηS.left := by
    refine IsPullback.of_isLimit' ⟨by
      change (lift (𝟙 H) (toUnit H ≫ ηS) ≫ snd H S₀).left = _; rw [lift_snd]; rfl⟩ <|
      PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ (fst H S₀).left)
      (fun s ↦ pullback.hom_ext
        (by rw [Category.assoc, ← Over.fst_left, ← Over.comp_left, lift_fst, Over.id_left,
          Category.comp_id])
        (by rw [Category.assoc, ← Over.snd_left, ← Over.comp_left, lift_snd, Over.comp_left,
          Over.toUnit_left, Category.assoc, ← Category.assoc (fst H S₀).left, Over.w (fst H S₀),
          ← Over.w (snd H S₀), Category.assoc, ← Category.assoc s.fst, s.condition, Category.assoc,
          ← Category.assoc ηS.left, Over.w ηS, Over.tensorUnit_hom, ← Category.assoc s.snd,
          Category.comp_id]))
      (fun s ↦ by
        rw [Category.assoc, Over.w (fst H S₀), ← Over.w (snd H S₀), ← Category.assoc,
          s.condition, Category.assoc, Over.w ηS, Over.tensorUnit_hom, Category.comp_id])
      (fun s m hm₁ _ ↦ by
        rw [← hm₁, Category.assoc, ← Over.comp_left, lift_fst, Over.id_left, Category.comp_id])
  have : IsClosedImmersion ηS.left := ηS.left.isClosedImmersion_of_comp_eq_id (Over.w ηS)
  have : IsClosedImmersion ιH := MorphismProperty.of_isPullback hpb_H.flip inferInstance
  have hrange : Set.range ιH = p₂ ⁻¹' {p₂ eHS} := by
    rw [hp₂e, Scheme.Pullback.range_fst_of_isPullback hpb_H]
    congr 1; ext s; simp [eS]
    exact ⟨fun ⟨t, ht⟩ ↦ Subsingleton.elim (α := Spec (.of K)) t ptK ▸ ht.symm, fun h ↦ ⟨ptK, h.symm⟩⟩
  let g : H.left → p₂ ⁻¹' {p₂ eHS} := Set.codRestrict ιH _ fun x ↦ hrange ▸ ⟨x, rfl⟩
  have hg_ind : Topology.IsInducing g := ιH.isClosedEmbedding.isInducing.codRestrict _
  have hg_gen : GeneralizingMap g := fun a ⟨y, hy⟩ hb ↦ by
    obtain ⟨a', rfl⟩ := hrange.ge hy; exact ⟨a', hg_ind.specializes_iff.mp hb, rfl⟩
  have hgeH : g eH = ⟨eHS, rfl⟩ := Subtype.ext <| by
    change ιH eH = eHS
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left,
      show ηH ≫ lift (𝟙 H) (toUnit H ≫ ηS) = lift ηH ηS by ext1 <;> simp]
  have hco : Order.coheight (⟨eHS, rfl⟩ : p₂ ⁻¹' {p₂ eHS}) = Order.coheight eH := by
    rw [← hgeH, ← specializationPreorder_subtype]; exact hg_ind.coheight_apply_eq_coheight hg_gen eH
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight,
    ringKrullDim_stalk_eq_coheight,
    p₂.coheight_eq_coheight_add_coheight_preimage (Flat.generalizingMap p₂) eHS,
    WithBot.coe_add, congrArg Order.coheight hp₂e, hco]

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
