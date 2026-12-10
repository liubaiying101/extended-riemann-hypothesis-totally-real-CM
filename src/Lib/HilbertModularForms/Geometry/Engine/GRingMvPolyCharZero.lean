module

public import TauCeti.RingTheory.RegularLocalRing.GeometricallyRegular
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Derivation.AdicCompletion
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.Kaehler.Conormal
import TauCeti.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.RingTheory.Smooth.Field

/-!
# Char-`0` Formal Fibers of `ℤ[x₁..xₙ]` Are Geometrically Regular (`G3` Step 3)

For any prime `q` of `MvPolynomial (Fin n) ℤ` and prime `P` of `A := Localization.AtPrime q` with
`CharZero P.ResidueField`, proves `GeometricallyRegular P.ResidueField (P.Fiber Â)` via:
- `CharZero κ(P)` trivializes finite purely inseparable extensions;
- `KaehlerDifferential.linearIndependent_tmul_D` + `TauCeti.formallySmooth_of_perfectField` over `ℚ`
  gives an `r × r` Jacobian minor `∉ P` for minimal generators `g₁, ..., g_r` of `P A_P`;
- `Derivation.adicCompletion` + `Derivation.extendOfIsLocalization` lift the partial derivatives to
  `Â_Q`, showing `g₁, ..., g_r` are linearly independent in `Q Â_Q / Q² Â_Q`, hence
  `Â_Q / P Â_Q` is a regular local ring.
-/

@[expose] public section

noncomputable section

open IsLocalRing TauCeti TauCeti.Excellence
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Composes formal smoothness when the scalar tower holds via `algebraMap`. -/
private theorem formallySmooth_comp_of_algebraMap_eq {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B]
    (h : ∀ r, algebraMap R B r = algebraMap A B (algebraMap R A r))
    [Algebra.FormallySmooth R A] [Algebra.FormallySmooth A B] :
    Algebra.FormallySmooth R B := by
  have := IsScalarTower.of_algebraMap_eq h
  exact Algebra.FormallySmooth.comp R A B

/-- Reinterprets a `ℤ`-derivation `A → A` using the `Algebra ℤ A` module structure. -/
private def intDerivationToAlg {A : Type*} [CommRing A] [Algebra ℤ A]
    (D : Derivation ℤ A A) : @Derivation ℤ A A _ _ _ _ _ Algebra.toModule :=
  let f : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) A A _ _ Algebra.toModule Algebra.toModule :=
    @LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) A A _ _ Algebra.toModule Algebra.toModule
      ⟨D, D.map_add⟩ fun z a ↦ by
        dsimp only
        rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply, D.leibniz,
          Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  @Derivation.mk ℤ A A _ _ _ _ _ Algebra.toModule f D.map_one_eq_zero D.leibniz

/-- Extends an `R`-derivation `A → A` to a localization `T` of `A` at `S`. -/
private def extendDerivationLoc {R A T : Type*} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
    (S : Submonoid A) [IsLocalization S T] (D : Derivation R A A) : Derivation R T T :=
  haveI : IsScalarTower R A A := .of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower A T T := .of_algebraMap_eq fun _ ↦ rfl
  ((Algebra.linearMap A T).compDer D).extendOfIsLocalization S

private theorem extendDerivationLoc_algebraMap {R A T : Type*} [CommRing R] [CommRing A]
    [CommRing T] [Algebra R A] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
    (S : Submonoid A) [IsLocalization S T] (D : Derivation R A A) (a : A) :
    extendDerivationLoc S D (algebraMap A T a) = algebraMap A T (D a) := by
  simp [extendDerivationLoc, Derivation.extendOfIsLocalization_algebraMap]

/-- Classifies an `R`-derivation `S → S` as an `S`-linear map `Ω[S⁄R] →ₗ[S] S`. -/
private def liftKaehler {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) : Ω[S⁄R] →ₗ[S] S :=
  haveI : IsScalarTower R S S := .of_algebraMap_eq fun _ ↦ rfl
  D.liftKaehlerDifferential

private theorem liftKaehler_D {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) (x : S) : liftKaehler D (KaehlerDifferential.D R S x) = D x :=
  Derivation.liftKaehlerDifferential_comp_D D x

private theorem adicCompletion_smul_eq_mul {A : Type*} [CommRing A] (I : Ideal A)
    (u v : AdicCompletion I A) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (AdicCompletion.module I).toSMul) u v = u * v := by
  refine AdicCompletion.ext fun n ↦ ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (u.val n)
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (v.val n)
  rw [AdicCompletion.smul_eval, AdicCompletion.val_mul, ← ha, ← hb]
  rfl

/-- Extends an `R`-derivation `A → A` to the localization `T` of `AdicCompletion I A` at `S`. -/
private def extendDerivationCompletionLoc {R A T : Type*} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] (I : Ideal A) [Algebra (AdicCompletion I A) T] [Algebra R T]
    [IsScalarTower R A (AdicCompletion I A)] [IsScalarTower R (AdicCompletion I A) T]
    (S : Submonoid (AdicCompletion I A)) [IsLocalization S T]
    (D : Derivation R A A) : Derivation R T T :=
  haveI : IsScalarTower R A A := .of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower R (AdicCompletion I A) (AdicCompletion I A) := .of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower (AdicCompletion I A) T T := .of_algebraMap_eq fun _ ↦ rfl
  let Dhat : Derivation R (AdicCompletion I A) T :=
    { toFun x := algebraMap (AdicCompletion I A) T (D.adicCompletion I x)
      map_add' x y := by simp
      map_smul' r x := by
        have h : (D.adicCompletion I) (r • x) =
            algebraMap R (AdicCompletion I A) r * (D.adicCompletion I) x := by
          rw [Algebra.smul_def, Derivation.leibniz, Derivation.map_algebraMap,
            adicCompletion_smul_eq_mul, adicCompletion_smul_eq_mul, mul_zero, add_zero]
        rw [RingHom.id_apply, h, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
      map_one_eq_zero' := by simp
      leibniz' x y := by
        have h : (D.adicCompletion I) (x * y) =
            x * (D.adicCompletion I) y + y * (D.adicCompletion I) x := by
          rw [Derivation.leibniz, adicCompletion_smul_eq_mul, adicCompletion_smul_eq_mul]
        exact (congrArg (algebraMap (AdicCompletion I A) T) h).trans
          (by simp [Algebra.smul_def, map_add, map_mul]) }
  Dhat.extendOfIsLocalization S

private theorem extendDerivationCompletionLoc_algebraMap {R A T : Type*} [CommRing R] [CommRing A]
    [CommRing T] [Algebra R A] (I : Ideal A) [Algebra (AdicCompletion I A) T] [Algebra R T]
    [Algebra A T] [IsScalarTower R A (AdicCompletion I A)]
    [IsScalarTower R (AdicCompletion I A) T] [IsScalarTower A (AdicCompletion I A) T]
    (S : Submonoid (AdicCompletion I A)) [IsLocalization S T]
    (D : Derivation R A A) (a : A) :
    extendDerivationCompletionLoc I S D (algebraMap A T a) = algebraMap A T (D a) := by
  rw [IsScalarTower.algebraMap_apply A (AdicCompletion I A) T, extendDerivationCompletionLoc,
    Derivation.extendOfIsLocalization_algebraMap]
  change algebraMap (AdicCompletion I A) T
      (D.adicCompletion I (algebraMap A (AdicCompletion I A) a)) = _
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Derivation.adicCompletion_of]
  simpa [AdicCompletion.algebraMap_apply] using
    (IsScalarTower.algebraMap_apply A (AdicCompletion I A) T (D a)).symm

/-- In characteristic zero, every Noetherian regular `k`-algebra is geometrically regular. -/
private theorem geometricallyRegular_of_charZero_of_isRegularRing
    {k B : Type*} [Field k] [CharZero k] [CommRing B] [Algebra k B]
    [IsRegularRing B] : GeometricallyRegular k B := by
  refine ⟨inferInstance, fun L _ _ _ _ ↦ ?_⟩
  have hbij := IsPurelyInseparable.bijective_algebraMap_of_isSeparable k L
  let e : k ≃ₐ[k] L := AlgEquiv.ofBijective (Algebra.ofId k L) hbij
  exact .of_ringEquiv ((Algebra.TensorProduct.congr e.symm AlgEquiv.refl).trans
    (Algebra.TensorProduct.lid k B)).symm.toRingEquiv

/-- In a regular local ring `S`, if `g : Fin r → S` lies in `𝔪_S` and `D : Fin r → Derivation R₀ S S`
has invertible Jacobian matrix `(residue S (D k (g j)))`, then `S ⧸ (g)` is a regular local ring. -/
private theorem isRegularLocalRing_quotient_of_derivations
    {R₀ S : Type*} [CommRing R₀] [CommRing S] [Algebra R₀ S] [IsRegularLocalRing S] {r : ℕ}
    (g : Fin r → S) (hg : ∀ j, g j ∈ maximalIdeal S) (D : Fin r → Derivation R₀ S S)
    (hdet : (Matrix.of fun j k ↦ residue S (D k (g j))).det ≠ 0) :
    IsRegularLocalRing (S ⧸ Ideal.span (Set.range g)) := by
  let M : Matrix (Fin r) (Fin r) (ResidueField S) :=
    Matrix.of fun j k ↦ residue S (D k (g j))
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hli : LinearIndependent (ResidueField S) M.row :=
    Matrix.linearIndependent_row_iff_isUnit.mpr hunit
  suffices h : ∀ k ≤ r, IsRegularLocalRing (S ⧸ Ideal.span (g '' {j : Fin r | (j : ℕ) < k})) by
    have hr := h r le_rfl
    rwa [show g '' {j : Fin r | (j : ℕ) < r} = Set.range g by ext; simp] at hr
  intro k hk
  induction k with
  | zero =>
    rw [show Ideal.span (g '' {j : Fin r | (j : ℕ) < 0}) = ⊥ by simp]
    exact .of_ringEquiv (RingEquiv.quotientBot S).symm
  | succ k ih =>
    let J := Ideal.span (g '' {j : Fin r | (j : ℕ) < k})
    have : IsRegularLocalRing (S ⧸ J) := ih (Nat.le_of_succ_le hk)
    let k₀ : Fin r := ⟨k, hk⟩
    let mkJ := Ideal.Quotient.mk J
    let x : S ⧸ J := mkJ (g k₀)
    have hmax : maximalIdeal (S ⧸ J) = (maximalIdeal S).map mkJ :=
      (IsLocalRing.map_maximalIdeal_of_surjective mkJ Ideal.Quotient.mk_surjective).symm
    have hxm : x ∈ maximalIdeal (S ⧸ J) := hmax ▸ Ideal.mem_map_of_mem mkJ (hg k₀)
    have hx2 : x ∉ maximalIdeal (S ⧸ J) ^ 2 := by
      intro hx2
      rw [hmax, ← Ideal.map_pow] at hx2
      obtain ⟨y, hy, hyx⟩ :=
        (Ideal.mem_map_iff_of_surjective mkJ Ideal.Quotient.mk_surjective).mp hx2
      have hmem : g k₀ - y ∈ Ideal.span (g '' {j : Fin r | (j : ℕ) < k}) :=
        Ideal.Quotient.eq.mp hyx.symm
      rw [show g '' {j : Fin r | (j : ℕ) < k} =
          Set.range (fun j : {j : Fin r // (j : ℕ) < k} ↦ g j) by ext; simp,
        ← Ideal.submodule_span_eq, Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      classical
      let coeff : Fin r → S := fun j ↦ if hj : (j : ℕ) < k then -c ⟨j, hj⟩ else if j = k₀ then 1 else 0
      have hsum : ∑ j : Fin r, coeff j * g j = y := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Fin r ↦ (j : ℕ) < k)]
        have h1 : ∑ j : {j : Fin r // (j : ℕ) < k}, coeff j * g j = -(g k₀ - y) := by
          rw [← hc, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [coeff, j.property, smul_eq_mul]
        have h2 : ∑ j : {j : Fin r // ¬ (j : ℕ) < k}, coeff j * g j = g k₀ := by
          have hk₀ : ¬ (k₀ : ℕ) < k := Nat.not_lt.mpr (Nat.le_refl k)
          rw [Finset.sum_eq_single ⟨k₀, hk₀⟩]
          · simp [coeff, hk₀]
          · intro j _ hj
            have hj' : (j : Fin r) ≠ k₀ := fun h ↦ hj (Subtype.ext h)
            simp [coeff, j.property, hj']
          · simp
        rw [h1, h2]; ring
      have hlin : ∑ j : Fin r, residue S (coeff j) • M.row j = 0 := by
        ext m
        have hres : residue S (D m y) = 0 := (residue_eq_zero_iff _).mpr ((D m).apply_mem_of_mem_sq hy)
        rw [← hsum, map_sum] at hres
        simp only [Derivation.leibniz, smul_eq_mul] at hres
        have hgj (j : Fin r) : residue S (g j) = 0 := (residue_eq_zero_iff _).mpr (hg j)
        simpa [M, hgj, Matrix.row] using hres
      have hck := Fintype.linearIndependent_iff.mp hli (fun j ↦ residue S (coeff j)) hlin k₀
      rw [show coeff k₀ = 1 by simp [coeff, k₀], map_one] at hck
      exact one_ne_zero hck
    have : IsRegularLocalRing ((S ⧸ J) ⧸ Ideal.span {x}) :=
      TauCeti.IsRegularLocalRing.quotient_span_singleton hxm hx2
    have hle : J ≤ Ideal.span (g '' {j : Fin r | (j : ℕ) < k + 1}) :=
      Ideal.span_mono (Set.image_mono fun j hj ↦ Nat.lt_succ_of_lt hj)
    let e : ((S ⧸ J) ⧸ Ideal.span {x}) ≃+* S ⧸ Ideal.span (g '' {j : Fin r | (j : ℕ) < k + 1}) :=
      (Ideal.quotEquivOfEq (by
        have him : g '' {j : Fin r | (j : ℕ) < k + 1} =
            insert (g k₀) (g '' {j : Fin r | (j : ℕ) < k}) := by
          ext z
          simp only [Set.mem_image, Set.mem_ofPred_eq, Nat.lt_succ_iff, Nat.le_iff_lt_or_eq,
            Set.mem_insert_iff]
          refine ⟨?_, ?_⟩
          · rintro ⟨j, hj | hj, rfl⟩; exact Or.inr ⟨j, hj, rfl⟩; exact Or.inl (congrArg g (Fin.ext hj))
          · rintro (rfl | ⟨j, hj, rfl⟩); exact ⟨k₀, Or.inr rfl, rfl⟩; exact ⟨j, Or.inl hj, rfl⟩
        rw [him, Ideal.span_insert, sup_comm, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq,
          Ideal.map_span, Set.image_singleton])).symm.trans (DoubleQuot.quotQuotEquivQuotOfLE hle)
    exact .of_ringEquiv e

/-- Extracts minimal generators `g : Fin r → A` of `P A_P` and partial derivative indices
`σ : Fin r → Fin n` whose Jacobian determinant is nonzero in `ResidueField A_P`. -/
private theorem exists_generators_jacobian_det_ne_zero (n : ℕ)
    (q : Ideal (MvPolynomial (Fin n) ℤ)) [q.IsPrime]
    (P : Ideal (Localization.AtPrime q)) [P.IsPrime] [CharZero P.ResidueField] :
    let R0 := MvPolynomial (Fin n) ℤ
    let A := Localization.AtPrime q
    let A_P := Localization.AtPrime P
    let δA (i : Fin n) : Derivation ℤ A A :=
      ((Algebra.linearMap R0 A).compDer (MvPolynomial.pderiv i)).extendOfIsLocalization q.primeCompl
    ∃ (r : ℕ) (g : Fin r → A) (σ : Fin r → Fin n),
      (∀ j, g j ∈ P) ∧
      Ideal.span (Set.range (algebraMap A A_P ∘ g)) = maximalIdeal A_P ∧
      (Matrix.of fun j k ↦ residue A_P (algebraMap A A_P (δA (σ k) (g j)))).det ≠ 0 := by
  intro R0 A A_P δA
  have hchar : CharZero (ResidueField A_P) :=
    RingHom.charZero (P.residueFieldAlgEquivOfIsLocalization A_P).toRingHom
  have : Algebra.FormallySmooth ℤ ℚ :=
    Algebra.FormallySmooth.of_isLocalization (Rₘ := ℚ) (nonZeroDivisors ℤ)
  have : Algebra.FormallySmooth ℚ (ResidueField A_P) := TauCeti.formallySmooth_of_perfectField
  have : Algebra.FormallySmooth ℤ (ResidueField A_P) :=
    formallySmooth_comp_of_algebraMap_eq (R := ℤ) (A := ℚ) (B := ResidueField A_P) fun z ↦
      RingHom.congr_fun (Subsingleton.elim (algebraMap ℤ (ResidueField A_P))
        ((algebraMap ℚ (ResidueField A_P)).comp (algebraMap ℤ ℚ))) z
  set r := (maximalIdeal A_P).spanFinrank
  obtain ⟨t, ht⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
    (maximalIdeal A_P).fg_of_isNoetherianRing r).mp le_rfl
  choose p hp using fun j ↦ IsLocalization.surj P.primeCompl (t j)
  let a (j : Fin r) : A := (p j).1
  let s (j : Fin r) : P.primeCompl := (p j).2
  have hs (j : Fin r) : t j * algebraMap A A_P (s j) = algebraMap A A_P (a j) := hp j
  have haP (j : Fin r) : a j ∈ P := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff A_P P, ← hs j]
    exact Ideal.mul_mem_right _ _ (ht ▸ Ideal.subset_span ⟨j, rfl⟩)
  let g : Fin r → A := a
  let g' : Fin r → A_P := algebraMap A A_P ∘ g
  have hg' : Ideal.span (Set.range g') = maximalIdeal A_P := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (ht ▸ Ideal.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A_P P _).mpr (haP j)
    · rintro _ ⟨j, rfl⟩
      obtain ⟨u, hu⟩ := IsLocalization.map_units A_P (s j)
      have heq : t j = ↑u⁻¹ * g' j := by
        calc
          t j = t j * (↑u * ↑u⁻¹) := by simp
          _ = ↑u⁻¹ * g' j := by rw [hu, ← mul_assoc, hs j, mul_comm]; rfl
      rw [heq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hli := KaehlerDifferential.linearIndependent_tmul_D (k := ℤ) (A := A_P) hg' rfl
  let δP (i : Fin n) := extendDerivationLoc (T := A_P) P.primeCompl (intDerivationToAlg (δA i))
  let f (i : Fin n) : Ω[A_P⁄ℤ] →ₗ[A_P] ResidueField A_P :=
    (Algebra.ofId A_P (ResidueField A_P)).toLinearMap.comp (liftKaehler (δP i))
  let Ψ : ResidueField A_P ⊗[A_P] Ω[A_P⁄ℤ] →ₗ[ResidueField A_P] (Fin n → ResidueField A_P) :=
    (LinearMap.pi f).liftBaseChange (ResidueField A_P)
  have hΨ_inj : Function.Injective Ψ := by
    let P₀ := P.comap (algebraMap R0 A)
    have : IsLocalization P₀.primeCompl A_P :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization q.primeCompl A_P P
    let e (i : Fin n) : ResidueField A_P ⊗[A_P] Ω[A_P⁄ℤ] :=
      (1 : ResidueField A_P) ⊗ₜ[A_P] KaehlerDifferential.D ℤ A_P (algebraMap R0 A_P (.X i))
    have hmap (ω₀ : Ω[R0⁄ℤ]) : KaehlerDifferential.map ℤ ℤ R0 A_P ω₀ ∈ Submodule.span A_P
        (Set.range fun i ↦ KaehlerDifferential.D ℤ A_P (algebraMap R0 A_P (.X i))) := by
      have hbas : Set.range (KaehlerDifferential.mvPolynomialBasis ℤ (Fin n)) =
          Set.range fun i ↦ KaehlerDifferential.D ℤ R0 (.X i) := by ext; simp [R0]
      have hω₀ : ω₀ ∈ Submodule.span R0 (Set.range fun i ↦ KaehlerDifferential.D ℤ R0 (.X i)) := by
        rw [← hbas, (KaehlerDifferential.mvPolynomialBasis ℤ (Fin n)).span_eq]; trivial
      induction hω₀ using Submodule.span_induction with
      | mem _ h => obtain ⟨i, rfl⟩ := h; rw [KaehlerDifferential.map_D]; exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul r x _ hx => rw [map_smul, ← algebraMap_smul A_P r]; exact Submodule.smul_mem _ _ hx
    have hspan_omega : Submodule.span A_P
        (Set.range fun i ↦ KaehlerDifferential.D ℤ A_P (algebraMap R0 A_P (.X i))) = ⊤ := by
      refine eq_top_iff.mpr fun ω _ ↦ ?_
      obtain ⟨⟨ω₀, u⟩, hu⟩ := IsLocalizedModule.surj P₀.primeCompl (KaehlerDifferential.map ℤ ℤ R0 A_P) ω
      obtain ⟨v, hv⟩ := IsLocalization.map_units A_P u
      have hsu : (↑v⁻¹ : A_P) • (u • ω) = ω := by
        rw [Submonoid.smul_def, ← algebraMap_smul (R := R0) A_P, ← hv, smul_smul, Units.inv_mul,
          one_smul]
      rw [← hsu, hu]
      exact Submodule.smul_mem _ _ (hmap ω₀)
    have hspan : Submodule.span (ResidueField A_P) (Set.range e) = ⊤ :=
      TauCeti.span_one_tmul_eq_top hspan_omega
    have hΨe (i : Fin n) : Ψ (e i) = Pi.single i 1 := by
      ext j
      have hd : δP j (algebraMap R0 A_P (.X i)) = algebraMap R0 A_P (MvPolynomial.pderiv j (.X i)) := by
        rw [IsScalarTower.algebraMap_apply R0 A A_P, extendDerivationLoc_algebraMap]
        exact congrArg (algebraMap A A_P) (Derivation.extendOfIsLocalization_algebraMap q.primeCompl _ _)
      simp [Ψ, e, f, liftKaehler_D, hd, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    have hv' : v ∈ Submodule.span (ResidueField A_P) (Set.range e) := hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hv'
    obtain ⟨c, rfl⟩ := hv'
    have hsum : ∑ i, c i • Pi.single i (1 : ResidueField A_P) = 0 := by
      simpa [map_sum, map_smul, hΨe] using LinearMap.mem_ker.mp hv
    have hc : ∀ i, c i = 0 := fun i ↦ by simpa [Pi.single_apply] using congrFun hsum i
    simp [hc]
  have hli2 : LinearIndependent (ResidueField A_P)
      (fun j i ↦ residue A_P (algebraMap A A_P (δA i (g j)))) := by
    have hli' := hli.map' Ψ (LinearMap.ker_eq_bot.mpr hΨ_inj)
    convert hli' using 1
    ext j i
    simp [Ψ, f, liftKaehler_D, δP, g', IsLocalRing.ResidueField.algebraMap_eq]
    rw [extendDerivationLoc_algebraMap]
    rfl
  obtain ⟨σ, hσ⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hli2
  exact ⟨r, g, σ, haP, hg', hσ⟩

/-- Every characteristic-zero formal fiber of `Localization.AtPrime q` for `MvPolynomial (Fin n) ℤ`
is geometrically regular. -/
theorem geometricallyRegular_fiber_adicCompletion_mvPolynomial_charZero (n : ℕ)
    (q : Ideal (MvPolynomial (Fin n) ℤ)) [q.IsPrime]
    (P : Ideal (Localization.AtPrime q)) [P.IsPrime] [CharZero P.ResidueField] :
    GeometricallyRegular P.ResidueField
      (P.Fiber (AdicCompletion (maximalIdeal (Localization.AtPrime q))
        (Localization.AtPrime q))) := by
  let R0 := MvPolynomial (Fin n) ℤ
  let A := Localization.AtPrime q
  let Â := AdicCompletion (maximalIdeal A) A
  have : IsRegularRing A := TauCeti.IsRegularRing.of_isLocalization q.primeCompl A
  have : IsRegularLocalRing A := IsRegularLocalRing.of_isRegularRing_of_isLocalRing A
  have : IsNoetherianRing (P.Fiber Â) :=
    letI : Algebra Â (P.Fiber Â) := Algebra.TensorProduct.rightAlgebra
    isNoetherianRing_of_ringEquiv _ (Ideal.Fiber.algEquivQuotient P).symm.toRingEquiv
  have : IsRegularRing (P.Fiber Â) := by
    refine isRegularRing_iff.mpr fun Q_f _ ↦ ?_
    let Q : Ideal Â := Q_f.comap Algebra.TensorProduct.includeRight
    have : Q.IsPrime := Ideal.IsPrime.comap _
    have : Q.LiesOver P := ⟨by rw [Ideal.over_def Q_f P]; ext a; simp [Q]⟩
    let Â_Q := Localization.AtPrime Q
    have : IsRegularLocalRing Â_Q := IsRegularRing.isRegularLocalRing_localization Q
    let := Localization.AtPrime.algebraOfLiesOver P Q
    obtain ⟨r, g, σ, hgP, hg', hdet⟩ := exists_generators_jacobian_det_ne_zero n q P
    let δA (i : Fin n) : Derivation ℤ A A :=
      ((Algebra.linearMap R0 A).compDer (MvPolynomial.pderiv i)).extendOfIsLocalization q.primeCompl
    let D (k : Fin r) := extendDerivationCompletionLoc (T := Â_Q) (maximalIdeal A) Q.primeCompl
      (intDerivationToAlg (δA (σ k)))
    have hD (k : Fin r) (a : A) : D k (algebraMap A Â_Q a) = algebraMap A Â_Q (δA (σ k) a) :=
      extendDerivationCompletionLoc_algebraMap (T := Â_Q) (maximalIdeal A) Q.primeCompl _ a
    let A_P := Localization.AtPrime P
    have : IsLocalHom (algebraMap A_P Â_Q) := by
      rw [RingHom.algebraMap_toAlgebra]
      exact Localization.isLocalHom_localRingHom _ _ _ Ideal.LiesOver.over
    let φ : ResidueField A_P →+* ResidueField Â_Q := ResidueField.map (algebraMap A_P Â_Q)
    have hdetQ : (Matrix.of fun j k ↦ residue Â_Q (D k (algebraMap A Â_Q (g j)))).det ≠ 0 := by
      have hmat : (Matrix.of fun j k ↦ residue Â_Q (D k (algebraMap A Â_Q (g j)))) =
          φ.mapMatrix (Matrix.of fun j k ↦ residue A_P (algebraMap A A_P (δA (σ k) (g j)))) := by
        ext j k
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, hD]
        simp [φ, IsLocalRing.ResidueField.map_residue, ← IsScalarTower.algebraMap_apply]
      rw [hmat, ← RingHom.map_det]
      exact (map_ne_zero φ).mpr hdet
    have hgQ : ∀ j, algebraMap A Â_Q (g j) ∈ maximalIdeal Â_Q := fun j ↦ by
      rw [IsScalarTower.algebraMap_apply A Â Â_Q, IsLocalization.AtPrime.to_map_mem_maximal_iff Â_Q Q]
      have hmem := hgP j; rwa [Ideal.over_def Q P] at hmem
    have := isRegularLocalRing_quotient_of_derivations (algebraMap A Â_Q ∘ g) hgQ D hdetQ
    have hPmap : P.map (algebraMap A Â_Q) = Ideal.span (Set.range (algebraMap A Â_Q ∘ g)) := by
      rw [IsScalarTower.algebraMap_eq A A_P Â_Q, ← Ideal.map_map,
        Localization.AtPrime.map_eq_maximalIdeal, ← hg', Ideal.map_span, ← Set.range_comp]; rfl
    have : IsRegularLocalRing (Â_Q ⧸ P.map (algebraMap A Â_Q)) :=
      IsRegularLocalRing.of_ringEquiv (Ideal.quotEquivOfEq hPmap.symm)
    exact IsRegularLocalRing.of_ringEquiv (Ideal.Fiber.localizationAlgEquivQuotient P Q_f).toRingEquiv.symm
  exact geometricallyRegular_of_charZero_of_isRegularRing

end Lib.HilbertModularForms.Geometry.Engine
