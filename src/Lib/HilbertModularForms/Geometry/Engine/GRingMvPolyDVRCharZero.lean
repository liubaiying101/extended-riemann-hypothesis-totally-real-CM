module

public import TauCeti.RingTheory.RegularLocalRing.GeometricallyRegular
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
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
# Characteristic-Zero Fiber Regularity for Completed Localizations of `MvPolynomial (Fin n) O`

For any discrete valuation ring `O` of characteristic `0`, prime `q` of `MvPolynomial (Fin n) O`,
and prime `P` of `A := Localization.AtPrime q` on which `O → P.ResidueField` is injective,
the formal fiber `P.Fiber (AdicCompletion (maximalIdeal A) A)` is geometrically regular.
-/

@[expose] public section

noncomputable section

open IsLocalRing TauCeti TauCeti.Excellence
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

private lemma adicCompletion_smul_eq_mul_padic {A : Type*} [CommRing A] (I : Ideal A)
    (u v : AdicCompletion I A) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (AdicCompletion.module I).toSMul) u v = u * v := by
  refine AdicCompletion.ext fun n ↦ ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (u.val n)
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (v.val n)
  rw [AdicCompletion.smul_eval, AdicCompletion.val_mul, ← ha, ← hb]
  rfl

private def extendDerivationLocO {R A T : Type*} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
    (S : Submonoid A) [IsLocalization S T] (D : Derivation R A A) : Derivation R T T :=
  haveI : IsScalarTower R A A := .of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower A T T := .of_algebraMap_eq fun _ ↦ rfl
  ((Algebra.linearMap A T).compDer D).extendOfIsLocalization S

private lemma extendDerivationLocO_algebraMap {R A T : Type*} [CommRing R] [CommRing A]
    [CommRing T] [Algebra R A] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
    (S : Submonoid A) [IsLocalization S T] (D : Derivation R A A) (a : A) :
    extendDerivationLocO S D (algebraMap A T a) = algebraMap A T (D a) := by
  simp [extendDerivationLocO, Derivation.extendOfIsLocalization_algebraMap]

private def extendDerivationCompletionLocO {R A T : Type*} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] (I : Ideal A) [Algebra (AdicCompletion I A) T] [Algebra R T]
    [IsScalarTower R A (AdicCompletion I A)] [IsScalarTower R (AdicCompletion I A) T]
    (S : Submonoid (AdicCompletion I A)) [IsLocalization S T]
    (D : Derivation R A A) : Derivation R T T :=
  haveI : IsScalarTower R A A := .of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower R (AdicCompletion I A) (AdicCompletion I A) := .of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower (AdicCompletion I A) T T := .of_algebraMap_eq fun _ ↦ rfl
  let Dhat : Derivation R (AdicCompletion I A) T :=
    { toFun x := algebraMap (AdicCompletion I A) T (D.adicCompletion I x)
      map_add' _ _ := by simp
      map_smul' r x := by
        have h : (D.adicCompletion I) (r • x) =
            algebraMap R (AdicCompletion I A) r * (D.adicCompletion I) x := by
          rw [Algebra.smul_def, Derivation.leibniz, Derivation.map_algebraMap,
            adicCompletion_smul_eq_mul_padic, adicCompletion_smul_eq_mul_padic, mul_zero, add_zero]
        rw [RingHom.id_apply, h, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
      map_one_eq_zero' := by simp
      leibniz' x y := by
        have h : (D.adicCompletion I) (x * y) =
            x * (D.adicCompletion I) y + y * (D.adicCompletion I) x := by
          rw [Derivation.leibniz, adicCompletion_smul_eq_mul_padic,
            adicCompletion_smul_eq_mul_padic]
        exact (congrArg (algebraMap (AdicCompletion I A) T) h).trans
          (by simp [Algebra.smul_def, map_add, map_mul]) }
  Dhat.extendOfIsLocalization S

private lemma extendDerivationCompletionLocO_algebraMap {R A T : Type*} [CommRing R] [CommRing A]
    [CommRing T] [Algebra R A] (I : Ideal A) [Algebra (AdicCompletion I A) T] [Algebra R T]
    [Algebra A T] [IsScalarTower R A (AdicCompletion I A)]
    [IsScalarTower R (AdicCompletion I A) T] [IsScalarTower A (AdicCompletion I A) T]
    (S : Submonoid (AdicCompletion I A)) [IsLocalization S T]
    (D : Derivation R A A) (a : A) :
    extendDerivationCompletionLocO I S D (algebraMap A T a) = algebraMap A T (D a) := by
  rw [IsScalarTower.algebraMap_apply A (AdicCompletion I A) T, extendDerivationCompletionLocO,
    Derivation.extendOfIsLocalization_algebraMap]
  change algebraMap (AdicCompletion I A) T
      (D.adicCompletion I (algebraMap A (AdicCompletion I A) a)) = _
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Derivation.adicCompletion_of]
  simpa [AdicCompletion.algebraMap_apply] using
    (IsScalarTower.algebraMap_apply A (AdicCompletion I A) T (D a)).symm

private theorem isRegularLocalRing_quotient_of_derivations_padic
    {R₀ S : Type*} [CommRing R₀] [CommRing S] [Algebra R₀ S] [IsRegularLocalRing S] {r : ℕ}
    (g : Fin r → S) (hg : ∀ j, g j ∈ maximalIdeal S) (D : Fin r → Derivation R₀ S S)
    (hdet : (Matrix.of fun j k ↦ residue S (D k (g j))).det ≠ 0) :
    IsRegularLocalRing (S ⧸ Ideal.span (Set.range g)) := by
  let M : Matrix (Fin r) (Fin r) (ResidueField S) := Matrix.of fun j k ↦ residue S (D k (g j))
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
      let coeff : Fin r → S := fun j ↦
        if hj : (j : ℕ) < k then -c ⟨j, hj⟩ else if j = k₀ then 1 else 0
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
            simp [coeff, j.property, show (j : Fin r) ≠ k₀ from fun h ↦ hj (Subtype.ext h)]
          · simp
        rw [h1, h2]; ring
      have hlin : ∑ j : Fin r, residue S (coeff j) • M.row j = 0 := by
        ext m
        have hres : residue S (D m y) = 0 :=
          (residue_eq_zero_iff _).mpr ((D m).apply_mem_of_mem_sq hy)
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
    let e : ((S ⧸ J) ⧸ Ideal.span {x}) ≃+*
        S ⧸ Ideal.span (g '' {j : Fin r | (j : ℕ) < k + 1}) :=
      (Ideal.quotEquivOfEq (by
        have him : g '' {j : Fin r | (j : ℕ) < k + 1} =
            insert (g k₀) (g '' {j : Fin r | (j : ℕ) < k}) := by
          ext z
          simp only [Set.mem_image, Set.mem_ofPred_eq, Nat.lt_succ_iff, Nat.le_iff_lt_or_eq,
            Set.mem_insert_iff]
          refine ⟨?_, ?_⟩
          · rintro ⟨j, hj | hj, rfl⟩
            · exact Or.inr ⟨j, hj, rfl⟩
            · exact Or.inl (congrArg g (Fin.ext hj))
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨k₀, Or.inr rfl, rfl⟩
            · exact ⟨j, Or.inl hj, rfl⟩
        rw [him, Ideal.span_insert, sup_comm, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq,
          Ideal.map_span, Set.image_singleton])).symm.trans (DoubleQuot.quotQuotEquivQuotOfLE hle)
    exact .of_ringEquiv e

/-- For a char-0 DVR `O`, any prime `P` of `A := (MvPolynomial (Fin n) O)_q` on which `O` embeds
into `P.ResidueField` has geometrically regular formal fiber in `AdicCompletion (maximalIdeal A) A`.
-/
theorem geometricallyRegular_fiber_adicCompletion_mvPolynomial_dvr_charZero
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (n : ℕ) (q : Ideal (MvPolynomial (Fin n) O)) [q.IsPrime]
    (P : Ideal (Localization.AtPrime q)) [P.IsPrime]
    (hO_inj : Function.Injective (algebraMap O P.ResidueField)) :
    GeometricallyRegular P.ResidueField
      (P.Fiber (AdicCompletion (maximalIdeal (Localization.AtPrime q))
        (Localization.AtPrime q))) := by
  let R0 := MvPolynomial (Fin n) O
  let A := Localization.AtPrime q
  let A_P := Localization.AtPrime P
  let Â := AdicCompletion (maximalIdeal A) A
  have : IsRegularRing O := TauCeti.isRegularRing_of_isRegularLocalRing (R := O)
  have : IsRegularRing R0 := MvPolynomial.isRegularRing_of_isRegularRing O
  have : IsRegularRing A := TauCeti.IsRegularRing.of_isLocalization q.primeCompl A
  have : IsRegularLocalRing A := IsRegularLocalRing.of_isRegularRing_of_isLocalRing A
  have : CharZero P.ResidueField :=
    ⟨fun a b h ↦ Nat.cast_injective (R := O) (hO_inj (by simpa [map_natCast] using h))⟩
  have hchar : CharZero (ResidueField A_P) :=
    RingHom.charZero (P.residueFieldAlgEquivOfIsLocalization A_P).toRingHom
  let K := FractionRing O
  have hO_AP : Function.Injective (algebraMap O (ResidueField A_P)) := by
    let : IsScalarTower O A P.ResidueField := .of_algebraMap_eq fun _ ↦ rfl
    have hcomp : algebraMap O (ResidueField A_P) =
        (P.residueFieldAlgEquivOfIsLocalization A_P).symm.toRingHom.comp
          (algebraMap O P.ResidueField) := by
      ext o
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply O A (ResidueField A_P)]
      change _ = (P.residueFieldAlgEquivOfIsLocalization A_P).symm
        (algebraMap A P.ResidueField (algebraMap O A o))
      exact ((P.residueFieldAlgEquivOfIsLocalization A_P).symm.commutes (algebraMap O A o)).symm
    rw [hcomp]
    exact (P.residueFieldAlgEquivOfIsLocalization A_P).symm.injective.comp hO_inj
  let fK : K →+* ResidueField A_P := IsFractionRing.lift hO_AP
  let _ : Algebra K (ResidueField A_P) := fK.toAlgebra
  have : IsScalarTower O K (ResidueField A_P) := .of_algebraMap_eq fun o ↦
    (IsFractionRing.lift_algebraMap hO_AP o).symm
  have : Algebra.FormallySmooth O K := Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors O)
  have : Algebra.FormallySmooth K (ResidueField A_P) := TauCeti.formallySmooth_of_perfectField
  have : Algebra.FormallySmooth O (ResidueField A_P) := Algebra.FormallySmooth.comp O K _
  let δA (i : Fin n) : Derivation O A A :=
    ((Algebra.linearMap R0 A).compDer (MvPolynomial.pderiv i)).extendOfIsLocalization q.primeCompl
  set r := (maximalIdeal A_P).spanFinrank
  obtain ⟨t, ht⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
    (maximalIdeal A_P).fg_of_isNoetherianRing r).mp le_rfl
  choose p hp using fun j ↦ IsLocalization.surj P.primeCompl (t j)
  let g : Fin r → A := fun j ↦ (p j).1
  let s : Fin r → P.primeCompl := fun j ↦ (p j).2
  have haP (j : Fin r) : g j ∈ P := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff A_P P, ← hp j]
    exact Ideal.mul_mem_right _ _ (ht ▸ Ideal.subset_span ⟨j, rfl⟩)
  let g' : Fin r → A_P := algebraMap A A_P ∘ g
  have hg' : Ideal.span (Set.range g') = maximalIdeal A_P := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (ht ▸ Ideal.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩; exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A_P P _).mpr (haP j)
    · rintro _ ⟨j, rfl⟩
      obtain ⟨u, hu⟩ := IsLocalization.map_units A_P (s j)
      have heq : t j = ↑u⁻¹ * g' j := by
        calc t j = t j * (↑u * ↑u⁻¹) := by simp
          _ = ↑u⁻¹ * g' j := by rw [hu, ← mul_assoc, hp j, mul_comm]; rfl
      rw [heq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hli := KaehlerDifferential.linearIndependent_tmul_D (k := O) (A := A_P) hg' rfl
  let δP (i : Fin n) := extendDerivationLocO (T := A_P) P.primeCompl (δA i)
  let f (i : Fin n) : Ω[A_P⁄O] →ₗ[A_P] ResidueField A_P :=
    (Algebra.ofId A_P (ResidueField A_P)).toLinearMap.comp (δP i).liftKaehlerDifferential
  let Ψ : ResidueField A_P ⊗[A_P] Ω[A_P⁄O] →ₗ[ResidueField A_P] (Fin n → ResidueField A_P) :=
    (LinearMap.pi f).liftBaseChange (ResidueField A_P)
  have hΨ_inj : Function.Injective Ψ := by
    let P₀ := P.comap (algebraMap R0 A)
    have : IsLocalization P₀.primeCompl A_P :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization q.primeCompl A_P P
    let e (i : Fin n) : ResidueField A_P ⊗[A_P] Ω[A_P⁄O] :=
      (1 : ResidueField A_P) ⊗ₜ[A_P] KaehlerDifferential.D O A_P (algebraMap R0 A_P (.X i))
    have hmap (ω₀ : Ω[R0⁄O]) : KaehlerDifferential.map O O R0 A_P ω₀ ∈ Submodule.span A_P
        (Set.range fun i ↦ KaehlerDifferential.D O A_P (algebraMap R0 A_P (.X i))) := by
      have hbas : Set.range (KaehlerDifferential.mvPolynomialBasis O (Fin n)) =
          Set.range fun i ↦ KaehlerDifferential.D O R0 (.X i) := by ext; simp [R0]
      have hω₀ : ω₀ ∈
          Submodule.span R0 (Set.range fun i ↦ KaehlerDifferential.D O R0 (.X i)) := by
        rw [← hbas, (KaehlerDifferential.mvPolynomialBasis O (Fin n)).span_eq]; trivial
      induction hω₀ using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨i, rfl⟩ := h
        rw [KaehlerDifferential.map_D]
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul r x _ hx => rw [map_smul, ← algebraMap_smul A_P r]; exact Submodule.smul_mem _ _ hx
    have hspan : Submodule.span (ResidueField A_P) (Set.range e) = ⊤ := by
      refine TauCeti.span_one_tmul_eq_top (eq_top_iff.mpr fun ω _ ↦ ?_)
      obtain ⟨⟨ω₀, u⟩, hu⟩ :=
        IsLocalizedModule.surj P₀.primeCompl (KaehlerDifferential.map O O R0 A_P) ω
      obtain ⟨v, hv⟩ := IsLocalization.map_units A_P u
      have hsu : (↑v⁻¹ : A_P) • (u • ω) = ω := by
        rw [Submonoid.smul_def, ← algebraMap_smul (R := R0) A_P, ← hv, smul_smul,
          Units.inv_mul, one_smul]
      rw [← hsu, hu]; exact Submodule.smul_mem _ _ (hmap ω₀)
    have hΨe (i : Fin n) : Ψ (e i) = Pi.single i 1 := by
      ext j
      have hd :
          δP j (algebraMap R0 A_P (.X i)) = algebraMap R0 A_P (MvPolynomial.pderiv j (.X i)) := by
        rw [IsScalarTower.algebraMap_apply R0 A A_P, extendDerivationLocO_algebraMap]
        exact congrArg (algebraMap A A_P)
          (Derivation.extendOfIsLocalization_algebraMap q.primeCompl _ _)
      simp [Ψ, e, f, hd, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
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
    simp [Ψ, f, δP, g', IsLocalRing.ResidueField.algebraMap_eq]
    exact congrArg (residue A_P) (extendDerivationLocO_algebraMap P.primeCompl (δA i) (g j)).symm
  obtain ⟨σ, hdet⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hli2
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
    let D (k : Fin r) := extendDerivationCompletionLocO (T := Â_Q) (maximalIdeal A) Q.primeCompl
      (δA (σ k))
    have hD (k : Fin r) (a : A) : D k (algebraMap A Â_Q a) = algebraMap A Â_Q (δA (σ k) a) :=
      extendDerivationCompletionLocO_algebraMap (T := Â_Q) (maximalIdeal A) Q.primeCompl _ a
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
      rw [hmat, ← RingHom.map_det]; exact (map_ne_zero φ).mpr hdet
    have hgQ : ∀ j, algebraMap A Â_Q (g j) ∈ maximalIdeal Â_Q := fun j ↦ by
      rw [IsScalarTower.algebraMap_apply A Â Â_Q,
        IsLocalization.AtPrime.to_map_mem_maximal_iff Â_Q Q]
      have hmem := haP j; rwa [Ideal.over_def Q P] at hmem
    have := isRegularLocalRing_quotient_of_derivations_padic (algebraMap A Â_Q ∘ g) hgQ D hdetQ
    have hPmap : P.map (algebraMap A Â_Q) = Ideal.span (Set.range (algebraMap A Â_Q ∘ g)) := by
      rw [IsScalarTower.algebraMap_eq A A_P Â_Q, ← Ideal.map_map,
        Localization.AtPrime.map_eq_maximalIdeal, ← hg', Ideal.map_span, ← Set.range_comp]; rfl
    have : IsRegularLocalRing (Â_Q ⧸ P.map (algebraMap A Â_Q)) :=
      IsRegularLocalRing.of_ringEquiv (Ideal.quotEquivOfEq hPmap.symm)
    exact IsRegularLocalRing.of_ringEquiv
      (Ideal.Fiber.localizationAlgEquivQuotient P Q_f).toRingEquiv.symm
  refine ⟨inferInstance, fun L _ _ _ _ ↦ ?_⟩
  have hbij := IsPurelyInseparable.bijective_algebraMap_of_isSeparable P.ResidueField L
  let e : P.ResidueField ≃ₐ[P.ResidueField] L := AlgEquiv.ofBijective (Algebra.ofId _ L) hbij
  exact .of_ringEquiv ((Algebra.TensorProduct.congr e.symm AlgEquiv.refl).trans
    (Algebra.TensorProduct.lid P.ResidueField (P.Fiber Â))).symm.toRingEquiv

end Lib.HilbertModularForms.Geometry.Engine
