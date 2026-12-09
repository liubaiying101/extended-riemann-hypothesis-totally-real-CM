module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.RegularLocalRing.GRing
import Lib.HilbertModularForms.Geometry.Engine.GRingMvPolyCharP
import Lib.HilbertModularForms.Geometry.Engine.GRingMvPolyDVRCharZero
import Lib.HilbertModularForms.Geometry.Engine.GRingMvPolyInt
import Lib.HilbertModularForms.Geometry.Engine.GRingSurjective
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# `MvPolynomial (Fin n) O` Is a G-Ring over `ℤ`-Localizations and Finite `ℤ_[p]`-DVRs

Discharges `hpoly : ∀ n : ℕ, IsGRing (MvPolynomial (Fin n) O)` without hypotheses for:
1. Any localization `R` of a finite-type `ℤ`-algebra
   (`isGRing_mvPolynomial_of_isLocalization_finiteType_int`).
2. `O = ℤ_[p]` and any finite DVR extension `O` of `ℤ_[p]`
   (`isGRing_mvPolynomial_of_finite_padicInt`, `isGRing_mvPolynomial_padicInt`).
-/

@[expose] public section

noncomputable section

open IsLocalRing TauCeti TauCeti.Excellence

namespace Lib.HilbertModularForms.Geometry.Engine

/-- For any localization `R` of a finite-type `ℤ`-algebra `R₀`, `MvPolynomial (Fin n) R` is a
G-ring for all `n : ℕ`. -/
theorem isGRing_mvPolynomial_of_isLocalization_finiteType_int
    {R₀ R : Type*} [CommRing R₀] [CommRing R]
    [Algebra ℤ R₀] [Algebra.FiniteType ℤ R₀] [Algebra R₀ R]
    (M : Submonoid R₀) [IsLocalization M R] (n : ℕ) :
    IsGRing (MvPolynomial (Fin n) R) := by
  let := MvPolynomial.algebraMvPolynomial (σ := Fin n) (R := R₀) (S := R)
  let M' : Submonoid (MvPolynomial (Fin n) R₀) := M.map MvPolynomial.C
  have : IsGRing (MvPolynomial (Fin n) R₀) :=
    isGRing_of_finiteType_int (MvPolynomial (Fin n) R₀)
  have : IsLocalization M' (MvPolynomial (Fin n) R) := MvPolynomial.isLocalization M R
  exact IsGRing.of_isLocalization M'

private theorem p_mem_maximalIdeal_of_finite_padicInt (p : ℕ) [Fact p.Prime]
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] :
    (p : O) ∈ maximalIdeal O := by
  by_contra hnot
  have hunit : IsUnit (p : O) := notMem_maximalIdeal.mp hnot
  let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p])}
  have hle_jac : I ≤ Ring.jacobson ℤ_[p] :=
    Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <| Ring.mem_jacobson_iff.mpr fun y ↦
      notMem_maximalIdeal.mp fun hmem ↦ (maximalIdeal.isMaximal ℤ_[p]).ne_top <|
        Ideal.eq_top_of_isUnit_mem _ (by
          have hp_m : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] :=
            (PadicInt.maximalIdeal_eq_span_p (p := p)) ▸ Ideal.subset_span rfl
          simpa using sub_mem hmem (Ideal.mul_mem_right y _ hp_m)) isUnit_one
  have hsmul : (⊤ : Submodule ℤ_[p] O) ≤ I • (⊤ : Submodule ℤ_[p] O) := fun x _ ↦ by
    have hmul : x = (p : ℤ_[p]) • ((↑hunit.unit⁻¹ : O) * x) := by
      rw [Algebra.smul_def, map_natCast, ← mul_assoc, hunit.mul_val_inv, one_mul]
    rw [hmul]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson I ⊤ Module.Finite.fg_top hsmul hle_jac
  have h1 : (1 : O) ∈ (⊥ : Submodule ℤ_[p] O) := hbot ▸ Submodule.mem_top
  simp at h1

private theorem charZero_of_finite_padicInt (p : ℕ) [Fact p.Prime]
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] :
    CharZero O := by
  have hinj : Function.Injective (algebraMap ℤ_[p] O) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hne
    let k := RingHom.ker (algebraMap ℤ_[p] O)
    have hk_max : k.IsMaximal := (RingHom.ker_isPrime _).isMaximal hne
    have : Field (ℤ_[p] ⧸ k) := Ideal.Quotient.field k
    let _ : Algebra (ℤ_[p] ⧸ k) O :=
      (Ideal.Quotient.lift k (algebraMap ℤ_[p] O) fun _ h ↦ h).toAlgebra
    have : IsScalarTower ℤ_[p] (ℤ_[p] ⧸ k) O := .of_algebraMap_eq fun _ ↦ rfl
    have : Module.Finite (ℤ_[p] ⧸ k) O := Module.Finite.of_restrictScalars_finite ℤ_[p] _ _
    have : IsArtinianRing O := isArtinian_of_tower (ℤ_[p] ⧸ k) inferInstance
    have hfO : IsField O := IsArtinianRing.isField_of_isDomain O
    let := hfO.toField
    exact IsDiscreteValuationRing.not_a_field O <| eq_bot_iff.mpr fun x hx ↦ by_contra fun hx0 ↦
      IsLocalRing.notMem_maximalIdeal.mpr (Ne.isUnit hx0) hx
  exact ⟨fun m n h ↦ Nat.cast_injective (R := ℤ_[p]) (hinj (by simpa [map_natCast] using h))⟩

private theorem isGRing_mvPolynomial_residueField_of_finite_padicInt (p : ℕ) [Fact p.Prime]
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (n : ℕ) :
    IsGRing (MvPolynomial (Fin n) (ResidueField O)) := by
  have hker : maximalIdeal ℤ_[p] ≤ RingHom.ker ((residue O).comp (algebraMap ℤ_[p] O)) := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      RingHom.comp_apply, map_natCast]
    exact (residue_eq_zero_iff (p : O)).mpr (p_mem_maximalIdeal_of_finite_padicInt p O)
  let q_hom : (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) →+* ResidueField O :=
    Ideal.Quotient.lift (maximalIdeal ℤ_[p]) ((residue O).comp (algebraMap ℤ_[p] O))
      fun _ hx ↦ hker hx
  let _ : Algebra (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) (ResidueField O) := q_hom.toAlgebra
  have : IsScalarTower ℤ_[p] (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) (ResidueField O) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite ℤ_[p] (ResidueField O) := by
    let : Algebra O (ResidueField O) := (residue O).toAlgebra
    have : IsScalarTower ℤ_[p] O (ResidueField O) := .of_algebraMap_eq fun _ ↦ rfl
    have : Module.Finite O (ResidueField O) :=
      Module.Finite.of_surjective (Algebra.linearMap O (ResidueField O)) residue_surjective
    exact Module.Finite.trans O (ResidueField O)
  have : Module.Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) (ResidueField O) :=
    Module.Finite.of_restrictScalars_finite ℤ_[p] _ _
  have h_quot : ℤ_[p] ⧸ maximalIdeal ℤ_[p] ≃+* ZMod p :=
    (Ideal.quotEquivOfEq PadicInt.ker_toZMod.symm).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective PadicInt.toZMod))
  let _ : Algebra (ZMod p) (ResidueField O) := (q_hom.comp h_quot.symm.toRingHom).toAlgebra
  have : Module.Finite (ZMod p) (ResidueField O) := by
    rw [Module.finite_def]
    obtain ⟨s, hs⟩ := Module.finite_def.mp
      (inferInstance : Module.Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) (ResidueField O))
    refine ⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hx : x ∈ Submodule.span (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) (s : Set (ResidueField O)) :=
      hs ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ ↦ y ∈ Submodule.span (ZMod p) (s : Set _))
      (fun y hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb) (fun c y _ hy ↦ ?_) hx
    rw [Algebra.smul_def,
      show algebraMap (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) (ResidueField O) c =
        algebraMap (ZMod p) (ResidueField O) (h_quot c) by
        change q_hom c = q_hom (h_quot.symm (h_quot c)); rw [h_quot.symm_apply_apply],
      ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hy
  have : Algebra.FiniteType (ZMod p) (ResidueField O) := inferInstance
  let := MvPolynomial.algebraMvPolynomial (σ := Fin n) (R := ZMod p) (S := ResidueField O)
  have : Algebra.FiniteType (ZMod p) (MvPolynomial (Fin n) (ResidueField O)) := by
    obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
      (inferInstance : Algebra.FiniteType (ZMod p) (ResidueField O))
    let g : MvPolynomial (Fin (n + m)) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin n) (ResidueField O) :=
      MvPolynomial.aeval fun i : Fin (n + m) ↦
        Fin.addCases (fun j ↦ MvPolynomial.X j) (fun k ↦ MvPolynomial.C (f (.X k))) i
    refine Algebra.FiniteType.of_surjective g ?_
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨q₀, hq₀⟩ := hf c
      refine ⟨MvPolynomial.rename (Fin.natAdd n) q₀, ?_⟩
      change MvPolynomial.aeval _ (MvPolynomial.rename (Fin.natAdd n) q₀) = MvPolynomial.C c
      rw [MvPolynomial.aeval_rename]
      have hcomp : ((fun i ↦ Fin.addCases (fun j ↦ (MvPolynomial.X j : MvPolynomial (Fin n) _))
          (fun k ↦ MvPolynomial.C (f (.X k))) i) ∘ Fin.natAdd n) =
          fun k ↦ MvPolynomial.C (f (.X k)) := by
        ext k; simp [Fin.addCases]
      have h_eval (p₀ : MvPolynomial (Fin m) (ZMod p)) :
          (MvPolynomial.aeval fun k ↦ MvPolynomial.C (σ := Fin n) (f (.X k))) p₀ =
            MvPolynomial.C (σ := Fin n) (f p₀) := by
        induction p₀ using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a k ha => simp [map_mul, ha, MvPolynomial.aeval_X]
      rw [hcomp, h_eval q₀, hq₀]
    | add a b ha hb =>
      obtain ⟨pa, rfl⟩ := ha; obtain ⟨pb, rfl⟩ := hb
      exact ⟨pa + pb, map_add g pa pb⟩
    | mul_X P j hP =>
      obtain ⟨pP, rfl⟩ := hP
      refine ⟨pP * MvPolynomial.X (Fin.castAdd m j), ?_⟩
      simp [g, map_mul, MvPolynomial.aeval_X, Fin.addCases]
  exact isGRing_of_finiteType_of_mvPolynomial (fun k ↦ isGRing_mvPolynomial_zmod k p)

private lemma mvPolynomial_residue_map_ker (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (n : ℕ) (ϖ : O) (hϖ : maximalIdeal O = Ideal.span {ϖ}) :
    RingHom.ker (MvPolynomial.map (residue O) :
      MvPolynomial (Fin n) O →+* MvPolynomial (Fin n) (ResidueField O)) =
      Ideal.span {MvPolynomial.C ϖ} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, MvPolynomial.ext_iff]
  change (∀ d, (MvPolynomial.map (residue O) f).coeff d =
    (0 : MvPolynomial (Fin n) (ResidueField O)).coeff d) ↔ _
  simp only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    residue_eq_zero_iff, hϖ, Ideal.mem_span_singleton]
  refine ⟨fun h ↦ ⟨∑ d ∈ f.support, MvPolynomial.monomial d (h d).choose, ?_⟩, ?_⟩
  · ext d
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with hd
    · exact (h d).choose_spec
    · simp [MvPolynomial.notMem_support_iff.mp (by simpa using hd)]
  · rintro ⟨g, rfl⟩ d
    rw [MvPolynomial.coeff_C_mul]
    exact dvd_mul_right _ _

/-- `MvPolynomial (Fin n) O` is a G-ring for any finite DVR extension `O` over `ℤ_[p]`. -/
theorem isGRing_mvPolynomial_of_finite_padicInt (p : ℕ) [Fact p.Prime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (n : ℕ) :
    IsGRing (MvPolynomial (Fin n) O) := by
  have : CharZero O := charZero_of_finite_padicInt p O
  refine isGRing_iff.mpr ⟨inferInstance, fun q _ P _ ↦ ?_⟩
  let A := Localization.AtPrime q
  by_cases hmem : (p : A) ∈ P
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hϖ_max : maximalIdeal O = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
    let k := P.comap (algebraMap O A)
    have hk_ne : k ≠ ⊥ := fun hb ↦ by
      have hpO : (p : O) ∈ k := by simpa [k, map_natCast] using hmem
      rw [hb, Ideal.mem_bot] at hpO
      exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero hpO
    have hk_eq : k = maximalIdeal O :=
      IsLocalRing.eq_maximalIdeal ((Ideal.IsPrime.comap _).isMaximal hk_ne)
    have hϖ_P : algebraMap O A ϖ ∈ P := by
      change ϖ ∈ k; rw [hk_eq, hϖ_max]; exact Ideal.subset_span rfl
    let π : MvPolynomial (Fin n) O →+* MvPolynomial (Fin n) (ResidueField O) :=
      MvPolynomial.map (residue O)
    have hπ : Function.Surjective π := MvPolynomial.map_surjective _ residue_surjective
    have hϖ_q : MvPolynomial.C ϖ ∈ q := by
      have hmax :
          (algebraMap (MvPolynomial (Fin n) O) A) (MvPolynomial.C ϖ) ∈ maximalIdeal A := by
        change algebraMap (MvPolynomial (Fin n) O) A (algebraMap O (MvPolynomial (Fin n) O) ϖ) ∈
          maximalIdeal A
        rw [← IsScalarTower.algebraMap_apply O (MvPolynomial (Fin n) O) A]
        exact IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance) hϖ_P
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q _).mp hmax
    have hker_q : RingHom.ker π ≤ q := by
      rw [mvPolynomial_residue_map_ker O n ϖ hϖ_max, Ideal.span_singleton_le_iff_mem]
      exact hϖ_q
    let qbar : Ideal (MvPolynomial (Fin n) (ResidueField O)) := q.map π
    have : qbar.IsPrime := Ideal.map_isPrime_of_surjective hπ hker_q
    let J : Ideal A := (RingHom.ker π).map (algebraMap _ A)
    have hJ : J ≤ P := by
      dsimp [J]
      rw [mvPolynomial_residue_map_ker O n ϖ hϖ_max, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_le_iff_mem]
      exact hϖ_P
    have hJ_max : J ≤ maximalIdeal A :=
      hJ.trans (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
    have : Nontrivial (A ⧸ J) :=
      Ideal.Quotient.nontrivial_iff.mpr
        (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hJ_max)
    have : IsLocalRing (A ⧸ J) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have hcomap : qbar.comap π = q := by
      dsimp [qbar]; rw [Ideal.comap_map_of_surjective π hπ q]; exact sup_eq_left.mpr hker_q
    have hsub : Submonoid.map π q.primeCompl = qbar.primeCompl := by
      ext y; refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩; exact fun h ↦ hx (hcomap ▸ Ideal.mem_comap.mpr h)
      · obtain ⟨x, rfl⟩ := hπ y; exact ⟨x, fun hx ↦ hy (Ideal.mem_map_of_mem π hx), rfl⟩
    let φ : A →+* Localization.AtPrime qbar :=
      IsLocalization.map (Localization.AtPrime qbar) π
        (hsub.symm ▸ q.primeCompl.le_comap_map)
    have hloc : IsLocalization (Submonoid.map π q.primeCompl) (Localization.AtPrime qbar) := by
      rw [hsub]; infer_instance
    have hsurj : Function.Surjective φ :=
      IsLocalization.map_surjective_of_surjective (M := q.primeCompl) (S := A)
        (Q := Localization.AtPrime qbar) (g := π) hπ
    have hker : RingHom.ker φ = J := IsLocalization.ker_map (Localization.AtPrime qbar) π hsub
    let e : (A ⧸ J) ≃+* Localization.AtPrime qbar :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have : IsGRing (MvPolynomial (Fin n) (ResidueField O)) :=
      isGRing_mvPolynomial_residueField_of_finite_padicInt p O n
    have hreg : RegularAlgebraMap (A ⧸ J) (AdicCompletion (maximalIdeal (A ⧸ J)) (A ⧸ J)) :=
      e.symm.regularAlgebraMap_adicCompletion (IsLocalRing.map_ringEquiv_maximalIdeal e.symm)
    exact (geometricallyRegular_fiber_adicCompletion_quotient_iff J hJ_max P hJ).mp inferInstance
  · refine geometricallyRegular_fiber_adicCompletion_mvPolynomial_dvr_charZero O n q P ?_
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hne
    let k := RingHom.ker (algebraMap O P.ResidueField)
    have hk_max : k.IsMaximal := (RingHom.ker_isPrime _).isMaximal hne
    have hk_eq : k = maximalIdeal O := IsLocalRing.eq_maximalIdeal hk_max
    have hp_ker : (p : O) ∈ k := hk_eq ▸ p_mem_maximalIdeal_of_finite_padicInt p O
    have hp_P : (p : A) ∈ P := by
      rw [← Ideal.ker_algebraMap_residueField P, RingHom.mem_ker]
      simpa [IsScalarTower.algebraMap_apply O A P.ResidueField] using RingHom.mem_ker.mp hp_ker
    exact hmem hp_P

/-- `MvPolynomial (Fin n) ℤ_[p]` is a G-ring for every prime `p` and `n : ℕ`. -/
theorem isGRing_mvPolynomial_padicInt (p n : ℕ) [Fact p.Prime] :
    IsGRing (MvPolynomial (Fin n) ℤ_[p]) :=
  isGRing_mvPolynomial_of_finite_padicInt p ℤ_[p] n

end Lib.HilbertModularForms.Geometry.Engine
