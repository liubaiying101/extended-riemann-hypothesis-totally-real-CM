module

public import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQ
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Lib.HilbertModularForms.Geometry.Engine.FormalQSeriesAlgClosed
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Geometric Irreducibility from Relative Algebraic Closedness

Proves `geometricallyIrreducible_Spec_field_of_algClosedIn` and
`geometricallyConnected_genericFiber_of_functionField_qExp`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Polynomial TauCeti
  TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section GeometricIrreducibility

private lemma irreducible_map_of_algClosedIn {K L : Type*} [Field K] [Field L] [Algebra K L]
    (halg : ∀ x : L, IsIntegral K x → x ∈ Set.range (algebraMap K L))
    {P : K[X]} (hP_mon : P.Monic) (hP_irr : Irreducible P) :
    Irreducible (P.map (algebraMap K L)) := by
  let PL := P.map (algebraMap K L)
  have hPL_mon : PL.Monic := hP_mon.map (algebraMap K L)
  have hPL_ne : PL ≠ 0 := hPL_mon.ne_zero
  have hnot_unit : ¬ IsUnit PL := fun hu ↦
    hP_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
      have h0 := Polynomial.isUnit_iff_degree_eq_zero.mp hu
      rwa [Polynomial.degree_map_eq_of_injective (algebraMap K L).injective] at h0))
  refine ⟨hnot_unit, fun f g hfg ↦ ?_⟩
  change PL = f * g at hfg
  have hf0 : f ≠ 0 := fun h ↦ hPL_ne (by rw [hfg, h, zero_mul])
  let f₁ : L[X] := C f.leadingCoeff⁻¹ * f
  let g₁ : L[X] := C f.leadingCoeff * g
  have hf₁_mon : f₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf0)]
  have hfg₁ : PL = f₁ * g₁ := by
    dsimp [f₁, g₁]
    rw [mul_comm (C f.leadingCoeff⁻¹) f, mul_assoc f, ← mul_assoc (C f.leadingCoeff⁻¹),
      ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf0), map_one, one_mul, hfg]
  have hg₁_mon : g₁.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hfg₁
    rw [Polynomial.leadingCoeff_mul, hf₁_mon.leadingCoeff, one_mul, hPL_mon.leadingCoeff] at hlc
    exact hlc.symm
  have hcoeff_mem : ∀ q : L[X], q.Monic → q ∣ PL →
      ∃ q₀ : K[X], q₀.map (algebraMap K L) = q := fun q hq_mon hq_dvd ↦ by
    let Ω := AlgebraicClosure L
    have hsplit : (q.map (algebraMap L Ω)).Splits := IsAlgClosed.splits _
    have hroots_int : ∀ r ∈ (q.map (algebraMap L Ω)).roots, IsIntegral K r := fun r hr ↦ by
      have hr_q : Polynomial.IsRoot (q.map (algebraMap L Ω)) r :=
        (Polynomial.mem_roots (hq_mon.map _).ne_zero).mp hr
      obtain ⟨h, hh⟩ := hq_dvd
      have hPL_r : Polynomial.aeval r P = 0 := by
        have h1 : (PL.map (algebraMap L Ω)).eval r = 0 := by
          rw [hh, Polynomial.map_mul, Polynomial.eval_mul, hr_q, zero_mul]
        rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K L Ω,
          ← Polynomial.eval₂_eq_eval_map] at h1
      exact ⟨P, hP_mon, hPL_r⟩
    have hq_eq_prod : q.map (algebraMap L Ω) =
        ((q.map (algebraMap L Ω)).roots.map fun r ↦ X - C r).prod :=
      hsplit.eq_prod_roots_of_monic (hq_mon.map (algebraMap L Ω))
    have hcoeff_int : ∀ (S : Multiset Ω), (∀ r ∈ S, IsIntegral K r) →
        ∀ i : ℕ, IsIntegral K ((S.map fun r ↦ X - C r).prod.coeff i) := fun S ↦ by
      induction S using Multiset.induction_on with
      | empty =>
        intro _ i
        simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
        split_ifs
        · exact isIntegral_one
        · exact isIntegral_zero
      | @cons a s ih =>
        intro hS i
        have ha : IsIntegral K a := hS a (Multiset.mem_cons_self a s)
        have hs : ∀ i, IsIntegral K ((s.map fun r ↦ X - C r).prod.coeff i) :=
          ih fun r hr ↦ hS r (Multiset.mem_cons_of_mem hr)
        rw [Multiset.map_cons, Multiset.prod_cons, sub_mul]
        cases i with
        | zero => simpa using (ha.mul (hs 0)).neg
        | succ i => simpa using (hs i).sub (ha.mul (hs (i + 1)))
    have hmem_K : ∀ i : ℕ, ∃ c : K, algebraMap K L c = q.coeff i := fun i ↦ by
      have hint_Ω : IsIntegral K (algebraMap L Ω (q.coeff i)) := by
        have hc : (q.map (algebraMap L Ω)).coeff i = algebraMap L Ω (q.coeff i) :=
          Polynomial.coeff_map (algebraMap L Ω) i
        rw [← hc, hq_eq_prod]
        exact hcoeff_int _ hroots_int i
      obtain ⟨r, hr_mon, hr_ev⟩ := hint_Ω
      have hint_L : IsIntegral K (q.coeff i) := ⟨r, hr_mon, (algebraMap L Ω).injective <| by
        rw [map_zero, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq K L Ω]; exact hr_ev⟩
      exact halg (q.coeff i) hint_L
    classical
    refine ⟨∑ i ∈ q.support, Polynomial.monomial i (hmem_K i).choose, ?_⟩
    rw [Polynomial.map_sum]
    have hq_sum : q = ∑ i ∈ q.support, Polynomial.monomial i (q.coeff i) :=
      Polynomial.as_sum_support q
    conv_rhs => rw [hq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_monomial, (hmem_K i).choose_spec]
  obtain ⟨f₀, hf₀⟩ := hcoeff_mem f₁ hf₁_mon ⟨g₁, hfg₁⟩
  obtain ⟨g₀, hg₀⟩ := hcoeff_mem g₁ hg₁_mon ⟨f₁, by rw [hfg₁, mul_comm]⟩
  have hP_fac : P = f₀ * g₀ :=
    Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective <| by
      rw [Polynomial.map_mul, hf₀, hg₀]; exact hfg₁
  rcases hP_irr.isUnit_or_isUnit hP_fac with hf₀_u | hg₀_u
  · left
    have hf₁_u : IsUnit f₁ := hf₀ ▸ hf₀_u.map (Polynomial.mapRingHom (algebraMap K L))
    have : f = C f.leadingCoeff * f₁ := by
      dsimp [f₁]; rw [← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf0), map_one, one_mul]
    rw [this]
    exact (Polynomial.isUnit_C.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf0).isUnit).mul hf₁_u
  · right
    have hg₁_u : IsUnit g₁ := hg₀ ▸ hg₀_u.map (Polynomial.mapRingHom (algebraMap K L))
    have : g = C f.leadingCoeff⁻¹ * g₁ := by
      dsimp [g₁]; rw [← mul_assoc, ← map_mul,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf0), map_one, one_mul]
    rw [this]
    exact (Polynomial.isUnit_C.mpr
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf0)).isUnit).mul hg₁_u

/-- If `CharZero K` and `K` is algebraically closed inside `L`, then `Spec L ⟶ Spec K` is
`GeometricallyIrreducible`. -/
theorem geometricallyIrreducible_Spec_field_of_algClosedIn {K L : Type} [Field K] [Field L]
    [Algebra K L] [CharZero K]
    (halg : ∀ x : L, IsIntegral K x → x ∈ Set.range (algebraMap K L)) :
    GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  classical
  let Ω := AlgebraicClosure K
  have hdom_Ω : IsDomain (L ⊗[K] Ω) := by
    have : Nontrivial (L ⊗[K] Ω) := inferInstance
    let : NoZeroDivisors (L ⊗[K] Ω) := ⟨fun {u v} huv ↦ by
      by_contra! hne; obtain ⟨hu0, hv0⟩ := hne
      have hfin_sub (w : L ⊗[K] Ω) : ∃ S : Finset Ω,
          w ∈ LinearMap.range (Algebra.TensorProduct.map (AlgHom.id K L)
            (IntermediateField.adjoin K (S : Set Ω)).val).toLinearMap := by
        induction w using TensorProduct.inductionOn with
        | tmul l ω =>
          refine ⟨{ω}, l ⊗ₜ[K] ⟨ω, IntermediateField.subset_adjoin K _ (by simp)⟩, rfl⟩
        | add w₁ w₂ h1 h2 =>
          obtain ⟨S₁, x₁, hx₁⟩ := h1; obtain ⟨S₂, x₂, hx₂⟩ := h2
          let E₁ := IntermediateField.adjoin K (S₁ : Set Ω)
          let E₂ := IntermediateField.adjoin K (S₂ : Set Ω)
          let E := IntermediateField.adjoin K ((S₁ ∪ S₂ : Finset Ω) : Set Ω)
          have h1E : E₁ ≤ E := IntermediateField.adjoin.mono K _ _ (by simp [Finset.coe_union])
          have h2E : E₂ ≤ E := IntermediateField.adjoin.mono K _ _ (by simp [Finset.coe_union])
          refine ⟨S₁ ∪ S₂,
            Algebra.TensorProduct.map (AlgHom.id K L) (IntermediateField.inclusion h1E) x₁ +
              Algebra.TensorProduct.map (AlgHom.id K L) (IntermediateField.inclusion h2E) x₂, ?_⟩
          change Algebra.TensorProduct.map (AlgHom.id K L) E.val _ = w₁ + w₂
          rw [map_add, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
            ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
          exact congrArg₂ (· + ·) hx₁ hx₂
      obtain ⟨Su, xu, hxu⟩ := hfin_sub u
      obtain ⟨Sv, xv, hxv⟩ := hfin_sub v
      let S := Su ∪ Sv
      let E := IntermediateField.adjoin K (S : Set Ω)
      have huE : IntermediateField.adjoin K (Su : Set Ω) ≤ E :=
        IntermediateField.adjoin.mono K _ _ (by simp [S, Finset.coe_union])
      have hvE : IntermediateField.adjoin K (Sv : Set Ω) ≤ E :=
        IntermediateField.adjoin.mono K _ _ (by simp [S, Finset.coe_union])
      let uE : L ⊗[K] E := Algebra.TensorProduct.map (AlgHom.id K L)
        (IntermediateField.inclusion huE) xu
      let vE : L ⊗[K] E := Algebra.TensorProduct.map (AlgHom.id K L)
        (IntermediateField.inclusion hvE) xv
      let ιE : L ⊗[K] E →ₐ[K] L ⊗[K] Ω := Algebra.TensorProduct.map (AlgHom.id K L) E.val
      have huE_eq : ιE uE = u := by
        dsimp [ιE, uE]
        rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]; exact hxu
      have hvE_eq : ιE vE = v := by
        dsimp [ιE, vE]
        rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]; exact hxv
      have hιE_inj : Function.Injective ιE :=
        Module.Flat.lTensor_preserves_injective_linearMap E.val.toLinearMap E.val.injective
      have hfinE : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun ω _ ↦
        IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic ω)
      obtain ⟨α, hα⟩ := Field.exists_primitive_element K E
      let P := minpoly K α
      have hP_irr : Irreducible P := minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
      have hP_mon : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
      have hPL_irr : Irreducible (P.map (algebraMap K L)) :=
        irreducible_map_of_algClosedIn halg hP_mon hP_irr
      let : Fact (Irreducible (P.map (algebraMap K L))) := ⟨hPL_irr⟩
      let Q_L := AdjoinRoot (P.map (algebraMap K L))
      let pb₀ : PowerBasis K (IntermediateField.adjoin K ({α} : Set E)) :=
        IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral α)
      let pb : PowerBasis K E :=
        pb₀.map ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
      have hpb_gen : pb.gen = α := by
        dsimp [pb, pb₀]; simp [IntermediateField.adjoin.powerBasis_gen]
      have hroot_ev : Polynomial.aeval (AdjoinRoot.root (P.map (algebraMap K L)))
          (minpoly K pb.gen) = 0 := by
        rw [hpb_gen]
        change Polynomial.eval₂ ((algebraMap L Q_L).comp (algebraMap K L))
          (AdjoinRoot.root (P.map (algebraMap K L))) P = 0
        rw [← Polynomial.eval₂_map]
        exact AdjoinRoot.eval₂_root (P.map (algebraMap K L))
      let fE : E →ₐ[K] Q_L := pb.lift (AdjoinRoot.root (P.map (algebraMap K L))) hroot_ev
      have hfE_α : fE α = AdjoinRoot.root (P.map (algebraMap K L)) := by
        rw [← hpb_gen]; exact pb.lift_gen _ _
      let Φ : L ⊗[K] E →ₐ[K] Q_L :=
        Algebra.TensorProduct.lift ((Algebra.ofId L Q_L).restrictScalars K) fE
          fun _ _ ↦ mul_comm _ _
      have hα_ev : Polynomial.aeval ((1 : L) ⊗ₜ[K] α) (P.map (algebraMap K L)) = 0 := by
        rw [Polynomial.aeval_map_algebraMap]
        have hinc := Polynomial.aeval_algHom_apply
          (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := E)) α P
        change Polynomial.aeval ((1 : L) ⊗ₜ[K] α) P = _ at hinc
        rw [hinc, minpoly.aeval K α, map_zero]
      let Ψ : Q_L →ₐ[L] L ⊗[K] E :=
        AdjoinRoot.liftAlgHom (P.map (algebraMap K L)) (Algebra.ofId L (L ⊗[K] E))
          ((1 : L) ⊗ₜ[K] α) hα_ev
      have hΨΦ : ∀ w : L ⊗[K] E, Ψ (Φ w) = w := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | add w₁ w₂ h1 h2 => rw [map_add, map_add, h1, h2]
        | tmul l e =>
          have he_rep : e = ∑ j : Fin pb.dim, pb.basis.repr e j • pb.gen ^ j.1 := by
            simpa [pb.basis_eq_pow] using (pb.basis.sum_repr e).symm
          rw [he_rep, TensorProduct.tmul_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [TensorProduct.tmul_smul, map_smul,
            ← IsScalarTower.algebraMap_smul L (pb.basis.repr e j), map_smul,
            IsScalarTower.algebraMap_smul]
          congr 1
          rw [show Φ (l ⊗ₜ[K] (pb.gen ^ j.1)) = algebraMap L Q_L l * fE (pb.gen ^ j.1) from
            Algebra.TensorProduct.lift_tmul _ _ _ l (pb.gen ^ j.1),
            map_mul, AlgHom.commutes, map_pow, hpb_gen, hfE_α, map_pow,
            show Ψ (AdjoinRoot.root (P.map (algebraMap K L))) = (1 : L) ⊗ₜ[K] α from
              AdjoinRoot.liftAlgHom_root _ _ _ _,
            Algebra.TensorProduct.algebraMap_apply,
            Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            one_mul]
          rfl
      have hΦ_inj : Function.Injective Φ := Function.LeftInverse.injective hΨΦ
      have huvE : uE * vE = 0 := hιE_inj (by rw [map_mul, huE_eq, hvE_eq, huv, map_zero])
      have hΦ0 : Φ uE = 0 ∨ Φ vE = 0 := mul_eq_zero.mp (by rw [← map_mul, huvE, map_zero])
      rcases hΦ0 with hu | hv
      · exact hu0 (by rw [← huE_eq, hΦ_inj (hu.trans (map_zero Φ).symm), map_zero])
      · exact hv0 (by rw [← hvE_eq, hΦ_inj (hv.trans (map_zero Φ).symm), map_zero])⟩
    exact NoZeroDivisors.to_isDomain _
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun M _ x ↦ ?_⟩
  let ι : Spec (.of Ω) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let f : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have : IrreducibleSpace (PrimeSpectrum (L ⊗[K] Ω)) := inferInstance
  have : GeometricallyIrreducible (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := Ω)).toRingHom)) :=
    TauCeti.AlgebraicGeometry.geometricallyIrreducible_Spec_of_isSepClosed
  have hgi_Ω : GeometricallyIrreducible (pullback.snd f ι) := by
    have hcomp : (pullbackSpecIso K L Ω).inv ≫ pullback.snd f ι =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := Ω)).toRingHom) :=
      pullbackSpecIso_inv_snd K L Ω
    have : GeometricallyIrreducible ((pullbackSpecIso K L Ω).inv ≫ pullback.snd f ι) := by
      rw [hcomp]; infer_instance
    exact GeometricallyIrreducible.of_comp_of_surjective (pullbackSpecIso K L Ω).inv _
  obtain ⟨z⟩ : Nonempty (pullback x ι : Scheme.{0}) := (pullback.fst x ι).surjective.nonempty
  let M' : Type := (pullback x ι).residueField z
  let m : Spec (.of M') ⟶ pullback x ι := (pullback x ι).fromSpecResidueField z
  let a := m ≫ pullback.fst x ι
  let b := m ≫ pullback.snd x ι
  have hab : b ≫ ι = a ≫ x := by simp [a, b, pullback.condition]
  have hirr_b : IrreducibleSpace (pullback (pullback.snd f ι) b : Scheme.{0}) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace b _ _
      (IsPullback.of_hasPullback (pullback.snd f ι) b)
  have hirr_ax : IrreducibleSpace (pullback f (a ≫ x) : Scheme.{0}) :=
    (pullbackLeftPullbackSndIso f ι b ≪≫
      pullback.congrHom rfl hab).hom.homeomorph.irreducibleSpace_iff.mp hirr_b
  have hirr_a : IrreducibleSpace (pullback (pullback.snd f x) a : Scheme.{0}) :=
    (pullbackLeftPullbackSndIso f x a).inv.homeomorph.irreducibleSpace_iff.mp hirr_ax
  exact (pullback.fst (pullback.snd f x) a).surjective.irreducibleSpace
    (pullback.fst (pullback.snd f x) a).continuous

/-- If `Y_O` is an integral scheme over a characteristic-zero domain `O` with `K = FractionRing O`,
and `Y_O.functionField` admits a `K`-compatible homomorphism into
`FractionRing (FormalQSeries F M K)`, then the generic fiber `Y_K ⟶ Spec K` is
`GeometricallyConnected`. -/
theorem geometricallyConnected_genericFiber_of_functionField_qExp
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    {Y_O : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y_O]
    (toBase : Y_O ⟶ Spec (.of O))
    (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (φK : FractionRing O →+* Y_O.functionField)
    (hφK_comm : Spec.map (CommRingCat.ofHom φK) ≫
        Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))) =
      Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase)
    (qExp : letI : IsDomain (FormalQSeries F M (FractionRing O)) := isDomain_formalQSeries
      Y_O.functionField →+* FractionRing (FormalQSeries F M (FractionRing O)))
    (hqExp_K : letI : IsDomain (FormalQSeries F M (FractionRing O)) := isDomain_formalQSeries
      ∀ c : FractionRing O, qExp (φK c) =
        algebraMap (FormalQSeries F M (FractionRing O)) _ (FormalQSeries.constHom c)) :
    GeometricallyConnected (pullback.snd toBase
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) := by
  let K := FractionRing O
  have : CharZero K := IsFractionRing.charZero O
  let L : CommRingCat := Y_O.functionField
  let : Algebra K L := φK.toAlgebra
  let : IsDomain (FormalQSeries F M K) := isDomain_formalQSeries
  let Q := FormalQSeries F M K
  let : Algebra K (FractionRing Q) :=
    ((algebraMap Q (FractionRing Q)).comp FormalQSeries.constHom).toAlgebra
  have halg_L : ∀ x : L, IsIntegral K x → x ∈ Set.range (algebraMap K L) := fun x hx ↦ by
    let qAlg : L →ₐ[K] FractionRing Q := { qExp with commutes' := hqExp_K }
    obtain ⟨c, hc⟩ := isAlgClosedIn_fractionRing_formalQSeries M K (qAlg x) (hx.map qAlg)
    exact ⟨c, qExp.injective (by
      change qAlg (algebraMap K L c) = qAlg x; rw [AlgHom.commutes]; exact hc)⟩
  let fK : Spec (.of K) ⟶ Spec (.of O) := Spec.map (CommRingCat.ofHom (algebraMap O K))
  let fL : Spec L ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hgi_L : GeometricallyIrreducible fL :=
    @geometricallyIrreducible_Spec_field_of_algClosedIn K Y_O.functionField _
      (AlgebraicGeometry.instFieldCarrierFunctionField Y_O) _ _ halg_L
  let g : Spec L ⟶ pullback toBase fK :=
    pullback.lift (Y_O.fromSpecStalk (genericPoint Y_O)) fL hφK_comm.symm
  have hg_snd : g ≫ pullback.snd toBase fK = fL := pullback.lift_snd _ _ _
  have hg_fst : g ≫ pullback.fst toBase fK = Y_O.fromSpecStalk (genericPoint Y_O) :=
    pullback.lift_fst _ _ _
  have hflat_fK : Flat fK := by
    rw [Flat.SpecMap_iff]; change RingHom.Flat (algebraMap O K)
    rw [RingHom.Flat, toAlgebra_algebraMap]; infer_instance
  have : Flat (pullback.fst toBase fK) := inferInstance
  have hdom_g : IsDominant g := by
    refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_iff_forall.mpr fun y ↦ ?_)⟩
    have hsp_O : genericPoint Y_O ⤳ pullback.fst toBase fK y :=
      (genericPoint_spec Y_O).specializes (Set.mem_univ _)
    obtain ⟨η, hη_sp, hη_eq⟩ := Flat.generalizingMap (pullback.fst toBase fK) hsp_O
    have hfib_sub : (pullback.fst toBase fK ⁻¹' {genericPoint Y_O}).Subsingleton := by
      let : Algebra O L := (φK.comp (algebraMap O K)).toAlgebra
      have : IsScalarTower O K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have hcomm_O : Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase =
          Spec.map (CommRingCat.ofHom (algebraMap O L)) := by rw [← hφK_comm, ← Spec.map_comp]; rfl
      let e1 : pullback (pullback.fst toBase fK) (Y_O.fromSpecStalk (genericPoint Y_O)) ≅
          pullback fK (Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase) :=
        pullbackSymmetry _ _ ≪≫
          (pullbackRightPullbackFstIso toBase fK _).trans (pullbackSymmetry _ _)
      let e2 : pullback fK (Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase) ≅
          Spec (.of (K ⊗[O] L)) :=
        pullback.congrHom rfl hcomm_O ≪≫ pullbackSpecIso O K L
      let mulKL : K ⊗[O] L →ₐ[O] L :=
        Algebra.TensorProduct.lift ((Algebra.ofId K L).restrictScalars O) (AlgHom.id O L)
          fun _ _ ↦ Commute.all _ _
      have heq_KL : K ⊗[O] L ≃+* L := RingEquiv.ofBijective mulKL.toRingHom
        ⟨fun x y hxy ↦ by
          have hsec (w : K ⊗[O] L) : w = (1 : K) ⊗ₜ[O] mulKL w := by
            induction w using TensorProduct.inductionOn with
            | add w₁ w₂ h1 h2 => rw [map_add, TensorProduct.tmul_add, ← h1, ← h2]
            | tmul k l =>
              obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) k
              have hbK : algebraMap O K b ≠ 0 := fun h ↦
                nonZeroDivisors.ne_zero hb
                  (IsFractionRing.injective O K (h.trans (map_zero _).symm))
              have hbL : φK (algebraMap O K b) ≠ 0 := fun h ↦
                hbK (φK.injective (h.trans (map_zero _).symm))
              rw [show mulKL ((algebraMap O K a / algebraMap O K b) ⊗ₜ[O] l) =
                φK (algebraMap O K a / algebraMap O K b) * l from
                  Algebra.TensorProduct.lift_tmul _ _ _ _ _]
              calc (algebraMap O K a / algebraMap O K b) ⊗ₜ[O] l
                  = (algebraMap O K a / algebraMap O K b) ⊗ₜ[O]
                      (b • ((φK (algebraMap O K b))⁻¹ * l)) := by
                    congr 1; change l = φK (algebraMap O K b) * ((φK (algebraMap O K b))⁻¹ * l)
                    rw [mul_inv_cancel_left₀ hbL]
                _ = (b • (algebraMap O K a / algebraMap O K b)) ⊗ₜ[O]
                      ((φK (algebraMap O K b))⁻¹ * l) :=
                    (TensorProduct.smul_tmul b _ _).symm
                _ = (a • (1 : K)) ⊗ₜ[O] ((φK (algebraMap O K b))⁻¹ * l) := by
                    congr 1; rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_div_cancel₀ _ hbK]
                _ = (1 : K) ⊗ₜ[O] (a • ((φK (algebraMap O K b))⁻¹ * l)) :=
                    TensorProduct.smul_tmul _ _ _
                _ = (1 : K) ⊗ₜ[O] (φK (algebraMap O K a / algebraMap O K b) * l) := by
                    congr 1; change φK (algebraMap O K a) * ((φK (algebraMap O K b))⁻¹ * l) = _
                    rw [map_div₀, div_eq_mul_inv, mul_assoc]
          rw [hsec x, hsec y]; exact congrArg ((1 : K) ⊗ₜ[O] ·) hxy,
         fun l ↦ ⟨(1 : K) ⊗ₜ[O] l, by
          change mulKL ((1 : K) ⊗ₜ[O] l) = l
          exact (Algebra.TensorProduct.lift_tmul _ _ _ (1 : K) l).trans (by simp)⟩⟩
      have : Subsingleton (PrimeSpectrum Y_O.functionField) := inferInstance
      have : Subsingleton (Spec (.of (K ⊗[O] L)) : Scheme.{0}) :=
        (PrimeSpectrum.homeomorphOfRingEquiv heq_KL).injective.subsingleton
      have : Subsingleton
          (pullback (pullback.fst toBase fK) (Y_O.fromSpecStalk (genericPoint Y_O)) :
            Scheme.{0}) :=
        (e1 ≪≫ e2).hom.homeomorph.injective.subsingleton
      have hrng : Set.range (Y_O.fromSpecStalk (genericPoint Y_O)) = {genericPoint Y_O} := by
        ext z; refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hz ↦ ⟨IsLocalRing.closedPoint L, by
          rw [Set.mem_singleton_iff.mp hz]; exact Scheme.fromSpecStalk_closedPoint⟩⟩
        rw [← hp, show p = IsLocalRing.closedPoint L from
          @Subsingleton.elim (PrimeSpectrum Y_O.functionField) inferInstance _ _,
          Scheme.fromSpecStalk_closedPoint]; rfl
      rw [← hrng, ← Scheme.Pullback.range_fst]; exact Set.subsingleton_range _
    let ptL : Spec L := IsLocalRing.closedPoint L
    have hg_mem : g ptL ∈ pullback.fst toBase fK ⁻¹' {genericPoint Y_O} := by
      change (g ≫ pullback.fst toBase fK) ptL = genericPoint Y_O; rw [hg_fst]
      exact Scheme.fromSpecStalk_closedPoint
    have hmem : y ∈ closure {g ptL} :=
      specializes_iff_mem_closure.mp ((hfib_sub hη_eq hg_mem) ▸ hη_sp)
    exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self ptL)) hmem
  have : GeometricallyIrreducible (g ≫ pullback.snd toBase fK) := hg_snd ▸ hgi_L
  have : GeometricallyIrreducible (pullback.snd toBase fK) :=
    GeometricallyIrreducible.of_comp_isDominant g (pullback.snd toBase fK)
  exact GeometricallyIrreducible.geometricallyConnected _

end GeometricIrreducibility

end Lib.HilbertModularForms.Silliman.ConstTerm
