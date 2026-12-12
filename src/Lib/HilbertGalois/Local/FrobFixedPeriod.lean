module

public import Lib.GaloisRep.Main.LocalConditions
import Lib.ClassField.Places.LocalFields
import Lib.ClassField.Places.TameInertia
import Lib.PadicHodge.Kisin.KummerChartExistence
import Lib.PadicHodge.PeriodRings.DeRhamPeriods
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Extracting a `φ`-fixed crystalline period from a `φ ^ fL`-fixed period

Given a nonzero period `w ∈ (Bmax ⊗_{ℤ_[ℓ]} V')^{D}` fixed by `φ ^ fL ⊗ id`, this file averages
`φ^i(t(a) • w)` over Teichmüller lifts `t(a) ∈ Bmax` of `a ∈ flatFq fL` and applies a polynomial
root-count bound in `Bmax[X]` (`deg ≤ ℓ^{fL - 1} < ℓ^{fL} = #flatFq fL`) to obtain a nonzero
`D`-fixed period `v₀` fixed by `φ ⊗ id` itself.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertGalois.Local

open New New.Period New.Lift New.Selmer Polynomial TensorProduct Filter Topology
open scoped NumberField

section PeriodBasis

variable {ℓ : ℕ} [New.ThePrime ℓ]
  {T : Type*} [AddCommGroup T] [Module ℤ_[ℓ] T] [Module ℚ_[ℓ] T] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] T]

/-- Scalar multiplication by `q ∈ ℚ_[ℓ]` moves across `⊗[ℤ_[ℓ]]` in `Bmax ⊗[ℤ_[ℓ]] T`. -/
lemma tmul_smul_padic (c : Bmax) (q : ℚ_[ℓ]) (x : T) :
    (c * algebraMap ℚ_[ℓ] Bmax q) ⊗ₜ[ℤ_[ℓ]] x = c ⊗ₜ[ℤ_[ℓ]] (q • x) := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[ℓ]) q
  have hs_ne : algebraMap ℤ_[ℓ] Bmax s.val ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℤ_[ℓ] Bmax)
      (FaithfulSMul.algebraMap_injective ℤ_[ℓ] Bmax)).mpr (nonZeroDivisors.ne_zero s.2)
  have h_ring : algebraMap ℤ_[ℓ] Bmax s.val * algebraMap ℚ_[ℓ] Bmax q =
      algebraMap ℤ_[ℓ] Bmax a := by
    rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] Bmax s.val,
      IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] Bmax a, ← map_mul, mul_comm, hs]
  apply smul_right_injective (Bmax ⊗[ℤ_[ℓ]] T) hs_ne
  change (algebraMap ℤ_[ℓ] Bmax s.val) • ((c * algebraMap ℚ_[ℓ] Bmax q) ⊗ₜ[ℤ_[ℓ]] x) =
    (algebraMap ℤ_[ℓ] Bmax s.val) • (c ⊗ₜ[ℤ_[ℓ]] (q • x))
  rw [smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul]
  have h1 : algebraMap ℤ_[ℓ] Bmax s.val * (c * algebraMap ℚ_[ℓ] Bmax q) =
      c * algebraMap ℤ_[ℓ] Bmax a := by
    rw [← mul_assoc, mul_comm (algebraMap ℤ_[ℓ] Bmax s.val) c, mul_assoc, h_ring]
  have h2 : (c * algebraMap ℤ_[ℓ] Bmax a) ⊗ₜ[ℤ_[ℓ]] x = c ⊗ₜ[ℤ_[ℓ]] (a • x) := by
    rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
  have h3 : (algebraMap ℤ_[ℓ] Bmax s.val * c) ⊗ₜ[ℤ_[ℓ]] (q • x) =
      c ⊗ₜ[ℤ_[ℓ]] (s.val • (q • x)) := by
    rw [← Algebra.smul_def, TensorProduct.smul_tmul]
  have h4 : s.val • (q • x) = a • x := by
    rw [← algebraMap_smul ℚ_[ℓ] s.val, smul_smul, mul_comm, hs, algebraMap_smul]
  rw [h1, h2, h3, h4]

/-- Given a finite `ℚ_[ℓ]`-basis `b : Module.Basis ι ℚ_[ℓ] T`, the canonical `Bmax`-linear
equivalence `Bmax ⊗[ℤ_[ℓ]] T ≃ₗ[Bmax] (ι → Bmax)` sending `c ⊗ₜ x` to
`i ↦ c * algebraMap ℚ_[ℓ] Bmax (b.repr x i)`. -/
def periodBasisEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ_[ℓ] T) :
    Bmax ⊗[ℤ_[ℓ]] T ≃ₗ[Bmax] (ι → Bmax) :=
  let toFun : Bmax ⊗[ℤ_[ℓ]] T →ₗ[Bmax] (ι → Bmax) :=
    LinearMap.liftBaseChange Bmax
      (((Algebra.linearMap ℚ_[ℓ] Bmax).restrictScalars ℤ_[ℓ]).compLeft ι ∘ₗ
        b.equivFun.toLinearMap.restrictScalars ℤ_[ℓ])
  let invFun : (ι → Bmax) →ₗ[Bmax] Bmax ⊗[ℤ_[ℓ]] T :=
    { toFun := fun f ↦ ∑ i : ι, f i ⊗ₜ[ℤ_[ℓ]] b i
      map_add' := fun f g ↦ by simp [Finset.sum_add_distrib, add_tmul]
      map_smul' := fun r f ↦ by simp [Finset.smul_sum, smul_tmul'] }
  LinearEquiv.ofLinearMap toFun invFun
    (LinearMap.ext fun f ↦ _root_.funext fun i ↦ by
      simp [toFun, invFun, Finsupp.single_apply, Finset.sum_ite_eq'])
    (LinearMap.ext fun z ↦ by
      induction z with
      | tmul c x =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, invFun, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.liftBaseChange_tmul, LinearMap.compLeft_apply,
          LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, Module.Basis.equivFun_apply,
          Pi.smul_apply, smul_eq_mul]
        calc ∑ i : ι, (c * algebraMap ℚ_[ℓ] Bmax (b.repr x i)) ⊗ₜ[ℤ_[ℓ]] b i
            = ∑ i : ι, c ⊗ₜ[ℤ_[ℓ]] (b.repr x i • b i) :=
              Finset.sum_congr rfl fun i _ ↦ tmul_smul_padic c (b.repr x i) (b i)
          _ = c ⊗ₜ[ℤ_[ℓ]] (∑ i : ι, b.repr x i • b i) := (TensorProduct.tmul_sum ..).symm
          _ = c ⊗ₜ[ℤ_[ℓ]] x := by rw [b.sum_repr]
      | add x y hx hy =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy ⊢
        rw [map_add, map_add, hx, hy])

@[simp]
lemma periodBasisEquiv_tmul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ_[ℓ] T) (c : Bmax) (x : T) (i : ι) :
    periodBasisEquiv b (c ⊗ₜ[ℤ_[ℓ]] x) i = c * algebraMap ℚ_[ℓ] Bmax (b.repr x i) := by
  simp [periodBasisEquiv]

end PeriodBasis

section FrobFixedPeriod

variable {ℓ : ℕ} [New.ThePrime ℓ]
  {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
  {v : New.FinPlace F} {A : New.ClosurePlace}
  [L : New.GaloisRep.PadicPlaceEmbedding F A ℓ]
  {K' : Type} [Field K'] [Algebra ℤ_[ℓ] K'] [Algebra ℚ_[ℓ] K']
  [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K'] [Module.Finite ℚ_[ℓ] K']

/-- Every element of `decompGroup Gal(New.Ω/F) A` fixes `WittFq ⟨fL, _⟩` pointwise in `Ainf`. -/
private lemma fixesLambda_decompGroup (hAv : New.IsPlaceOver A v) {fL : ℕ} (hfL : v.q = ℓ ^ fL)
    (hfL_pos : 0 < fL) {s₀ : New.decompGroup Gal(New.Ω/F) A} (hs₀ : New.IsFrob A v.q s₀.val⁻¹)
    (g : New.decompGroup Gal(New.Ω/F) A) :
    New.Lift.FixesLambda ⟨fL, hfL_pos⟩ (L.toGp g) := by
  let D := New.decompGroup Gal(New.Ω/F) A
  let _ : New.IsLocalGalois D (New.fixedFieldOf D) A := hAv.isLocalGalois_decompGroup Gal(New.Ω/F)
  have hcard : New.residueCard (New.fixedFieldOf D) A = v.q :=
    hAv.residueCard_fixedFieldOf_decompGroup Gal(New.Ω/F)
  have hφ_D : New.IsFrob A (New.residueCard (New.fixedFieldOf D) A) s₀⁻¹ := by
    rw [hcard]
    exact ⟨s₀⁻¹.property, fun x hx ↦ hs₀.2 x hx⟩
  have h_dense := (hAv.isLocalGalois_decompGroup Gal(New.Ω/F)).denseRange_frob_pow_mul_inertia hφ_D
  have hφ_gp : New.IsFrob (intQpBar ℓ) (ℓ ^ fL) (L.toGp s₀⁻¹) := by
    rw [← hfL]
    exact L.isFrob_iff.mpr hs₀
  refine (New.Lift.fixes_roots_iff_fixesLambda (f := ⟨fL, hfL_pos⟩) (L.toGp g)).mp fun ζ hζ ↦ ?_
  have h_closed : IsClosed {x : D | L.toGp x ζ = ζ} :=
    (isClosed_setOf_smul ζ fun x ↦ x = ζ).preimage L.inducesPlace.2.1.continuous
  refine isClosed_property h_dense h_closed (fun ⟨n, i⟩ ↦ ?_) g
  have hi_gp : L.toGp i.1 ∈ New.inertiaGroup (New.Gp ℓ) (intQpBar ℓ) :=
    New.Period.isWeilPair_zero_iff.mp (L.isWeilPair_zero_iff.mpr i.2)
  have h_frob_ni : New.IsFrob (intQpBar ℓ) ((ℓ ^ fL) ^ n) (L.toGp (s₀⁻¹ ^ n * i.1)) := by
    rw [map_mul, map_pow]
    simpa using (hφ_gp.pow n).mul_iff.mpr hi_gp
  have _ : NeZero fL := ⟨hfL_pos.ne'⟩
  refine (apply_eq_pow_of_isFrob h_frob_ni (not_dvd_pow_sub_one (p := ℓ) (f := fL)) hζ).trans ?_
  have hmod : (ℓ ^ fL) ^ n ≡ 1 [MOD (ℓ ^ fL - 1)] := by
    have h1 : ℓ ^ fL ≡ 1 [MOD (ℓ ^ fL - 1)] :=
      Nat.modEq_sub (Nat.one_le_pow _ _ (Fact.out : ℓ.Prime).pos)
    simpa using h1.pow n
  exact (pow_eq_pow_of_modEq hmod hζ).trans (pow_one ζ)

/-- From a nonzero `D`-fixed period `w ∈ Bmax ⊗_{ℤ_[ℓ]} (Fin 2 → K')` satisfying
`(φ^{fL} ⊗ id)(w) = w`, extract a nonzero `D`-fixed period `v₀` satisfying `(φ ⊗ id)(v₀) = v₀`. -/
lemma exists_frob_fixed_period (hAv : New.IsPlaceOver A v) {fL : ℕ} (hfL : v.q = ℓ ^ fL)
    {s₀ : New.decompGroup Gal(New.Ω/F) A} (hs₀ : New.IsFrob A v.q s₀.val⁻¹)
    (ρ' : Representation K' (New.decompGroup Gal(New.Ω/F) A) (Fin 2 → K'))
    {w : Bmax ⊗[ℤ_[ℓ]] (Fin 2 → K')} (hw_ne : w ≠ 0)
    (hw_fix : w ∈ fixedPeriods ρ' Bmax ⊤)
    (hw_frob : tensorAction (R := K') Bmax ((Multiplicative.ofAdd fL, 1) : FrobGal) 1 w = w) :
    ∃ v₀ : Bmax ⊗[ℤ_[ℓ]] (Fin 2 → K'),
      v₀ ≠ 0 ∧
      v₀ ∈ fixedPeriods ρ' Bmax ⊤ ∧
      tensorAction (R := K') Bmax ((Multiplicative.ofAdd 1, 1) : FrobGal) 1 v₀ = v₀ := by
  classical
  let D := New.decompGroup Gal(New.Ω/F) A
  have hfL_pos : 0 < fL := by
    by_contra h0
    have hzero : fL = 0 := by omega
    have hq1 : v.q = 1 := by simpa [hzero] using hfL
    exact absurd hq1 v.one_lt_q.ne'
  let fLp : ℕ+ := ⟨fL, hfL_pos⟩
  let _ : Fintype (flatFq fLp) := Fintype.ofFinite _
  let Φ : Module.End ℤ_[ℓ] (Bmax ⊗[ℤ_[ℓ]] (Fin 2 → K')) :=
    tensorAction (R := K') Bmax ((Multiplicative.ofAdd 1, 1) : FrobGal) 1
  have hΦ_iter (n : ℕ) (x : Bmax ⊗[ℤ_[ℓ]] (Fin 2 → K')) :
      Φ^[n] x = tensorAction (R := K') Bmax ((Multiplicative.ofAdd n, 1) : FrobGal) 1 x := by
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply, ofAdd_zero]
      change x = tensorAction (R := K') Bmax (1 : FrobGal) 1 x
      induction x with
      | tmul b t => simp [tensorAction]
      | add x y hx hy => simp [map_add, ← hx, ← hy]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      change tensorAction (R := K') Bmax ((Multiplicative.ofAdd 1, 1) : FrobGal) 1
        (tensorAction (R := K') Bmax ((Multiplicative.ofAdd n, 1) : FrobGal) 1 x) = _
      rw [tensorAction_tensorAction]
      simp [Prod.mul_def, ← ofAdd_add, add_comm]
  let ta (a : flatFq fLp) : Bmax :=
    algebraMap Ainf Bmax (WittVector.teichmuller ℓ (a : OFlat))
  have hta_inj : Function.Injective ta := by
    intro a b hab
    have h_ainf : WittVector.teichmuller ℓ (a : OFlat) = WittVector.teichmuller ℓ (b : OFlat) :=
      (algebraMap.coe_inj Ainf BdR).mp (by
        change algebraMap Ainf BdR (WittVector.teichmuller ℓ (a : OFlat)) =
          algebraMap Ainf BdR (WittVector.teichmuller ℓ (b : OFlat))
        rw [IsScalarTower.algebraMap_apply Ainf Bmax BdR,
          IsScalarTower.algebraMap_apply Ainf Bmax BdR]
        exact congrArg (algebraMap Bmax BdR) hab)
    exact Subtype.ext (by simpa using congrArg WittVector.constantCoeff h_ainf)
  have hta_gal (a : flatFq fLp) (g : D) : L.toGp g • ta a = ta a := by
    have hfix := fixesLambda_decompGroup hAv hfL hfL_pos hs₀ g (WittVector.teichmuller ℓ a)
    have h_eq : algebraMap (WittFq fLp) Ainf (WittVector.teichmuller ℓ a) =
        WittVector.teichmuller ℓ (a : OFlat) :=
      WittVector.map_teichmuller ℓ (flatFq fLp).subtype a
    rw [h_eq] at hfix
    change L.toGp g • algebraMap Ainf Bmax (WittVector.teichmuller ℓ (a : OFlat)) = _
    rw [smul_algebraMap_eq_algebraMap_smul, hfix]
  have hta_frob (a : flatFq fLp) (i : ℕ) :
      ((Multiplicative.ofAdd i, 1) : FrobGal) • ta a = ta a ^ (ℓ ^ i) := by
    have h1 : ((Multiplicative.ofAdd i, 1) : FrobGal) • WittVector.teichmuller ℓ (a : OFlat) =
        WittVector.teichmuller ℓ (a : OFlat) ^ (ℓ ^ i) := by
      simp [FrobGal.smul_def]
    change ((Multiplicative.ofAdd i, 1) : FrobGal) •
      algebraMap Ainf Bmax (WittVector.teichmuller ℓ (a : OFlat)) = _
    rw [smul_algebraMap_eq_algebraMap_smul, h1]
    exact map_pow (algebraMap Ainf Bmax) _ _
  have hta_frob_fL (a : flatFq fLp) :
      ((Multiplicative.ofAdd fL, 1) : FrobGal) • ta a = ta a := by
    rw [hta_frob a fL]
    have ha_pow : (a : OFlat) ^ (ℓ ^ fL) = (a : OFlat) :=
      TauCeti.mem_frobeniusFixedSubring.mp a.property
    change algebraMap Ainf Bmax (WittVector.teichmuller ℓ (a : OFlat)) ^ (ℓ ^ fL) = _
    rw [← map_pow, ← map_pow, ha_pow]
  let v_cand (a : flatFq fLp) : Bmax ⊗[ℤ_[ℓ]] (Fin 2 → K') :=
    ∑ i ∈ Finset.range fL, Φ^[i] (ta a • w)
  have hv_fix (a : flatFq fLp) : v_cand a ∈ fixedPeriods ρ' Bmax ⊤ := by
    rw [mem_fixedPeriods_iff, Filter.eventually_top]
    intro g
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hΦ_iter i, tensorAction_smul]
    have h_comm : tensorAction Bmax (L.toGp g) (ρ' g)
        (tensorAction (R := K') Bmax ((Multiplicative.ofAdd i, 1) : FrobGal) 1 w) =
        tensorAction (R := K') Bmax ((Multiplicative.ofAdd i, 1) : FrobGal) 1
          (tensorAction Bmax (L.toGp g) (ρ' g) w) := by
      change tensorAction Bmax ((1, L.toGp g) : FrobGal) (ρ' g) _ =
        tensorAction (R := K') Bmax ((Multiplicative.ofAdd i, 1) : FrobGal) 1
          (tensorAction Bmax ((1, L.toGp g) : FrobGal) (ρ' g) w)
      rw [tensorAction_tensorAction, tensorAction_tensorAction]
      simp [Prod.mul_def]
    rw [tensorAction_smul, h_comm, Filter.eventually_top.mp hw_fix g, hta_frob a i,
      smul_pow', hta_gal a g]
  have hv_frob (a : flatFq fLp) : Φ (v_cand a) = v_cand a := by
    have h_wrap : Φ^[fL] (ta a • w) = ta a • w := by
      rw [hΦ_iter fL, tensorAction_smul, hta_frob_fL a, hw_frob]
    calc Φ (v_cand a) = ∑ i ∈ Finset.range fL, Φ^[i + 1] (ta a • w) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (Function.iterate_succ_apply' Φ i _).symm
      _ = ∑ i ∈ Finset.range fL, Φ^[i] (ta a • w) := by
          have h1 := Finset.sum_range_succ (fun i ↦ Φ^[i] (ta a • w)) fL
          have h2 := Finset.sum_range_succ' (fun i ↦ Φ^[i] (ta a • w)) fL
          rw [h_wrap] at h1
          rw [Function.iterate_zero_apply] at h2
          exact add_right_cancel (h2.symm.trans h1)
  suffices h_exists : ∃ a : flatFq fLp, v_cand a ≠ 0 by
    obtain ⟨a, ha⟩ := h_exists
    exact ⟨v_cand a, ha, hv_fix a, hv_frob a⟩
  by_contra! h_all_zero
  let b := Module.finBasis ℚ_[ℓ] (Fin 2 → K')
  let eB := periodBasisEquiv b
  obtain ⟨j, hj⟩ : ∃ j, eB w j ≠ 0 := by
    by_contra! hz
    exact hw_ne (eB.injective (_root_.funext fun i ↦ by simp [hz i]))
  let P : Bmax[X] := ∑ i ∈ Finset.range fL, C (eB (Φ^[i] w) j) * X ^ (ℓ ^ i)
  have hP_coeff1 : P.coeff 1 = eB w j := by
    change Polynomial.lcoeff Bmax 1 P = eB w j
    rw [map_sum, Finset.sum_eq_single 0]
    · simp [Polynomial.lcoeff_apply]
    · intro i _ hi0
      rw [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
      have hne : ℓ ^ i ≠ 1 := by
        have h1 : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt
        have h2 : ℓ ≤ ℓ ^ i := by
          simpa using Nat.pow_le_pow_right (Fact.out : ℓ.Prime).pos (Nat.pos_of_ne_zero hi0)
        omega
      simp [hne.symm]
    · intro h0; exact absurd (Finset.mem_range.mpr hfL_pos) h0
  have hP_ne : P ≠ 0 := fun h0 ↦ hj (by rw [← hP_coeff1, h0, coeff_zero])
  have hP_deg : P.natDegree ≤ ℓ ^ (fL - 1) := by
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    have hi_le : i ≤ fL - 1 := by
      have := Finset.mem_range.mp hi
      omega
    exact (natDegree_C_mul_X_pow_le (eB (Φ^[i] w) j) (ℓ ^ i)).trans
      (Nat.pow_le_pow_right (Fact.out : ℓ.Prime).pos hi_le)
  have hP_eval (a : flatFq fLp) : P.eval (ta a) = 0 := by
    have hv0 : eB (v_cand a) j = 0 := by rw [h_all_zero a, map_zero, Pi.zero_apply]
    have h_calc : eB (v_cand a) j = P.eval (ta a) := by
      change eB (∑ i ∈ Finset.range fL, Φ^[i] (ta a • w)) j =
        Polynomial.evalRingHom (ta a) (∑ i ∈ Finset.range fL, C (eB (Φ^[i] w) j) * X ^ (ℓ ^ i))
      rw [map_sum, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hΦ_iter i, tensorAction_smul, hta_frob a i, map_smul, Pi.smul_apply, smul_eq_mul,
        mul_comm, ← hΦ_iter i]
      simp [Polynomial.coe_evalRingHom]
    exact h_calc.symm.trans hv0
  have h_roots_sub : Finset.univ.image ta ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hP_ne).mpr (hP_eval a))
  have h_card_flat : Fintype.card (flatFq fLp) = ℓ ^ fL := by
    rw [← Nat.card_eq_fintype_card]
    exact New.Lift.card_flatFq fLp
  have h_le : ℓ ^ fL ≤ ℓ ^ (fL - 1) :=
    calc ℓ ^ fL = Fintype.card (flatFq fLp) := h_card_flat.symm
      _ = (Finset.univ.image ta).card := (Finset.card_image_of_injective _ hta_inj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card h_roots_sub
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ ℓ ^ (fL - 1) := hP_deg
  have h_lt : ℓ ^ (fL - 1) < ℓ ^ fL :=
    Nat.pow_lt_pow_right (Fact.out : ℓ.Prime).one_lt (by omega)
  omega

end FrobFixedPeriod

end Lib.HilbertGalois.Local
