module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.FiniteDim.IntegralLatticeFG
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.TypeStar

/-!
# Pure Char-0 `formsOverChar` Membership from `IntegralLatticeFullProp`

Proves from `IntegralLatticeFullProp` alone (with zero `AlgHMFData` and zero `flatBridge_to`):
1. `formsOver_of_complex_specializations`: any `q : QExpansion F R` over a `ℂ`-separated ring `R`
   whose `ℂ`-specializations lie in `qExpImage P k (ModularForms k (K1 𝔫))` lies in
   `formsOver P k (K1 𝔫) R`.
2. `mem_formsOverChar_of_integral_classical`: specialized to `ModularFormsChar k 𝔫 (φ ∘ ψ)`,
   concludes `q ∈ formsOverChar P k 𝔫 R ψ`.
3. `complex_separates_of_isReduced_finite_torsionFree`: any reduced, module-finite,
   torsion-free `ℤ_[p]`-algebra `R` is separated by `R →+* ℂ`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Lib.HilbertModularForms Lib.BrumerStark
open scoped NumberField nonZeroDivisors

section MemFormsOverChar

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Linear retraction projection onto a finite generating set `vQ : J → QExpansion F ℤ` of
`integralQExp P k (K1 𝔫)`. -/
private def qExpProj {R : Type*} [CommRing R]
    (J : Finset (QExpIndex F)) (vQ : J → QExpansion F ℤ) :
    QExpansion F R →ₗ[R] QExpansion F R where
  toFun d := ∑ j : J, qExpToFun d j.1 • QExpansion.map (Int.castRingHom R) (vQ j)
  map_add' _ _ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_smul]
    cases j.1 <;> rfl
  map_smul' _ _ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
    cases j.1 <;> rfl

/-- Given `IntegralLatticeFull P k 𝔫` and a `ℂ`-separated ring `R`, any `q : QExpansion F R`
whose `ℂ`-specializations lie in `qExpImage P k (ModularForms k (K1 𝔫))` lies in
`formsOver P k (K1 𝔫) R`. -/
theorem formsOver_of_complex_specializations
    (P : PolarizationData F) {k : ℤ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hFull : IntegralLatticeFull P k 𝔫)
    {R : Type*} [CommRing R]
    (hsep : ∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0)
    (q : QExpansion F R)
    (hspec : ∀ φ : R →+* ℂ,
      QExpansion.map φ q ∈ qExpImage P k (ModularForms k (K1 𝔫))) :
    q ∈ formsOver P k (K1 𝔫) R := by
  classical
  obtain ⟨J, p, hp⟩ := exists_finset_qExp_retraction P k 𝔫
  let vQ : J → QExpansion F ℤ := fun j ↦ (p (Pi.single j (1 : ℤ))).1
  have hvQ_mem : ∀ j : J, vQ j ∈ integralQExp P k (K1 𝔫) := fun j ↦
    (p (Pi.single j (1 : ℤ))).2
  have hx_repr : ∀ x ∈ integralQExp P k (K1 𝔫),
      x = ∑ j : J, qExpToFun x j.1 • vQ j := fun x hx ↦ by
    have hdecomp : qExpRestrict J x = ∑ j : J, qExpToFun x j.1 • Pi.single j (1 : ℤ) := by
      ext t
      simp [qExpRestrict, Finset.sum_apply, Pi.single_apply]
    have hpx := congrArg Subtype.val (hp ⟨x, hx⟩)
    rw [hdecomp, map_sum, Submodule.coe_sum] at hpx
    simp only [map_smul, Submodule.coe_smul_of_tower] at hpx
    exact hpx.symm
  have hproj_id : ∀ y ∈ formsOver P k (K1 𝔫) ℂ, qExpProj J vQ y = y := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨x, hx, rfl⟩
      dsimp only [qExpProj, LinearMap.coe_mk, AddHom.coe_mk]
      conv_rhs => rw [hx_repr x hx, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hq : qExpToFun (QExpansion.map (Int.castRingHom ℂ) x) j.1 =
          (qExpToFun (F := F) (A := ℤ) x j.1 : ℂ) := by
        cases j.1 <;> rfl
      rw [hq, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add, hx, hy]
    | smul a _ _ hx => rw [map_smul, hx]
  have hproj_map : ∀ φ : R →+* ℂ,
      QExpansion.map φ (qExpProj J vQ q) = qExpProj J vQ (QExpansion.map φ q) := by
    intro φ
    dsimp only [qExpProj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hq : qExpToFun (QExpansion.map φ q) j.1 = φ (qExpToFun q j.1) := by
      cases j.1 <;> rfl
    rw [← QExpansion.mapSemilinear_apply φ, (QExpansion.mapSemilinear φ).map_smulₛₗ,
      QExpansion.mapSemilinear_apply, ← QExpansion.map_comp,
      show φ.comp (Int.castRingHom R) = Int.castRingHom ℂ from RingHom.ext_int _ _, hq]
  have hq_eq : qExpProj J vQ q = q := by
    have hφ : ∀ φ : R →+* ℂ, QExpansion.map φ (qExpProj J vQ q) = QExpansion.map φ q :=
      fun φ ↦ by
        rw [hproj_map φ]
        exact hproj_id _ (hFull (hspec φ))
    ext 𝔪
    · exact sub_eq_zero.mp (hsep _ fun φ ↦ by
        rw [map_sub, sub_eq_zero]; exact congrFun (congrArg Prod.fst (hφ φ)) 𝔪)
    · exact sub_eq_zero.mp (hsep _ fun φ ↦ by
        rw [map_sub, sub_eq_zero]; exact congrFun (congrArg Prod.snd (hφ φ)) 𝔪)
  rw [← hq_eq]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨vQ j, hvQ_mem j, rfl⟩)

/-- Given `IntegralLatticeFull P k 𝔫`, any `q : QExpansion F R` over a `ℂ`-separated ring `R`
whose complex specializations `QExpansion.map φ q` lie in
`qExpImage P k (ModularFormsChar k 𝔫 (φ ∘ ψ))` actually lies in `formsOverChar P k 𝔫 R ψ`. -/
theorem mem_formsOverChar_of_integralLatticeFull
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) {k : ℤ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hFull : IntegralLatticeFull P k 𝔫)
    {R : Type*} [CommRing R]
    (hsep : ∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0)
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (q : QExpansion F R)
    (hspec : ∀ φ : R →+* ℂ,
      QExpansion.map φ q ∈
        qExpImage P k (ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ))) :
    q ∈ formsOverChar P k 𝔫 R ψ := by
  rw [mem_formsOverChar_iff]
  refine ⟨formsOver_of_complex_specializations P 𝔫 hFull hsep q fun φ ↦ ?_, hspec⟩
  exact Submodule.map_mono (Submodule.comap_mono (ModularFormsChar_le k 𝔫 _)) (hspec φ)

/-- Given `IntegralLatticeFullProp`, any `q : QExpansion F R` over a `ℂ`-separated ring `R`
whose complex specializations `QExpansion.map φ q` lie in
`qExpImage P k (ModularFormsChar k 𝔫 (φ ∘ ψ))` actually lies in `formsOverChar P k 𝔫 R ψ`. -/
theorem mem_formsOverChar_of_integral_classical
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hLat : IntegralLatticeFullProp)
    {R : Type*} [CommRing R]
    (hsep : ∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0)
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (q : QExpansion F R)
    (hspec : ∀ φ : R →+* ℂ,
      QExpansion.map φ q ∈
        qExpImage P k (ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ))) :
    q ∈ formsOverChar P k 𝔫 R ψ :=
  mem_formsOverChar_of_integralLatticeFull P 𝔫 (hLat F P k hk 𝔫).1 hsep ψ q hspec

/-- Any reduced, module-finite, torsion-free `ℤ_[p]`-algebra `R` is separated by `R →+* ℂ`. -/
theorem complex_separates_of_isReduced_finite_torsionFree
    {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsReduced R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] :
    ∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0 := by
  intro r hr
  by_contra hr0
  have hpr0 : (p : R) * r ≠ 0 := by
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    intro h
    exact hr0 (smul_right_injective R hp0 (by simpa [Algebra.smul_def] using h))
  have hpr_not_nil : (p : R) * r ∉ nilradical R := fun hnil ↦ hpr0 (IsReduced.eq_zero _ hnil)
  rw [nilradical_eq_sInf] at hpr_not_nil
  simp only [Ideal.mem_sInf, Set.mem_ofPred_eq, not_forall, exists_prop] at hpr_not_nil
  obtain ⟨Q, hQ_prime, hpr_not_Q⟩ := hpr_not_nil
  have hr_not_Q : r ∉ Q := fun hrQ ↦ hpr_not_Q (Ideal.mul_mem_left Q (p : R) hrQ)
  have hp_not_Q : (p : R) ∉ Q := fun hpQ ↦ hpr_not_Q (Ideal.mul_mem_right r Q hpQ)
  let D := R ⧸ Q
  have : IsDomain D := Ideal.Quotient.isDomain Q
  have hinj_ZD : Function.Injective (algebraMap ℤ_[p] D) := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    by_contra hx0
    obtain ⟨n, u, hxu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0
      (PadicInt.irreducible_p (p := p))
    have hx_mem : algebraMap ℤ_[p] R x ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hx
    rw [hxu, map_mul, map_pow, map_natCast] at hx_mem
    rcases hQ_prime.mem_or_mem hx_mem with hu | hpn
    · exact hQ_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q hu
        ((u.map (algebraMap ℤ_[p] R).toMonoidHom).isUnit))
    · exact hp_not_Q (hQ_prime.mem_of_pow_mem n hpn)
  let K := FractionRing ℤ_[p]
  let L := FractionRing D
  let fKL : K →+* L := IsFractionRing.map (A := ℤ_[p]) (B := D) hinj_ZD
  let : Algebra K L := RingHom.toAlgebra fKL
  have hIsInt : Algebra.IsIntegral ℤ_[p] D := Algebra.IsIntegral.of_finite ℤ_[p] D
  have hcomp : fKL.comp (algebraMap ℤ_[p] K) = (algebraMap D L).comp (algebraMap ℤ_[p] D) :=
    RingHom.ext fun x ↦ IsLocalization.map_eq (M := ℤ_[p]⁰) (T := D⁰)
      (fun z hz ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
        (nonZeroDivisors.ne_zero hz) (hinj_ZD (h0.trans (map_zero _).symm))) x
  let : IsScalarTower ℤ_[p] K L := IsScalarTower.of_algebraMap_eq' hcomp.symm
  have : Algebra.IsAlgebraic K L := by
    rw [Algebra.isAlgebraic_def]
    intro y
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := D) y
    have halg : ∀ d : D, IsAlgebraic K (algebraMap D L d) := fun d ↦ by
      obtain ⟨q, hqmon, hqd⟩ := hIsInt.isIntegral (R := ℤ_[p]) d
      refine ⟨q.map (algebraMap ℤ_[p] K), (hqmon.map _).ne_zero, ?_⟩
      change Polynomial.aeval (algebraMap D L d) (q.map (algebraMap ℤ_[p] K)) = 0
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def,
        IsScalarTower.algebraMap_eq ℤ_[p] D L, ← Polynomial.hom_eval₂]
      simpa [Polynomial.aeval_def] using congrArg (algebraMap D L) hqd
    exact (halg a).mul (halg b).inv
  obtain ⟨eℂ⟩ := nonempty_algClosure_fractionRing_ringEquiv_complex (p := p) (O := ℤ_[p])
  let embL : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift (R := K) (S := L) (M := AlgebraicClosure K)
  let φ : R →+* ℂ :=
    eℂ.toRingHom.comp (embL.toRingHom.comp ((algebraMap D L).comp (Ideal.Quotient.mk Q)))
  have hφr : φ r ≠ 0 := by
    have hrD : (Ideal.Quotient.mk Q) r ≠ 0 := fun h ↦ hr_not_Q (Ideal.Quotient.eq_zero_iff_mem.mp h)
    intro h0
    apply hrD
    apply IsFractionRing.injective D L
    apply embL.injective
    apply eℂ.injective
    simpa [φ] using h0
  exact hφr (hr φ)

end MemFormsOverChar

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
