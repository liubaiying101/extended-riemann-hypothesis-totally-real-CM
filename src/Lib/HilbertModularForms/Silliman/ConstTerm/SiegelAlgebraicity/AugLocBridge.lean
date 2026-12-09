module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.GenericLocMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.UniquePrimeOverAug
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Ideal.GoingUp

/-!
# Augmentation Localization Bridge (`AugLocBridge`)

Proves `localization_at_I_A_data`: under `haug_locus`, localizing `D.T` at `I_A.primeCompl` agrees
with `Localization.AtPrime I_aug`, yielding `Module.Finite A_{I_A} T_{I_aug}`, surjective
residue-field map `A_{I_A} / 𝔪 → T_{I_aug} / 𝔪`, and `g_A : R_η →+* A_{I_A}` with
`(augLocIota D).comp (f_loc.comp g_A) = D.genericStalkHom`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry IsLocalRing NumberField Order TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section AugLocBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}

/-- Localization of a module-finite extension `f : A →+* T` at `I_A.primeCompl` stays finite. -/
private lemma moduleFinite_loc_of_moduleFinite {A T : Type*} [CommRing A] [CommRing T]
    (f : A →+* T) (I_A : Ideal A) [I_A.IsPrime]
    (hfinA : letI : Algebra A T := f.toAlgebra; Module.Finite A T) :
    let A_loc := Localization.AtPrime I_A
    let T_S := Localization (I_A.primeCompl.map f)
    let f_S : A_loc →+* T_S := IsLocalization.map T_S f I_A.primeCompl.le_comap_map
    letI : Algebra A_loc T_S := f_S.toAlgebra
    Module.Finite A_loc T_S := by
  intro A_loc T_S f_S
  let _ : Algebra A T := f.toAlgebra
  let _ : Algebra A_loc T_S := f_S.toAlgebra
  obtain ⟨S_gen, hS_gen⟩ := hfinA.fg_top
  refine ⟨S_gen.image (algebraMap T T_S), eq_top_iff.mpr fun y _ ↦ ?_⟩
  obtain ⟨⟨t, ⟨_, ⟨s, hs, rfl⟩⟩⟩, hyt⟩ := IsLocalization.surj (I_A.primeCompl.map f) y
  have ht_mem : t ∈ Submodule.span A (S_gen : Set T) := hS_gen ▸ Submodule.mem_top
  rw [Submodule.mem_span_finset] at ht_mem
  obtain ⟨c, _, hc⟩ := ht_mem
  let u : A_loc := IsLocalization.mk' A_loc (1 : A) ⟨s, hs⟩
  have hsu : f_S u * algebraMap T T_S (f s) = 1 := by
    have h1 := congrArg f_S (IsLocalization.mk'_spec A_loc (1 : A) ⟨s, hs⟩)
    rw [map_mul, map_one, map_one, show f_S (algebraMap A A_loc s) = algebraMap T T_S (f s) from
      IsLocalization.map_eq _ s] at h1
    exact h1
  have hy_eq : y = ∑ x ∈ S_gen, (u * algebraMap A A_loc (c x)) • algebraMap T T_S x := by
    have h1 : y = f_S u * algebraMap T T_S t := by
      calc y = y * 1 := (mul_one y).symm
        _ = y * (algebraMap T T_S (f s) * f_S u) := by rw [mul_comm _ (f_S u), hsu]
        _ = f_S u * (y * algebraMap T T_S (f s)) := by ring
        _ = f_S u * algebraMap T T_S t := by rw [hyt]
    rw [h1, ← hc, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    change f_S u * (algebraMap T T_S (f (c x)) * algebraMap T T_S x) =
      f_S (u * algebraMap A A_loc (c x)) * algebraMap T T_S x
    rw [map_mul, show f_S (algebraMap A A_loc (c x)) = algebraMap T T_S (f (c x)) from
      IsLocalization.map_eq _ (c x), mul_assoc]
  rw [hy_eq]
  exact Submodule.sum_mem _ fun x hx ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hx))

/-- If `I_aug` is the unique prime of `T` lying over `I_A = I_aug.comap f` and `T` is finite over
`A`, then `Localization (I_A.primeCompl.map f) ≃+* Localization.AtPrime I_aug`. -/
private def locEquivAtUniquePrime {A T : Type*} [CommRing A] [CommRing T]
    (f : A →+* T) (I_aug : Ideal T) [I_aug.IsPrime]
    (hfinA : letI : Algebra A T := f.toAlgebra; Module.Finite A T)
    (huniq : ∀ Q : Ideal T, Q.IsPrime → Q.comap f = I_aug.comap f → Q = I_aug) :
    Localization ((I_aug.comap f).primeCompl.map f) ≃+* Localization.AtPrime I_aug := by
  let I_A := I_aug.comap f
  let A_loc := Localization.AtPrime I_A
  let T_S := Localization (I_A.primeCompl.map f)
  let T_loc := Localization.AtPrime I_aug
  let f_S : A_loc →+* T_S := IsLocalization.map T_S f I_A.primeCompl.le_comap_map
  have hfinS := moduleFinite_loc_of_moduleFinite f I_A hfinA
  have hunit_Iaug : ∀ s : I_aug.primeCompl, IsUnit (algebraMap T T_S s.1) := fun s ↦ by
    by_contra hnu
    obtain ⟨𝔪, h𝔪_max, hs_mem⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap T T_S s.1})
      (Ideal.span_singleton_ne_top hnu)
    have hs_𝔪 : algebraMap T T_S s.1 ∈ 𝔪 := hs_mem (Ideal.subset_span rfl)
    let Q : Ideal T := 𝔪.comap (algebraMap T T_S)
    have hQ_prime : Q.IsPrime := Ideal.IsPrime.comap _
    have h𝔪_over : 𝔪.comap f_S = maximalIdeal A_loc := by
      let _ : Algebra A_loc T_S := f_S.toAlgebra
      have _ : Algebra.IsIntegral A_loc T_S := Algebra.IsIntegral.of_finite A_loc T_S
      exact Ideal.comap_eq_maximalIdeal_of_isIntegral (R := A_loc) 𝔪
    have hQ_comap : Q.comap f = I_A := by
      ext a
      change algebraMap T T_S (f a) ∈ 𝔪 ↔ a ∈ I_A
      rw [← IsLocalization.map_eq (S := A_loc) (Q := T_S) I_A.primeCompl.le_comap_map a]
      change a ∈ (𝔪.comap f_S).comap (algebraMap A A_loc) ↔ a ∈ I_A
      rw [h𝔪_over]
      exact IsLocalization.AtPrime.to_map_mem_maximal_iff A_loc I_A a
    have hQ_eq : Q = I_aug := huniq Q hQ_prime hQ_comap
    have hs_mem_Iaug : (s : T) ∈ I_aug := by
      have hmemQ : (s : T) ∈ Q := hs_𝔪
      rwa [hQ_eq] at hmemQ
    exact s.2 hs_mem_Iaug
  let toLoc : T_S →+* T_loc := IsLocalization.lift (M := I_A.primeCompl.map f) (S := T_S)
    (g := algebraMap T T_loc) fun ⟨_, ⟨s, hs, rfl⟩⟩ ↦
      IsLocalization.map_units (M := I_aug.primeCompl) T_loc ⟨f s, hs⟩
  let ofLoc : T_loc →+* T_S := IsLocalization.lift (M := I_aug.primeCompl) (S := T_loc)
    (g := algebraMap T T_S) hunit_Iaug
  exact RingEquiv.ofRingHom toLoc ofLoc
    (IsLocalization.ringHom_ext I_aug.primeCompl (RingHom.ext fun t ↦ by
      change toLoc (ofLoc (algebraMap T T_loc t)) = algebraMap T T_loc t
      have h1 : ofLoc (algebraMap T T_loc t) = algebraMap T T_S t := IsLocalization.lift_eq _ t
      rw [h1]; exact IsLocalization.lift_eq _ t))
    (IsLocalization.ringHom_ext (I_A.primeCompl.map f) (RingHom.ext fun t ↦ by
      change ofLoc (toLoc (algebraMap T T_S t)) = algebraMap T T_S t
      have h1 : toLoc (algebraMap T T_S t) = algebraMap T T_loc t := IsLocalization.lift_eq _ t
      rw [h1]; exact IsLocalization.lift_eq _ t))

private lemma locEquivAtUniquePrime_algebraMap {A T : Type*} [CommRing A] [CommRing T]
    (f : A →+* T) (I_aug : Ideal T) [I_aug.IsPrime]
    (hfinA : letI : Algebra A T := f.toAlgebra; Module.Finite A T)
    (huniq : ∀ Q : Ideal T, Q.IsPrime → Q.comap f = I_aug.comap f → Q = I_aug) (t : T) :
    locEquivAtUniquePrime f I_aug hfinA huniq
      (algebraMap T (Localization ((I_aug.comap f).primeCompl.map f)) t) =
      algebraMap T (Localization.AtPrime I_aug) t := by
  dsimp only [locEquivAtUniquePrime]
  exact IsLocalization.lift_eq (M := (I_aug.comap f).primeCompl.map f)
    (S := Localization ((I_aug.comap f).primeCompl.map f))
    (g := algebraMap T (Localization.AtPrime I_aug)) _ t

/-- Residue-field surjectivity for `f_loc : A_{I_A} →+* T_{I_aug}`. -/
private lemma augLoc_residue_surj
    (D : FormalCuspChartData (F := F) O' toBase)
    (f_loc :
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
      letI : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
      Localization.AtPrime (I_aug.comap (formalRingQ0LatAdicLiftHom D.ψ)) →+*
        Localization.AtPrime I_aug)
    (hf_alg : ∀ x, f_loc (algebraMap _ _ x) = algebraMap D.T _ (formalRingQ0LatAdicLiftHom D.ψ x)) :
    ∀ y, ∃ a, y - f_loc a ∈ maximalIdeal _ := by
  let R_c := Y.presheaf.stalk D.c
  let A := AdicCompletion (maximalIdeal R_c) R_c
  let ι_c : R_c →+* A := algebraMap R_c A
  let f : A →+* D.T := formalRingQ0LatAdicLiftHom D.ψ
  let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
    (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
  have : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
  let I_A := I_aug.comap f
  let A_loc := Localization.AtPrime I_A
  let T_loc := Localization.AtPrime I_aug
  intro y
  obtain ⟨⟨t, s⟩, hys⟩ := IsLocalization.surj I_aug.primeCompl y
  let a₀ := FormalRingQ0Lat.constCoeffHom O' t
  let b₀ := FormalRingQ0Lat.constCoeffHom O' s.1
  have hb₀_nmem : ι_c (baseSectionStalkHom D b₀) ∈ I_A.primeCompl := fun hmem ↦ by
    have h1 : f (ι_c (baseSectionStalkHom D b₀)) ∈ I_aug := hmem
    rw [f_baseSection] at h1
    change FormalRingQ0Lat.constCoeffHom O' (FormalRingQ0Lat.constHom O' b₀) = 0 at h1
    rw [constCoeffHom_constHom_D] at h1
    exact s.2 h1
  let a : A_loc := IsLocalization.mk' A_loc (ι_c (baseSectionStalkHom D a₀))
    ⟨ι_c (baseSectionStalkHom D b₀), hb₀_nmem⟩
  refine ⟨a, ?_⟩
  have hfa : f_loc a * algebraMap D.T T_loc (FormalRingQ0Lat.constHom O' b₀) =
      algebraMap D.T T_loc (FormalRingQ0Lat.constHom O' a₀) := by
    have h1 := congrArg f_loc (IsLocalization.mk'_spec A_loc (ι_c (baseSectionStalkHom D a₀))
      ⟨ι_c (baseSectionStalkHom D b₀), hb₀_nmem⟩)
    rw [map_mul, hf_alg, hf_alg, f_baseSection, f_baseSection] at h1
    exact h1
  let ca₀ : D.T := FormalRingQ0Lat.constHom O' a₀
  let cb₀ : D.T := FormalRingQ0Lat.constHom O' b₀
  have hcb₀_mem : cb₀ ∈ I_aug.primeCompl := by
    change FormalRingQ0Lat.constCoeffHom O' cb₀ ≠ 0
    rw [constCoeffHom_constHom_D]; exact s.2
  have hu_b : IsUnit (algebraMap D.T T_loc cb₀) :=
    IsLocalization.map_units (M := I_aug.primeCompl) T_loc ⟨cb₀, hcb₀_mem⟩
  have hu_s : IsUnit (algebraMap D.T T_loc s.1) :=
    IsLocalization.map_units (M := I_aug.primeCompl) T_loc s
  rw [← Ideal.mul_unit_mem_iff_mem _ hu_b, ← Ideal.mul_unit_mem_iff_mem _ hu_s]
  have hdiff : ((y - f_loc a) * algebraMap D.T T_loc cb₀) * algebraMap D.T T_loc s.1 =
      algebraMap D.T T_loc ((t - ca₀) * s.1 + t * (cb₀ - s.1)) := by
    have hsplit : ((y - f_loc a) * algebraMap D.T T_loc cb₀) * algebraMap D.T T_loc s.1 =
        (y * algebraMap D.T T_loc s.1) * algebraMap D.T T_loc cb₀ -
        (f_loc a * algebraMap D.T T_loc cb₀) * algebraMap D.T T_loc s.1 := by
      generalize algebraMap D.T T_loc cb₀ = ub
      generalize algebraMap D.T T_loc s.1 = us
      generalize f_loc a = fa
      ring
    rw [hsplit, hys, hfa, ← map_mul, ← map_mul, ← map_sub]
    congr 1
    change t * cb₀ - ca₀ * s.1 = (t - ca₀) * s.1 + t * (cb₀ - s.1)
    ring
  rw [hdiff, ← IsLocalization.AtPrime.map_eq_maximalIdeal I_aug T_loc]
  refine Ideal.mem_map_of_mem _ (I_aug.add_mem
    (I_aug.mul_mem_right _ (sub_constHom_mem_augIdeal D t))
    (I_aug.mul_mem_left _ (by
      have := I_aug.neg_mem (sub_constHom_mem_augIdeal D s.1); rwa [neg_sub] at this)))

private lemma map_maximalIdeal_ringEquiv_bridge {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (e : A ≃+* B) :
    (maximalIdeal A).map e.toRingHom = maximalIdeal B :=
  le_antisymm
    (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (mem_maximalIdeal _).mpr fun hu ↦
      (mem_maximalIdeal _).mp hx (show IsUnit x from e.symm_apply_apply x ▸ hu.map e.symm.toRingHom))
    fun y hy ↦ by
      rw [show y = e (e.symm y) from (e.apply_symm_apply y).symm]
      exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp hy (show IsUnit y from e.apply_symm_apply y ▸ hu.map e.toRingHom))

private lemma map_maximalIdeal_atPrime_of_map_eq {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime]
    (hsub : p.primeCompl ≤ q.primeCompl.comap f) (hpq : p.map f = q) :
    (maximalIdeal (Localization.AtPrime p)).map
      (IsLocalization.map (S := Localization.AtPrime p) (Localization.AtPrime q) f hsub) =
      maximalIdeal (Localization.AtPrime q) := by
  let ι_loc := IsLocalization.map (S := Localization.AtPrime p) (Localization.AtPrime q) f hsub
  have hcomp : ι_loc.comp (algebraMap A (Localization.AtPrime p)) =
      (algebraMap B (Localization.AtPrime q)).comp f :=
    RingHom.ext fun r ↦ IsLocalization.map_eq hsub r
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p),
    ← IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q),
    Ideal.map_map, hcomp, ← Ideal.map_map, hpq]

private lemma augLoc_comp_eq_bridge (D : FormalCuspChartData (F := F) O' toBase)
    [(RingHom.ker D.evalStalkHom).IsPrime]
    (e_loc : Localization.AtPrime (RingHom.ker D.evalStalkHom) ≃+* Y.presheaf.stalk D.genericPoint)
    (he_loc_germ : ∀ a : Γ(Y, D.W),
      e_loc (algebraMap (Y.presheaf.stalk D.c)
        (Localization.AtPrime (RingHom.ker D.evalStalkHom)) (Y.presheaf.germ D.W D.c D.hc_mem a)) =
        Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem a)
    (ι_loc :
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
      let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
      Localization.AtPrime (RingHom.ker D.evalStalkHom) →+*
        Localization.AtPrime (I_aug.comap (formalRingQ0LatAdicLiftHom D.ψ)))
    (hι_eq : ∀ r : Y.presheaf.stalk D.c,
      ι_loc (algebraMap _ _ r) = algebraMap _ _ (algebraMap (Y.presheaf.stalk D.c)
        (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c)) r))
    (f_loc :
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
      let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
      Localization.AtPrime (I_aug.comap (formalRingQ0LatAdicLiftHom D.ψ)) →+*
        Localization.AtPrime I_aug)
    (hf_alg : ∀ x, f_loc (algebraMap _ _ x) = algebraMap D.T _ (formalRingQ0LatAdicLiftHom D.ψ x)) :
    (augLocIota D).comp (f_loc.comp (ι_loc.comp e_loc.symm.toRingHom)) = D.genericStalkHom := by
  let R_c := Y.presheaf.stalk D.c
  let R_η := Y.presheaf.stalk D.genericPoint
  let ι_c : R_c →+* AdicCompletion (maximalIdeal R_c) R_c := algebraMap R_c _
  let _ : Algebra Γ(Y, D.W) R_η := (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem).hom.toAlgebra
  have _ : IsLocalization (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal.primeCompl
      R_η := D.hW.isLocalization_stalk ⟨D.genericPoint, D.genericPoint_mem⟩
  refine IsLocalization.ringHom_ext
    (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal.primeCompl ?_
  refine RingHom.ext fun a ↦ ?_
  change (augLocIota D) (f_loc (ι_loc (e_loc.symm
    (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem a)))) =
    D.genericStalkHom (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem a)
  rw [D.genericStalkHom_germ]
  have h_germ_eq : e_loc.symm (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem a) =
      algebraMap R_c (Localization.AtPrime (RingHom.ker D.evalStalkHom))
        (Y.presheaf.germ D.W D.c D.hc_mem a) :=
    e_loc.symm_apply_eq.mpr (he_loc_germ a).symm
  rw [h_germ_eq, hι_eq, hf_alg,
    show ι_c (Y.presheaf.germ D.W D.c D.hc_mem a) =
      AdicCompletion.of (maximalIdeal R_c) R_c (Y.presheaf.germ D.W D.c D.hc_mem a) from rfl,
    formalRingQ0LatAdicLiftHom_of, D.hψ_germ, augLocIota, IsLocalization.lift_eq]
  rfl

/-- Under `haug_locus`, localizing `D.T` at `I_A.primeCompl` agrees with `Localization.AtPrime I_aug`,
making `T_{I_aug}` a finite `A_{I_A}`-module with surjective residue-field map and commuting with
`D.genericStalkHom`. -/
theorem localization_at_I_A_data (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (hnorm : IsNormalScheme Y)
    (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (haug_locus :
      let f := formalRingQ0LatAdicLiftHom D.ψ
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
      ∀ Q : Ideal D.T, Q.IsPrime → Q.comap f = I_aug.comap f → I_aug ≤ Q) :
    let f := formalRingQ0LatAdicLiftHom D.ψ
    let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
      (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
    letI : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
    let I_A := I_aug.comap f
    let A_loc := Localization.AtPrime I_A
    let T_S := Localization (I_A.primeCompl.map f)
    let T_loc := Localization.AtPrime I_aug
    ∃ (e_T : T_S ≃+* T_loc) (g_A : Y.presheaf.stalk D.genericPoint →+* A_loc),
      (∀ t : D.T, e_T (algebraMap D.T T_S t) = algebraMap D.T T_loc t) ∧
      (let f_loc : A_loc →+* T_loc :=
          e_T.toRingHom.comp (IsLocalization.map T_S f I_A.primeCompl.le_comap_map);
        (letI : Algebra A_loc T_loc := f_loc.toAlgebra; Module.Finite A_loc T_loc) ∧
        (maximalIdeal A_loc).map f_loc ≤ maximalIdeal T_loc ∧
        (∀ y : T_loc, ∃ a : A_loc, y - f_loc a ∈ maximalIdeal T_loc) ∧
        (maximalIdeal (Y.presheaf.stalk D.genericPoint)).map g_A = maximalIdeal A_loc ∧
        (augLocIota D).comp (f_loc.comp g_A) = D.genericStalkHom) := by
  intro f I_aug I_A A_loc T_S T_loc
  classical
  let R_c := Y.presheaf.stalk D.c
  let A := AdicCompletion (maximalIdeal R_c) R_c
  have : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
  let R_η := Y.presheaf.stalk D.genericPoint
  have _ : IsDomain R_c := (isNormalScheme_iff_forall_stalk.mp hnorm D.c).1
  let ι_c : R_c →+* A := algebraMap R_c A
  let f_S : A_loc →+* T_S := IsLocalization.map T_S f I_A.primeCompl.le_comap_map
  have hfinA : letI : Algebra A D.T := f.toAlgebra; Module.Finite A D.T :=
    moduleFinite_adicCompletion_formalRingQ0Lat hg D hL_ne
  have huniq : ∀ Q : Ideal D.T, Q.IsPrime → Q.comap f = I_A → Q = I_aug :=
    fun Q _ hQ ↦ unique_prime_over_augIdeal D haug_locus Q hQ
  let e_T : T_S ≃+* T_loc := locEquivAtUniquePrime f I_aug hfinA huniq
  have he_T (t : D.T) : e_T (algebraMap D.T T_S t) = algebraMap D.T T_loc t :=
    locEquivAtUniquePrime_algebraMap f I_aug hfinA huniq t
  let f_loc : A_loc →+* T_loc := e_T.toRingHom.comp f_S
  have hf_alg (x : A) : f_loc (algebraMap A A_loc x) = algebraMap D.T T_loc (f x) := by
    change e_T (f_S (algebraMap A A_loc x)) = _
    rw [IsLocalization.map_eq, he_T]
  let 𝔮_η : Ideal R_c := RingHom.ker D.evalStalkHom
  have _ : 𝔮_η.IsPrime := by change ((⊥ : Ideal O').comap D.evalStalkHom).IsPrime; infer_instance
  have h𝔮_comap : I_A.comap ι_c = 𝔮_η := by
    ext r
    change f (AdicCompletion.of (maximalIdeal R_c) R_c r) ∈ I_aug ↔ D.evalStalkHom r = 0
    rw [formalRingQ0LatAdicLiftHom_of]; rfl
  have hsub_ι : 𝔮_η.primeCompl ≤ I_A.primeCompl.comap ι_c := fun r hr hmem ↦ hr (h𝔮_comap ▸ hmem)
  let ι_loc : Localization.AtPrime 𝔮_η →+* A_loc := IsLocalization.map A_loc ι_c hsub_ι
  let g_A : R_η →+* A_loc := ι_loc.comp D.genericStalkLocalizationEquiv.symm.toRingHom
  refine ⟨e_T, g_A, he_T, ?_, ?_, augLoc_residue_surj D f_loc hf_alg, ?_, ?_⟩
  · have hfinS := moduleFinite_loc_of_moduleFinite f I_A hfinA
    let _ : Algebra A_loc T_S := f_S.toAlgebra
    let _ : Algebra A_loc T_loc := f_loc.toAlgebra
    let hlin : T_S →ₗ[A_loc] T_loc :=
      { toFun := e_T, map_add' := map_add e_T, map_smul' := fun a x ↦ map_mul e_T (f_S a) x }
    exact Module.Finite.of_surjective hlin e_T.surjective
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I_A A_loc, Ideal.map_map]
    refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
    rw [Ideal.mem_comap, RingHom.comp_apply, hf_alg,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal I_aug T_loc]
    exact Ideal.mem_map_of_mem _ ha
  · have hmax_loc : (maximalIdeal (Localization.AtPrime 𝔮_η)).map ι_loc = maximalIdeal A_loc :=
      map_maximalIdeal_atPrime_of_map_eq ι_c 𝔮_η I_A hsub_ι
        (evalStalkHom_ker_map_completion_eq_of_chart hg D hL_ne)
    dsimp only [g_A]
    rw [← Ideal.map_map, map_maximalIdeal_ringEquiv_bridge D.genericStalkLocalizationEquiv.symm,
      hmax_loc]
  · exact augLoc_comp_eq_bridge D D.genericStalkLocalizationEquiv
      D.genericStalkLocalizationEquiv_germ ι_loc (fun r ↦ IsLocalization.map_eq hsub_ι r)
      f_loc hf_alg

end AugLocBridge

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
