module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspHilbert
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.EvalKerMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.GenericPointData
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Closed-to-Generic Localization Map & Flatness (`GenericLocMap`)

Helper definitions and lemmas factoring out the localization bridge between
`AdicCompletion 𝔪_c 𝒪_{Y, c}` and `𝒪_{Y, D.genericPoint}` for `ClosedAndGenericIso.lean`:
- `augLocIota`: canonical map `Localization.AtPrime (augIdeal O') →+* D.TK`.
- `augLoc_to_generic_data`: constructs `g_loc : 𝒪_{Y, η} →+* (D.T)_{I_aug}` which is flat,
  induces an isomorphism on maximal ideals, is surjective on residue fields, and satisfies
  `augLocIota.comp g_loc = D.genericStalkHom`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry IsLocalRing NumberField Order TauCeti TauCeti.AlgebraicGeometry
open TauCeti.Excellence
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction

section GenericLocMap

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}

private lemma map_maximalIdeal_ringEquiv {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (e : A ≃+* B) :
    (maximalIdeal A).map e.toRingHom = maximalIdeal B :=
  le_antisymm
    (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (mem_maximalIdeal _).mpr fun hu ↦
      (mem_maximalIdeal _).mp hx (show IsUnit x from e.symm_apply_apply x ▸ hu.map e.symm.toRingHom))
    fun y hy ↦ by
      rw [show y = e (e.symm y) from (e.apply_symm_apply y).symm]
      exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp hy (show IsUnit y from e.apply_symm_apply y ▸ hu.map e.toRingHom))

private lemma flat_localization_map_of_comap {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.Flat) (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime]
    (hpq : q.comap f = p) (hsub : p.primeCompl ≤ q.primeCompl.comap f) :
    (IsLocalization.map (S := Localization.AtPrime p) (Localization.AtPrime q) f hsub).Flat := by
  subst hpq
  let locA := Localization.AtPrime (q.comap f)
  let locB := Localization.AtPrime q
  let f_loc := IsLocalization.map (S := locA) locB f hsub
  let _ : Algebra A B := f.toAlgebra
  let _ : Algebra locA locB := f_loc.toAlgebra
  have hcomp_eq : ∀ a : A, f_loc (algebraMap A locA a) = algebraMap B locB (f a) :=
    fun a ↦ IsLocalization.map_eq hsub a
  have _ : IsScalarTower A locA locB :=
    { smul_assoc x y z := by
        rw [Algebra.smul_def (R := locA), Algebra.smul_def (R := A), map_mul,
          show (algebraMap locA locB) = f_loc from rfl, hcomp_eq x, mul_assoc,
          ← Algebra.smul_def (R := B) (f x) (f_loc y * z),
          show f x = x • (1 : B) from
            ((Algebra.smul_def (R := A) x (1 : B)).trans (mul_one _)).symm,
          smul_assoc, one_smul]
        rfl }
  have _ : Module.Flat A B := RingHom.flat_algebraMap_iff.mp hf
  exact RingHom.flat_algebraMap_iff.mp
    ((Module.flat_iff_of_isLocalization locA (q.comap f).primeCompl locB).mpr inferInstance)

def augLocIota (D : FormalCuspChartData (F := F) O' toBase) :
    let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
      (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
    let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
    Localization.AtPrime I_aug →+* D.TK :=
  let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
    (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
  let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
  IsLocalization.lift (M := I_aug.primeCompl) (S := Localization.AtPrime I_aug)
    (g := D.iotaT) fun s ↦ by
      let _ : IsLocalRing D.TK := isLocalRing_formalRingQ0Lat
      refine (isUnit_iff_constCoeff_formalRingQ0Lat _).mpr (IsUnit.mk0 _ ?_)
      change algebraMap O' (FractionRing O') (FormalRingQ0Lat.constCoeffHom O' s.1) ≠ 0
      exact (map_ne_zero_iff _ (IsFractionRing.injective O' (FractionRing O'))).mpr s.2

private lemma psi_baseSection (D : FormalCuspChartData (F := F) O' toBase) (o : O') :
    D.ψ (baseSectionStalkHom D o) = FormalRingQ0Lat.constHom O' o := by
  change D.ψ (Y.presheaf.germ ⊤ D.c trivial
    (toBase.appTop ((Scheme.ΓSpecIso (.of O')).inv o))) = _
  exact D.hϖ_compat o

private lemma augLoc_res_surj (D : FormalCuspChartData (F := F) O' toBase)
    (e_c : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) ≃+* D.T)
    (he_c : ∀ r : Y.presheaf.stalk D.c,
      e_c (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) r) =
        D.ψ r)
    [(RingHom.ker D.evalStalkHom).IsPrime]
    (f_loc :
      let 𝔮_η : Ideal (Y.presheaf.stalk D.c) := RingHom.ker D.evalStalkHom
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
      let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
      Localization.AtPrime 𝔮_η →+* Localization.AtPrime (I_aug.comap e_c.toRingHom))
    (hf_eq : ∀ r : Y.presheaf.stalk D.c,
      f_loc (algebraMap _ _ r) = algebraMap _ _ (algebraMap (Y.presheaf.stalk D.c)
        (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c)) r))
    (hf_map_max :
      let 𝔮_η : Ideal (Y.presheaf.stalk D.c) := RingHom.ker D.evalStalkHom
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
      let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
      let 𝔮' := I_aug.comap e_c.toRingHom
      (maximalIdeal (Localization.AtPrime 𝔮_η)).map f_loc = maximalIdeal (Localization.AtPrime 𝔮')) :
    let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
      (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
    let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
    let 𝔮' := I_aug.comap e_c.toRingHom
    Function.Surjective (Ideal.quotientMap (maximalIdeal (Localization.AtPrime 𝔮')) f_loc
      (Ideal.map_le_iff_le_comap.mp hf_map_max.le)) := by
  intro I_aug _ 𝔮' q
  let R_c := Y.presheaf.stalk D.c
  let R_hat := AdicCompletion (maximalIdeal R_c) R_c
  let ι_c : R_c →+* R_hat := algebraMap R_c R_hat
  let 𝔮_η : Ideal R_c := RingHom.ker D.evalStalkHom
  let R_loc := Localization.AtPrime 𝔮_η
  let R_hat_loc := Localization.AtPrime 𝔮'
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨⟨x, s⟩, hys⟩ := IsLocalization.surj 𝔮'.primeCompl y
  let a₀ : O' := FormalRingQ0Lat.constCoeffHom O' (e_c x)
  let b₀ : O' := FormalRingQ0Lat.constCoeffHom O' (e_c s.1)
  have hb₀_nker : baseSectionStalkHom D b₀ ∉ 𝔮_η := by
    rw [RingHom.mem_ker, evalStalkHom_baseSection]; exact s.2
  let z : R_loc := IsLocalization.mk' R_loc (baseSectionStalkHom D a₀)
    (⟨baseSectionStalkHom D b₀, hb₀_nker⟩ : 𝔮_η.primeCompl)
  refine ⟨Ideal.Quotient.mk _ z, ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
  have ha₀_mem : ι_c (baseSectionStalkHom D b₀) ∈ 𝔮'.primeCompl := fun h ↦
    hb₀_nker (by
      change e_c (AdicCompletion.of _ _ (baseSectionStalkHom D b₀)) ∈ I_aug at h
      rw [he_c] at h; exact h)
  have hu_b : IsUnit (algebraMap R_hat R_hat_loc (ι_c (baseSectionStalkHom D b₀))) :=
    IsLocalization.map_units R_hat_loc ⟨ι_c (baseSectionStalkHom D b₀), ha₀_mem⟩
  have hu_s : IsUnit (algebraMap R_hat R_hat_loc s.1) := IsLocalization.map_units R_hat_loc s
  rw [← Ideal.mul_unit_mem_iff_mem _ hu_b, ← Ideal.mul_unit_mem_iff_mem _ hu_s]
  have hfz : f_loc z * algebraMap R_hat R_hat_loc (ι_c (baseSectionStalkHom D b₀)) =
      algebraMap R_hat R_hat_loc (ι_c (baseSectionStalkHom D a₀)) := by
    have hspec := congrArg f_loc (IsLocalization.mk'_spec R_loc (baseSectionStalkHom D a₀)
      (⟨baseSectionStalkHom D b₀, hb₀_nker⟩ : 𝔮_η.primeCompl))
    rw [map_mul, show f_loc (algebraMap R_c R_loc (baseSectionStalkHom D b₀)) =
        algebraMap R_hat R_hat_loc (ι_c (baseSectionStalkHom D b₀)) from hf_eq _,
      show f_loc (algebraMap R_c R_loc (baseSectionStalkHom D a₀)) =
        algebraMap R_hat R_hat_loc (ι_c (baseSectionStalkHom D a₀)) from hf_eq _]
      at hspec
    exact hspec
  have hdiff_eq : ((f_loc z - y) * algebraMap R_hat R_hat_loc (ι_c (baseSectionStalkHom D b₀))) *
        algebraMap R_hat R_hat_loc s.1 =
      algebraMap R_hat R_hat_loc ((ι_c (baseSectionStalkHom D a₀) - x) * s.1 +
        x * (s.1 - ι_c (baseSectionStalkHom D b₀))) := by
    have hy_eq : y * algebraMap R_hat R_hat_loc s.1 = algebraMap R_hat R_hat_loc x := hys
    have hsplit : (f_loc z - y) * algebraMap R_hat R_hat_loc (ι_c (baseSectionStalkHom D b₀)) *
        algebraMap R_hat R_hat_loc s.1 =
        (f_loc z * algebraMap R_hat R_hat_loc (ι_c (baseSectionStalkHom D b₀))) *
          algebraMap R_hat R_hat_loc s.1 -
        (y * algebraMap R_hat R_hat_loc s.1) *
          algebraMap R_hat R_hat_loc (ι_c (baseSectionStalkHom D b₀)) := by ring
    rw [hsplit, hfz, hy_eq, ← map_mul, ← map_mul, ← map_sub]
    congr 1; ring
  rw [hdiff_eq, ← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔮' R_hat_loc]
  refine Ideal.mem_map_of_mem _ (𝔮'.add_mem (𝔮'.mul_mem_right _ ?_) (𝔮'.mul_mem_left _ ?_))
  · change FormalRingQ0Lat.constCoeffHom O' (e_c (ι_c (baseSectionStalkHom D a₀) - x)) = 0
    rw [map_sub, map_sub,
      show ι_c (baseSectionStalkHom D a₀) = AdicCompletion.of _ _ (baseSectionStalkHom D a₀) from rfl,
      he_c, psi_baseSection, constCoeffHom_constHom_D, sub_self]
  · change FormalRingQ0Lat.constCoeffHom O' (e_c (s.1 - ι_c (baseSectionStalkHom D b₀))) = 0
    rw [map_sub, map_sub,
      show ι_c (baseSectionStalkHom D b₀) = AdicCompletion.of _ _ (baseSectionStalkHom D b₀) from rfl,
      he_c, psi_baseSection, constCoeffHom_constHom_D, sub_self]

private lemma map_comp_algebraMap_abstract {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime]
    (hsub : p.primeCompl ≤ q.primeCompl.comap f) :
    (IsLocalization.map (S := Localization.AtPrime p) (Localization.AtPrime q) f hsub).comp
      (algebraMap A (Localization.AtPrime p)) =
      (algebraMap B (Localization.AtPrime q)).comp f :=
  RingHom.ext fun r ↦ IsLocalization.map_eq hsub r

private lemma quotientMap_comp_equiv_surj {A B C D : Type*}
    [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    [CommRing C] [IsLocalRing C] [CommRing D] [IsLocalRing D]
    (e₁ : B ≃+* A) (f : B →+* C) (e₂ : C ≃+* D)
    (hf_max : (maximalIdeal B).map f = maximalIdeal C)
    (hf_res : Function.Surjective (Ideal.quotientMap (maximalIdeal C) f
      (Ideal.map_le_iff_le_comap.mp hf_max.le))) :
    let g : A →+* D := e₂.toRingHom.comp (f.comp e₁.symm.toRingHom)
    have hg_max : (maximalIdeal A).map g = maximalIdeal D := by
      dsimp only [g]
      rw [← Ideal.map_map, ← Ideal.map_map, map_maximalIdeal_ringEquiv e₁.symm, hf_max,
        map_maximalIdeal_ringEquiv e₂]
    Function.Surjective (Ideal.quotientMap (maximalIdeal D) g
      (Ideal.map_le_iff_le_comap.mp hg_max.le)) := by
  intro g hg_max q
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨v₀, hv₀⟩ := hf_res (Ideal.Quotient.mk (maximalIdeal C) (e₂.symm w))
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v₀
  refine ⟨Ideal.Quotient.mk (maximalIdeal A) (e₁ v), ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
  have hv_mem : f v - e₂.symm w ∈ maximalIdeal C := by
    have hq : Ideal.Quotient.mk (maximalIdeal C) (f v) =
        Ideal.Quotient.mk (maximalIdeal C) (e₂.symm w) := by simpa using hv₀
    exact Ideal.Quotient.eq.mp hq
  have hm := Ideal.mem_map_of_mem e₂.toRingHom hv_mem
  rw [map_maximalIdeal_ringEquiv e₂] at hm
  have hsub_eq : e₂ (f (e₁.symm (e₁ v))) - w = e₂ (f v - e₂.symm w) := by
    rw [e₁.symm_apply_apply, map_sub, e₂.apply_symm_apply]
  exact hsub_eq ▸ hm

private lemma augLoc_comp_eq (D : FormalCuspChartData (F := F) O' toBase)
    [(RingHom.ker D.evalStalkHom).IsPrime]
    (e_c : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) ≃+* D.T)
    (he_c : ∀ r : Y.presheaf.stalk D.c,
      e_c (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) r) =
        D.ψ r)
    (e_loc : Localization.AtPrime (RingHom.ker D.evalStalkHom) ≃+* Y.presheaf.stalk D.genericPoint)
    (he_loc_germ : ∀ a : Γ(Y, D.W),
      e_loc (algebraMap (Y.presheaf.stalk D.c)
        (Localization.AtPrime (RingHom.ker D.evalStalkHom)) (Y.presheaf.germ D.W D.c D.hc_mem a)) =
        Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem a)
    (f_loc :
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
      let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
      Localization.AtPrime (RingHom.ker D.evalStalkHom) →+*
        Localization.AtPrime (Ideal.comap e_c.toRingHom I_aug))
    (hf_eq : ∀ r : Y.presheaf.stalk D.c,
      f_loc (algebraMap _ _ r) = algebraMap _ _ (algebraMap (Y.presheaf.stalk D.c)
        (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c)) r))
    (e_c_loc :
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
      let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
      Localization.AtPrime (Ideal.comap e_c.toRingHom I_aug) ≃+* Localization.AtPrime I_aug)
    (he_c_loc : ∀ x, e_c_loc (algebraMap _ _ x) = algebraMap D.T _ (e_c x)) :
    (augLocIota D).comp (e_c_loc.toRingHom.comp (f_loc.comp e_loc.symm.toRingHom)) =
      D.genericStalkHom := by
  let R_c := Y.presheaf.stalk D.c
  let R_η := Y.presheaf.stalk D.genericPoint
  let ι_c : R_c →+* AdicCompletion (maximalIdeal R_c) R_c := algebraMap R_c _
  let _ : Algebra Γ(Y, D.W) R_η := (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem).hom.toAlgebra
  have _ : IsLocalization (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal.primeCompl
      R_η := D.hW.isLocalization_stalk ⟨D.genericPoint, D.genericPoint_mem⟩
  refine IsLocalization.ringHom_ext
    (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal.primeCompl ?_
  refine RingHom.ext fun a ↦ ?_
  change (augLocIota D) (e_c_loc (f_loc (e_loc.symm
    (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem a)))) =
    D.genericStalkHom (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem a)
  rw [D.genericStalkHom_germ]
  have h_germ_eq : e_loc.symm (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem a) =
      algebraMap R_c (Localization.AtPrime (RingHom.ker D.evalStalkHom))
        (Y.presheaf.germ D.W D.c D.hc_mem a) :=
    e_loc.symm_apply_eq.mpr (he_loc_germ a).symm
  rw [h_germ_eq, hf_eq, he_c_loc,
    show ι_c (Y.presheaf.germ D.W D.c D.hc_mem a) =
      AdicCompletion.of (maximalIdeal R_c) R_c (Y.presheaf.germ D.W D.c D.hc_mem a) from rfl,
    he_c, D.hψ_germ, augLocIota, IsLocalization.lift_eq]
  rfl

private lemma augLoc_to_generic_abstract {R_η R_loc R_hat_loc T_loc T_K : Type}
    [CommRing R_η] [IsLocalRing R_η] [CommRing R_loc] [IsLocalRing R_loc]
    [CommRing R_hat_loc] [IsLocalRing R_hat_loc] [CommRing T_loc] [IsLocalRing T_loc]
    [CommRing T_K]
    (e_loc : R_loc ≃+* R_η) (f_loc : R_loc →+* R_hat_loc) (e_c_loc : R_hat_loc ≃+* T_loc)
    (hf_flat : f_loc.Flat)
    (hf_map_max : (maximalIdeal R_loc).map f_loc = maximalIdeal R_hat_loc)
    (hf_res : Function.Surjective (Ideal.quotientMap (maximalIdeal R_hat_loc) f_loc
      (Ideal.map_le_iff_le_comap.mp hf_map_max.le)))
    (augIota : T_loc →+* T_K) (genericStalkHom : R_η →+* T_K)
    (hcomp : augIota.comp (e_c_loc.toRingHom.comp (f_loc.comp e_loc.symm.toRingHom)) =
      genericStalkHom) :
    ∃ (g_loc : R_η →+* T_loc), g_loc.Flat ∧
      ∃ (hg_max : (maximalIdeal R_η).map g_loc = maximalIdeal T_loc),
        Function.Surjective (Ideal.quotientMap (maximalIdeal T_loc) g_loc
          (Ideal.map_le_iff_le_comap.mp hg_max.le)) ∧
        augIota.comp g_loc = genericStalkHom := by
  let g_loc : R_η →+* T_loc := e_c_loc.toRingHom.comp (f_loc.comp e_loc.symm.toRingHom)
  have hg_map_max : (maximalIdeal R_η).map g_loc = maximalIdeal T_loc := by
    dsimp only [g_loc]
    rw [← Ideal.map_map, ← Ideal.map_map, map_maximalIdeal_ringEquiv e_loc.symm, hf_map_max,
      map_maximalIdeal_ringEquiv e_c_loc]
  have hg_flat : g_loc.Flat :=
    ((RingHom.Flat.of_bijective e_loc.symm.bijective).comp hf_flat).comp
      (RingHom.Flat.of_bijective e_c_loc.bijective)
  have hg_res : Function.Surjective (Ideal.quotientMap (maximalIdeal T_loc) g_loc
      (Ideal.map_le_iff_le_comap.mp hg_map_max.le)) :=
    quotientMap_comp_equiv_surj e_loc f_loc e_c_loc hf_map_max hf_res
  exact ⟨g_loc, hg_flat, hg_map_max, hg_res, hcomp⟩

theorem augLoc_to_generic_data (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (hnorm : IsNormalScheme Y)
    (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (e_c : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) ≃+* D.T)
    (he_c : ∀ r : Y.presheaf.stalk D.c,
      e_c (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) r) =
        D.ψ r) :
    let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
      (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
    let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
    let R_η := Y.presheaf.stalk D.genericPoint
    let T_loc := Localization.AtPrime I_aug
    ∃ (g_loc : R_η →+* T_loc), g_loc.Flat ∧
      ∃ (hg_max : (maximalIdeal R_η).map g_loc = maximalIdeal T_loc),
        Function.Surjective (Ideal.quotientMap (maximalIdeal T_loc) g_loc
          (Ideal.map_le_iff_le_comap.mp hg_max.le)) ∧
        (augLocIota D).comp g_loc = D.genericStalkHom := by
  intro I_aug _ R_η T_loc
  let R_c := Y.presheaf.stalk D.c
  let R_hat := AdicCompletion (maximalIdeal R_c) R_c
  let ι_c : R_c →+* R_hat := algebraMap R_c R_hat
  have _ : IsDomain R_c := (isNormalScheme_iff_forall_stalk.mp hnorm D.c).1
  have _ : IsDomain R_η := (isNormalScheme_iff_forall_stalk.mp hnorm D.genericPoint).1
  let _ : IsLocalRing D.T := isLocalRing_formalRingQ0Lat
  have _ : IsNoetherianRing D.T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
  have _ : IsNoetherianRing R_hat := isNoetherianRing_of_ringEquiv D.T e_c.symm
  let 𝔮_η : Ideal R_c := RingHom.ker D.evalStalkHom
  have _ : 𝔮_η.IsPrime := by change ((⊥ : Ideal O').comap D.evalStalkHom).IsPrime; infer_instance
  let 𝔮' : Ideal R_hat := I_aug.comap e_c.toRingHom
  let R_loc := Localization.AtPrime 𝔮_η
  let R_hat_loc := Localization.AtPrime 𝔮'
  obtain ⟨e_loc, he_loc_germ⟩ : ∃ e_loc : R_loc ≃+* R_η, ∀ a : Γ(Y, D.W),
      e_loc (algebraMap R_c R_loc (Y.presheaf.germ D.W D.c D.hc_mem a)) =
        Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem a :=
    ⟨D.genericStalkLocalizationEquiv, D.genericStalkLocalizationEquiv_germ⟩
  have h𝔮_comap : 𝔮'.comap ι_c = 𝔮_η := by
    ext r
    change e_c (AdicCompletion.of (maximalIdeal R_c) R_c r) ∈ I_aug ↔ D.evalStalkHom r = 0
    rw [he_c]; rfl
  have hf_sub : 𝔮_η.primeCompl ≤ 𝔮'.primeCompl.comap ι_c :=
    fun r hr hmem ↦ hr (h𝔮_comap ▸ hmem)
  let f_loc : R_loc →+* R_hat_loc := IsLocalization.map (S := R_loc) R_hat_loc ι_c hf_sub
  have hf_comp : f_loc.comp (algebraMap R_c R_loc) = (algebraMap R_hat R_hat_loc).comp ι_c :=
    map_comp_algebraMap_abstract ι_c 𝔮_η 𝔮' hf_sub
  have hf_map_max : (maximalIdeal R_loc).map f_loc = maximalIdeal R_hat_loc := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔮_η R_loc,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔮' R_hat_loc, Ideal.map_map, hf_comp,
      ← Ideal.map_map, evalStalkHom_ker_map_completion_eq hg D hL_ne e_c he_c]
  have hf_flat : f_loc.Flat :=
    flat_localization_map_of_comap ι_c (RingHom.flat_algebraMap_iff.mpr inferInstance) 𝔮_η 𝔮'
      h𝔮_comap hf_sub
  have hf_res := augLoc_res_surj D e_c he_c f_loc (fun r ↦ IsLocalization.map_eq hf_sub r) hf_map_max
  have h𝔮'_map : 𝔮'.primeCompl.map e_c.toMonoidHom = I_aug.primeCompl := by
    ext t
    simp only [Submonoid.mem_map, Ideal.primeCompl, Submonoid.mem_mk]
    exact ⟨fun ⟨x, hx, hxt⟩ ↦ hxt ▸ hx, fun ht ↦ ⟨e_c.symm t, by
      change e_c (e_c.symm t) ∉ I_aug; simpa using ht, e_c.apply_symm_apply t⟩⟩
  obtain ⟨e_c_loc, he_c_loc⟩ : ∃ e_c_loc : R_hat_loc ≃+* T_loc,
      ∀ x, e_c_loc (algebraMap R_hat R_hat_loc x) = algebraMap D.T T_loc (e_c x) :=
    ⟨IsLocalization.ringEquivOfRingEquiv R_hat_loc T_loc e_c h𝔮'_map,
      fun x ↦ IsLocalization.ringEquivOfRingEquiv_eq _ x⟩
  have hcomp := augLoc_comp_eq D e_c he_c e_loc he_loc_germ f_loc
    (fun r ↦ IsLocalization.map_eq hf_sub r) e_c_loc he_c_loc
  obtain ⟨g_loc, hg_flat, hg_max, hg_res, hcomp'⟩ :=
    @augLoc_to_generic_abstract R_η R_loc R_hat_loc T_loc D.TK
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance
      e_loc f_loc e_c_loc hf_flat hf_map_max hf_res (augLocIota D) D.genericStalkHom hcomp
  exact ⟨g_loc, hg_flat, hg_max, hg_res, hcomp'⟩

end GenericLocMap

end Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
