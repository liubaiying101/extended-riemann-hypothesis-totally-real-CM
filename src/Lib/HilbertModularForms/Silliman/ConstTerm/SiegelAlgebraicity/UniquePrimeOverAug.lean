module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.EvalKerMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.GenericLocMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.LocCompletionIso
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspHilbert
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Ideal.GoingUp

/-!
# Unique Prime over Augmentation & Module Finiteness (`UniquePrimeOverAug`)

For `D : FormalCuspChartData O' toBase` on a locally Noetherian `O'`-scheme `Y`, let
`A := AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c)`,
`f := formalRingQ0LatAdicLiftHom D.ψ : A →+* D.T`, `I_aug := FormalRingQ0Lat.augIdeal O'`,
and `I_A := I_aug.comap f`.

Proves unconditionally:
1. `unique_prime_over_augIdeal`: under `haug_locus`, `I_aug` is the unique prime of `D.T` over `I_A`.
2. `moduleFinite_adicCompletion_formalRingQ0Lat`: `Module.Finite A D.T` via Complete Nakayama.
3. `evalStalkHom_ker_map_completion_eq_of_chart`: `(RingHom.ker D.evalStalkHom).map ι_c = I_A`
   (without assuming `f` is an equivalence).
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

section UniquePrimeOverAug

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}

lemma f_baseSection (D : FormalCuspChartData (F := F) O' toBase) (o : O') :
    formalRingQ0LatAdicLiftHom D.ψ
        (algebraMap (Y.presheaf.stalk D.c)
          (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c))
          (baseSectionStalkHom D o)) =
      FormalRingQ0Lat.constHom O' o := by
  change formalRingQ0LatAdicLiftHom D.ψ (AdicCompletion.of _ _ (baseSectionStalkHom D o)) = _
  rw [formalRingQ0LatAdicLiftHom_of]
  exact D.hϖ_compat o

lemma sub_constHom_mem_augIdeal (D : FormalCuspChartData (F := F) O' toBase) (t : D.T) :
    t - FormalRingQ0Lat.constHom O' (FormalRingQ0Lat.constCoeffHom O' t) ∈
      FormalRingQ0Lat.augIdeal O' := by
  change FormalRingQ0Lat.constCoeffHom O'
      (t - FormalRingQ0Lat.constHom O' (FormalRingQ0Lat.constCoeffHom O' t)) = 0
  rw [map_sub, constCoeffHom_constHom_D, sub_self]

/-- **Unique prime over `I_A`:** if every prime `Q` of `D.T` contracting to `I_A` contains `I_aug`,
then `I_aug` is the unique prime of `D.T` lying over `I_A` (by Incomparability for integral maps). -/
theorem unique_prime_over_augIdeal (D : FormalCuspChartData (F := F) O' toBase)
    (haug_locus :
      let f := formalRingQ0LatAdicLiftHom D.ψ
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
      ∀ Q : Ideal D.T, Q.IsPrime → Q.comap f = I_aug.comap f → I_aug ≤ Q)
    (Q : Ideal D.T) [Q.IsPrime]
    (hQ : Q.comap (formalRingQ0LatAdicLiftHom D.ψ) =
      (FormalRingQ0Lat.augIdeal O').comap (formalRingQ0LatAdicLiftHom D.ψ)) :
    Q = FormalRingQ0Lat.augIdeal O' := by
  let f := formalRingQ0LatAdicLiftHom D.ψ
  let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
    (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
  let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
  let _ : Algebra (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c)) D.T :=
    f.toAlgebra
  have _ : Algebra.IsIntegral _ D.T := Algebra.isIntegral_def.mpr D.hint
  have hle : I_aug ≤ Q := haug_locus Q inferInstance hQ
  have hmin := Ideal.IsIntegral.mem_minimalPrimes_map_under
    (R := AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c)) Q
  have hge : Q ≤ I_aug := hmin.2 ⟨inferInstance, Ideal.map_le_iff_le_comap.mpr (by
    rw [Ideal.under_def, RingHom.algebraMap_toAlgebra, hQ])⟩ hle
  exact le_antisymm hge hle

/-- **Module finiteness `Module.Finite Ô_{Y, D.c} D.T`:** proved unconditionally via Complete
Nakayama (`Module.Finite.of_finite_quotient_smul_top`), using `D.hint`, Noetherianity of `D.T`,
and residue-field surjectivity via `baseSectionStalkHom`. -/
theorem moduleFinite_adicCompletion_formalRingQ0Lat (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥) :
    let R_c := Y.presheaf.stalk D.c
    let A := AdicCompletion (maximalIdeal R_c) R_c
    letI : Algebra A D.T := (formalRingQ0LatAdicLiftHom D.ψ).toAlgebra
    Module.Finite A D.T := by
  classical
  let R_c := Y.presheaf.stalk D.c
  let A := AdicCompletion (maximalIdeal R_c) R_c
  let ι_c : R_c →+* A := algebraMap R_c A
  let f : A →+* D.T := formalRingQ0LatAdicLiftHom D.ψ
  let _ : Algebra A D.T := f.toAlgebra
  have _ : Algebra.IsIntegral A D.T := Algebra.isIntegral_def.mpr D.hint
  let _ : IsLocalRing D.T := isLocalRing_formalRingQ0Lat
  have _ : IsNoetherianRing D.T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
  have _ : IsNoetherianRing A := inferInstance
  have _ : IsLocalRing A := TauCeti.AdicCompletion.isLocalRing_of_le le_rfl (IsNoetherian.noetherian _)
  have hmaxA : maximalIdeal A = (maximalIdeal R_c).map ι_c :=
    TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl (IsNoetherian.noetherian _)
  have _ : IsAdicComplete (maximalIdeal A) A := by
    rw [hmaxA]; exact AdicCompletion.isAdicComplete_self (maximalIdeal R_c) (IsNoetherian.noetherian _)
  have hmap_le : (maximalIdeal A).map f ≤ maximalIdeal D.T :=
    Ideal.map_le_iff_le_comap.mpr
      (Ideal.comap_eq_maximalIdeal_of_isIntegral (R := A) (maximalIdeal D.T)).ge
  have _ : IsHausdorff (maximalIdeal A) D.T := by
    refine isHausdorff_iff.mpr fun x hx ↦ ?_
    have hT : IsHausdorff (maximalIdeal D.T) D.T := inferInstance
    refine isHausdorff_iff.mp hT x fun n ↦ ?_
    have hn := hx n
    rw [SModEq.zero, Ideal.smul_top_eq_map, Ideal.map_pow] at hn ⊢
    rw [Algebra.algebraMap_self, Ideal.map_id]
    exact Ideal.pow_right_mono hmap_le n hn
  have hrad : ((maximalIdeal A).map f).radical = maximalIdeal D.T :=
    TauCeti.radical_map_maximalIdeal_of_isIntegral (R := A) (S := D.T)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal D.T)
    (J := (maximalIdeal A).map f) (by rw [hrad]) (IsNoetherian.noetherian _)
  have hspan_pow : ∀ k : ℕ, ∃ S : Finset D.T, ∀ x : D.T,
      ∃ c : D.T → A, x - ∑ y ∈ S, f (c y) * y ∈ maximalIdeal D.T ^ k := by
    intro k
    induction k with
    | zero => exact ⟨∅, fun _ ↦ ⟨fun _ ↦ 0, by simp⟩⟩
    | succ k ih =>
      obtain ⟨S₀, hS₀⟩ := ih
      obtain ⟨G, hG⟩ := IsNoetherian.noetherian (maximalIdeal D.T ^ k)
      refine ⟨S₀ ∪ G, fun x ↦ ?_⟩
      obtain ⟨c₀, hc₀⟩ := hS₀ x
      rw [← hG, Ideal.submodule_span_eq, Submodule.mem_span_finset] at hc₀
      obtain ⟨t, _, ht⟩ := hc₀
      let aOf (g : D.T) : A := ι_c (baseSectionStalkHom D (FormalRingQ0Lat.constCoeffHom O' (t g)))
      have htg_mem (g : D.T) : t g - f (aOf g) ∈ maximalIdeal D.T := by
        have h1 : f (aOf g) = FormalRingQ0Lat.constHom O' (FormalRingQ0Lat.constCoeffHom O' (t g)) :=
          f_baseSection D _
        rw [h1]
        exact le_maximalIdeal (isPrime_augIdeal_of_isDomain O').ne_top
          (sub_constHom_mem_augIdeal D (t g))
      let c (y : D.T) : A :=
        (if y ∈ S₀ then c₀ y else 0) + (if y ∈ G then aOf y else 0)
      refine ⟨c, ?_⟩
      have hsum : ∑ y ∈ S₀ ∪ G, f (c y) * y =
          (∑ y ∈ S₀, f (c₀ y) * y) + ∑ g ∈ G, f (aOf g) * g := by
        simp_rw [c, map_add, add_mul, Finset.sum_add_distrib]
        congr 1
        · refine (Finset.sum_subset Finset.subset_union_left fun y _ hy ↦ by simp [hy]).symm.trans
            (Finset.sum_congr rfl fun y hy ↦ by simp [hy])
        · refine (Finset.sum_subset Finset.subset_union_right fun y _ hy ↦ by simp [hy]).symm.trans
            (Finset.sum_congr rfl fun y hy ↦ by simp [hy])
      rw [hsum, show x - ((∑ y ∈ S₀, f (c₀ y) * y) + ∑ g ∈ G, f (aOf g) * g) =
          (x - ∑ y ∈ S₀, f (c₀ y) * y) - ∑ g ∈ G, f (aOf g) * g by ring,
        ← ht, ← Finset.sum_sub_distrib, pow_succ']
      refine Ideal.sum_mem _ fun g hg ↦ ?_
      rw [smul_eq_mul, ← sub_mul]
      exact Ideal.mul_mem_mul (htg_mem g) (hG ▸ Ideal.subset_span hg)
  obtain ⟨S, hS⟩ := hspan_pow N
  let J : Submodule A D.T := maximalIdeal A • (⊤ : Submodule A D.T)
  have hJ_eq : (J : Set D.T) = ((maximalIdeal A).map f : Set D.T) := by
    change ((maximalIdeal A • (⊤ : Submodule A D.T) : Submodule A D.T) : Set D.T) = _
    rw [Ideal.smul_top_eq_map]; rfl
  have _ : Module.Finite A (D.T ⧸ J) := by
    let φ : (S → A) →ₗ[A] (D.T ⧸ J) :=
      { toFun := fun c ↦ Submodule.Quotient.mk (∑ y : S, f (c y) * y.1)
        map_add' := fun c₁ c₂ ↦ by
          simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib,
            Submodule.Quotient.mk_add]
        map_smul' := fun a c ↦ by
          simp_rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]; rfl }
    refine Module.Finite.of_surjective φ fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨c, hc⟩ := hS x
    refine ⟨fun y ↦ c y.1, ?_⟩
    change Submodule.Quotient.mk (∑ y : S, f (c y.1) * y.1) = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq, Finset.sum_coe_sort S (fun y ↦ f (c y) * y)]
    have hmem' : -(x - ∑ y ∈ S, f (c y) * y) ∈ (maximalIdeal A).map f :=
      Submodule.neg_mem _ (hN hc)
    rw [neg_sub] at hmem'
    exact (Set.ext_iff.mp hJ_eq _).mpr hmem'
  exact Module.Finite.of_finite_quotient_smul_top (maximalIdeal A) D.T

/-- Without assuming `formalRingQ0LatAdicLiftHom D.ψ` is an equivalence, the extension of
`ker D.evalStalkHom` to `Ô_{Y, D.c}` equals `(FormalRingQ0Lat.augIdeal O').comap f`. -/
theorem evalStalkHom_ker_map_completion_eq_of_chart (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥) :
    let R_c := Y.presheaf.stalk D.c
    let A := AdicCompletion (maximalIdeal R_c) R_c
    let ι_c : R_c →+* A := algebraMap R_c A
    (RingHom.ker D.evalStalkHom).map ι_c =
      (FormalRingQ0Lat.augIdeal O').comap (formalRingQ0LatAdicLiftHom D.ψ) := by
  intro R_c A ι_c
  let f : A →+* D.T := formalRingQ0LatAdicLiftHom D.ψ
  let _ : IsLocalRing D.T := isLocalRing_formalRingQ0Lat
  have _ : IsNoetherianRing D.T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
  have _ : IsNoetherianRing A := inferInstance
  have _ : IsLocalRing A := TauCeti.AdicCompletion.isLocalRing_of_le le_rfl (IsNoetherian.noetherian _)
  have hmax_hat : maximalIdeal A = (maximalIdeal R_c).map ι_c :=
    TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl (IsNoetherian.noetherian _)
  have hmax_le : (maximalIdeal A).map f ≤ maximalIdeal D.T := by
    rw [hmax_hat, Ideal.map_map]
    refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_
    rw [Ideal.mem_comap, RingHom.comp_apply,
      show ι_c r = AdicCompletion.of (maximalIdeal R_c) R_c r from rfl,
      formalRingQ0LatAdicLiftHom_of]
    exact (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hr (D.instLocal.map_nonunit r hu)
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_
    rw [Ideal.mem_comap]
    change f (AdicCompletion.of (maximalIdeal R_c) R_c r) ∈ FormalRingQ0Lat.augIdeal O'
    rw [formalRingQ0LatAdicLiftHom_of]
    exact RingHom.mem_ker.mp hr
  · intro x hx
    let K := (RingHom.ker D.evalStalkHom).map ι_c
    let M := A ⧸ K
    have _ : Module.Finite A M := Module.Finite.of_surjective
      ((Submodule.mkQ K).restrictScalars A) Ideal.Quotient.mk_surjective
    have hq_zero : Ideal.Quotient.mk K x = 0 := by
      refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)).mpr fun n ↦ ?_
      obtain ⟨r, hr⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
        (IsNoetherian.noetherian (maximalIdeal R_c)) n x
      have hxr_pow : x - ι_c r ∈ maximalIdeal A ^ n := by rwa [hmax_hat, ← Ideal.map_pow]
      have he_pow : f x - D.ψ r ∈ maximalIdeal D.T ^ n := by
        have hm := Ideal.mem_map_of_mem f hxr_pow
        rw [Ideal.map_pow, map_sub,
          show ι_c r = AdicCompletion.of (maximalIdeal R_c) R_c r from rfl,
          formalRingQ0LatAdicLiftHom_of] at hm
        exact Ideal.pow_right_mono hmax_le n hm
      have hcc_le : (maximalIdeal D.T).map (FormalRingQ0Lat.constCoeffHom O') ≤ maximalIdeal O' := by
        refine Ideal.map_le_iff_le_comap.mpr fun t ht ↦ ?_
        rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact (mem_maximalIdeal _).mp ht ((isUnit_iff_constCoeff_formalRingQ0Lat t).mpr hu)
      have heval_pow : D.evalStalkHom r ∈ maximalIdeal O' ^ n := by
        have hm := Ideal.mem_map_of_mem (FormalRingQ0Lat.constCoeffHom O') he_pow
        have hle_n : (maximalIdeal D.T ^ n).map (FormalRingQ0Lat.constCoeffHom O') ≤
            maximalIdeal O' ^ n := by
          rw [Ideal.map_pow]; exact Ideal.pow_right_mono hcc_le n
        have hm' : FormalRingQ0Lat.constCoeffHom O' (f x) - D.evalStalkHom r ∈
            maximalIdeal O' ^ n := by
          change FormalRingQ0Lat.constCoeffHom O' (f x) -
            FormalRingQ0Lat.constCoeffHom O' (D.ψ r) ∈ maximalIdeal O' ^ n
          rw [← map_sub]; exact hle_n hm
        have h0 : FormalRingQ0Lat.constCoeffHom O' (f x) = 0 := hx
        rw [h0, zero_sub] at hm'
        simpa using (maximalIdeal O' ^ n).neg_mem hm'
      have _ : IsLocalHom (baseSectionStalkHom D) := isLocalHom_baseSection D
      have hsec_max : (maximalIdeal O').map (baseSectionStalkHom D) ≤ maximalIdeal R_c :=
        Ideal.map_le_iff_le_comap.mpr fun o ho ↦ (mem_maximalIdeal _).mpr fun hu ↦
          (mem_maximalIdeal _).mp ho (isUnit_of_map_unit (baseSectionStalkHom D) o hu)
      have hsec_pow : ι_c (baseSectionStalkHom D (D.evalStalkHom r)) ∈ maximalIdeal A ^ n := by
        have hm : baseSectionStalkHom D (D.evalStalkHom r) ∈ maximalIdeal R_c ^ n := by
          have := Ideal.mem_map_of_mem (baseSectionStalkHom D) heval_pow
          rw [Ideal.map_pow] at this; exact (Ideal.pow_right_mono hsec_max n) this
        have hm2 := Ideal.mem_map_of_mem ι_c hm
        rwa [Ideal.map_pow, ← hmax_hat] at hm2
      have hr_ker : r - baseSectionStalkHom D (D.evalStalkHom r) ∈ RingHom.ker D.evalStalkHom := by
        rw [RingHom.mem_ker, map_sub, evalStalkHom_baseSection, sub_self]
      have hsplit : x = ι_c (r - baseSectionStalkHom D (D.evalStalkHom r)) +
          ((x - ι_c r) + ι_c (baseSectionStalkHom D (D.evalStalkHom r))) := by
        rw [map_sub]; ring
      let w := (x - ι_c r) + ι_c (baseSectionStalkHom D (D.evalStalkHom r))
      have hw : w ∈ maximalIdeal A ^ n := (maximalIdeal A ^ n).add_mem hxr_pow hsec_pow
      have hmk_eq : Ideal.Quotient.mk K x = Ideal.Quotient.mk K w := by
        conv_lhs => rw [hsplit]
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr_ker), zero_add]
      rw [SModEq.zero, hmk_eq, show (Ideal.Quotient.mk K w : M) = w • (1 : M) from
        ((Algebra.smul_def w (1 : M)).trans (mul_one _)).symm]
      exact Submodule.smul_mem_smul hw Submodule.mem_top
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq_zero

end UniquePrimeOverAug

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
