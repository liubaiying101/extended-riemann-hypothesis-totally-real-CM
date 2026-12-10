module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Extending `K_base`-Automorphisms of `ℂ` to Move a Non-Base Algebraic Number (`Constants/FieldAutExt`)

Pure field-theory engine: if `K₀ ≤ K_base ≤ ℂ`, `K₀` is algebraically closed in `K_base`, and
`z₀ ∈ ℂ` is algebraic over `K₀` with `z₀ ∉ K₀`, then there exists `σ : ℂ ≃ₐ[K_base] ℂ` with
`σ z₀ ≠ z₀`.
-/

@[expose] public section

noncomputable section

open Complex Polynomial
open scoped Classical IntermediateField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section FieldAutExt

/-- If `K₀ ≤ K_base ≤ ℂ`, `K₀` is algebraically closed in `K_base`, and `z₀ ∈ ℂ` is algebraic over
`K₀` with `z₀ ∉ K₀`, then there exists `σ : ℂ ≃ₐ[K_base] ℂ` with `σ z₀ ≠ z₀`. -/
theorem exists_sigma_fixing_subfield_ne (K₀ K_base : Subfield ℂ) (hK_le : K₀ ≤ K_base)
    (hK_closed : ∀ x : ℂ, x ∈ K_base → IsAlgebraic K₀ x → x ∈ K₀)
    {z₀ : ℂ} (hz₀_alg : IsAlgebraic K₀ z₀) (hz₀_not : z₀ ∉ K₀) :
    ∃ σ : ℂ ≃ₐ[K_base] ℂ, σ z₀ ≠ z₀ := by
  classical
  let : Algebra K₀ K_base := (Subfield.inclusion hK_le).toAlgebra
  have : IsScalarTower K₀ K_base ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hz₀_int₀ : IsIntegral K₀ z₀ := hz₀_alg.isIntegral
  have hz₀_int : IsIntegral K_base z₀ := hz₀_int₀.tower_top
  -- Show `minpoly K_base z₀` has degree `≥ 2`.
  let f₀ : K₀[X] := minpoly K₀ z₀
  let g : K_base[X] := minpoly K_base z₀
  have hf₀_irr : Irreducible f₀ := minpoly.irreducible hz₀_int₀
  have hg_monic : g.Monic := minpoly.monic hz₀_int
  have hg_irr : Irreducible g := minpoly.irreducible hz₀_int
  have hg_dvd : g ∣ f₀.map (algebraMap K₀ K_base) := by
    refine minpoly.dvd K_base z₀ ?_
    rw [Polynomial.aeval_map_algebraMap, minpoly.aeval]
  have hcoeff_mem (m : ℕ) : ((g.coeff m : K_base) : ℂ) ∈ K₀ := by
    refine hK_closed (g.coeff m : ℂ) (g.coeff m).2 ?_
    let gC : ℂ[X] := g.map (algebraMap K_base ℂ)
    have hsplits : gC.Splits := IsAlgClosed.splits gC
    have hgC_prod : gC = (gC.roots.map fun r ↦ X - C r).prod :=
      hsplits.eq_prod_roots_of_monic (hg_monic.map (algebraMap K_base ℂ))
    have hroot_alg : ∀ r ∈ gC.roots, IsAlgebraic K₀ r := fun r hr ↦ by
      have hr0 : gC.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
      have hdvdC : gC ∣ f₀.map (algebraMap K₀ ℂ) := by
        have h := Polynomial.map_dvd (algebraMap K_base ℂ) hg_dvd
        rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K₀ K_base ℂ] at h
      obtain ⟨s, hs⟩ := hdvdC
      refine ⟨f₀, hf₀_irr.ne_zero, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hs, Polynomial.eval_mul, hr0, zero_mul]
    have hprod_alg : ∀ S : Multiset ℂ, (∀ r ∈ S, IsAlgebraic K₀ r) →
        ∀ j : ℕ, IsAlgebraic K₀ ((S.map fun r ↦ X - C r).prod.coeff j) := by
      intro S
      induction S using Multiset.induction with
      | empty =>
        intro _ j
        simp only [Multiset.map_zero, Multiset.prod_zero]
        by_cases hj : j = 0
        · subst hj; simpa using isAlgebraic_one (R := K₀) (A := ℂ)
        · simp only [Polynomial.coeff_one, hj, ↓reduceIte]; exact isAlgebraic_zero
      | cons a S ih =>
        intro hS j
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coeff_mul]
        have ha : IsAlgebraic K₀ a := hS a (Multiset.mem_cons_self a S)
        have hS' := ih fun r hr ↦ hS r (Multiset.mem_cons_of_mem hr)
        have hlin (t : ℕ) : IsAlgebraic K₀ ((X - C a).coeff t) := by
          rcases t with _ | _ | t
          · simpa using ha.neg
          · simpa using isAlgebraic_one (R := K₀) (A := ℂ)
          · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
            simp only [show ¬ 1 = t + 1 + 1 by omega, show ¬ t + 1 + 1 = 0 by omega, ↓reduceIte, sub_zero]
            exact isAlgebraic_zero
        refine Finset.sum_induction (p := IsAlgebraic K₀) _ (fun _ _ h₁ h₂ ↦ h₁.add h₂)
          isAlgebraic_zero fun x _ ↦ (hlin x.1).mul (hS' x.2)
    have hcm : (g.coeff m : ℂ) = gC.coeff m := (Polynomial.coeff_map (algebraMap K_base ℂ) m).symm
    rw [hcm, hgC_prod]
    exact hprod_alg _ hroot_alg m
  let g₀ : K₀[X] := ∑ m ∈ g.support, Polynomial.monomial m ⟨(g.coeff m : ℂ), hcoeff_mem m⟩
  have hg₀_map : g₀.map (algebraMap K₀ K_base) = g := by
    ext m
    simp only [g₀, Polynomial.map_sum, Polynomial.map_monomial]
    rw [show (∑ x ∈ g.support, Polynomial.monomial x (algebraMap K₀ K_base ⟨(g.coeff x : ℂ), hcoeff_mem x⟩)).coeff m =
        ∑ x ∈ g.support, (Polynomial.monomial x (algebraMap K₀ K_base ⟨(g.coeff x : ℂ), hcoeff_mem x⟩)).coeff m from
      map_sum (Polynomial.lcoeff K_base m) _ _]
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hm : m ∈ g.support
    · rw [Finset.sum_eq_single m (fun b _ hbm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hbm)
        (fun h ↦ absurd hm h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rfl
    · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun (h : b = m) ↦ absurd (h ▸ hb) hm]
      simp [Polynomial.notMem_support_iff.mp hm]
  have hf₀_dvd_g₀ : f₀ ∣ g₀ := by
    refine minpoly.dvd K₀ z₀ ?_
    have h1 : Polynomial.aeval z₀ (g₀.map (algebraMap K₀ K_base)) = 0 := by
      rw [hg₀_map]; exact minpoly.aeval K_base z₀
    rwa [Polynomial.aeval_map_algebraMap] at h1
  have hg_deg_ge2 : 2 ≤ g.natDegree := by
    have hf₀_ge2 : 2 ≤ f₀.natDegree := by
      have hpos : 0 < f₀.natDegree := minpoly.natDegree_pos hz₀_int₀
      by_contra hlt
      have hdeg1 : f₀.natDegree = 1 := by omega
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
      have h1 : f₀.coeff 1 = 1 := by rw [← hdeg1]; exact minpoly.monic hz₀_int₀
      rw [h1, map_one, one_mul] at hlin
      have hev := minpoly.aeval K₀ z₀
      change Polynomial.aeval z₀ f₀ = 0 at hev
      rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hev
      have hz_eq : z₀ = -((f₀.coeff 0 : K₀) : ℂ) := eq_neg_of_add_eq_zero_left hev
      exact hz₀_not (hz_eq ▸ K₀.neg_mem (f₀.coeff 0).2)
    have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ hg_irr.ne_zero (by rw [← hg₀_map, h0, Polynomial.map_zero])
    have hle := Polynomial.natDegree_le_of_dvd hf₀_dvd_g₀ hg₀_ne
    have hinj : Function.Injective (algebraMap K₀ K_base) := fun a b h ↦
      Subtype.ext (congrArg (fun x : K_base ↦ (x : ℂ)) h)
    have hdeg_eq : g.natDegree = g₀.natDegree := by
      rw [← hg₀_map]; exact Polynomial.natDegree_map_eq_of_injective hinj g₀
    omega
  -- `g` is separable over `K_base` (`CharZero`), so it has a second root `z₁ ≠ z₀` in `ℂ`.
  let gC : ℂ[X] := g.map (algebraMap K_base ℂ)
  have hgC_sep : gC.Separable := hg_irr.separable.map
  have hnodup : gC.roots.Nodup := Polynomial.nodup_roots hgC_sep
  have hcard : gC.roots.card = g.natDegree := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits gC),
      Polynomial.natDegree_map_eq_of_injective (algebraMap K_base ℂ).injective]
  have hz₀_root : z₀ ∈ gC.roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero hg_irr.ne_zero), Polynomial.IsRoot,
      ← Polynomial.eval₂_eq_eval_map]
    exact minpoly.aeval K_base z₀
  obtain ⟨z₁, hz₁_root, hz₁_ne⟩ : ∃ z₁ ∈ gC.roots, z₁ ≠ z₀ := by
    by_contra hnone
    push Not at hnone
    have hsub : gC.roots.toFinset ⊆ {z₀} := fun r hr ↦
      Finset.mem_singleton.mpr (hnone r (Multiset.mem_toFinset.mp hr))
    have hcard_le : gC.roots.toFinset.card ≤ 1 := Finset.card_le_card hsub
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard] at hcard_le
    omega
  have hz₁_eval : Polynomial.aeval z₁ g = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact Polynomial.isRoot_of_mem_roots hz₁_root
  have hg_z₁ : minpoly K_base z₁ = g :=
    (minpoly.eq_of_irreducible_of_monic hg_irr hz₁_eval hg_monic).symm
  have hz₁_int : IsIntegral K_base z₁ := ⟨g, hg_monic, hz₁_eval⟩
  -- Build `e_z : K_base⟮z₀⟯ ≃ₐ[K_base] K_base⟮z₁⟯` via `PowerBasis.equivOfMinpoly`.
  let pb₀ := IntermediateField.adjoin.powerBasis hz₀_int
  let pb₁ := IntermediateField.adjoin.powerBasis hz₁_int
  have hmin_eq : minpoly K_base pb₀.gen = minpoly K_base pb₁.gen := by
    have h0 : minpoly K_base pb₀.gen = g := by
      refine (minpoly.eq_of_irreducible_of_monic hg_irr ?_ hg_monic).symm
      apply (K_base⟮z₀⟯).val.injective
      change (K_base⟮z₀⟯).val (Polynomial.aeval pb₀.gen g) = (K_base⟮z₀⟯).val 0
      rw [map_zero, ← Polynomial.aeval_algHom_apply (K_base⟮z₀⟯).val]
      exact minpoly.aeval K_base z₀
    have h1 : minpoly K_base pb₁.gen = g := by
      refine (minpoly.eq_of_irreducible_of_monic hg_irr ?_ hg_monic).symm
      apply (K_base⟮z₁⟯).val.injective
      change (K_base⟮z₁⟯).val (Polynomial.aeval pb₁.gen g) = (K_base⟮z₁⟯).val 0
      rw [map_zero, ← Polynomial.aeval_algHom_apply (K_base⟮z₁⟯).val]
      exact hz₁_eval
    rw [h0, h1]
  let e_z : K_base⟮z₀⟯ ≃ₐ[K_base] K_base⟮z₁⟯ := pb₀.equivOfMinpoly pb₁ hmin_eq
  have hez_z₀ : (e_z ⟨z₀, IntermediateField.mem_adjoin_simple_self K_base z₀⟩ : ℂ) = z₁ :=
    congrArg Subtype.val (pb₀.equivOfMinpoly_gen pb₁ hmin_eq)
  -- Step 1: extend `e_z` to the subfield `E_alg` of all elements of `ℂ` algebraic over `K_base`.
  let L₀ : Subfield ℂ := (K_base⟮z₀⟯).toSubfield
  let L₁ : Subfield ℂ := (K_base⟮z₁⟯).toSubfield
  let E_alg : Subfield ℂ :=
    { carrier := {x : ℂ | IsAlgebraic K_base x}
      mul_mem' := fun ha hb ↦ ha.mul hb
      one_mem' := isAlgebraic_one
      add_mem' := fun ha hb ↦ ha.add hb
      zero_mem' := isAlgebraic_zero
      neg_mem' := fun ha ↦ ha.neg
      inv_mem' := fun {x} hx ↦ hx.inv }
  have hKB_le_E : K_base ≤ E_alg := fun x hx ↦
    (isAlgebraic_algebraMap (⟨x, hx⟩ : K_base))
  let : Algebra K_base E_alg := (Subfield.inclusion hKB_le_E).toAlgebra
  have hE_alg_closed : IsAlgClosed E_alg := by
    refine IsAlgClosed.of_exists_root E_alg fun p hp_monic hp_irr ↦ ?_
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map (algebraMap E_alg ℂ))
      (by rw [Polynomial.degree_map_eq_of_injective (algebraMap E_alg ℂ).injective]; exact hp_irr.degree_pos.ne')
    have hr_int_E : IsIntegral E_alg r := ⟨p, hp_monic, by rwa [Polynomial.eval₂_eq_eval_map]⟩
    have : IsScalarTower K_base E_alg ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hE_int : Algebra.IsIntegral K_base E_alg := ⟨fun x ↦
      ((isAlgebraic_algebraMap_iff (algebraMap E_alg ℂ).injective).mp x.2).isIntegral⟩
    have hr_mem : r ∈ E_alg := (isIntegral_trans (A := E_alg) r hr_int_E).isAlgebraic
    refine ⟨⟨r, hr_mem⟩, (algebraMap E_alg ℂ).injective ?_⟩
    rw [map_zero, ← Polynomial.eval_map_apply]; exact hr
  have hL0_le : L₀ ≤ E_alg := fun x hx ↦ by
    have : FiniteDimensional K_base (K_base⟮z₀⟯) :=
      IntermediateField.adjoin.finiteDimensional hz₀_int
    have h1 := (Algebra.IsAlgebraic.of_finite K_base (K_base⟮z₀⟯)).isAlgebraic ⟨x, hx⟩
    exact h1.algHom (K_base⟮z₀⟯).val
  have hL1_le : L₁ ≤ E_alg := fun x hx ↦ by
    have : FiniteDimensional K_base (K_base⟮z₁⟯) :=
      IntermediateField.adjoin.finiteDimensional hz₁_int
    have h1 := (Algebra.IsAlgebraic.of_finite K_base (K_base⟮z₁⟯)).isAlgebraic ⟨x, hx⟩
    exact h1.algHom (K_base⟮z₁⟯).val
  let : Algebra K_base L₀ := (Subfield.inclusion fun x hx ↦ (K_base⟮z₀⟯).algebraMap_mem ⟨x, hx⟩).toAlgebra
  let : Algebra K_base L₁ := (Subfield.inclusion fun x hx ↦ (K_base⟮z₁⟯).algebraMap_mem ⟨x, hx⟩).toAlgebra
  let : Algebra L₀ E_alg := (Subfield.inclusion hL0_le).toAlgebra
  let : Algebra L₁ E_alg := (Subfield.inclusion hL1_le).toAlgebra
  have hE_alg_L0 : Algebra.IsAlgebraic L₀ E_alg := ⟨fun x ↦ by
    have : IsScalarTower K_base L₀ E_alg := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hxK : IsAlgebraic K_base x := by
      have : IsScalarTower K_base E_alg ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      exact (isAlgebraic_algebraMap_iff (algebraMap E_alg ℂ).injective).mp x.2
    exact hxK.tower_top L₀⟩
  have hE_alg_L1 : Algebra.IsAlgebraic L₁ E_alg := ⟨fun x ↦ by
    have : IsScalarTower K_base L₁ E_alg := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hxK : IsAlgebraic K_base x := by
      have : IsScalarTower K_base E_alg ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      exact (isAlgebraic_algebraMap_iff (algebraMap E_alg ℂ).injective).mp x.2
    exact hxK.tower_top L₁⟩
  have : IsAlgClosure L₀ E_alg := ⟨hE_alg_closed, hE_alg_L0⟩
  have : IsAlgClosure L₁ E_alg := ⟨hE_alg_closed, hE_alg_L1⟩
  let e_alg_ring : E_alg ≃+* E_alg := IsAlgClosure.equivOfEquiv E_alg E_alg e_z.toRingEquiv
  have he_alg_L0 (x : L₀) : e_alg_ring ⟨x.1, hL0_le x.2⟩ = ⟨(e_z x).1, hL1_le (e_z x).2⟩ :=
    IsAlgClosure.equivOfEquiv_algebraMap E_alg E_alg e_z.toRingEquiv x
  -- Step 2: extend `e_alg_ring` across a transcendence basis of `ℂ / E_alg` to `ℂ ≃ₐ[K_base] ℂ`.
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis E_alg ℂ
  let A_sub : Subalgebra E_alg ℂ := Algebra.adjoin E_alg (Set.range ((↑) : t → ℂ))
  let e_poly : MvPolynomial t E_alg ≃ₐ[E_alg] A_sub := ht.1.aevalEquiv
  let L_tr : IntermediateField E_alg ℂ := IntermediateField.adjoin E_alg (Set.range ((↑) : t → ℂ))
  have hA_le_L : A_sub ≤ L_tr.toSubalgebra := by
    rw [Algebra.adjoin_le_iff]; exact IntermediateField.subset_adjoin E_alg _
  let iAL : A_sub →+* L_tr := (Subalgebra.inclusion hA_le_L).toRingHom
  let : Algebra A_sub L_tr := iAL.toAlgebra
  have hfrac : IsFractionRing A_sub L_tr := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ((map_ne_zero_iff iAL (Subalgebra.inclusion_injective hA_le_L)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp x.2)).isUnit
    · intro z
      let liftHom : FractionRing A_sub →+* ℂ :=
        IsLocalization.lift (M := nonZeroDivisors A_sub) (g := A_sub.val.toRingHom) fun y ↦ by
          have hy : (y : A_sub) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
          exact (show ((y : A_sub) : ℂ) ≠ 0 from fun h0 ↦ hy (Subtype.ext h0)).isUnit
      let F_img : IntermediateField E_alg ℂ :=
        { liftHom.fieldRange with
          algebraMap_mem' := fun c ↦
            ⟨algebraMap A_sub (FractionRing A_sub) ⟨algebraMap E_alg ℂ c, A_sub.algebraMap_mem c⟩,
              by simp [liftHom]⟩ }
      have hz_mem : (z : ℂ) ∈ liftHom.fieldRange := by
        have hle : L_tr ≤ F_img := by
          rw [IntermediateField.adjoin_le_iff]
          rintro _ ⟨y, rfl⟩
          exact ⟨algebraMap A_sub (FractionRing A_sub)
            ⟨y.1, Algebra.subset_adjoin (Set.mem_range_self y)⟩, by simp [liftHom]⟩
        exact hle z.2
      obtain ⟨q, hq⟩ := hz_mem
      obtain ⟨⟨a', ⟨b', hb'⟩⟩, hq'⟩ := IsLocalization.surj (nonZeroDivisors A_sub) q
      refine ⟨(a', ⟨b', hb'⟩), Subtype.ext ?_⟩
      have h1 := congrArg liftHom hq'
      simp only [map_mul, liftHom, IsLocalization.lift_eq, Subalgebra.coe_val,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
      change (z : ℂ) * (b' : ℂ) = (a' : ℂ)
      rw [← hq]; exact h1
    · intro x y hxy
      exact ⟨1, by simpa using Subalgebra.inclusion_injective hA_le_L hxy⟩
  have : IsAlgClosure L_tr ℂ := ⟨inferInstance, ht.isAlgebraic_field⟩
  let e_mv : MvPolynomial t E_alg ≃+* MvPolynomial t E_alg := MvPolynomial.mapEquiv t e_alg_ring
  let e_A : A_sub ≃+* A_sub := (e_poly.symm.toRingEquiv.trans e_mv).trans e_poly.toRingEquiv
  let e_L_ring : L_tr ≃+* L_tr :=
    IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors A_sub)
      (T := nonZeroDivisors A_sub) L_tr L_tr e_A (by
        ext y
        simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
        exact ⟨fun ⟨a, ha, hay⟩ ↦ by
            subst hay; exact (map_ne_zero_iff e_A e_A.injective).mpr ha,
          fun hy ↦ ⟨e_A.symm y, (map_ne_zero_iff e_A.symm e_A.symm.injective).mpr hy,
            e_A.apply_symm_apply y⟩⟩)
  let σ_ring : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ e_L_ring
  have hσ_E (c : E_alg) : σ_ring (c : ℂ) = (e_alg_ring c : ℂ) := by
    have h1 := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e_L_ring
      (algebraMap A_sub L_tr (algebraMap E_alg A_sub c))
    have h2 : e_L_ring (algebraMap A_sub L_tr (algebraMap E_alg A_sub c)) =
        algebraMap A_sub L_tr (e_A (algebraMap E_alg A_sub c)) :=
      IsLocalization.ringEquivOfRingEquiv_eq _ _
    have h3 : e_A (algebraMap E_alg A_sub c) = algebraMap E_alg A_sub (e_alg_ring c) := by
      change e_poly (e_mv (e_poly.symm (algebraMap E_alg A_sub c))) = _
      rw [AlgEquiv.commutes]
      change e_poly (MvPolynomial.map e_alg_ring.toRingHom (MvPolynomial.C c)) = _
      rw [MvPolynomial.map_C]
      exact AlgEquiv.commutes e_poly (e_alg_ring c)
    change σ_ring (algebraMap L_tr ℂ (algebraMap A_sub L_tr (algebraMap E_alg A_sub c))) =
      algebraMap L_tr ℂ (algebraMap A_sub L_tr (algebraMap E_alg A_sub (e_alg_ring c)))
    rw [show σ_ring = IsAlgClosure.equivOfEquiv ℂ ℂ e_L_ring from rfl, h1, h2, h3]
  let σ : ℂ ≃ₐ[K_base] ℂ :=
    { σ_ring with
      commutes' := fun c ↦ by
        have h1 := hσ_E ⟨c.1, hKB_le_E c.2⟩
        have h2 := he_alg_L0 ⟨c.1, (K_base⟮z₀⟯).algebraMap_mem c⟩
        have h3 : e_z ⟨c.1, (K_base⟮z₀⟯).algebraMap_mem c⟩ =
            ⟨c.1, (K_base⟮z₁⟯).algebraMap_mem c⟩ := AlgEquiv.commutes e_z c
        rw [h3] at h2
        change σ_ring c.1 = c.1
        rw [h1]
        exact congrArg Subtype.val h2 }
  refine ⟨σ, ?_⟩
  change σ_ring z₀ ≠ z₀
  have h1 := hσ_E ⟨z₀, hz₀_int.isAlgebraic⟩
  have h2 := he_alg_L0 ⟨z₀, IntermediateField.mem_adjoin_simple_self K_base z₀⟩
  rw [h1, congrArg Subtype.val h2, hez_z₀]
  exact hz₁_ne

end FieldAutExt

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
