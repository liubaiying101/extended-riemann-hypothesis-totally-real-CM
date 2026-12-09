module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Tactic.Continuity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Complex field automorphisms and rational bases of `Aut(ℂ)`-invariant subspaces

Proves two field-theoretic / linear-algebraic facts used for rational descent of cusp forms:
* `exists_ringHom_complex_ne`: every `x ∈ ℂ \ ℚ` is moved by some ring homomorphism `σ : ℂ →+* ℂ`.
* `exists_rat_basis_of_ringHom_invariant`: every subspace `W ≤ (Fin m → ℂ)` preserved
  coordinatewise by all `σ : ℂ →+* ℂ` is spanned over `ℂ` by vectors in `W` with `ℚ`-entries.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace Lib.HilbertModularForms

/-- Every complex number outside `ℚ` is moved by some ring homomorphism `σ : ℂ →+* ℂ`. -/
theorem exists_ringHom_complex_ne {x : ℂ} (hx : x ∉ Set.range (algebraMap ℚ ℂ)) :
    ∃ σ : ℂ →+* ℂ, σ x ≠ x := by
  classical
  by_cases halg : IsAlgebraic ℚ x
  · have hx_int : IsIntegral ℚ x := halg.isIntegral
    let p : ℚ[X] := minpoly ℚ x
    have hp_irr : Irreducible p := minpoly.irreducible hx_int
    have hp_mon : p.Monic := minpoly.monic hx_int
    have hp_deg : 1 < p.natDegree := by
      by_contra hle; push Not at hle
      have hpos : 0 < p.natDegree := hp_irr.natDegree_pos
      have hdeg1 : p.natDegree = 1 := by omega
      have hc1 : p.coeff 1 = 1 := by rw [← hdeg1]; exact hp_mon.leadingCoeff
      have hp_eq : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
        conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hle]
        rw [hc1, map_one, one_mul]
      have h0 : Polynomial.aeval x p = 0 := minpoly.aeval ℚ x
      rw [hp_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
      exact hx ⟨-p.coeff 0, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h0).symm⟩
    have hcard : Fintype.card (p.rootSet ℂ) = p.natDegree :=
      Polynomial.card_rootSet_eq_natDegree hp_irr.separable (IsAlgClosed.splits _)
    have hex_y : ∃ y : ℂ, y ∈ p.rootSet ℂ ∧ y ≠ x := by
      by_contra! hall
      have hsub : Subsingleton (p.rootSet ℂ) :=
        ⟨fun a b ↦ Subtype.ext ((hall a.1 a.2).trans (hall b.1 b.2).symm)⟩
      have hle1 : Fintype.card (p.rootSet ℂ) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨y, hy_mem, hy_ne⟩ := hex_y
    have hy_aeval : Polynomial.aeval y p = 0 := (Polynomial.mem_rootSet_of_ne hp_mon.ne_zero).mp hy_mem
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {x}
    have hxK : x ∈ K := IntermediateField.subset_adjoin ℚ {x} (Set.mem_singleton x)
    let pb := IntermediateField.adjoin.powerBasis hx_int
    have hpb_min : minpoly ℚ pb.gen = p := by
      rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
    let φ₀ : K →ₐ[ℚ] ℂ := pb.lift y (by rw [hpb_min]; exact hy_aeval)
    have hφ₀_x : φ₀ ⟨x, hxK⟩ = y :=
      (congrArg φ₀ (IntermediateField.adjoin.powerBasis_gen hx_int).symm).trans
        (pb.lift_gen y (by rw [hpb_min]; exact hy_aeval))
    let K' : IntermediateField ℚ ℂ := φ₀.fieldRange
    let eK : K ≃+* K' := (AlgEquiv.ofInjectiveField φ₀).toRingEquiv
    have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hx_int
    have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
    have : FiniteDimensional ℚ K' :=
      LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField φ₀).toLinearEquiv
    have : Algebra.IsAlgebraic ℚ K' := Algebra.IsAlgebraic.of_finite ℚ K'
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
    have htK_ind : AlgebraicIndependent K ((↑) : t → ℂ) := ht.1.extendScalars (S := K)
    have htK'_ind : AlgebraicIndependent K' ((↑) : t → ℂ) := ht.1.extendScalars (S := K')
    have htb_of : ∀ (L : IntermediateField ℚ ℂ), AlgebraicIndependent L ((↑) : t → ℂ) →
        IsTranscendenceBasis L ((↑) : t → ℂ) := fun L hind ↦ by
      rw [hind.isTranscendenceBasis_iff_isAlgebraic]
      refine ⟨fun z ↦ ?_⟩
      obtain ⟨q, hq0, hqz⟩ := ht.isAlgebraic.isAlgebraic z
      have hle : Algebra.adjoin ℚ (Set.range ((↑) : t → ℂ)) ≤
          (Algebra.adjoin L (Set.range ((↑) : t → ℂ))).restrictScalars ℚ := by
        rw [Algebra.adjoin_le_iff]; exact Algebra.subset_adjoin
      let inc : Algebra.adjoin ℚ (Set.range ((↑) : t → ℂ)) →+*
          Algebra.adjoin L (Set.range ((↑) : t → ℂ)) := (Subalgebra.inclusion hle).toRingHom
      have hinc_inj : Function.Injective inc := Subalgebra.inclusion_injective hle
      refine ⟨q.map inc, Polynomial.map_ne_zero_iff hinc_inj |>.mpr hq0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hqz
    let := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : t → ℂ) (htb_of K htK_ind)
    let := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : t → ℂ) (htb_of K' htK'_ind)
    let e : Algebra.adjoin K (Set.range ((↑) : t → ℂ)) ≃+*
        Algebra.adjoin K' (Set.range ((↑) : t → ℂ)) :=
      htK_ind.aevalEquiv.symm.toRingEquiv.trans
        ((MvPolynomial.mapEquiv t eK).trans htK'_ind.aevalEquiv.toRingEquiv)
    let σ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ e
    refine ⟨σ.toRingHom, ?_⟩
    have hx_eq : x = algebraMap (Algebra.adjoin K (Set.range ((↑) : t → ℂ))) ℂ
        (htK_ind.aevalEquiv (MvPolynomial.C (⟨x, hxK⟩ : K))) := by
      change x = MvPolynomial.aeval ((↑) : t → ℂ) (MvPolynomial.C (⟨x, hxK⟩ : K))
      simp
    have hσx : σ x = y := by
      conv_lhs => rw [hx_eq]
      rw [IsAlgClosure.equivOfEquiv_algebraMap]
      simp only [e, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.symm_apply_apply]
      rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
      change MvPolynomial.aeval ((↑) : t → ℂ) (MvPolynomial.C (eK ⟨x, hxK⟩)) = y
      rw [MvPolynomial.aeval_C]
      exact hφ₀_x
    change σ x ≠ x
    exact hσx.symm ▸ hy_ne
  · have hx_tr : Transcendental ℚ x := halg
    have hx0 : x ≠ 0 := fun h0 ↦ hx ⟨0, by simp [h0]⟩
    have hsing : AlgebraicIndependent ℚ ((↑) : ({x} : Set ℂ) → ℂ) := by
      let : Unique ({x} : Set ℂ) := Set.uniqueSingleton x
      have h1 : AlgebraicIndependent ℚ (fun _ : ({x} : Set ℂ) ↦ x) :=
        algebraicIndependent_unique_type_iff.mpr hx_tr
      have heq : ((↑) : ({x} : Set ℂ) → ℂ) = fun _ ↦ x :=
        funext fun ⟨_, hz⟩ ↦ Set.mem_singleton_iff.mp hz
      exact heq ▸ h1
    obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset (R := ℚ) hsing
    let := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : s → ℂ) hs
    let φ : MvPolynomial s ℚ →ₐ[ℚ] MvPolynomial s ℚ :=
      MvPolynomial.aeval fun z : s ↦ if z.1 = x then -MvPolynomial.X z else MvPolynomial.X z
    have hφ2 : φ.comp φ = AlgHom.id ℚ (MvPolynomial s ℚ) := by
      apply MvPolynomial.algHom_ext; intro z
      simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, MvPolynomial.aeval_X]
      split_ifs <;> simp [*]
    let eMv : MvPolynomial s ℚ ≃ₐ[ℚ] MvPolynomial s ℚ := AlgEquiv.ofAlgHom φ φ hφ2 hφ2
    let e : Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ)) ≃+*
        Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ)) :=
      (hs.1.aevalEquiv.symm.trans (eMv.trans hs.1.aevalEquiv)).toRingEquiv
    let σ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ e
    refine ⟨σ.toRingHom, ?_⟩
    let xs : s := ⟨x, hxs (Set.mem_singleton x)⟩
    have hx_eq : x = algebraMap (Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ))) ℂ
        (hs.1.aevalEquiv (MvPolynomial.X xs)) := by
      change x = MvPolynomial.aeval ((↑) : s → ℂ) (MvPolynomial.X xs)
      simp [xs]
    have hσx : σ x = -x := by
      conv_lhs => rw [hx_eq]
      rw [IsAlgClosure.equivOfEquiv_algebraMap]
      simp only [e, AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
        eMv, AlgEquiv.ofAlgHom_apply, φ, MvPolynomial.aeval_X, xs, ↓reduceIte, map_neg]
      change -(MvPolynomial.aeval ((↑) : s → ℂ) (MvPolynomial.X xs)) = -x
      simp [xs]
    change σ x ≠ x
    rw [hσx]
    intro hneg; exact hx0 (by linear_combination -hneg / 2)

/-- Any subspace `W ≤ (Fin m → ℂ)` preserved coordinatewise by all ring homomorphisms `ℂ →+* ℂ`
is spanned over `ℂ` by vectors in `W` with rational entries. -/
theorem exists_rat_basis_of_ringHom_invariant {m : ℕ} (W : Submodule ℂ (Fin m → ℂ))
    (hW : ∀ (σ : ℂ →+* ℂ) (w : Fin m → ℂ), w ∈ W → σ ∘ w ∈ W) :
    ∃ (S : Finset (Fin m)) (v : S → (Fin m → ℚ)),
      (∀ s, (fun i ↦ (v s i : ℂ)) ∈ W) ∧
      W ≤ Submodule.span ℂ (Set.range fun s : S ↦ fun i : Fin m ↦ (v s i : ℂ)) := by
  classical
  let res (T : Finset (Fin m)) : W →ₗ[ℂ] (T → ℂ) :=
    { toFun := fun w t ↦ w.1 t.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let good : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun T ↦ Function.Surjective (res T)
  have hne : good.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y ↦
    ⟨0, funext fun ⟨_, h⟩ ↦ absurd h (Finset.notMem_empty _)⟩⟩⟩
  obtain ⟨S, hSgood, hSmax⟩ := good.exists_max_image Finset.card hne
  have hSsurj : Function.Surjective (res S) := (Finset.mem_filter.mp hSgood).2
  have hSinj : Function.Injective (res S) := by
    rw [injective_iff_map_eq_zero]
    intro w hw; by_contra hw0
    have hw1 : w.1 ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, w.1 i₀ ≠ 0 := Function.ne_iff.mp hw1
    have hi₀_notS : i₀ ∉ S := fun hmem ↦ hi₀ (congrFun hw ⟨i₀, hmem⟩)
    have hsurj' : Function.Surjective (res (insert i₀ S)) := fun y ↦ by
      obtain ⟨u, hu⟩ := hSsurj (fun s : S ↦ y ⟨s.1, Finset.mem_insert_of_mem s.2⟩)
      refine ⟨u + ((y ⟨i₀, Finset.mem_insert_self i₀ S⟩ - u.1 i₀) / w.1 i₀) • w, funext fun t ↦ ?_⟩
      rcases Finset.mem_insert.mp t.2 with ht | ht
      · have hteq : t = ⟨i₀, Finset.mem_insert_self i₀ S⟩ := Subtype.ext ht
        subst hteq
        simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Submodule.coe_smul_of_tower,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi₀, add_sub_cancel]
      · have hw_t : w.1 t.1 = 0 := congrFun hw ⟨t.1, ht⟩
        have hu_t : u.1 t.1 = y ⟨t.1, Finset.mem_insert_of_mem ht⟩ := congrFun hu ⟨t.1, ht⟩
        simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Submodule.coe_smul_of_tower,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw_t, mul_zero, add_zero, hu_t]
    have hcard_le := hSmax (insert i₀ S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurj'⟩)
    rw [Finset.card_insert_of_notMem hi₀_notS] at hcard_le
    omega
  let eS : W ≃ₗ[ℂ] (S → ℂ) := LinearEquiv.ofBijective (res S) ⟨hSinj, hSsurj⟩
  let ws (s : S) : W := eS.symm (Pi.single s (1 : ℂ))
  have hws_apply : ∀ (s t : S), (ws s).1 t.1 = (Pi.single s (1 : ℂ) : S → ℂ) t := fun s t ↦
    congrFun (eS.apply_symm_apply (Pi.single s (1 : ℂ))) t
  have hws_rat : ∀ (s : S) (i : Fin m), (ws s).1 i ∈ Set.range (algebraMap ℚ ℂ) := fun s i ↦ by
    by_contra hnot
    obtain ⟨σ, hσ⟩ := exists_ringHom_complex_ne hnot
    let w' : W := ⟨σ ∘ (ws s).1, hW σ (ws s).1 (ws s).2⟩
    have heq : eS w' = eS (ws s) := funext fun t ↦ by
      change σ ((ws s).1 t.1) = (ws s).1 t.1
      rw [hws_apply s t]
      by_cases hts : t = s
      · subst hts; simp
      · simp [Pi.single_eq_of_ne hts]
    exact hσ (congrFun (congrArg Subtype.val (eS.injective heq)) i)
  choose v hv using hws_rat
  refine ⟨S, v, fun s ↦ ?_, fun w hw ↦ ?_⟩
  · have : (fun i ↦ (v s i : ℂ)) = (ws s).1 := funext fun i ↦ hv s i
    rw [this]; exact (ws s).2
  · have hdecomp : (⟨w, hw⟩ : W) = ∑ s : S, w s.1 • ws s := eS.injective <| funext fun t ↦ by
      rw [map_sum, Finset.sum_apply]
      change w t.1 = ∑ s : S, (w s.1 • eS (ws s)) t
      simp_rw [Pi.smul_apply, smul_eq_mul,
        show ∀ s : S, eS (ws s) t = (Pi.single s (1 : ℂ) : S → ℂ) t from fun s ↦ hws_apply s t]
      simp [Pi.single_apply]
    have hw_eq : w = ∑ s : S, w s.1 • (fun i ↦ (v s i : ℂ)) := by
      have h1 := congrArg Subtype.val hdecomp
      rw [Submodule.coe_sum] at h1
      refine h1.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
      rw [Submodule.coe_smul_of_tower]
      congr 1; exact funext fun i ↦ (hv s i).symm
    rw [hw_eq]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

end Lib.HilbertModularForms
