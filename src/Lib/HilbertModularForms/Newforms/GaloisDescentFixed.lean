module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.SetTheory.Cardinal.Order
import Lib.HilbertModularForms.Newforms.GaloisDescentCard
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Tactic.Lemma

/-!
# Fixed field of `Aut(ℂ / K₀)` for countable subfields `K₀ ⊆ ℂ`

Proves `fixed_by_aut_eq`: every complex number fixed by all `K₀`-algebra automorphisms of `ℂ`
lies in `K₀`, handling both algebraic elements (via `AlgebraicClosure K₀` + transcendence-basis
extension) and transcendental elements (via swapping two elements of a transcendence basis).
-/

@[expose] public section

noncomputable section

open scoped Cardinal

namespace Lib.HilbertModularForms

lemma fixed_by_aut_eq {K₀ : Type} [Field K₀] (hK₀ : #K₀ ≤ ℵ₀) [Algebra K₀ ℂ]
    (z : ℂ) (hz : ∀ σ : ℂ ≃ₐ[K₀] ℂ, σ z = z) :
    z ∈ Set.range (algebraMap K₀ ℂ) := by
  classical
  by_contra hz_not
  have : CharZero K₀ := (algebraMap K₀ ℂ).charZero
  have h_lift_Kalg : ∀ (K₁ : Type) [Field K₁] [Algebra K₀ K₁] [Algebra K₁ ℂ]
      [IsScalarTower K₀ K₁ ℂ] [IsAlgClosure K₀ K₁] (σ₁ : K₁ ≃ₐ[K₀] K₁),
      ∃ σ : ℂ ≃ₐ[K₀] ℂ, ∀ x : K₁, σ (algebraMap K₁ ℂ x) = algebraMap K₁ ℂ (σ₁ x) := by
    intro K₁ _ _ _ _ _ σ₁
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K₁ ℂ
    let R₁ := Algebra.adjoin K₁ (Set.range ((↑) : t → ℂ))
    let := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : t → ℂ) ht
    let e_poly : MvPolynomial t K₁ ≃+* MvPolynomial t K₁ :=
      { toFun := MvPolynomial.map σ₁.toRingHom
        invFun := MvPolynomial.map σ₁.symm.toRingHom
        left_inv := fun p ↦ by
          induction p using MvPolynomial.induction_on with
          | C a => simp
          | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
          | mul_X _ _ ih => rw [map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.map_X, ih]
        right_inv := fun p ↦ by
          induction p using MvPolynomial.induction_on with
          | C a => simp
          | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
          | mul_X _ _ ih => rw [map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.map_X, ih]
        map_mul' := map_mul _
        map_add' := map_add _ }
    let e_R₁ : R₁ ≃+* R₁ := ht.1.aevalEquiv.symm.toRingEquiv.trans
      (e_poly.trans ht.1.aevalEquiv.toRingEquiv)
    let σC : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ e_R₁
    refine ⟨{ σC with commutes' := fun a ↦ ?_ }, fun x ↦ ?_⟩
    · have ha : algebraMap K₀ ℂ a = algebraMap R₁ ℂ (algebraMap K₁ R₁ (algebraMap K₀ K₁ a)) := by
        rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      rw [ha]
      change σC (algebraMap R₁ ℂ _) = _
      rw [IsAlgClosure.equivOfEquiv_algebraMap]
      have he : e_R₁ (algebraMap K₁ R₁ (algebraMap K₀ K₁ a)) =
          algebraMap K₁ R₁ (algebraMap K₀ K₁ a) := by
        change ht.1.aevalEquiv (e_poly (ht.1.aevalEquiv.symm (algebraMap K₁ R₁ (algebraMap K₀ K₁ a)))) = _
        have h1 : ht.1.aevalEquiv.symm (algebraMap K₁ R₁ (algebraMap K₀ K₁ a)) =
            MvPolynomial.C (algebraMap K₀ K₁ a) := by
          apply ht.1.aevalEquiv.injective
          rw [ht.1.aevalEquiv.apply_symm_apply]
          exact (ht.1.aevalEquiv.commutes (algebraMap K₀ K₁ a)).symm
        rw [h1]
        have h2 : e_poly (MvPolynomial.C (algebraMap K₀ K₁ a)) = MvPolynomial.C (algebraMap K₀ K₁ a) := by
          simp [e_poly]
        rw [h2]
        exact ht.1.aevalEquiv.commutes (algebraMap K₀ K₁ a)
      rw [he, ← ha]
    · have hx : algebraMap K₁ ℂ x = algebraMap R₁ ℂ (algebraMap K₁ R₁ x) := rfl
      rw [hx]
      change σC (algebraMap R₁ ℂ _) = _
      rw [IsAlgClosure.equivOfEquiv_algebraMap]
      have he : e_R₁ (algebraMap K₁ R₁ x) = algebraMap K₁ R₁ (σ₁ x) := by
        change ht.1.aevalEquiv (e_poly (ht.1.aevalEquiv.symm (algebraMap K₁ R₁ x))) = _
        have h1 : ht.1.aevalEquiv.symm (algebraMap K₁ R₁ x) = MvPolynomial.C x := by
          apply ht.1.aevalEquiv.injective
          rw [ht.1.aevalEquiv.apply_symm_apply]
          exact (ht.1.aevalEquiv.commutes x).symm
        rw [h1]
        have h2 : e_poly (MvPolynomial.C x) = MvPolynomial.C (σ₁ x) := MvPolynomial.map_C _ _
        rw [h2]
        exact ht.1.aevalEquiv.commutes (σ₁ x)
      rw [he]; rfl
  by_cases h_alg : IsAlgebraic K₀ z
  · let K_z := IntermediateField.adjoin K₀ ({z} : Set ℂ)
    have hz_int : IsIntegral K₀ z := h_alg.isIntegral
    have hdeg_ge : 2 ≤ (minpoly K₀ z).natDegree := by
      have hpos := minpoly.natDegree_pos hz_int
      have hne1 : (minpoly K₀ z).natDegree ≠ 1 := fun h1 ↦ by
        let p := minpoly K₀ z
        have hp_mon := minpoly.monic hz_int
        have hlin : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) :=
          Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
        have hc1 : p.coeff 1 = 1 := by
          simpa [p, ← h1] using hp_mon.leadingCoeff
        rw [hc1, map_one, one_mul] at hlin
        have hev := congrArg (Polynomial.aeval z) hlin
        rw [minpoly.aeval, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hev
        exact hz_not ⟨-(p.coeff 0), by
          rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hev.symm).symm⟩
      omega
    have hsep : (minpoly K₀ z).Separable := (minpoly.irreducible hz_int).separable
    have hcard : Fintype.card ((minpoly K₀ z).rootSet ℂ) = (minpoly K₀ z).natDegree :=
      Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
    obtain ⟨z', hz'_root, hz'_ne⟩ : ∃ z' ∈ (minpoly K₀ z).rootSet ℂ, z' ≠ z := by
      by_contra h
      push Not at h
      have hle1 : Fintype.card ((minpoly K₀ z).rootSet ℂ) ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦
          Subtype.ext ((h a.1 a.2).trans (h b.1 b.2).symm)
      omega
    have : FiniteDimensional K₀ K_z := IntermediateField.adjoin.finiteDimensional hz_int
    have : Algebra.IsAlgebraic K₀ K_z := Algebra.IsAlgebraic.of_finite K₀ K_z
    let z_Kz : K_z := ⟨z, IntermediateField.mem_adjoin_simple_self K₀ z⟩
    have hz_Kz_min : minpoly K₀ z_Kz = minpoly K₀ z :=
      (minpoly.algHom_eq (IsScalarTower.toAlgHom K₀ K_z ℂ) (algebraMap K_z ℂ).injective z_Kz).symm
    obtain ⟨ψ_z, hψ_z⟩ : ∃ ψ_z : K_z →ₐ[K₀] ℂ, ψ_z z_Kz = z' := by
      have hmem : z' ∈ Set.range (fun ψ : K_z →ₐ[K₀] ℂ ↦ ψ z_Kz) := by
        rw [Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ z_Kz, hz_Kz_min]
        exact hz'_root
      exact hmem
    let A₀ := AlgebraicClosure K₀
    let emb : A₀ →ₐ[K₀] ℂ := IsAlgClosed.lift
    let : Algebra A₀ ℂ := emb.toRingHom.toAlgebra
    have : IsScalarTower K₀ A₀ ℂ :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (emb.commutes x).symm
    let eA₀ : A₀ ≃ₐ[K₀] emb.fieldRange := AlgEquiv.ofInjectiveField emb
    have hsplit_A₀ : ∀ x : K_z, ((minpoly K₀ x).map (algebraMap K₀ emb.fieldRange)).Splits :=
      fun x ↦ by
        have hs : ((minpoly K₀ x).map (algebraMap K₀ A₀)).Splits := IsAlgClosed.splits _
        have hmap : (minpoly K₀ x).map (algebraMap K₀ emb.fieldRange) =
            ((minpoly K₀ x).map (algebraMap K₀ A₀)).map eA₀.toRingHom := by
          rw [Polynomial.map_map]
          congr 1
          exact RingHom.ext fun a ↦ (eA₀.commutes a).symm
        rw [hmap]
        exact hs.map eA₀.toRingHom
    let fac := IntermediateField.algHomEquivAlgHomOfSplits ℂ emb.fieldRange hsplit_A₀
    let ι₁ : K_z →ₐ[K₀] A₀ := eA₀.symm.toAlgHom.comp (fac.symm (K_z.val))
    let ι₂ : K_z →ₐ[K₀] A₀ := eA₀.symm.toAlgHom.comp (fac.symm ψ_z)
    have hι₁_emb : emb (ι₁ z_Kz) = z := by
      have h1 : eA₀ (ι₁ z_Kz) = fac.symm K_z.val z_Kz := eA₀.apply_symm_apply _
      have h2 := IntermediateField.algHomEquivAlgHomOfSplits_apply_apply ℂ emb.fieldRange
        hsplit_A₀ (fac.symm K_z.val) z_Kz
      rw [fac.apply_symm_apply] at h2
      change emb.fieldRange.val (eA₀ (ι₁ z_Kz)) = z
      rw [h1]; exact h2
    have hι₂_emb : emb (ι₂ z_Kz) = z' := by
      have h1 : eA₀ (ι₂ z_Kz) = fac.symm ψ_z z_Kz := eA₀.apply_symm_apply _
      have h2 := IntermediateField.algHomEquivAlgHomOfSplits_apply_apply ℂ emb.fieldRange
        hsplit_A₀ (fac.symm ψ_z) z_Kz
      rw [fac.apply_symm_apply] at h2
      change emb.fieldRange.val (eA₀ (ι₂ z_Kz)) = z'
      rw [h1]; exact h2.trans hψ_z
    have h_iso : ∃ σA₀ : A₀ ≃ₐ[K₀] A₀, ∀ x : K_z, σA₀ (ι₁ x) = ι₂ x := by
      let : Algebra K_z A₀ := ι₁.toRingHom.toAlgebra
      have : IsScalarTower K₀ K_z A₀ :=
        IsScalarTower.of_algebraMap_eq fun x ↦ (ι₁.commutes x).symm
      have : Algebra.IsAlgebraic K_z A₀ :=
        Algebra.IsAlgebraic.extendScalars (algebraMap K₀ K_z).injective
      obtain ⟨φ, hφ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := K₀) (L := K_z)
        (E := A₀) (M := A₀) ι₂
      refine ⟨AlgEquiv.ofBijective φ (IsAlgClosure.isAlgebraic.algHom_bijective₂ φ φ).1,
        fun x ↦ AlgHom.congr_fun hφ x⟩
    obtain ⟨σA₀, hσA₀_comm⟩ := h_iso
    obtain ⟨σ, hσ⟩ := h_lift_Kalg A₀ σA₀
    have hσz : σ z = z' := by
      calc σ z = σ (algebraMap A₀ ℂ (ι₁ z_Kz)) := by rw [← hι₁_emb]; rfl
        _ = algebraMap A₀ ℂ (σA₀ (ι₁ z_Kz)) := hσ _
        _ = algebraMap A₀ ℂ (ι₂ z_Kz) := by congr 1; exact hσA₀_comm z_Kz
        _ = z' := hι₂_emb
    exact hz'_ne (hσz.symm.trans (hz σ))
  · have h_indep : AlgebraicIndepOn K₀ id ({z} : Set ℂ) := by
      change AlgebraicIndependent K₀ (fun x : ({z} : Set ℂ) ↦ x.1)
      intro p q hpq
      let φ_p : MvPolynomial ({z} : Set ℂ) K₀ →ₐ[K₀] Polynomial K₀ :=
        MvPolynomial.aeval fun _ ↦ Polynomial.X
      let ψ_p : Polynomial K₀ →ₐ[K₀] MvPolynomial ({z} : Set ℂ) K₀ :=
        Polynomial.aeval (MvPolynomial.X ⟨z, Set.mem_singleton z⟩)
      have hψφ : ∀ r : MvPolynomial ({z} : Set ℂ) K₀, ψ_p (φ_p r) = r := fun r ↦ by
        induction r using MvPolynomial.induction_on with
        | C a => simp [φ_p, ψ_p]
        | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X r x ih =>
          have hx : x = ⟨z, Set.mem_singleton z⟩ := Subtype.ext x.2
          simp [φ_p, ψ_p, map_mul, ih, hx]
      have hev : ∀ r : MvPolynomial ({z} : Set ℂ) K₀,
          Polynomial.aeval z (φ_p r) = MvPolynomial.aeval (Subtype.val : _ → ℂ) r := fun r ↦ by
        induction r using MvPolynomial.induction_on with
        | C a => simp [φ_p]
        | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X r x ih =>
          simp [φ_p, ih, Set.mem_singleton_iff.mp x.2]
      have hdiff : Polynomial.aeval z (φ_p (p - q)) = 0 := by
        rw [hev, map_sub, hpq, sub_self]
      have h0 : φ_p (p - q) = 0 := by
        by_contra hne
        exact h_alg ⟨φ_p (p - q), hne, hdiff⟩
      have hsub0 : p - q = 0 := by rw [← hψφ (p - q), h0, map_zero]
      exact sub_eq_zero.mp hsub0
    obtain ⟨t, hzt, ht⟩ := exists_isTranscendenceBasis_superset h_indep
    have ht_card : #t = Cardinal.continuum := by
      have hc := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
        (R := K₀) (v' := ((↑) : t → ℂ)) ht hK₀
        (card_complex_eq_continuum ▸ Cardinal.aleph0_lt_continuum)
      exact hc.symm.trans card_complex_eq_continuum
    have ht_nontriv : Nontrivial t :=
      Cardinal.one_lt_iff_nontrivial.mp
        (ht_card ▸ Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum)
    have hz_t : z ∈ t := hzt (Set.mem_singleton z)
    obtain ⟨⟨z', hz'_t⟩, hz'_ne⟩ := exists_ne (⟨z, hz_t⟩ : t)
    have hz'_ne' : z' ≠ z := fun h ↦ hz'_ne (Subtype.ext h)
    let e := Equiv.swap (⟨z, hz_t⟩ : t) ⟨z', hz'_t⟩
    let R := Algebra.adjoin K₀ (Set.range ((↑) : t → ℂ))
    let := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : t → ℂ) ht
    let e_poly : MvPolynomial t K₀ ≃ₐ[K₀] MvPolynomial t K₀ :=
      AlgEquiv.ofAlgHom (MvPolynomial.rename e) (MvPolynomial.rename e.symm)
        (by ext; simp) (by ext; simp)
    let e_R : R ≃ₐ[K₀] R :=
      ht.1.aevalEquiv.symm.trans (e_poly.trans ht.1.aevalEquiv)
    let σC : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ e_R.toRingEquiv
    let σ : ℂ ≃ₐ[K₀] ℂ :=
      { σC with
        commutes' := fun a ↦ by
          have ha : algebraMap K₀ ℂ a = algebraMap R ℂ (algebraMap K₀ R a) := rfl
          rw [ha]
          change σC (algebraMap R ℂ _) = _
          rw [IsAlgClosure.equivOfEquiv_algebraMap]
          change algebraMap R ℂ (e_R (algebraMap K₀ R a)) = _
          rw [e_R.commutes] }
    have hσz : σ z = z' := by
      have hz_R : z = algebraMap R ℂ ⟨z, Algebra.subset_adjoin ⟨⟨z, hz_t⟩, rfl⟩⟩ := rfl
      have hz'_R : z' = algebraMap R ℂ ⟨z', Algebra.subset_adjoin ⟨⟨z', hz'_t⟩, rfl⟩⟩ := rfl
      rw [hz_R]
      change σC (algebraMap R ℂ _) = z'
      rw [IsAlgClosure.equivOfEquiv_algebraMap]
      have he_eq : e_R ⟨z, Algebra.subset_adjoin ⟨⟨z, hz_t⟩, rfl⟩⟩ =
          ⟨z', Algebra.subset_adjoin ⟨⟨z', hz'_t⟩, rfl⟩⟩ := by
        change ht.1.aevalEquiv (e_poly (ht.1.aevalEquiv.symm _)) = _
        have h1 : ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz_t⟩) =
            ⟨z, Algebra.subset_adjoin ⟨⟨z, hz_t⟩, rfl⟩⟩ := by
          ext; simp [AlgebraicIndependent.aevalEquiv]
        rw [← h1, ht.1.aevalEquiv.symm_apply_apply]
        change ht.1.aevalEquiv (MvPolynomial.rename e (MvPolynomial.X ⟨z, hz_t⟩)) = _
        rw [MvPolynomial.rename_X]
        ext; simp [e, AlgebraicIndependent.aevalEquiv]
      change algebraMap R ℂ (e_R ⟨z, _⟩) = z'
      rw [he_eq, ← hz'_R]
    exact hz'_ne' (hσz.symm.trans (hz σ))

end Lib.HilbertModularForms
