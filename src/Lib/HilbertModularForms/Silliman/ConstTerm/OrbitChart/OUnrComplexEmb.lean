module

public import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Instances
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Tactic.Ext

/-!
# Complex Embedding of `U.S.OUnr` Extending `U.G.ιO` (`OUnrComplexEmb`)

Proves unconditionally that there exists an injective ring homomorphism `φO : U.S.OUnr →+* ℂ`
with `φO.comp U.S.toUnr = U.G.ιO`, using `nonempty_algClosure_fractionRing_ringEquiv_complex`
and `IsAlgClosure.equivOfEquiv` over a transcendence basis of `ℂ` over the countable ring
`U.G.OGlob`.
-/

@[expose] public section

noncomputable section

open Cardinal NumberField
open Lib.HilbertModularForms.Silliman.ConstTerm
open scoped NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section OUnrComplexEmb

private theorem exists_ringEquiv_comm_of_card_eq {R K L : Type}
    [CommRing R] [Nontrivial R] [Countable R]
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [Algebra R K] [Algebra R L] [FaithfulSMul R K] [FaithfulSMul R L]
    (hKL : #K = #L) (hL : ℵ₀ < #L) :
    ∃ e : K ≃+* L, e.toRingHom.comp (algebraMap R K) = algebraMap R L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have hR_card : #R ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hK : ℵ₀ < #K := hKL.symm ▸ hL
  have hst_card : #s = #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
          ((↑) : s → K) hs hR_card hK,
        ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
          ((↑) : t → L) ht hR_card hL, hKL]
  obtain ⟨e_st⟩ := Cardinal.eq.mp hst_card
  let e_ren : MvPolynomial s R ≃ₐ[R] MvPolynomial t R :=
    AlgEquiv.ofAlgHom (MvPolynomial.rename e_st) (MvPolynomial.rename e_st.symm)
      (by ext x; simp) (by ext x; simp)
  let e_adj : Algebra.adjoin R (Set.range ((↑) : s → K)) ≃ₐ[R]
      Algebra.adjoin R (Set.range ((↑) : t → L)) :=
    hs.1.aevalEquiv.symm.trans (e_ren.trans ht.1.aevalEquiv)
  have _ : IsAlgClosure (Algebra.adjoin R (Set.range ((↑) : s → K))) K :=
    IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : s → K) hs
  have _ : IsAlgClosure (Algebra.adjoin R (Set.range ((↑) : t → L))) L :=
    IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : t → L) ht
  let e : K ≃+* L := IsAlgClosure.equivOfEquiv K L e_adj.toRingEquiv
  refine ⟨e, ?_⟩
  ext r
  change e (algebraMap (Algebra.adjoin R (Set.range ((↑) : s → K))) K
    (algebraMap R (Algebra.adjoin R (Set.range ((↑) : s → K))) r)) = algebraMap R L r
  rw [IsAlgClosure.equivOfEquiv_algebraMap]
  change algebraMap (Algebra.adjoin R (Set.range ((↑) : t → L))) L
    (e_adj (algebraMap R (Algebra.adjoin R (Set.range ((↑) : s → K))) r)) = algebraMap R L r
  rw [e_adj.commutes]
  rfl

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Unconditional complex embedding `φO : U.S.OUnr →+* ℂ` extending `U.G.ιO : U.G.OGlob →+* ℂ`. -/
theorem exists_oUnr_complex_embedding (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    ∃ φO : U.S.OUnr →+* ℂ, Function.Injective φO ∧ φO.comp U.S.toUnr = U.G.ιO := by
  let R := U.G.OGlob
  have _ : IsDomain R := U.G.isDomain_OGlob
  have _ : Countable R := U.G.countable_OGlob
  let _ : Algebra ℤ_[p] U.S.OUnr := U.S.algebraPadicInt
  have _ : Module.Finite ℤ_[p] U.S.OUnr := U.S.moduleFinite_padicInt
  obtain ⟨eKC⟩ := Lib.BrumerStark.nonempty_algClosure_fractionRing_ringEquiv_complex (p := p) U.S.OUnr
  let fOC : U.S.OUnr →+* ℂ :=
    eKC.toRingHom.comp
      ((algebraMap (FractionRing U.S.OUnr) (AlgebraicClosure (FractionRing U.S.OUnr))).comp
        (algebraMap U.S.OUnr (FractionRing U.S.OUnr)))
  have hfOC_inj : Function.Injective fOC :=
    eKC.injective.comp
      ((algebraMap (FractionRing U.S.OUnr) _).injective.comp (IsFractionRing.injective U.S.OUnr _))
  let ι₁ : R →+* ℂ := fOC.comp U.S.toUnr
  have hι₁_inj : Function.Injective ι₁ := hfOC_inj.comp U.S.toUnr_injective
  have hC_card : ℵ₀ < #ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e, he⟩ := @exists_ringEquiv_comm_of_card_eq R ℂ ℂ _ _ _ _ _ _ _
    ι₁.toAlgebra U.G.ιO.toAlgebra
    ((@faithfulSMul_iff_algebraMap_injective R ℂ _ _ ι₁.toAlgebra).mpr hι₁_inj)
    ((@faithfulSMul_iff_algebraMap_injective R ℂ _ _ U.G.ιO.toAlgebra).mpr U.G.hιO)
    rfl hC_card
  exact ⟨e.toRingHom.comp fOC, e.injective.comp hfOC_inj, by
    rw [RingHom.comp_assoc]; exact he⟩

end OUnrComplexEmb

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
