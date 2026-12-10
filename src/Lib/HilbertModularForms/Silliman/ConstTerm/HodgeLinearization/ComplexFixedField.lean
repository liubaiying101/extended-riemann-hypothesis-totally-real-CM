module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Fixed Field of `Aut(ℂ/K)`

Proves that for any algebraically closed field `L` over a characteristic-zero subfield `K`,
every element fixed by `Aut(L/K)` lies in `K` (`mem_range_of_forall_algEquiv_eq`), and
specializes this to `L = ℂ` (`complex_mem_range_of_forall_algEquiv_eq`).

Both the algebraic and transcendental cases proceed via transcendence bases and
`IsAlgClosure.equivOfEquiv`:
- **Algebraic case:** pick a conjugate root `y ≠ x` of `minpoly K x` (using separability in
  characteristic `0` and algebraic closedness of `L`), form `K(x) ≃ₐ[K] K(y)`, adjoin a
  transcendence basis `s` of `L / K` (which stays algebraically independent over `K(x)` and `K(y)`),
  and extend to `L ≃ₐ[K] L` via `IsAlgClosure.equivOfEquiv`.
- **Transcendental case:** extend `{x}` to a transcendence basis `t` of `L / K`, define the
  `K`-automorphism of `K[t]` sending `x ↦ x + 1` and fixing `t \ {x}`, and extend to `L ≃ₐ[K] L`
  via `IsAlgClosure.equivOfEquiv`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent

open Polynomial
open scoped Classical

section General

variable {K L : Type*} [Field K] [CharZero K] [Field L] [IsAlgClosed L] [Algebra K L]

omit [CharZero K] [IsAlgClosed L] in
private lemma isTranscendenceBasis_extendScalars
    (E : IntermediateField K L) [Algebra.IsAlgebraic K E]
    {s : Set L} (hs : IsTranscendenceBasis K ((↑) : s → L)) :
    IsTranscendenceBasis E ((↑) : s → L) := by
  refine (hs.1.extendScalars E).isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  have hle : Algebra.adjoin K (Set.range ((↑) : s → L)) ≤
      (Algebra.adjoin E (Set.range ((↑) : s → L))).restrictScalars K :=
    Algebra.adjoin_le fun _ h ↦ Algebra.subset_adjoin h
  let : Algebra (Algebra.adjoin K (Set.range ((↑) : s → L)))
      (Algebra.adjoin E (Set.range ((↑) : s → L))) := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower (Algebra.adjoin K (Set.range ((↑) : s → L)))
      (Algebra.adjoin E (Set.range ((↑) : s → L))) L := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range ((↑) : s → L))) L := hs.isAlgebraic
  exact Algebra.IsAlgebraic.extendScalars (Subalgebra.inclusion_injective hle)

omit [CharZero K] in
/-- Extending an isomorphism `E₁ ≃ₐ[K] E₂` of algebraic intermediate fields of `L / K` to
`L ≃ₐ[K] L` via a transcendence basis of `L / K`. -/
private lemma exists_algEquiv_extending_of_isAlgebraic
    {E₁ E₂ : IntermediateField K L} [Algebra.IsAlgebraic K E₁] [Algebra.IsAlgebraic K E₂]
    (e : E₁ ≃ₐ[K] E₂) :
    ∃ σ : L ≃ₐ[K] L, ∀ z : E₁, σ (z : L) = (e z : L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have hs₁ : IsTranscendenceBasis E₁ ((↑) : s → L) := isTranscendenceBasis_extendScalars E₁ hs
  have hs₂ : IsTranscendenceBasis E₂ ((↑) : s → L) := isTranscendenceBasis_extendScalars E₂ hs
  let R₁ := Algebra.adjoin E₁ (Set.range ((↑) : s → L))
  let R₂ := Algebra.adjoin E₂ (Set.range ((↑) : s → L))
  let : IsAlgClosure R₁ L := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : s → L) hs₁
  let : IsAlgClosure R₂ L := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : s → L) hs₂
  let hR : R₁ ≃+* R₂ :=
    hs₁.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv s e.toRingEquiv).trans hs₂.1.aevalEquiv.toRingEquiv)
  have hR_alg (z : E₁) : hR (algebraMap E₁ R₁ z) = algebraMap E₂ R₂ (e z) := by
    have h1 : hs₁.1.aevalEquiv.symm (algebraMap E₁ R₁ z) = MvPolynomial.C z := by
      apply hs₁.1.aevalEquiv.injective
      rw [AlgEquiv.apply_symm_apply]
      exact (hs₁.1.aevalEquiv.commutes z).symm
    have h2 : hs₂.1.aevalEquiv (MvPolynomial.C (e z)) = algebraMap E₂ R₂ (e z) :=
      hs₂.1.aevalEquiv.commutes (e z)
    simp only [hR, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, h1,
      MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    exact h2
  let σ₀ : L ≃+* L := IsAlgClosure.equivOfEquiv L L hR
  have hσ₀ (z : E₁) : σ₀ (z : L) = (e z : L) := by
    change σ₀ (algebraMap R₁ L (algebraMap E₁ R₁ z)) = algebraMap R₂ L (algebraMap E₂ R₂ (e z))
    rw [IsAlgClosure.equivOfEquiv_algebraMap, hR_alg]
  refine ⟨AlgEquiv.ofRingEquiv (f := σ₀) fun c ↦ ?_, hσ₀⟩
  simpa using hσ₀ (algebraMap K E₁ c)

/-- If `x ∈ L` is algebraic over `K` and not in `K`, some `σ ∈ Aut(L/K)` moves `x`. -/
private lemma exists_algEquiv_ne_of_isAlgebraic {x : L} (hx_alg : IsAlgebraic K x)
    (hxK : x ∉ Set.range (algebraMap K L)) :
    ∃ σ : L ≃ₐ[K] L, σ x ≠ x := by
  have hx_int : IsIntegral K x := hx_alg.isIntegral
  set p := minpoly K x with hp_def
  have hp_irr : Irreducible p := minpoly.irreducible hx_int
  have hp_monic : p.Monic := minpoly.monic hx_int
  have hp_sep : p.Separable := hp_irr.separable
  have hp_deg : 2 ≤ p.natDegree := by
    have hpos : 0 < p.natDegree := minpoly.natDegree_pos hx_int
    by_contra hlt
    have hdeg1 : p.natDegree = 1 := by omega
    have hp_eq : p = X + C (p.coeff 0) := by
      ext n
      rcases n with _ | _ | n
      · simp
      · have hlc : p.coeff 1 = 1 := by rw [← hdeg1]; exact hp_monic.coeff_natDegree
        simp [hlc]
      · have hgt : p.natDegree < n + 2 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
          Polynomial.coeff_X_of_ne_one (by omega : n + 2 ≠ 1)]
    have hroot : aeval x p = 0 := minpoly.aeval K x
    rw [hp_eq, map_add, aeval_X, aeval_C] at hroot
    exact hxK ⟨-p.coeff 0, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hroot).symm⟩
  have hp_nodup : (p.map (algebraMap K L)).roots.Nodup :=
    Polynomial.nodup_roots hp_sep.map
  have hp_splits : (p.map (algebraMap K L)).Splits := IsAlgClosed.splits _
  have hp_card : (p.map (algebraMap K L)).roots.card = p.natDegree := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hp_splits,
      Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  have hcard_gt : 1 < (p.map (algebraMap K L)).roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hp_nodup, hp_card]
    omega
  obtain ⟨y, hy_mem, hy_ne⟩ := Finset.exists_mem_ne hcard_gt x
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_monic_ne_zero hp_monic)] at hy_mem
  have hy_aeval : aeval y p = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hy_mem
  have hy_int : IsIntegral K y := ⟨p, hp_monic, hy_aeval⟩
  have hmin_y : minpoly K y = p :=
    (minpoly.eq_of_irreducible_of_monic hp_irr hy_aeval hp_monic).symm
  let pbx := IntermediateField.adjoin.powerBasis hx_int
  let pby := IntermediateField.adjoin.powerBasis hy_int
  have hmin_gen : minpoly K pbx.gen = minpoly K pby.gen := by
    have hx' : minpoly K x = minpoly K pbx.gen :=
      minpoly.algHom_eq (IntermediateField.adjoin K {x}).val Subtype.val_injective pbx.gen
    have hy' : minpoly K y = minpoly K pby.gen :=
      minpoly.algHom_eq (IntermediateField.adjoin K {y}).val Subtype.val_injective pby.gen
    rw [← hx', ← hy', hmin_y]
  let e : IntermediateField.adjoin K {x} ≃ₐ[K] IntermediateField.adjoin K {y} :=
    pbx.equivOfMinpoly pby hmin_gen
  have : Module.Finite K (IntermediateField.adjoin K ({x} : Set L)) := pbx.finite
  have : Module.Finite K (IntermediateField.adjoin K ({y} : Set L)) := pby.finite
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K ({x} : Set L)) :=
    Algebra.IsAlgebraic.of_finite K _
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K ({y} : Set L)) :=
    Algebra.IsAlgebraic.of_finite K _
  obtain ⟨σ, hσ⟩ := exists_algEquiv_extending_of_isAlgebraic e
  refine ⟨σ, ?_⟩
  have hgen : σ x = y := by
    have h1 := hσ pbx.gen
    rw [show e pbx.gen = pby.gen from pbx.equivOfMinpoly_gen pby hmin_gen] at h1
    exact h1
  rw [hgen]
  exact hy_ne

omit [CharZero K] in
/-- If `x ∈ L` is transcendental over `K`, some `σ ∈ Aut(L/K)` sends `x ↦ x + 1 ≠ x`. -/
private lemma exists_algEquiv_ne_of_transcendental {x : L} (hx : Transcendental K x) :
    ∃ σ : L ≃ₐ[K] L, σ x ≠ x := by
  have hx_ind : AlgebraicIndepOn K id ({x} : Set L) := by
    change AlgebraicIndependent K ((↑) : ({x} : Set L) → L)
    rw [algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set L))]
    exact hx
  obtain ⟨t, hxt, ht⟩ := exists_isTranscendenceBasis_superset hx_ind
  have hx_mem : x ∈ t := hxt rfl
  let x₀ : t := ⟨x, hx_mem⟩
  let f : MvPolynomial t K →ₐ[K] MvPolynomial t K :=
    MvPolynomial.aeval fun b ↦ if b = x₀ then MvPolynomial.X b + 1 else MvPolynomial.X b
  let g : MvPolynomial t K →ₐ[K] MvPolynomial t K :=
    MvPolynomial.aeval fun b ↦ if b = x₀ then MvPolynomial.X b - 1 else MvPolynomial.X b
  have hfg : f.comp g = AlgHom.id K _ :=
    MvPolynomial.algHom_ext fun b ↦ by by_cases hb : b = x₀ <;> simp [f, g, hb]
  have hgf : g.comp f = AlgHom.id K _ :=
    MvPolynomial.algHom_ext fun b ↦ by by_cases hb : b = x₀ <;> simp [f, g, hb]
  let eP : MvPolynomial t K ≃ₐ[K] MvPolynomial t K := AlgEquiv.ofAlgHom f g hfg hgf
  let R₀ := Algebra.adjoin K (Set.range ((↑) : t → L))
  let eR : R₀ ≃ₐ[K] R₀ := ht.1.aevalEquiv.symm.trans (eP.trans ht.1.aevalEquiv)
  let : IsAlgClosure R₀ L := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : t → L) ht
  let σ₀ : L ≃+* L := IsAlgClosure.equivOfEquiv L L eR.toRingEquiv
  let σ : L ≃ₐ[K] L := AlgEquiv.ofRingEquiv (f := σ₀) fun c ↦ by
    change σ₀ (algebraMap R₀ L (algebraMap K R₀ c)) = algebraMap R₀ L (algebraMap K R₀ c)
    rw [IsAlgClosure.equivOfEquiv_algebraMap]
    simp [eR]
  refine ⟨σ, ?_⟩
  have hval : σ x = x + 1 := by
    have hX : ht.1.aevalEquiv (MvPolynomial.X x₀) = ⟨x, Algebra.subset_adjoin ⟨x₀, rfl⟩⟩ := by
      ext
      rw [show (ht.1.aevalEquiv (MvPolynomial.X x₀) : L) =
        MvPolynomial.aeval ((↑) : t → L) (MvPolynomial.X x₀) from
        ht.1.algebraMap_aevalEquiv (MvPolynomial.X x₀)]
      simp [x₀]
    have hX' : ht.1.aevalEquiv.symm ⟨x, Algebra.subset_adjoin ⟨x₀, rfl⟩⟩ = MvPolynomial.X x₀ := by
      apply ht.1.aevalEquiv.injective
      simp [hX]
    have heR : eR ⟨x, Algebra.subset_adjoin ⟨x₀, rfl⟩⟩ =
        ⟨x, Algebra.subset_adjoin ⟨x₀, rfl⟩⟩ + 1 := by
      simp [eR, hX', eP, f, hX]
    change σ₀ (algebraMap R₀ L ⟨x, Algebra.subset_adjoin ⟨x₀, rfl⟩⟩) = x + 1
    rw [IsAlgClosure.equivOfEquiv_algebraMap, AlgEquiv.coe_toRingEquiv, heR]
    rfl
  rw [hval]
  exact fun h ↦ one_ne_zero (add_left_cancel (h.trans (add_zero x).symm))

/-- **Fixed field of `Aut(L/K)`:** for any algebraically closed field `L` over a characteristic-zero
field `K`, every element of `L` fixed by all `K`-automorphisms of `L` lies in `K`. -/
theorem mem_range_of_forall_algEquiv_eq (x : L) (hx : ∀ σ : L ≃ₐ[K] L, σ x = x) :
    x ∈ Set.range (algebraMap K L) := by
  by_contra hxK
  by_cases halg : IsAlgebraic K x
  · obtain ⟨σ, hσ⟩ := exists_algEquiv_ne_of_isAlgebraic halg hxK
    exact hσ (hx σ)
  · obtain ⟨σ, hσ⟩ := exists_algEquiv_ne_of_transcendental (K := K) halg
    exact hσ (hx σ)

end General

/-- **Fixed field of `Aut(ℂ/K)`:** for any subfield `K ↪ ℂ`, `ℂ^{Aut(ℂ/K)} = K`. -/
theorem complex_mem_range_of_forall_algEquiv_eq (K : Type) [Field K] [Algebra K ℂ]
    (x : ℂ) (hx : ∀ σ : ℂ ≃ₐ[K] ℂ, σ x = x) :
    x ∈ Set.range (algebraMap K ℂ) := by
  have : CharZero K := RingHom.charZero (algebraMap K ℂ)
  exact mem_range_of_forall_algEquiv_eq x hx

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
