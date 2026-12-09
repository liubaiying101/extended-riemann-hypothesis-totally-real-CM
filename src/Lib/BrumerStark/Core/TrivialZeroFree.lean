module

public import Lib.BrumerStark.Core.EulerFactorDepletion
import Lib.BrumerStark.Core.SmoothedLValues
import Lib.LFunctions.Factorization
import Lib.TateThesis.EulerFactorsInverse
import Lib.TateThesis.HeckeTheoremConj
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Lattice
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# Non-Vanishing of Odd `L`-Values at `0` and Trivial-Zero-Free Quotients (DK §7.1)

Contains both halves of Dasgupta–Kakde (2023), §7.1:

1. **Analytic non-vanishing / trivial-zero criterion** (`heckeLContinued_one_ne_zero_of_ne_one`,
   `heckeLContinued_zero_ne_zero_of_odd`, `smoothedLValueT_ne_zero_iff_of_odd`): for a totally real
   field `F`, CM abelian extension `H / F`, and any odd character `χ : Gal(H/F) →* ℂˣ`,
   `L(0, χ) ≠ 0`, and `L_{S,T}(χ, 0) ≠ 0` if and only if no `v ∈ S` has a trivial zero
   (`χ` unramified at `v` with `χ(v) = 1`).
2. **Algebraic trivial-zero-free reduction** (DK Lemma 7.1,
   `fittingIdeal_le_of_trivialZeroFree_quotient`): partitioning `Ψ₀ = Ψ ∪ Ψ'`, if `Fitt₀(M) = (x)`
   over `R_{Ψ₀}` with both `x` and `θ` vanishing on `R_{Ψ'}`, then `Fitt₀(R_Ψ ⊗ M) ⊆ (θ)` over
   `R_Ψ` implies `Fitt₀(M) ⊆ (θ)` over `R_{Ψ₀}`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra TensorProduct nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark

/-! ### Part A: Non-vanishing of `L(1, χ)` and odd `L_{S,T}(χ, 0)` -/

/-- For any finite abelian extension `H / F` of number fields and nontrivial character
`χ : Gal(H/F) →* ℂˣ` (`χ ≠ 1`), the continued Hecke `L`-function does not vanish at `s = 1`:
`L(1, χ) ≠ 0`.

Proof sketch (for Flash):
Apply `New.Tower.order_dedekindZetaC_eq_sum F H 1` together with
`TauCeti.LFunctions.meromorphicOrderAt_dedekindZetaC_one` (`-1` for both `H` and `F`).
The `ρ = 1` summand equals `meromorphicOrderAt (dedekindZetaC F) 1 = -1` (via
`heckeLContinued_one_eq_dedekindZetaC` and `galCharToHecke_one`). Every other summand `ρ ≠ 1` is
entire (`New.Tower.heckeLContinued_differentiable`), so its `meromorphicOrderAt` at `1` is `≥ 0`
(in fact `Nat.cast (analyticOrderNatAt _ 1)`). Since the sum of nonnegative orders over `ρ ≠ 1`
equals `0` (`-1 = -1 + ∑_{ρ ≠ 1} ord_1`), every summand has `meromorphicOrderAt = 0`, hence
`heckeLContinued (galCharToHecke F H χ) _ 1 ≠ 0`. -/
theorem heckeLContinued_one_ne_zero_of_ne_one
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] [IsAbelianGalois F H]
    {χ : (H ≃ₐ[F] H) →* ℂˣ} (hχ1 : χ ≠ 1) :
    New.Tower.heckeLContinued (galCharToHecke F H χ) (galCharToHecke_isFiniteOrder F H χ) 1 ≠ 0 := by
  classical
  intro h0
  let f : ((H ≃ₐ[F] H) →* ℂˣ) → ℂ → ℂ := fun ρ ↦
    New.Tower.heckeLContinued (galCharToHecke F H ρ) (galCharToHecke_isFiniteOrder F H ρ)
  have hord := New.Tower.order_dedekindZetaC_eq_sum F H 1
  rw [TauCeti.LFunctions.meromorphicOrderAt_dedekindZetaC_one,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : (H ≃ₐ[F] H) →* ℂˣ))] at hord
  have h1_eq : f 1 =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] TauCeti.LFunctions.dedekindZetaC F := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s ≠ 1 := Set.mem_compl_singleton_iff.mp hs
    have hg1 : galCharToHecke F H (1 : (H ≃ₐ[F] H) →* ℂˣ) = 1 := New.Tower.galCharToHecke_one F H
    have hfin1 : HeckeCharacterIsFiniteOrder (1 : NumberField.HeckeCharacter (𝓞 F) F) :=
      hg1 ▸ galCharToHecke_isFiniteOrder F H 1
    have heq : f 1 s =
        New.Tower.heckeLContinued (1 : NumberField.HeckeCharacter (𝓞 F) F) hfin1 s := by
      dsimp [f]; congr 1
    rw [heq, New.Tower.heckeLContinued_one_eq_dedekindZetaC F hfin1 hs1]
  have hord1 : meromorphicOrderAt (f 1) 1 = ((-1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_congr h1_eq, TauCeti.LFunctions.meromorphicOrderAt_dedekindZetaC_one]
  change ((-1 : ℤ) : WithTop ℤ) = meromorphicOrderAt (f 1) 1 +
    ∑ ρ ∈ Finset.univ.erase 1, meromorphicOrderAt (f ρ) 1 at hord
  rw [hord1, ← Finset.add_sum_erase (Finset.univ.erase 1) _
    (Finset.mem_erase.mpr ⟨hχ1, Finset.mem_univ χ⟩)] at hord
  have han : ∀ ρ ≠ (1 : (H ≃ₐ[F] H) →* ℂˣ), AnalyticAt ℂ (f ρ) 1 := fun ρ hρ ↦ by
    have hne1 : galCharToHecke F H ρ ≠ 1 := by
      change New.Tower.galCharToHecke F H ρ ≠ 1
      rwa [Ne, New.Tower.galCharToHecke_eq_one_iff]
    exact (New.Tower.heckeLContinued_differentiable _ _ hne1).analyticAt 1
  have hnonneg : (0 : WithTop ℤ) ≤
      ∑ ρ ∈ (Finset.univ.erase 1).erase χ, meromorphicOrderAt (f ρ) 1 :=
    Finset.sum_nonneg fun ρ hρ ↦
      (han ρ (Finset.mem_erase.mp (Finset.mem_erase.mp hρ).2).1).meromorphicOrderAt_nonneg
  have hχ_pos : (0 : WithTop ℤ) < meromorphicOrderAt (f χ) 1 := by
    have hanχ := han χ hχ1
    rw [hanχ.meromorphicOrderAt_eq]
    cases h : analyticOrderAt (f χ) 1 with
    | top => simp
    | coe n =>
      have hn0 : n ≠ 0 := by
        rintro rfl
        exact hanχ.analyticOrderAt_eq_zero.mp h h0
      change (0 : WithTop ℤ) < ((n : ℤ) : WithTop ℤ)
      exact_mod_cast Nat.pos_of_ne_zero hn0
  have hsum_pos : (0 : WithTop ℤ) <
      meromorphicOrderAt (f χ) 1 +
        ∑ ρ ∈ (Finset.univ.erase 1).erase χ, meromorphicOrderAt (f ρ) 1 := by
    cases ha : meromorphicOrderAt (f χ) 1 with
    | top => simp
    | coe a =>
      cases hb : ∑ ρ ∈ (Finset.univ.erase 1).erase χ, meromorphicOrderAt (f ρ) 1 with
      | top => simp
      | coe b =>
        rw [ha] at hχ_pos
        rw [hb] at hnonneg
        norm_cast at hχ_pos hnonneg ⊢
        omega
  have hlt : ((-1 : ℤ) : WithTop ℤ) <
      ((-1 : ℤ) : WithTop ℤ) + (meromorphicOrderAt (f χ) 1 +
        ∑ ρ ∈ (Finset.univ.erase 1).erase χ, meromorphicOrderAt (f ρ) 1) := by
    simpa using WithTop.add_lt_add_left (WithTop.coe_ne_top : ((-1 : ℤ) : WithTop ℤ) ≠ ⊤) hsum_pos
  exact hlt.ne hord

/-- For a totally real field `F`, CM abelian extension `H / F`, and odd character
`χ : Gal(H/F) →* ℂˣ` (`χ (cmConjAut F H) = -1`), the primitive Hecke `L`-value at `0` is nonzero:
`L(0, χ) ≠ 0` (Dasgupta–Kakde §7.1, `bs-refs/dk.txt` L2325–2331).

Proof sketch (for Flash):
1. Note `χ ≠ 1` (since `χ c = -1 ≠ 1`), hence `χ⁻¹ ≠ 1` as well.
2. Let `χa := New.Tower.toAlpogeHecke (galCharToHecke F H χ) _`. For every infinite place `w` of
   totally real `F`, `w.IsReal` holds and by `ideleClassArtinMap_ofCompletion_of_pos` /
   `ideleClassArtinMap_ofCompletion_of_neg` with `χ c = -1`, we have
   `(χa.infiniteComponent w a : ℂ) = extensionEmbedding w a / ‖a‖` (sign character), so
   `χa.infiniteParams_unique w` gives `χa.infiniteParams w = (1, 0)` (hence `infiniteWeight w = 1`,
   `infiniteTau w = 0`), and similarly for `χa⁻¹`.
3. Thus `χa.infiniteGamma w 0 = Gammaℝ 1 ≠ 0` and `χa⁻¹.infiniteGamma w 1 = Gammaℝ 2 ≠ 0`, so
   `χa.gammaFactor 0 ≠ 0` and `χa⁻¹.gammaFactor 1 ≠ 0`.
4. By `GroundTheory.Global.HeckeCharacter.continuedLFunction_functional_equation` at `s = 0`:
   `A^0 * Γ(χa, 0) * L(0, χ) = W(χa) * A^{1/2} * Γ(χa⁻¹, 1) * L(1, χ⁻¹)`.
   Here `W(χa) ≠ 0` (from `rootNumber_mul_rootNumber_inv`), `A^{1/2} ≠ 0`
   (`discrNormConductor_cpow_ne_zero`), `Γ(χa⁻¹, 1) ≠ 0`, and `L(1, χ⁻¹) ≠ 0` (by
   `heckeLContinued_one_ne_zero_of_ne_one` applied to `χ⁻¹`, identifying
   `χa⁻¹ = toAlpogeHecke (galCharToHecke F H χ⁻¹) _`). Conclude `L(0, χ) ≠ 0`. -/
theorem heckeLContinued_zero_ne_zero_of_odd
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    {χ : (H ≃ₐ[F] H) →* ℂˣ} (hχ_odd : χ (cmConjAut F H) = -1) :
    New.Tower.heckeLContinued (galCharToHecke F H χ) (galCharToHecke_isFiniteOrder F H χ) 0 ≠ 0 := by
  have hχ1 : χ ≠ 1 := fun h ↦ by
    have hval := congrArg Units.val hχ_odd
    rw [h, MonoidHom.one_apply, Units.val_one, Units.val_neg, Units.val_one] at hval
    norm_num at hval
  have hχ_inv_ne1 : χ⁻¹ ≠ 1 := fun h ↦ hχ1 (inv_eq_one.mp h)
  let hfin := galCharToHecke_isFiniteOrder F H χ
  let χa := New.Tower.toAlpogeHecke (galCharToHecke F H χ) hfin
  have hχa_inv : χa⁻¹ = New.Tower.toAlpogeHecke (galCharToHecke F H χ⁻¹)
      (galCharToHecke_isFiniteOrder F H χ⁻¹) := by
    ext c
    change (((χa c)⁻¹ : Circle) : ℂ) = _
    rw [Circle.coe_inv_eq_conj, New.Tower.coe_toAlpogeHecke_apply,
      New.Tower.coe_toAlpogeHecke_apply]
    change (starRingEnd ℂ) (χ (ideleClassArtinMap F H (New.Tower.alpogeIdeleClassEquiv F c)) : ℂ) =
      ((χ⁻¹) (ideleClassArtinMap F H (New.Tower.alpogeIdeleClassEquiv F c)) : ℂ)
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    exact (Complex.inv_eq_conj (New.Tower.norm_eq_one_of_isFiniteOrder hfin _)).symm
  have hparams : ∀ w : InfinitePlace F, (1, (0 : ℝ)) = χa.infiniteParams w := fun w ↦ by
    have hw : w.IsReal := NumberField.IsTotallyReal.isReal w
    refine χa.infiniteParams_unique w (fun _ ↦ ⟨by norm_num, by norm_num⟩) fun a ↦ ?_
    simp only [zpow_one, ofReal_zero, zero_mul, cpow_zero, mul_one]
    have hι : InfinitePlace.Completion.extensionEmbedding w (a : w.Completion) =
        ((InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (a : w.Completion) : ℝ) : ℂ) :=
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hw _).symm
    have hn : ‖(a : w.Completion)‖ =
        |InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (a : w.Completion)| :=
      ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
        (map_zero _) _).symm
    have hr0 : InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (a : w.Completion) ≠ 0 :=
      (map_ne_zero_iff _
        (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw).injective).mpr a.ne_zero
    rw [hι, hn]
    change (χ (ideleClassArtinMap F H (IdeleClassGroup.ofCompletion (𝓞 F) F w a)) : ℂ) = _
    rcases lt_or_gt_of_ne hr0 with hneg | hpos
    · rw [ideleClassArtinMap_ofCompletion_of_neg w hneg, hχ_odd, Units.val_neg, Units.val_one,
        abs_of_neg hneg, ofReal_neg, div_neg, div_self (ofReal_ne_zero.mpr hr0)]
    · rw [ideleClassArtinMap_ofCompletion_of_pos w hpos, map_one, Units.val_one,
        abs_of_pos hpos, div_self (ofReal_ne_zero.mpr hr0)]
  have hγ0 : χa.gammaFactor 0 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun w _ ↦ ?_
    have hw : w.IsReal := NumberField.IsTotallyReal.isReal w
    have hwt : χa.infiniteWeight w = 1 := by
      change (χa.infiniteParams w).1 = 1
      rw [← hparams w]
    have htau : χa.infiniteTau w = 0 := by
      change (χa.infiniteParams w).2 = 0
      rw [← hparams w]
    rw [GroundTheory.Global.HeckeCharacter.infiniteGamma, ite_eq_left hw, htau, hwt]
    simp only [zero_add, ofReal_zero, zero_mul, add_zero, Int.cast_one]
    exact Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hγ1 : χa⁻¹.gammaFactor (1 - 0) ≠ 0 :=
    χa⁻¹.gammaFactor_ne_zero (by simp)
  have hfe := χa.continuedLFunction_functional_equation hγ0 hγ1
  have hL1_ne : χa⁻¹.continuedLFunction (1 - 0) ≠ 0 := by
    rw [sub_zero, hχa_inv]
    exact heckeLContinued_one_ne_zero_of_ne_one hχ_inv_ne1
  have hrhs_ne : χa.rootNumber *
      ((χa.discrNormConductor : ℂ) ^ ((1 - (0 : ℂ)) / 2) * χa⁻¹.gammaFactor (1 - 0) *
        χa⁻¹.continuedLFunction (1 - 0)) ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one χa.rootNumber_mul_rootNumber_inv)
      (mul_ne_zero (mul_ne_zero (χa.discrNormConductor_cpow_ne_zero _) hγ1) hL1_ne)
  intro h0
  change χa.continuedLFunction 0 = 0 at h0
  rw [h0, mul_zero] at hfe
  exact hrhs_ne hfe.symm

/-- For any odd character `χ` and arbitrary finite sets `S, T` of finite primes of `F`, the
`(S, T)`-smoothed `L`-value `L_{S,T}(χ, 0)` is nonzero if and only if no prime `v ∈ S` has a
trivial zero (i.e., `1 - c_v(χ) ≠ 0` for all `v ∈ S`). In particular, the `T`-smoothing factors
`1 - Nv · c_v(χ)` never vanish because `Nv ≥ 2` and `|c_v(χ)| ≤ 1`. -/
theorem smoothedLValueT_ne_zero_iff_of_odd
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S T : Finset (HeightOneSpectrum (𝓞 F)))
    {χ : (H ≃ₐ[F] H) →* ℂˣ} (hχ_odd : χ (cmConjAut F H) = -1) :
    smoothedLValueT F H S T χ ≠ 0 ↔
      ∀ v ∈ S,
        (open Classical in
          if (galCharToHecke F H χ).IsUnramifiedAt v then
            (galCharToHecke F H χ).localValue v
          else 0) ≠ 1 := by
  classical
  have hL0 : New.Tower.heckeLContinued (galCharToHecke F H χ)
      (galCharToHecke_isFiniteOrder F H χ) 0 ≠ 0 :=
    heckeLContinued_zero_ne_zero_of_odd hχ_odd
  have hT_ne :
      (∏ v ∈ T, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) *
        if (galCharToHecke F H χ).IsUnramifiedAt v then
          (galCharToHecke F H χ).localValue v
        else 0)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
    intro h0
    have hN1 : 1 < Ideal.absNorm v.asIdeal := by
      have hne0 : Ideal.absNorm v.asIdeal ≠ 0 :=
        mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
      have hne1 : Ideal.absNorm v.asIdeal ≠ 1 :=
        mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
      omega
    have heq1 : (Ideal.absNorm v.asIdeal : ℂ) *
        (if (galCharToHecke F H χ).IsUnramifiedAt v then
          (galCharToHecke F H χ).localValue v else 0) = 1 := by
      linear_combination -h0
    have hnorm := congrArg norm heq1
    rw [norm_mul, norm_one, Complex.norm_natCast] at hnorm
    have hlt : (1 : ℝ) < Ideal.absNorm v.asIdeal := by exact_mod_cast hN1
    by_cases hunr : (galCharToHecke F H χ).IsUnramifiedAt v
    · rw [ite_eq_left hunr] at hnorm
      let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
      obtain ⟨ϖ, hϖ⟩ := val.exists_isUniformizer_of_isCyclic_of_nontrivial
      have hϖ_ne : (ϖ.1 : v.adicCompletion F) ≠ 0 := fun h0' ↦ by
        have hv0 : val (ϖ.1 : v.adicCompletion F) =
            ↑(Valuation.IsRankOneDiscrete.generator val) := hϖ
        rw [h0', map_zero] at hv0
        exact absurd hv0.symm (by simp)
      have hloc : (galCharToHecke F H χ).localValue v =
          galCharToHecke F H χ
            (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v (Units.mk0 ϖ.1 hϖ_ne)) := by
        rw [hunr.localValue_eq ϖ.1 hϖ]
        simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
          IdeleClassGroup.ofAdicCompletion, MonoidHom.comp_apply, MulChar.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk]
        rw [dite_eq_left (isUnit_iff_ne_zero.mpr hϖ_ne)]
        have hunit : (isUnit_iff_ne_zero.mpr hϖ_ne).unit = Units.mk0 ϖ.1 hϖ_ne := Units.ext rfl
        rw [hunit]
        simp
      rw [hloc, New.Tower.norm_eq_one_of_isFiniteOrder (galCharToHecke_isFiniteOrder F H χ),
        mul_one] at hnorm
      linarith
    · rw [ite_eq_right hunr, norm_zero, mul_zero] at hnorm
      norm_num at hnorm
  dsimp only [smoothedLValueT]
  rw [mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨⟨_, hS⟩, _⟩ v hv heq
    exact hS v hv (sub_eq_zero.mpr heq.symm)
  · intro h
    refine ⟨⟨hL0, fun v hv ↦ sub_ne_zero.mpr (h v hv).symm⟩, hT_ne⟩

/-- Specialization of `smoothedLValueT_ne_zero_iff_of_odd` when every `v ∈ S` is unramified in
`H / F` (the `Σ_p = ∅` non-vanishing hypothesis of DK §5.1 & §7.1). -/
theorem smoothedLValueT_ne_zero_of_odd_of_unramified
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S T : Finset (HeightOneSpectrum (𝓞 F)))
    {χ : (H ≃ₐ[F] H) →* ℂˣ} (hχ_odd : χ (cmConjAut F H) = -1)
    (hunram : ∀ v ∈ S, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (hno_triv : ∀ v ∈ S, χ (arithFrob F H v) ≠ 1) :
    smoothedLValueT F H S T χ ≠ 0 := by
  rw [smoothedLValueT_ne_zero_iff_of_odd S T hχ_odd]
  intro v hv
  rw [localCoeff_galCharToHecke_of_isUnramifiedIn χ v (hunram v hv)]
  exact fun h1 ↦ hno_triv v hv (Units.ext h1)

/-! ### Part B: Algebraic trivial-zero-free reduction (DK Lemma 7.1) -/

section CharacterGroupRingQuotient

variable {O G : Type*} [CommRing O] [CommGroup G]

/-- If `Ψ₀ = Ψ ∪ Ψ'`, the product of restriction homomorphisms
`R_{Ψ₀} →ₐ[O] R_Ψ × R_{Ψ'}` is injective (Dasgupta–Kakde §7.1, `bs-refs/dk.txt` L2345–2346). -/
theorem restrictAlgHom_prod_injective {Ψ Ψ' Ψ₀ : Set (G →* Oˣ)}
    (hΨ : Ψ ⊆ Ψ₀) (hΨ' : Ψ' ⊆ Ψ₀) (hcover : Ψ ∪ Ψ' = Ψ₀) :
    Function.Injective
      (AlgHom.prod (Set.charGroupRing.restrictAlgHom hΨ)
        (Set.charGroupRing.restrictAlgHom hΨ')) := by
  intro a b hab
  have h1 : Set.charGroupRing.restrictAlgHom hΨ a = Set.charGroupRing.restrictAlgHom hΨ b :=
    congrArg Prod.fst hab
  have h2 : Set.charGroupRing.restrictAlgHom hΨ' a = Set.charGroupRing.restrictAlgHom hΨ' b :=
    congrArg Prod.snd hab
  ext ⟨ψ, hψ⟩
  have hmem : ψ ∈ Ψ ∪ Ψ' := hcover.symm ▸ hψ
  rcases hmem with hψ1 | hψ2
  · simpa using congrArg (fun z : Ψ.charGroupRing ↦ (z : Ψ → O) ⟨ψ, hψ1⟩) h1
  · simpa using congrArg (fun z : Ψ'.charGroupRing ↦ (z : Ψ' → O) ⟨ψ, hψ2⟩) h2

/-- **Dasgupta–Kakde Lemma 7.1** (`bs-refs/dk.txt` L2333–2354): let `Ψ₀ = Ψ ∪ Ψ'` partition a set
of characters (e.g. `Ψ` = trivial-zero-free characters in a `χ`-component, `Ψ'` = characters with a
trivial zero). Suppose `Fitt₀(M) = (x)` is principal over `R_{Ψ₀}`, both `x` and `θ` vanish in
`R_{Ψ'}`, and `Fitt₀(R_Ψ ⊗_{R_{Ψ₀}} M) ≤ (ι₁(θ))` over `R_Ψ`. Then `Fitt₀(M) ≤ (θ)` over `R_{Ψ₀}`. -/
theorem fittingIdeal_le_of_trivialZeroFree_quotient {Ψ Ψ' Ψ₀ : Set (G →* Oˣ)}
    (hΨ : Ψ ⊆ Ψ₀) (hΨ' : Ψ' ⊆ Ψ₀) (hcover : Ψ ∪ Ψ' = Ψ₀)
    {M : Type*} [AddCommGroup M] [Module Ψ₀.charGroupRing M] [Module.Finite Ψ₀.charGroupRing M]
    {x θ : Ψ₀.charGroupRing}
    (hfitt : TauCeti.fittingIdeal Ψ₀.charGroupRing M 0 = Ideal.span {x})
    (hx' : Set.charGroupRing.restrictAlgHom hΨ' x = 0)
    (hθ' : Set.charGroupRing.restrictAlgHom hΨ' θ = 0)
    (hle :
      letI : Algebra Ψ₀.charGroupRing Ψ.charGroupRing :=
        (Set.charGroupRing.restrictAlgHom hΨ).toRingHom.toAlgebra
      TauCeti.fittingIdeal Ψ.charGroupRing (Ψ.charGroupRing ⊗[Ψ₀.charGroupRing] M) 0 ≤
        Ideal.span {Set.charGroupRing.restrictAlgHom hΨ θ}) :
    TauCeti.fittingIdeal Ψ₀.charGroupRing M 0 ≤ Ideal.span {θ} := by
  let : Algebra Ψ₀.charGroupRing Ψ.charGroupRing :=
    (Set.charGroupRing.restrictAlgHom hΨ).toRingHom.toAlgebra
  have hmap : Ideal.map (Set.charGroupRing.restrictAlgHom hΨ).toRingHom (Ideal.span {x}) ≤
      Ideal.span {Set.charGroupRing.restrictAlgHom hΨ θ} := by
    rw [← hfitt]
    change Ideal.map (algebraMap Ψ₀.charGroupRing Ψ.charGroupRing)
        (TauCeti.fittingIdeal Ψ₀.charGroupRing M 0) ≤ _
    simpa [TauCeti.fittingIdeal_baseChange] using hle
  have hx_mem : Set.charGroupRing.restrictAlgHom hΨ x ∈
      Ideal.span {Set.charGroupRing.restrictAlgHom hΨ θ} :=
    hmap (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))
  rw [Ideal.mem_span_singleton] at hx_mem
  obtain ⟨y, hy⟩ := hx_mem
  obtain ⟨yLift, rfl⟩ := Set.charGroupRing.restrictAlgHom_surjective hΨ y
  have heq : x = θ * yLift := by
    apply restrictAlgHom_prod_injective hΨ hΨ' hcover
    apply Prod.ext
    · change Set.charGroupRing.restrictAlgHom hΨ x =
        Set.charGroupRing.restrictAlgHom hΨ (θ * yLift)
      rw [map_mul, hy]
    · change Set.charGroupRing.restrictAlgHom hΨ' x =
        Set.charGroupRing.restrictAlgHom hΨ' (θ * yLift)
      rw [map_mul, hx', hθ', zero_mul]
  rw [hfitt, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  exact ⟨yLift, heq⟩

/-- Non-zerodivisor criterion in `R_Ψ` (DK §7.1, `bs-refs/dk.txt` L2357): over an integral domain
`O` in which `#G ≠ 0`, an element `θ ∈ R_Ψ` whose coordinate at every `ψ ∈ Ψ` is nonzero is a
non-zerodivisor in `R_Ψ`. -/
theorem mem_nonZeroDivisors_charGroupRing_of_ne_zero [IsDomain O] [Finite G]
    (hG : (Nat.card G : O) ≠ 0) {Ψ : Set (G →* Oˣ)} {θ : Ψ.charGroupRing}
    (hθ : ∀ ψ : Ψ, (θ : Ψ → O) ψ ≠ 0) :
    θ ∈ nonZeroDivisors Ψ.charGroupRing :=
  (Set.charGroupRing.mem_nonZeroDivisors_iff Ψ hG θ).mpr hθ

end CharacterGroupRingQuotient

end Lib.BrumerStark
