module

public import Lib.BrumerStark.Core.Defs
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.Core.LValueUnique
import Lib.TateThesis.EulerFactorsInverse
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Parity and Group-Ring Relations for Smoothed `L`-Values and Stickelberger Elements

Proves the finite-`T` archimedean parity properties of smoothed `L`-values and Stickelberger
elements (Dasgupta–Kakde (2023), §2.1), using
`TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin`:

* `Lib.BrumerStark.ideleClassArtinMap_ofCompletion_of_pos` and
  `Lib.BrumerStark.ideleClassArtinMap_ofCompletion_of_neg`: the global Artin symbol of a local
  element at a real place of `F` is `1` when positive and `cmConjAut F H` when negative.
* `Lib.BrumerStark.smoothedLValueT_eq_zero_of_even` and
  `Lib.BrumerStark.smoothedHeckeLZero_eq_zero_of_even`: for totally real `F`, CM abelian `H / F`,
  nonempty `S`, and any even character `χ` (`χ (cmConjAut F H) = 1`), `L_{S,T}(χ, 0) = 0`.
* `Lib.BrumerStark.one_add_cmConjAut_mul_eq_zero_of_isStickelbergerSharpT` and
  `Lib.BrumerStark.two_nsmul_eq_one_sub_cmConjAut_mul_of_isStickelbergerSharpT`:
  `(1 + c) * Θ_{S,T}^# = 0` and `2 • Θ_{S,T}^# = (1 - c) * Θ_{S,T}^#` in `ℤ[Gal(H/F)]`, with
  corollaries for `IsSmoothedLValueAtZero`.
* `Lib.BrumerStark.char_sum_groupRingInvolution`: relates evaluation of `Θ^#` at `χ` to evaluation
  of `Θ = (Θ^#)^#` at `χ⁻¹`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra IsMulCommutative

namespace Lib.BrumerStark

/-! ### Archimedean local Artin symbols for CM extensions of totally real fields -/

private lemma complexConjugationAt_eq_cmConjAut
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsGalois F H]
    (w : InfinitePlace H) {v : InfinitePlace F} [w.LiesOver v] (hw : w.IsRamified F) :
    TauCeti.NumberField.complexConjugationAt F w hw = cmConjAut F H := by
  refine (TauCeti.NumberField.eq_complexConjugationAt F hw ?_).symm
  ext x
  simp [cmConjAut_apply]

private lemma exists_infinitePlace_liesOver
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (v : InfinitePlace F) : ∃ w : InfinitePlace H, w.LiesOver v := by
  let : Algebra F ℂ := v.embedding.toAlgebra
  let ψ : H →ₐ[F] ℂ := IsAlgClosed.lift
  let w : InfinitePlace H := InfinitePlace.mk ψ.toRingHom
  have hcomp : ψ.toRingHom.comp (algebraMap F H) = v.embedding := by
    ext x
    exact ψ.commutes x
  have hlo : w.LiesOver v := by
    rw [InfinitePlace.liesOver_iff_comap_eq, ← InfinitePlace.mk_embedding v]
    change (InfinitePlace.mk ψ.toRingHom).comap (algebraMap F H) = InfinitePlace.mk v.embedding
    rw [InfinitePlace.comap_mk, hcomp]
  exact ⟨w, hlo⟩

/-- At any infinite (hence real) place `v` of a totally real field `F`, a positive element of
`F_vˣ` has trivial global Artin symbol in `Gal(H/F)`. -/
theorem ideleClassArtinMap_ofCompletion_of_pos
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (v : InfinitePlace F) {a : (v.Completion)ˣ}
    (hpos : 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal
      (NumberField.IsTotallyReal.isReal v) (a : v.Completion)) :
    ideleClassArtinMap F H (IdeleClassGroup.ofCompletion (𝓞 F) F v a) = 1 := by
  apply Group.Abelianization.of_injective
  rw [map_one]
  have h1 := of_ideleClassArtinMap F H IsSepClosed.lift
    (IdeleClassGroup.ofCompletion (𝓞 F) F v a)
  rw [IdeleClassGroup.ofCompletion_apply, globalArtinMap_infiniteLocal, toMul_ofMul] at h1
  rw [IdeleClassGroup.ofCompletion_apply, h1]
  exact infiniteLocalArtinAt_eq_one_of_pos (NumberField.IsTotallyReal.isReal v) hpos

/-- At any infinite (hence real) place `v` of a totally real field `F` with CM abelian extension
`H / F`, a negative element of `F_vˣ` has global Artin symbol `cmConjAut F H`. -/
theorem ideleClassArtinMap_ofCompletion_of_neg
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (v : InfinitePlace F) {a : (v.Completion)ˣ}
    (hneg : InfinitePlace.Completion.extensionEmbeddingOfIsReal
      (NumberField.IsTotallyReal.isReal v) (a : v.Completion) < 0) :
    ideleClassArtinMap F H (IdeleClassGroup.ofCompletion (𝓞 F) F v a) = cmConjAut F H := by
  have hv : v.IsReal := NumberField.IsTotallyReal.isReal v
  obtain ⟨w, hw⟩ := exists_infinitePlace_liesOver (H := H) v
  have hwC : w.IsComplex := NumberField.IsTotallyComplex.isComplex w
  have hw_ram : w.IsRamified F := InfinitePlace.isRamified_iff.mpr ⟨hwC, by
    rwa [InfinitePlace.LiesOver.comap_eq w v]⟩
  let := hw
  rw [← complexConjugationAt_eq_cmConjAut (v := v) w hw_ram]
  apply Group.Abelianization.of_injective
  have h1 := of_ideleClassArtinMap F H IsSepClosed.lift
    (IdeleClassGroup.ofCompletion (𝓞 F) F v a)
  rw [IdeleClassGroup.ofCompletion_apply, globalArtinMap_infiniteLocal, toMul_ofMul] at h1
  rw [IdeleClassGroup.ofCompletion_apply, h1]
  exact infiniteLocalArtinAt_eq_complexConjugationAt (K := F) (L := H) (v := v) (w := w)
    hw_ram hneg

/-- Every local archimedean element at an infinite place `v` of totally real `F` maps under
`ideleClassArtinMap F H` to either `1` or `cmConjAut F H`. -/
theorem ideleClassArtinMap_ofCompletion_eq_one_or_cmConjAut
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (v : InfinitePlace F) (a : (v.Completion)ˣ) :
    ideleClassArtinMap F H (IdeleClassGroup.ofCompletion (𝓞 F) F v a) = 1 ∨
      ideleClassArtinMap F H (IdeleClassGroup.ofCompletion (𝓞 F) F v a) = cmConjAut F H := by
  have hv : v.IsReal := NumberField.IsTotallyReal.isReal v
  have hne : InfinitePlace.Completion.extensionEmbeddingOfIsReal hv (a : v.Completion) ≠ 0 :=
    (map_ne_zero _).mpr a.ne_zero
  rcases (lt_or_gt_of_ne hne).symm with hpos | hneg
  · exact Or.inl (ideleClassArtinMap_ofCompletion_of_pos v hpos)
  · exact Or.inr (ideleClassArtinMap_ofCompletion_of_neg v hneg)

/-! ### Vanishing of `smoothedLValueT` for even characters -/

/-- For a totally real field `F`, CM abelian extension `H / F`, nonempty `S`, any finite `T`, and
any even character `χ : Gal(H/F) →* ℂˣ` (`χ (cmConjAut F H) = 1`), the `(S, T)`-smoothed `L`-value
at `0` vanishes: `smoothedLValueT F H S T χ = 0` (Dasgupta–Kakde §2.1). -/
theorem smoothedLValueT_eq_zero_of_even
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS_ne : S.Nonempty)
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    {χ : (H ≃ₐ[F] H) →* ℂˣ} (hχ_even : χ (cmConjAut F H) = 1) :
    smoothedLValueT F H S T χ = 0 := by
  classical
  let hχ := galCharToHecke F H χ
  let hfin := galCharToHecke_isFiniteOrder F H χ
  by_cases hχ1 : χ = 1
  · obtain ⟨v, hvS⟩ := hS_ne
    have hχ_one : ∀ c, hχ c = 1 := fun c ↦ by
      change (χ (ideleClassArtinMap F H c) : ℂ) = 1
      simp [hχ1]
    have hrest_one : ∀ x : (v.adicCompletion F)ˣ, hχ.restrict v (x : v.adicCompletion F) = 1 :=
      fun x ↦ by
        simpa [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom] using
          hχ_one (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v x)
    have hunr : hχ.IsUnramifiedAt v :=
      NumberField.HeckeCharacter.isUnramifiedAt_iff.mpr fun x ↦ by
        change hχ.restrict v ((Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom) x :
          v.adicCompletion F) = 1
        exact hrest_one _
    have hloc : hχ.localValue v = 1 := by
      let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
      obtain ⟨ϖ, hϖ⟩ := val.exists_isUniformizer_of_isCyclic_of_nontrivial
      rw [hunr.localValue_eq ϖ.1 hϖ]
      have hϖ_ne : (ϖ.1 : v.adicCompletion F) ≠ 0 := fun h0 ↦ by
        have hv0 : val (ϖ.1 : v.adicCompletion F) =
            ↑(Valuation.IsRankOneDiscrete.generator val) := hϖ
        rw [h0, map_zero] at hv0
        exact absurd hv0.symm (by simp)
      change hχ.restrict v ((Units.mk0 ϖ.1 hϖ_ne : (v.adicCompletion F)ˣ) :
        v.adicCompletion F) = 1
      exact hrest_one (Units.mk0 ϖ.1 hϖ_ne)
    have hprod0 :
        (∏ w ∈ S, ((1 : ℂ) - if hχ.IsUnramifiedAt w then hχ.localValue w else 0)) = 0 := by
      refine Finset.prod_eq_zero hvS ?_
      simp [hunr, hloc]
    simp only [smoothedLValueT]
    change New.Tower.heckeLContinued hχ hfin 0 *
        (∏ v ∈ S, ((1 : ℂ) - if hχ.IsUnramifiedAt v then hχ.localValue v else 0)) * _ = 0
    rw [hprod0, mul_zero, zero_mul]
  · have hχ_ne1 : hχ ≠ 1 := by
      intro heq
      apply hχ1
      ext σ
      obtain ⟨c, rfl⟩ := ideleClassArtinMap_surjective F H σ
      have hc := congrArg (fun ψ : NumberField.HeckeCharacter (𝓞 F) F ↦ ψ c) heq
      have h1_c : (1 : NumberField.HeckeCharacter (𝓞 F) F) c = 1 := rfl
      have hc' : χ (ideleClassArtinMap F H c) = 1 := by
        apply Units.ext
        simpa [hχ, galCharToHecke] using hc.trans h1_c
      exact congrArg Units.val hc'
    let χa := New.Tower.toAlpogeHecke hχ hfin
    have hL0 : New.Tower.heckeLContinued hχ hfin 0 =
        (χa.discrNormConductor : ℂ) ^ (-(0 / 2 : ℂ)) * (χa.gammaFactor 0)⁻¹ *
          χa.completedLFunction 0 := by
      change χa.continuedLFunction 0 = χa.normalizedLFunction 0
      rw [χa.continuedLFunction_of_not (New.Tower.not_exists_eq_ideleModule_cpow hχ hfin hχ_ne1)]
    let w : InfinitePlace F := Classical.choice inferInstance
    have hwR : w.IsReal := NumberField.IsTotallyReal.isReal w
    have hinf_triv : ∀ a : (w.Completion)ˣ, (χa.infiniteComponent w a : ℂ) = 1 := by
      intro a
      change (χ (ideleClassArtinMap F H (IdeleClassGroup.ofCompletion (𝓞 F) F w a)) : ℂ) = 1
      rcases ideleClassArtinMap_ofCompletion_eq_one_or_cmConjAut (H := H) w a with h1 | hc
      · rw [h1, map_one, Units.val_one]
      · rw [hc, hχ_even, Units.val_one]
    have hparams : (0, (0 : ℝ)) = χa.infiniteParams w := by
      refine χa.infiniteParams_unique w (fun _ ↦ ⟨le_rfl, by norm_num⟩) fun a ↦ ?_
      rw [hinf_triv a]
      simp
    have hwt : χa.infiniteWeight w = 0 := by
      change (χa.infiniteParams w).1 = 0
      rw [← hparams]
    have htau : χa.infiniteTau w = 0 := by
      change (χa.infiniteParams w).2 = 0
      rw [← hparams]
    have hgam_w : χa.infiniteGamma w 0 = 0 := by
      rw [GroundTheory.Global.HeckeCharacter.infiniteGamma, ite_eq_left hwR, htau, hwt]
      simp [Complex.Gammaℝ_eq_zero_iff]
    have hgam0 : χa.gammaFactor 0 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ w) hgam_w
    have hL_zero : New.Tower.heckeLContinued hχ hfin 0 = 0 := by
      rw [hL0, hgam0, inv_zero, mul_zero, zero_mul]
    simp only [smoothedLValueT]
    change New.Tower.heckeLContinued hχ hfin 0 * _ * _ = 0
    rw [hL_zero, zero_mul, zero_mul]

/-- Singleton specialization: `smoothedHeckeLZero F H S q χ = 0` for any even `χ`. -/
theorem smoothedHeckeLZero_eq_zero_of_even
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS_ne : S.Nonempty)
    (q : HeightOneSpectrum (𝓞 F))
    {χ : (H ≃ₐ[F] H) →* ℂˣ} (hχ_even : χ (cmConjAut F H) = 1) :
    smoothedHeckeLZero F H S q χ = 0 := by
  change smoothedLValue F H S q χ = 0
  rw [← smoothedLValueT_singleton]
  exact smoothedLValueT_eq_zero_of_even S hS_ne {q} hχ_even

/-! ### `(1 + c) * Θ_{S,T}^# = 0` and involution `#` -/

/-- If `Θ_sharp ∈ ℤ[Gal(H/F)]` satisfies `IsStickelbergerSharpT F H S T Θ_sharp` with `S.Nonempty`,
then `(1 + cmConjAut F H) * Θ_sharp = 0` in `ℤ[Gal(H/F)]`. -/
theorem one_add_cmConjAut_mul_eq_zero_of_isStickelbergerSharpT
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS_ne : S.Nonempty)
    {T : Finset (HeightOneSpectrum (𝓞 F))}
    {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}
    (hΘ : IsStickelbergerSharpT F H S T Θ_sharp) :
    (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ) +
      MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) * Θ_sharp = 0 := by
  let G := H ≃ₐ[F] H
  let c := cmConjAut F H
  refine eq_of_forall_char_sum_eq fun χ ↦ ?_
  rw [← charEval_intCast_eq_sum, map_mul, map_mul, map_add, map_add,
    MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapRingHom_single, map_one,
    TauCeti.DiagonalizableGroup.point_single_one, TauCeti.DiagonalizableGroup.point_single_one,
    map_one, Units.val_one, charEval_intCast_eq_sum, hΘ χ]
  simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply, Int.cast_zero, zero_mul,
    Finset.sum_const_zero]
  by_cases heven : χ c = 1
  · rw [smoothedLValueT_eq_zero_of_even S hS_ne T heven, mul_zero]
  · have hc2 : χ c * χ c = 1 := by rw [← map_mul, cmConjAut_mul_self, map_one]
    have hsq : (χ c : ℂ) ^ 2 = 1 := by rw [sq, ← Units.val_mul, hc2, Units.val_one]
    have hneg1 : (χ c : ℂ) = -1 := by
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact absurd (Units.ext h1) heven
      · exact hm1
    rw [hneg1, add_neg_cancel, zero_mul]

/-- Corollary: `2 • Θ_sharp = (1 - cmConjAut F H) * Θ_sharp` in `ℤ[Gal(H/F)]`. -/
theorem two_nsmul_eq_one_sub_cmConjAut_mul_of_isStickelbergerSharpT
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS_ne : S.Nonempty)
    {T : Finset (HeightOneSpectrum (𝓞 F))}
    {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}
    (hΘ : IsStickelbergerSharpT F H S T Θ_sharp) :
    (2 : ℤ) • Θ_sharp =
      (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ) -
        MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) * Θ_sharp := by
  have h1 := one_add_cmConjAut_mul_eq_zero_of_isStickelbergerSharpT hS_ne hΘ
  have h1_one : MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ) = 1 := MonoidAlgebra.one_def.symm
  have hc : MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) * Θ_sharp = -Θ_sharp := by
    rw [add_mul, h1_one, one_mul] at h1
    exact eq_neg_of_add_eq_zero_right h1
  rw [sub_mul, h1_one, one_mul, hc, sub_neg_eq_add, two_smul]

/-- Trust-boundary specialization of `one_add_cmConjAut_mul_eq_zero_of_isStickelbergerSharpT`. -/
theorem one_add_cmConjAut_mul_eq_zero_of_isSmoothedLValueAtZero
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS_ne : S.Nonempty)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    {q : HeightOneSpectrum (𝓞 F)} (hqS : q ∉ S)
    {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}
    (hΘ : IsStickelbergerSharp F H S q Θ_sharp) :
    (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ) +
      MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) * Θ_sharp = 0 :=
  one_add_cmConjAut_mul_eq_zero_of_isStickelbergerSharpT hS_ne
    ((isStickelbergerSharp_iff_isStickelbergerSharpT_singleton hS_ram hqS Θ_sharp).mp hΘ)

/-- Trust-boundary specialization of `two_nsmul_eq_one_sub_cmConjAut_mul_of_isStickelbergerSharpT`. -/
theorem two_nsmul_eq_one_sub_cmConjAut_mul_of_isSmoothedLValueAtZero
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS_ne : S.Nonempty)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    {q : HeightOneSpectrum (𝓞 F)} (hqS : q ∉ S)
    {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}
    (hΘ : IsStickelbergerSharp F H S q Θ_sharp) :
    (2 : ℤ) • Θ_sharp =
      (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ) -
        MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) * Θ_sharp :=
  two_nsmul_eq_one_sub_cmConjAut_mul_of_isStickelbergerSharpT hS_ne
    ((isStickelbergerSharp_iff_isStickelbergerSharpT_singleton hS_ram hqS Θ_sharp).mp hΘ)

/-- Character evaluation of the contragredient involution `groupRingInvolution ℤ G Θ` at `χ`
equals the evaluation of `Θ` at `χ⁻¹`. -/
theorem char_sum_groupRingInvolution {G : Type*} [CommGroup G] [Fintype G]
    (Θ : MonoidAlgebra ℤ G) (χ : G →* ℂˣ) :
    (∑ σ : G, ((groupRingInvolution ℤ G Θ).coeff σ : ℂ) * (χ σ : ℂ)) =
      ∑ σ : G, (Θ.coeff σ : ℂ) * ((χ⁻¹ σ : ℂˣ) : ℂ) := by
  rw [← charEval_intCast_eq_sum, ← charEval_intCast_eq_sum]
  induction Θ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a =>
    simp [groupRingInvolution_single, MonoidAlgebra.mapRingHom_single,
      TauCeti.DiagonalizableGroup.point_single]

end Lib.BrumerStark
