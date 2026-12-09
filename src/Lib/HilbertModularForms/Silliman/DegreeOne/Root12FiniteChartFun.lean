module

public import Lib.HilbertModularForms.Silliman.DegreeOne.ModPCuspSep
public import Lib.HilbertModularForms.Silliman.DegreeOne.Root12FiniteChart
public import TauCeti.NumberTheory.ModularForms.WeakForm
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Holomorphic

/-!
# `finiteChart` Holomorphic Weak Forms (`g = 1`)

Constructs `finiteChartFun` (weight-0 weak form on `Γ(N)` attached to `finiteChart`), its ring
and slash-equivariance properties, `complex_fun_ext_of_nhdsNE`, and
`boundedAtImInfty_of_pow_twelve`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Filter Matrix.SpecialLinearGroup MulOpposite NumberField
  OnePoint Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Manifold Matrix MatrixGroups ModularForm Real Topology

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section FiniteChartWeakForm

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

lemma finiteChart_ne_infty (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (r : let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
      projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) (τ : ℍ) :
    ((r.1.1 : modularFunctionField N) :
        MeromorphicFunction ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := by
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  let ψ : LOneK N m hmN →+* MeromorphicFunction
      ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
    (modularFunctionField N).subtype.comp (LOneK N m hmN).subtype
  have hmem : ∀ a ∈ Algebra.adjoin B.RLoc {(jUnit hmN : LOneK N m hmN)},
      ψ a ∈ jPolynomialSubalgebra N := fun a ha ↦ by
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.mp hy]
      have hj : ψ (jUnit hmN : LOneK N m hmN) = Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          ModularGroup.jMeromorphicFunction := coe_modularFunctionFieldMapOfLevelOne_apply _
      rw [hj]; exact Algebra.subset_adjoin (Set.mem_singleton _)
    | algebraMap c =>
      change ((modularFunctionFieldConst N (cycFieldToCycN hmN (B.toCyclotomicField c))).1 :
          MeromorphicFunction _) ∈ jPolynomialSubalgebra N
      rw [coe_modularFunctionFieldConst_apply]
      exact (jPolynomialSubalgebra N).algebraMap_mem _
    | add _ _ _ _ ha hb =>
      rw [RingHom.map_add ψ]; exact Subalgebra.add_mem _ ha hb
    | mul _ _ _ _ ha hb =>
      rw [RingHom.map_mul ψ]; exact Subalgebra.mul_mem _ ha hb
  let A_ad := Algebra.adjoin B.RLoc {(jUnit hmN : LOneK N m hmN)}
  let φ : A_ad →+* jPolynomialSubalgebra N :=
    (ψ.comp A_ad.val.toRingHom).codRestrict _ fun a ↦ hmem a.1 a.2
  have hint : IsIntegral (jPolynomialSubalgebra N) (ψ r.1) := by
    obtain ⟨P, hP_mon, hP_eval⟩ := r.2
    refine ⟨P.map φ, hP_mon.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (jPolynomialSubalgebra N) _).comp φ =
        ψ.comp (algebraMap A_ad (LOneK N m hmN)) := RingHom.ext fun a ↦ rfl
    rw [hcomp, ← Polynomial.hom_eval₂]
    exact (congrArg ψ hP_eval).trans (map_zero _)
  exact ((_root_.CongruenceSubgroup.Gamma N).isIntegral_adjoin_jMeromorphicFunction_iff _).mp hint τ

/-- Weight-0 weak form on `Γ(N)` induced by an element of `finiteChart B.RLoc (jUnit hmN)`. -/
def finiteChartFun (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (r : let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
      projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) (τ : ℍ) : ℂ :=
  ((r.1.1 : modularFunctionField N) :
    MeromorphicFunction ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient).finitePart
    (ofQuotient (Quotient.mk _ τ))

lemma finiteChartFun_coe_eq (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (r : let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
      projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) (τ : ℍ) :
    ((finiteChartFun B hmN r τ : ℂ) : OnePoint ℂ) =
      ((r.1.1 : modularFunctionField N) :
        MeromorphicFunction ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) :=
  MeromorphicFunction.coe_finitePart (finiteChart_ne_infty B hmN r τ)

lemma finiteChartFun_isWeakForm (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N)
    (r : let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
      projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) :
    IsWeakForm (_root_.CongruenceSubgroup.Gamma N) 0 (finiteChartFun B hmN r) :=
  isWeakForm_finitePart_ofQuotient_mk (finiteChart_ne_infty B hmN r)

lemma finiteChartFun_ne_zero (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    {r : let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
      projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)}
    (hr : r ≠ 0) : finiteChartFun B hmN r ≠ 0 := by
  intro h0; apply hr; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
  let F : MeromorphicFunction
      ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient := r.1.1.1
  change F = 0
  refine DFunLike.coe_injective <| F.continuous.ext_on
    Subgroup.CompactifiedQuotient.dense_range_ofQuotient
    (0 : MeromorphicFunction _).continuous (by
      rintro _ ⟨q, rfl⟩
      induction q using Quotient.inductionOn with | h τ =>
      rw [← finiteChartFun_coe_eq B hmN r τ, congrFun h0 τ]; simp)

lemma finiteChartFun_eventually_ne_zero (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N)
    {r : let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
      projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)}
    (hr : r ≠ 0) (τ : ℍ) :
    ∀ᶠ u in 𝓝[≠] (τ : ℂ), finiteChartFun B hmN r (ofComplex u) ≠ 0 := by
  have hr_an : AnalyticOnNhd ℂ (fun u ↦ finiteChartFun B hmN r (ofComplex u)) {z : ℂ | 0 < z.im} :=
    ((UpperHalfPlane.mdifferentiable_iff.mp (finiteChartFun_isWeakForm B hmN r).mdifferentiable).congr
      fun _ _ ↦ rfl).analyticOnNhd isOpen_upperHalfPlaneSet
  have hnz : _root_.meromorphicOrderAt (fun u ↦ finiteChartFun B hmN r (ofComplex u)) (τ : ℂ) ≠ ⊤ := by
    have hall : ∀ z ∈ {z : ℂ | 0 < z.im},
        _root_.meromorphicOrderAt (fun u ↦ finiteChartFun B hmN r (ofComplex u)) z ≠ ⊤ :=
      (MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem
        (fun z hz ↦ (hr_an z hz).meromorphicAt)
        ⟨⟨Complex.I, by simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩).mp <| by
        by_contra! htop
        exact finiteChartFun_ne_zero B hmN hr (funext fun z ↦ by
          simpa only [ofComplex_apply_of_im_pos z.im_pos, Pi.zero_apply] using
            ((hr_an _ z.im_pos).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
              continuousAt_const).mp (meromorphicOrderAt_eq_top_iff.mp (htop _ z.im_pos)) |>.eq_of_nhds)
    exact hall (τ : ℂ) τ.im_pos
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hr_an (τ : ℂ) τ.im_pos).meromorphicAt).mp hnz

lemma finiteChartFun_slash_diagSL (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N)
    (r : let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
      projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN))
    (a : (ZMod N)ˣ) {γ : SL(2, ℤ)}
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ = diagSL N a) :
    (finiteChartFun B hmN r ∣[(0 : ℤ)] γ) =
      finiteChartFun B hmN (gActionFinChart B hmN a r) := by
  ext τ
  change ((fun τ' ↦ (r.1.1.1 : MeromorphicFunction _).finitePart
      (ofQuotient (Quotient.mk _ τ'))) ∣[(0 : ℤ)] γ) τ = _
  rw [TauCeti.finitePart_ofQuotient_slash_zero, ← modularFunctionActionZMod_map, hγ,
    ← coe_unop_modularFunctionFieldActionZMod_apply, ← modularFunctionFieldGLAction_toGL]
  rfl

lemma finiteChartFun_slash_eq_of_mem_Gamma1 (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N)
    (r : let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
      projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    (finiteChartFun B hmN r ∣[(0 : ℤ)] γ) = finiteChartFun B hmN r := by
  rw [Gamma1_mem] at hγ
  have hmem : (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ : GL (Fin 2) (ZMod N)) ∈
      HOneKSubgroup N m hmN :=
    ⟨by simpa using hγ.2.2, by simpa using hγ.1, by simp⟩
  ext τ
  change ((fun τ' ↦ (r.1.1.1 : MeromorphicFunction _).finitePart
      (ofQuotient (Quotient.mk _ τ'))) ∣[(0 : ℤ)] γ) τ = _
  rw [TauCeti.finitePart_ofQuotient_slash_zero, ← modularFunctionActionZMod_map,
    ← coe_unop_modularFunctionFieldActionZMod_apply, ← modularFunctionFieldGLAction_toGL,
    r.1.2 _ hmem]
  rfl

lemma finiteChartFun_mul (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (r₁ r₂ : let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
      projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) (τ : ℍ) :
    finiteChartFun B hmN (r₁ * r₂) τ = finiteChartFun B hmN r₁ τ * finiteChartFun B hmN r₂ τ := by
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  apply OnePoint.coe_injective
  rw [finiteChartFun_coe_eq]
  have hm : ((r₁ * r₂).1.1.1 : MeromorphicFunction _) =
      (r₁.1.1.1 : MeromorphicFunction _) * (r₂.1.1.1 : MeromorphicFunction _) := by
    rw [Subalgebra.coe_mul, Subfield.coe_mul, Subfield.coe_mul]
  rw [hm]
  exact MeromorphicFunction.mul_apply_of_eq_coe (finiteChartFun_coe_eq B hmN r₁ τ).symm
    (finiteChartFun_coe_eq B hmN r₂ τ).symm

lemma finiteChartFun_add (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (r₁ r₂ : let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
      projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) (τ : ℍ) :
    finiteChartFun B hmN (r₁ + r₂) τ = finiteChartFun B hmN r₁ τ + finiteChartFun B hmN r₂ τ := by
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  apply OnePoint.coe_injective
  rw [finiteChartFun_coe_eq]
  have ha : ((r₁ + r₂).1.1.1 : MeromorphicFunction _) =
      (r₁.1.1.1 : MeromorphicFunction _) + (r₂.1.1.1 : MeromorphicFunction _) := by
    rw [Subalgebra.coe_add, Subfield.coe_add, Subfield.coe_add]
  rw [ha]
  exact MeromorphicFunction.add_apply_of_eq_coe (finiteChartFun_coe_eq B hmN r₁ τ).symm
    (finiteChartFun_coe_eq B hmN r₂ τ).symm

lemma finiteChartFun_algebraMap (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) (c : B.RLoc) (τ : ℍ) :
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    finiteChartFun B hmN
        (algebraMap B.RLoc (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) c) τ =
      cyclotomicFieldToComplex m (B.toCyclotomicField c) := by
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  apply OnePoint.coe_injective
  rw [finiteChartFun_coe_eq]
  have halg : (algebraMap B.RLoc (projectiveLineNormalization.finiteChart B.RLoc
      (jUnit hmN)) c).1 = rLocToLOneK B hmN c := rfl
  have hc : (((algebraMap B.RLoc (projectiveLineNormalization.finiteChart B.RLoc
      (jUnit hmN)) c).1.1 : modularFunctionField N) : MeromorphicFunction _) =
      (modularFunctionFieldConst N (cycFieldToCycN hmN (B.toCyclotomicField c))).1 := by
    rw [halg]; rfl
  rw [hc, coe_modularFunctionFieldConst_apply]
  change ((algebraMap ℂ (MeromorphicFunction _)
      (cyclotomicFieldToComplex m (B.toCyclotomicField c)))
    (ofQuotient (Quotient.mk _ τ)) : OnePoint ℂ) = _
  simp

lemma complex_fun_ext_of_nhdsNE {u v : ℍ → ℂ} (hu : MDiff u) (hv : MDiff v)
    (hev : ∀ τ : ℍ, (u ∘ ofComplex) =ᶠ[𝓝[≠] (τ : ℂ)] (v ∘ ofComplex)) : u = v :=
  funext fun τ ↦ by
    simpa only [Function.comp_apply, ofComplex_apply_of_im_pos τ.im_pos] using
      (((UpperHalfPlane.mdifferentiable_iff.mp hu).analyticOnNhd
          isOpen_upperHalfPlaneSet _ τ.im_pos).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        ((UpperHalfPlane.mdifferentiable_iff.mp hv).analyticOnNhd
          isOpen_upperHalfPlaneSet _ τ.im_pos).continuousAt).mp (hev τ) |>.eq_of_nhds

lemma boundedAtImInfty_of_pow_twelve {f : ℍ → ℂ}
    (hf12 : IsBoundedAtImInfty (f ^ 12)) : IsBoundedAtImInfty f := by
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, Asymptotics.isBigO_iff] at hf12 ⊢
  obtain ⟨C, hC⟩ := hf12
  refine ⟨max C 1, Filter.Eventually.mono hC fun τ hτ ↦ ?_⟩
  by_cases h1 : ‖f τ‖ ≤ 1
  · simp [h1.trans (le_max_right C 1)]
  · have hpow : ‖f τ‖ ≤ ‖(f ^ 12) τ‖ := by
      rw [Pi.pow_apply, norm_pow]; exact le_self_pow₀ (lt_of_not_ge h1).le (by decide)
    exact hpow.trans (hτ.trans (by simp [le_max_left C 1]))

end FiniteChartWeakForm

end Lib.HilbertModularForms.Silliman.DegreeOne
