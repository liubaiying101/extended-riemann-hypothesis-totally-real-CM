module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexFunctionFieldEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1FunctionField
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleAct
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.Uniqueness

/-!
# Generic-Point Evaluation and Constant-Field Embeddings (`K1ConstHom`)

1. `genericPtFieldMap`, `specMap_genericPtFieldMap_fromSpecStalk`, `specCPt`,
   `ofSection_eq_genericPtFieldMap`: evaluation of sections through the generic point.
2. `schemeConstRingHom`, `schemeConstFieldHom`, `orbitBaseConstHom`, `orbitK1ConstHom`:
   canonical embeddings of `M.KGlob = FractionRing M.OGlob` into `K(Z_{c₀})` and `K(U'_{c₀, T})`,
   compatible with `orbitK1ToBase`, `orbitK1Act`, `orbitK1ScaleAct`, and `genericPtFieldMap`.
3. Algebraic/analytic helper lemmas (`homog_eval_eq_leadingCoeff_mul_prod_roots`,
   `exists_root_eqOn_of_prod_zero`, `exists_clear_denom_poly`) for `K1AlgConst`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  Polynomial TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.PointFn New.Variety
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

universe u

section GenericPtFieldMap

/-- The function-field embedding `K(X) ⟶ R` through which a local-ring point `f : Spec R ⟶ X`
hitting the generic point factors. -/
def genericPtFieldMap {X : Scheme.{u}} [IrreducibleSpace X] {R : CommRingCat.{u}}
    [IsLocalRing R] (f : Spec R ⟶ X) (hf : f (IsLocalRing.closedPoint R) = genericPoint X) :
    X.functionField ⟶ R :=
  X.presheaf.stalkSpecializes (Inseparable.of_eq hf).specializes ≫ Scheme.stalkClosedPointTo f

lemma specMap_genericPtFieldMap_fromSpecStalk {X : Scheme.{u}} [IrreducibleSpace X]
    {R : CommRingCat.{u}} [IsLocalRing R] (f : Spec R ⟶ X)
    (hf : f (IsLocalRing.closedPoint R) = genericPoint X) :
    Spec.map (genericPtFieldMap f hf) ≫ X.fromSpecStalk (genericPoint X) = f := by
  rw [genericPtFieldMap, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

/-- The closed point of `Spec ℂ`, typed as a point of the scheme `Spec ℂ`. -/
abbrev specCPt : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ

lemma ofSection_eq_genericPtFieldMap {X : Scheme.{0}} [IrreducibleSpace X]
    {pt : Spec (CommRingCat.of ℂ) ⟶ X} (hpt : pt specCPt = genericPoint X)
    {W : X.Opens} [Nonempty W] (hW : LandsIn pt W) (s : Γ(X, W)) :
    PointFn.ofSection s (CommRingCat.of ℂ) pt =
      genericPtFieldMap pt hpt (X.germToFunctionField W s) := by
  have hgenW : genericPoint X ∈ W := hpt ▸ landsIn_iff_mem.1 hW
  have hfac := specMap_genericPtFieldMap_fromSpecStalk pt hpt
  have h1 := PointFn.ofSection_appLE (x := Spec.map (genericPtFieldMap pt hpt))
    (X.fromSpecStalk (genericPoint X)) (W := ⊤)
    (landsIn_fromSpecStalk hgenW) s landsIn_top
  rw [hfac] at h1
  rw [← h1]
  have htop : (X.fromSpecStalk (genericPoint X)).appLE W ⊤ (landsIn_fromSpecStalk hgenW) s =
      (Scheme.ΓSpecIso X.functionField).inv (X.germToFunctionField W s) := by
    have h2 := PointFn.ofSection_fromSpecStalk hgenW s
    rw [PointFn.ofSection_eq (landsIn_fromSpecStalk hgenW), PointFn.evalSection] at h2
    have h3 : (Scheme.ΓSpecIso X.functionField).hom
        ((X.fromSpecStalk (genericPoint X)).appLE W ⊤ (landsIn_fromSpecStalk hgenW) s) =
        X.germToFunctionField W s := h2
    rw [← h3]
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso X.functionField).hom_inv_id _).symm
  rw [htop]
  exact PointFn.ofSection_ΓSpecIso_inv (genericPtFieldMap pt hpt) (X.germToFunctionField W s)

end GenericPtFieldMap

section SchemeConstHom

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Ring hom `M.OGlob →+* X.functionField` induced by `s : X ⟶ Spec M.OGlob`. -/
def schemeConstRingHom (M : S7CommonGlobalModels P p m_aux hpm) {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (s : X ⟶ Spec (.of M.OGlob)) :
    M.OGlob →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫ s.appTop ≫ X.germToFunctionField ⊤).hom

lemma genericPtFieldMap_comp_schemeConstRingHom (M : S7CommonGlobalModels P p m_aux hpm)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (s : X ⟶ Spec (.of M.OGlob))
    (pt : Spec (.of ℂ) ⟶ X) (hpt : pt specCPt = genericPoint X)
    (hpt_s : pt ≫ s = Spec.map (CommRingCat.ofHom M.ιO)) :
    (genericPtFieldMap pt hpt).hom.comp (schemeConstRingHom M s) = M.ιO := by
  ext r
  simp only [RingHom.comp_apply, schemeConstRingHom, CommRingCat.hom_comp]
  change genericPtFieldMap pt hpt (X.germToFunctionField ⊤
    (s.appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv r))) = M.ιO r
  rw [← ofSection_eq_genericPtFieldMap hpt landsIn_top, PointFn.ofSection_appTop, hpt_s]
  exact PointFn.ofSection_ΓSpecIso_inv (CommRingCat.ofHom M.ιO) r

lemma schemeConstRingHom_injective (M : S7CommonGlobalModels P p m_aux hpm)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (s : X ⟶ Spec (.of M.OGlob))
    (pt : Spec (.of ℂ) ⟶ X) (hpt : pt specCPt = genericPoint X)
    (hpt_s : pt ≫ s = Spec.map (CommRingCat.ofHom M.ιO)) :
    Function.Injective (schemeConstRingHom M s) :=
  Function.Injective.of_comp (f := (genericPtFieldMap pt hpt).hom) <| by
    rw [← RingHom.coe_comp, genericPtFieldMap_comp_schemeConstRingHom M s pt hpt hpt_s]
    exact M.hιO

/-- Constant field embedding `M.KGlob →+* X.functionField` from `s : X ⟶ Spec M.OGlob`. -/
def schemeConstFieldHom (M : S7CommonGlobalModels P p m_aux hpm) {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (s : X ⟶ Spec (.of M.OGlob))
    (hinj : Function.Injective (schemeConstRingHom M s)) :
    M.KGlob →+* X.functionField :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  IsFractionRing.lift hinj

lemma schemeConstFieldHom_algebraMap (M : S7CommonGlobalModels P p m_aux hpm) {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (s : X ⟶ Spec (.of M.OGlob))
    (hinj : Function.Injective (schemeConstRingHom M s)) (r : M.OGlob) :
    schemeConstFieldHom M s hinj (algebraMap M.OGlob M.KGlob r) = schemeConstRingHom M s r := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  exact IsFractionRing.lift_algebraMap hinj r

lemma genericPtFieldMap_comp_schemeConstFieldHom (M : S7CommonGlobalModels P p m_aux hpm)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (s : X ⟶ Spec (.of M.OGlob))
    (hinj : Function.Injective (schemeConstRingHom M s))
    (pt : Spec (.of ℂ) ⟶ X) (hpt : pt specCPt = genericPoint X)
    (hpt_s : pt ≫ s = Spec.map (CommRingCat.ofHom M.ιO)) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    (genericPtFieldMap pt hpt).hom.comp (schemeConstFieldHom M s hinj) =
      IsFractionRing.lift M.hιO := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  refine IsFractionRing.ringHom_ext (A := M.OGlob) fun r ↦ ?_
  simp only [RingHom.comp_apply, schemeConstFieldHom_algebraMap, IsFractionRing.lift_algebraMap]
  exact RingHom.congr_fun (genericPtFieldMap_comp_schemeConstRingHom M s pt hpt hpt_s) r

lemma dominantFunctionFieldMap_comp_schemeConstFieldHom (M : S7CommonGlobalModels P p m_aux hpm)
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (sX : X ⟶ Spec (.of M.OGlob)) (sY : Y ⟶ Spec (.of M.OGlob))
    (hinjX : Function.Injective (schemeConstRingHom M sX))
    (hinjY : Function.Injective (schemeConstRingHom M sY))
    (f : X ⟶ Y) [IsDominant f] (hf : f ≫ sY = sX) :
    (dominantFunctionFieldMap f).hom.comp (schemeConstFieldHom M sY hinjY) =
      schemeConstFieldHom M sX hinjX := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  refine IsFractionRing.ringHom_ext (A := M.OGlob) fun r ↦ ?_
  simp only [RingHom.comp_apply, schemeConstFieldHom_algebraMap,
    schemeConstRingHom, CommRingCat.hom_comp]
  change (dominantFunctionFieldMap f) (Y.germToFunctionField ⊤
    (sY.appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv r))) =
    X.germToFunctionField ⊤ (sX.appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv r))
  have hcmp := ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap f ⊤)
    (sY.appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv r))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcmp
  rw [hcmp, ← hf]
  rfl

lemma orbitK1_genericPoint_exists (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
    ∃ τ₀ : HilbertHalfSpace F,
      ((orbitK1Closure M 𝔫 c₀ T).point τ₀).left specCPt = genericPoint (orbitK1Scheme M 𝔫 c₀ T) := by
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
  obtain ⟨τ₀, -, hd⟩ := exists_generic_orbitK1Closure M 𝔫 c₀ T
  refine ⟨τ₀, ?_⟩
  have h1 : closure (Set.range fun _ : Unit ↦
      ((orbitK1Closure M 𝔫 c₀ T).point τ₀).left specCPt) = Set.univ := hd.closure_range
  have h_rng : Set.range (fun _ : Unit ↦ ((orbitK1Closure M 𝔫 c₀ T).point τ₀).left specCPt) =
      {((orbitK1Closure M 𝔫 c₀ T).point τ₀).left specCPt} := by ext x; simp
  rw [h_rng] at h1
  exact ((genericPoint_spec (orbitK1Scheme M 𝔫 c₀ T)).eq
    (isGenericPoint_def.mpr (h1.trans Set.top_eq_univ.symm))).symm

/-- Constant field embedding `M.KGlob →+* K(U'_{c₀, T})`. -/
def orbitK1ConstHom (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
    M.KGlob →+* (orbitK1Scheme M 𝔫 c₀ T).functionField :=
  letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
  let τ₀ := (orbitK1_genericPoint_exists M 𝔫 c₀ T).choose
  schemeConstFieldHom M (orbitK1Base M 𝔫 c₀ T)
    (schemeConstRingHom_injective M (orbitK1Base M 𝔫 c₀ T)
      ((orbitK1Closure M 𝔫 c₀ T).point τ₀).left
      (orbitK1_genericPoint_exists M 𝔫 c₀ T).choose_spec
      (Over.w ((orbitK1Closure M 𝔫 c₀ T).point τ₀)))

/-- Constant field embedding `M.KGlob →+* K(Z_{c₀})`. -/
def orbitBaseConstHom (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    M.KGlob →+* (orbitBaseScheme M 𝔫 c₀).functionField :=
  letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
    isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  let τ₀ := (orbitK1_genericPoint_exists M 𝔫 c₀ (muLine P 𝔫)).choose
  schemeConstFieldHom M (orbitBaseBase M 𝔫 c₀)
    (schemeConstRingHom_injective M (orbitBaseBase M 𝔫 c₀)
      ((orbitBaseClosure M 𝔫 c₀).point τ₀).left
      (by
        rw [← orbitK1ToBase_point M 𝔫 c₀ (muLine P 𝔫), Over.comp_left, Scheme.Hom.comp_apply,
          (orbitK1_genericPoint_exists M 𝔫 c₀ (muLine P 𝔫)).choose_spec,
          genericPoint_map_of_isDominant])
      (Over.w ((orbitBaseClosure M 𝔫 c₀).point τ₀)))

lemma orbitK1ToBase_comp_constHom (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
    letI : IsDominant (orbitK1ToBase M 𝔫 c₀ T).left := isDominant_orbitK1ToBase M 𝔫 c₀ T
    (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ T).left).hom.comp (orbitBaseConstHom M 𝔫 c₀) =
      orbitK1ConstHom M 𝔫 c₀ T := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
  let : IsDominant (orbitK1ToBase M 𝔫 c₀ T).left := isDominant_orbitK1ToBase M 𝔫 c₀ T
  exact dominantFunctionFieldMap_comp_schemeConstFieldHom M _ _ _ _ _
    (Over.w (orbitK1ToBase M 𝔫 c₀ T))

lemma orbitK1ScaleAct_comp_constHom (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (a : (ZMod (pPartNorm p 𝔫))ˣ) :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    (dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom).hom.comp
        (orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫)) =
      orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫) := by
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  exact dominantFunctionFieldMap_comp_schemeConstFieldHom M _ _ _ _ _
    (Over.w (orbitK1ScaleActOver M 𝔫 c₀ a))

lemma orbitK1Act_comp_constHom (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (h : OrbitG0 M 𝔫 c₀) :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
    (dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ T h).asIso.hom).hom.comp
        (orbitK1ConstHom M 𝔫 c₀ T) =
      orbitK1ConstHom M 𝔫 c₀ T := by
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
  exact dominantFunctionFieldMap_comp_schemeConstFieldHom M _ _ _ _ _
    (Over.w (orbitK1ActOver M 𝔫 c₀ T h))

end SchemeConstHom

section PolyAnalyticHelpers

lemma homog_eval_eq_leadingCoeff_mul_prod_roots (Q : ℂ[X]) (u v : ℂ) :
    ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * u ^ k * v ^ (Q.natDegree - k) =
      Q.leadingCoeff * (Q.roots.map fun r ↦ u - r * v).prod := by
  have hsplits : Q.Splits := IsAlgClosed.splits Q
  have hcard : Q.roots.card = Q.natDegree := hsplits.natDegree_eq_card_roots.symm
  by_cases hv : v = 0
  · subst hv
    rw [Finset.sum_eq_single Q.natDegree
      (fun k hk hkne ↦ by
        have hpos : 0 < Q.natDegree - k := by
          have := Finset.mem_range.mp hk; omega
        rw [zero_pow hpos.ne', mul_zero])
      (fun h ↦ absurd (Finset.self_mem_range_succ Q.natDegree) h)]
    simp only [Nat.sub_self, pow_zero, mul_one, mul_zero, sub_zero]
    rw [Multiset.map_const', Multiset.prod_replicate, hcard, Polynomial.coeff_natDegree]
  · have hsum : ∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * u ^ k * v ^ (Q.natDegree - k) = v ^ Q.natDegree * Q.eval (u / v) := by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [div_pow, show v ^ Q.natDegree = v ^ k * v ^ (Q.natDegree - k) by
        rw [← pow_add, Nat.add_sub_of_le hk_le]]
      field_simp [hv]
    rw [hsum, hsplits.eval_eq_prod_roots (u / v)]
    have hprod : v ^ Q.natDegree * (Q.roots.map fun r ↦ u / v - r).prod =
        (Q.roots.map fun r ↦ u - r * v).prod := by
      rw [← hcard]
      induction Q.roots using Multiset.induction with
      | empty => simp
      | cons r S ih =>
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]
        calc v ^ S.card * v * ((u / v - r) * (Multiset.map (fun r ↦ u / v - r) S).prod)
            = (v * (u / v - r)) * (v ^ S.card * (Multiset.map (fun r ↦ u / v - r) S).prod) := by ring
          _ = (u - r * v) * (Multiset.map (fun r ↦ u - r * v) S).prod := by
            rw [ih]; congr 1; field_simp [hv]
    calc v ^ Q.natDegree * (Q.leadingCoeff * (Multiset.map (fun r ↦ u / v - r) Q.roots).prod)
        = Q.leadingCoeff * (v ^ Q.natDegree * (Multiset.map (fun r ↦ u / v - r) Q.roots).prod) := by ring
      _ = Q.leadingCoeff * (Multiset.map (fun r ↦ u - r * v) Q.roots).prod := by rw [hprod]

lemma exists_root_eqOn_of_prod_zero {F : Type} [Field F] [NumberField F]
    {S : Multiset ℂ} {N : Set (InfinitePlace F → ℂ)}
    (hN_open : IsOpen N) (hN_conn : IsConnected N)
    {f₁ f₂ : (InfinitePlace F → ℂ) → ℂ} (hf₁ : AnalyticOnNhd ℂ f₁ N) (hf₂ : AnalyticOnNhd ℂ f₂ N)
    (hprod : ∀ e ∈ N, (S.map fun r ↦ f₁ e - r * f₂ e).prod = 0) :
    ∃ r ∈ S, ∀ e ∈ N, f₁ e = r * f₂ e := by
  induction S using Multiset.induction with
  | empty =>
    obtain ⟨e, he⟩ := hN_conn.nonempty
    exact absurd (hprod e he) (by simp)
  | cons r S ih =>
    have hf_lin : AnalyticOnNhd ℂ (fun e ↦ f₁ e - r * f₂ e) N :=
      hf₁.sub (analyticOnNhd_const.mul hf₂)
    have hf_rest : AnalyticOnNhd ℂ (fun e ↦ (S.map fun a ↦ f₁ e - a * f₂ e).prod) N := by
      clear hprod ih
      induction S using Multiset.induction with
      | empty => simpa using analyticOnNhd_const
      | cons a T ihT =>
        simpa [Multiset.map_cons, Multiset.prod_cons] using
          (hf₁.sub (analyticOnNhd_const.mul hf₂)).mul ihT
    have hmul : ∀ e ∈ N, (f₁ e - r * f₂ e) * (S.map fun a ↦ f₁ e - a * f₂ e).prod = 0 :=
      fun e he ↦ by simpa [Multiset.map_cons, Multiset.prod_cons] using hprod e he
    rcases AnalyticOnNhd.eqOn_zero_or_eqOn_zero_of_mul_eq_zero hf_lin hf_rest
        hN_conn.isPreconnected hN_open hmul with h1 | h2
    · exact ⟨r, Multiset.mem_cons_self r S, fun e he ↦ sub_eq_zero.mp (h1 he)⟩
    · obtain ⟨a, haS, ha⟩ := ih fun e he ↦ h2 he
      exact ⟨a, Multiset.mem_cons_of_mem haS, ha⟩

lemma exists_clear_denom_poly {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) {K : Type*} [Field K] (ι : M.KGlob →+* K) {y : K}
    (hy : @IsAlgebraic M.KGlob K _ _ ι.toAlgebra y) :
    ∃ Q : Polynomial M.OGlob, Q ≠ 0 ∧
      Q.eval₂ (ι.comp (algebraMap M.OGlob M.KGlob)) y = 0 := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob K := ι.toAlgebra
  obtain ⟨P, hP0, hPy⟩ := hy
  have hfrac : ∀ k : ℕ, ∃ a b : M.OGlob, b ≠ 0 ∧
      algebraMap M.OGlob M.KGlob b * P.coeff k = algebraMap M.OGlob M.KGlob a := fun k ↦ by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := M.OGlob) (P.coeff k)
    refine ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, ?_⟩
    rw [← hab, mul_div_cancel₀ _
      ((map_ne_zero_iff (algebraMap M.OGlob M.KGlob)
        (IsFractionRing.injective M.OGlob M.KGlob)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb))]
  choose num den hden0 hden_eq using hfrac
  let D : M.OGlob := ∏ k ∈ P.support, den k
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden0 k
  let Q : Polynomial M.OGlob :=
    ∑ k ∈ P.support, Polynomial.monomial k (num k * ∏ j ∈ P.support.erase k, den j)
  have hQ_map : Q.map (algebraMap M.OGlob M.KGlob) =
      Polynomial.C (algebraMap M.OGlob M.KGlob D) * P := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    have hcoeff : Q.coeff n =
        ∑ k ∈ P.support, (Polynomial.monomial k (num k * ∏ j ∈ P.support.erase k, den j)).coeff n := by
      change (Polynomial.lcoeff M.OGlob n) Q = _
      exact map_sum (Polynomial.lcoeff M.OGlob n) _ _
    rw [hcoeff]
    by_cases hn : n ∈ P.support
    · rw [Finset.sum_eq_single n
        (fun k _ hkn ↦ by rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hkn.symm)
        (fun h ↦ absurd hn h)]
      simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same, map_mul, map_prod]
      have hD_split : D = den n * ∏ j ∈ P.support.erase n, den j :=
        (Finset.mul_prod_erase P.support den hn).symm
      rw [hD_split, map_mul, map_prod]
      have := hden_eq n
      linear_combination (∏ j ∈ P.support.erase n, algebraMap M.OGlob M.KGlob (den j)) * this.symm
    · rw [Finset.sum_eq_zero (fun k hk ↦ by
          rw [Polynomial.coeff_monomial]
          exact Finsupp.single_eq_of_ne fun h ↦ hn (h.symm ▸ hk)),
        map_zero, Polynomial.notMem_support_iff.mp hn, mul_zero]
  have hQ0 : Q ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.map_zero] at hQ_map
    have hD_K : algebraMap M.OGlob M.KGlob D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective M.OGlob M.KGlob)).mpr hD0
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hD_K) hP0) hQ_map.symm
  refine ⟨Q, hQ0, ?_⟩
  rw [← Polynomial.eval₂_map, hQ_map, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have hPy' : P.eval₂ ι y = 0 := hPy
  rw [hPy', mul_zero]

end PolyAnalyticHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
