module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
import Lib.General.Geometry.SerreTheorem
import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import Lib.Shimura.Deformation.TangentBound
import Lib.Speed
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.DualNumber

/-!
# RM Point Rigidity, Frobenius-Kernel Annihilation, and Dual-Number Drinfeld Lifting

Proves the CM-free RM analogues of `ThetaFamilyRigidity` and `DrinfeldLifting`:
- `rm_eq_zero_of_pairing_eq_zero`: kernel-of-polarization vanishing over local Noetherian rings;
- `rm_nsmul_eq_zero_of_frobenius_eq_zero`: points killed by Frobenius are killed by `p`;
- `rm_drinfeld_lift_ringChar`: lifts `[p]` between any two deformations of `x₀` over `k[ε]`;
- `rm_isLinear_and_pairing_eq_of_reduction`: `𝓞_F`-linearity and pairing preservation for lifts;
- `rm_eq_of_dualNumber_hom`: at every ODD prime `p ≠ 2`, an additive lift of `𝟙` over `k[ε]` forces
  equality of the two `k[ε]`-points of `X.U_ab`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat DualNumber Limits MonoidalCategory
  CartesianMonoidalCategory NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section PointRigidity

open Scheme

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- Two points of `X.fiber z` and `X.fiber z'` over `Spec k[ε]` agree modulo `ε`. -/
def RMAgreeModEps (X : RMConcreteFamily P he hn hr hr1 i ιO C) {k : Type} [Field k]
    {x₀ : Spec (.of k) ⟶ X.U_ab.toScheme}
    {z z' : Spec (.of (TrivSqZeroExt k k)) ⟶ X.U_ab.toScheme}
    (hq : sqZeroReduction k k ≫ z = x₀) (hq' : sqZeroReduction k k ≫ z' = x₀)
    (T : Over (Spec (.of (TrivSqZeroExt k k))))
    (y : T ⟶ X.fiber z) (y' : T ⟶ X.fiber z') : Prop :=
  ∀ (B : CommRingCat) (b : Spec B ⟶ Spec (.of k))
    (t : (Over.map (sqZeroReduction k k)).obj (Over.mk b) ⟶ T),
    (isGroupBaseChange_counit (O := 𝓞 F) z).pointEquiv (t ≫ y) =
      Over.homMk (𝟙 (Spec B)) (by simp [hq, hq']) ≫
        (isGroupBaseChange_counit (O := 𝓞 F) z').pointEquiv (t ≫ y')

private lemma rm_fiberBundle_parallelogram (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S : Scheme} (t : S ⟶ X.U_ab.toScheme) : (X.fiberBundle t).picClass.ParallelogramLaw :=
  fun _ u v ↦ by have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t; simpa
    [hbc.atPoint_picClass_pull, LinearEquiv.map_add, map_sub, LinearEquiv.map_zero] using
    X.parallelogram (hbc.pointEquiv u) (hbc.pointEquiv v)

private lemma rm_fiberBundle_pull_fiberMap (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' S : Scheme} {b : S' ⟶ S} {t' t : _} (h : b ≫ t = t') :
    (X.fiberBundle t).pull (X.fiberMap h).left = X.fiberBundle t' :=
  (LineBundle.pull_comp _ _ _).symm.trans (congrArg X.N_U.pull
    ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t).isPullback.lift_fst _ _ _))

omit [NumberField F] [IsTotallyReal F] in
private lemma rm_comp_natCast_smul {S : Scheme} {A T : Over S} [AddObj A] [ModuleObj (𝓞 F) A]
    (m : ℕ) (u : T ⟶ A) : u ≫ ((m : 𝓞 F) • 𝟙 A) = m • u := by
  rw [ModuleObj.comp_smul, Category.comp_id, Nat.cast_smul_eq_nsmul (𝓞 F)]

private lemma rm_exists_frob_over_sqZero (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (T₀ : Over (Spec (.of (TrivSqZeroExt k k)))) :
    ∃ Fr : (Over.map (sqZeroReduction k k)).obj (Over.mk ((T₀.hom ≫ (specOver k _).hom) ≫
        specMap (frobPow (natCast_eq_zero_of_over_charP (l := p) (𝟙 _)) 1))) ⟶ T₀,
      ∀ {z₁ : Spec (.of (TrivSqZeroExt k k)) ⟶ X.U_ab.toScheme} (v : T₀ ⟶ X.fiber z₁),
        p • (X.fiberBundle z₁).picClass.atPoint v = (X.fiberBundle z₁).picClass.atPoint (Fr ≫ v) := by
  let X_T : Over (Spec (.of k)) := Over.mk (T₀.hom ≫ (specOver k _).hom)
  let Fr : (Over.map (sqZeroReduction k k)).obj (Over.mk (X_T.hom ≫ specMap (frobPow
      (natCast_eq_zero_of_over_charP (l := p) (𝟙 _)) 1))) ⟶ T₀ := Over.homMk (absFrobenius 1 X_T) <| by
    rw [absFrobenius_comm 1 X_T (specOver ..), ← Category.id_comp (absFrobenius ..), comp_absFrobenius]
    simpa [X_T] using _ ≫= Spec.homEquiv.injective (by
      simp only [Spec.homEquiv_apply, Spec.preimage_map, Spec.preimage_comp, Category.assoc]
      ext : 2
      · ext : 2 <;> simp
      · ext : 1 <;> simp [CharP.cast_eq_zero])
  refine ⟨Fr, fun {z₁} v ↦ ?_⟩
  have h := picClass_pull_absFrobenius (l := p) 1 X_T ((X.embeds.isLinearSystem.pull (X.toFamily z₁).left).pull v.left)
  rwa [pow_one, ← LineBundle.pull_comp] at h

private lemma rm_odd_and_not_dvd_card [Fintype (RMLevelIndex P e (r * r * n))]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {k : Type} [Field k] {p : ℕ} [Fact p.Prime]
    [CharP k p] (x₀ : Spec (.of k) ⟶ X.U_ab.toScheme) :
    Odd (Nat.card (RMLevelIndex P e (r * r * n))) ∧ ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) ∧
    ¬ p ∣ Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  let τ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  have hcard1 : Nat.card (RMLevelIndex P e (r * r * n)) = ((r * r * n) ^ Module.finrank ℚ F * polDegree P e) ^ 2 := by
    obtain ⟨e1⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hN0 τ; rw [← Nat.card_congr e1.toEquiv, card_rmDualTorsion P he hN0 τ]
  have hcard2 : Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) = ((r ^ i * (r * r * n)) ^ Module.finrank ℚ F * polDegree P e) ^ 2 := by
    obtain ⟨e2⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hM0 τ; rw [← Nat.card_congr e2.toEquiv, card_rmDualTorsion P he hM0 τ]
  have h_uk : IsUnit ((Nat.card (RMLevelIndex P e (r * r * n)) : ℕ) : k) := by
    rw [← map_natCast (Spec.preimage (x₀ ≫ X.U_ab.ι ≫ C.scheme.hom)).hom]; exact hT.map _
  have h_nd1 : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) := fun ⟨m, hm⟩ ↦ h_uk.ne_zero (by rw [hm, Nat.cast_mul, CharP.cast_eq_zero, zero_mul])
  have hr_dvd : r ∣ Nat.card (RMLevelIndex P e (r * r * n)) := hcard1 ▸ dvd_pow (dvd_mul_of_dvd_left
    (dvd_pow (dvd_mul_of_dvd_left (dvd_mul_right r r) n) Module.finrank_pos.ne') _) two_ne_zero
  refine ⟨hcard1 ▸ (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow, h_nd1, fun hdvd ↦ ?_⟩
  rw [hcard2, show ((r ^ i * (r * r * n)) ^ Module.finrank ℚ F * polDegree P e) ^ 2 = ((r ^ i) ^ Module.finrank ℚ F) ^ 2 *
    ((r * r * n) ^ Module.finrank ℚ F * polDegree P e) ^ 2 by ring, ← hcard1] at hdvd
  rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with h1 | h2
  · exact h_nd1 ((Fact.out : p.Prime).dvd_of_dvd_pow ((Fact.out : p.Prime).dvd_of_dvd_pow ((Fact.out : p.Prime).dvd_of_dvd_pow h1)) |>.trans hr_dvd)
  · exact h_nd1 h2

private lemma rm_nsmul_eq_zero_of_agreeModEps (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {x₀ : Spec (.of k) ⟶ X.U_ab.toScheme} {z : Spec (.of (TrivSqZeroExt k k)) ⟶ X.U_ab.toScheme}
    (hq : sqZeroReduction k k ≫ z = x₀) {T : Over (Spec (.of (TrivSqZeroExt k k)))}
    {y : T ⟶ X.fiber z} (h_agree : RMAgreeModEps X hq hq T y 0) : p • y = 0 := by
  refine OverMorphism.ext (hom_ext_of_cover .one fun _ A t _ ↦ ?_)
  obtain ⟨B, ψ, b, h_over, h_sq, -⟩ := exists_isReductionModEps (t ≫ T.hom)
  let τ : Over.mk (t ≫ T.hom) ⟶ T := Over.homMk t
  have h_tiny : IsInfinitesimal ψ (τ ≫ y) := by simpa [IsInfinitesimal, eq_zero_iff_factors_zero_section] using h_agree B b (Over.homMk _ h_over ≫ τ)
  have h_kill := h_tiny.nsmul_eq_zero (rmConcreteFamily_fiber_smoothOfRelativeDimension X z)
    (mkIdTerminal.from _) (natCast_eq_zero_of_over_charP (l := p) ((t ≫ T.hom) ≫ (specOver k _).hom))
  change (τ ≫ (p • y)).left = (τ ≫ 0).left; rw [comp_nsmul, h_kill, AddMonObj.comp_zero]

private lemma rm_red_of_comp_fiberMap (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {k : Type} [Field k] {x₀ : Spec (.of k) ⟶ X.U_ab.toScheme}
    {z z' : Spec (.of (TrivSqZeroExt k k)) ⟶ X.U_ab.toScheme}
    (hq : sqZeroReduction k k ≫ z = x₀) (hq' : sqZeroReduction k k ≫ z' = x₀)
    (f : X.fiber z ⟶ X.fiber z') [IsAdditive f] {m : ℕ} (hf : X.fiberMap hq ≫ f = m • X.fiberMap hq')
    {T : Over (Spec (.of k))} (v : (Over.map (sqZeroReduction k k)).obj T ⟶ X.fiber z) :
    v ≫ f = (rmConcreteFamily_fiberMap_isGroupBaseChange X hq').pointEquiv
        ((rmConcreteFamily_fiberMap_isGroupBaseChange X hq).pointEquiv.symm (m • v)) ∧
      (X.fiberBundle z').picClass.atPoint (v ≫ f) = (X.fiberBundle z).picClass.atPoint (m • v) := by
  let hbc := rmConcreteFamily_fiberMap_isGroupBaseChange X hq
  let hbc' := rmConcreteFamily_fiberMap_isGroupBaseChange X hq'
  obtain ⟨w, rfl⟩ := hbc.pointEquiv.surjective v; rw [← map_nsmul, LinearEquiv.symm_apply_apply]
  have h_fst : hbc.pointEquiv w ≫ f = hbc'.pointEquiv (m • w) := by simp [IsGroupBaseChange.pointEquiv_apply, hf, comp_nsmul, map_nsmul]
  exact ⟨h_fst, by rw [h_fst, ← hbc'.atPoint_picClass_pull, rm_fiberBundle_pull_fiberMap X hq', ← rm_fiberBundle_pull_fiberMap X hq, hbc.atPoint_picClass_pull]⟩

private lemma rm_hasSpanningCoords_of_eq (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {k : Type} [Field k] {x₀ : Spec (.of k) ⟶ X.U_ab.toScheme} (hx : RMHasSpanningCoords X x₀)
    {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {b : Spec (.of B) ⟶ Spec (.of k)} {z₀ : Spec (.of B) ⟶ X.U_ab.toScheme} (hz : b ≫ x₀ = z₀) :
    HasConstFunctions (X.fiber z₀).hom ∧ Submodule.span B (Set.range (coordSection
      (X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) z₀).isPullback).isLinearSystem)) = ⊤ := by subst hz; exact hx b

private lemma rm_absFrobenius_specOver {k B : Type} [Field k] [CommRing B] [Algebra k B]
    {p : ℕ} [Fact p.Prime] [CharP k p] [CharP B p] :
    absFrobenius (l := p) 1 (specOver k B) = specMap (frobenius B p) := by
  have h1 := comp_absFrobenius (l := p) 1 (specOver k B) (𝟙 (Spec (.of B)))
  rw [Category.id_comp, Category.comp_id] at h1; rw [h1]; congr 1; ext x; simp [frobPow_apply, frobenius_def]

theorem rm_eq_zero_of_pairing_eq_zero [Fintype (RMLevelIndex P e (r * r * n))]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {x₀ : Spec (.of k) ⟶ X.U_ab.toScheme} (hx : RMHasSpanningCoords X x₀)
    {S : Scheme} {b : S ⟶ Spec (.of k)}
    {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {t : Spec (.of B) ⟶ S} (y : Over.mk t ⟶ X.fiber (b ≫ x₀)) (m : ℕ)
    {D : CommRingCat} (a : Spec D ⟶ Spec (.of B)) [Nontrivial D]
    (h_pow_zero : p ^ m • (Over.homMk a : Over.mk (a ≫ t) ⟶ Over.mk t) ≫ y = 0)
    (h_ker : ∀ ⦃T : Over S⦄ (u : T ⟶ Over.mk t) (w : T ⟶ X.fiber (b ≫ x₀)),
      (X.fiberBundle (b ≫ x₀)).picClass.pairing (u ≫ y) w = 0) :
    y = 0 := by
  let t' : Spec (.of B) ⟶ X.U_ab.toScheme := t ≫ b ≫ x₀
  let hbc := rmConcreteFamily_fiberMap_isGroupBaseChange X (rfl : t ≫ (b ≫ x₀) = t')
  obtain ⟨z, rfl⟩ := (hbc.pointEquiv (T := .mk (𝟙 _))).surjective y
  have h_pair : (X.fiberBundle t').picClass.pairing (SemiCartesianMonoidalCategory.toUnit (X.fiber t') ≫ z)
      (𝟙 (X.fiber t')) = 0 := by
    rw [← rm_fiberBundle_pull_fiberMap X (rfl : t ≫ (b ≫ x₀) = t')]
    simpa [Pic.pairing, hbc.atPoint_picClass_pull, LinearEquiv.map_add, LinearEquiv.map_zero,
      show hbc.pointEquiv (SemiCartesianMonoidalCategory.toUnit (X.fiber t') ≫ z) = (Over.homMk
        (X.fiber t').hom rfl : (Over.map t).obj (X.fiber t') ⟶ .mk t) ≫ hbc.pointEquiv z from
        OverMorphism.ext (Category.assoc _ _ _), show hbc.pointEquiv (𝟙 (X.fiber t')) = X.fiberMap
        (rfl : t ≫ (b ≫ x₀) = t') from OverMorphism.ext (Category.id_comp _)] using
      h_ker (Over.homMk (X.fiber t').hom rfl) (X.fiberMap (rfl : t ≫ (b ≫ x₀) = t'))
  obtain ⟨_, h_theta⟩ := exists_rm_isThetaStructure P he hn hr hr1 i ιO hT X t' (isGroupBaseChange_counit (O := 𝓞 F) t')
  obtain ⟨h_const, h_span⟩ := rm_hasSpanningCoords_of_eq X hx (Category.assoc t b x₀)
  have h_card : Nat.card (RMLevelIndex P e (r * r * n)) • z = 0 := h_theta.card_nsmul_eq_zero_of_isTranslationLift
    h_const h_span (X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) t').isPullback)
    (exists_isTranslationLift_iff.mpr h_pair).choose_spec
  let z₀ : Over.mk a ⟶ X.fiber t' := SemiCartesianMonoidalCategory.toUnit (Over.mk a) ≫ z
  have h_pow : p ^ m • z₀ = 0 := by
    apply hbc.pointEquiv.injective; rw [map_nsmul, LinearEquiv.map_zero, show hbc.pointEquiv z₀ =
      (Over.homMk a : Over.mk (a ≫ t) ⟶ Over.mk t) ≫ hbc.pointEquiv z from OverMorphism.ext (Category.assoc _ _ _)]; exact h_pow_zero
  exact hbc.pointEquiv.map_eq_zero_iff.mpr <| eq_zero_of_nsmul_eq_zero_of_comp_eq_zero
    (rmConcreteFamily_fiber_smoothOfRelativeDimension X t') h_theta.isUnit_card h_card
    ((nsmul_eq_zero_iff_of_coprime ((Fact.out : p.Prime).coprime_pow_of_not_dvd (rm_odd_and_not_dvd_card hT X x₀).2.1)).mp
      ⟨by change _ • (SemiCartesianMonoidalCategory.toUnit _ ≫ z) = 0; rw [← comp_nsmul, h_card, AddMonObj.comp_zero], h_pow⟩)

theorem rm_nsmul_eq_zero_of_frobenius_eq_zero [Fintype (RMLevelIndex P e (r * r * n))]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {x₀ : Spec (.of k) ⟶ X.U_ab.toScheme} (hx : RMHasSpanningCoords X x₀)
    {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B] [CharP B p]
    (y : specOver k B ⟶ X.fiber x₀)
    (hfrob : specMap (frobenius B p) ≫ y.left =
      specMap (frobenius B p) ≫ (0 : specOver k B ⟶ X.fiber x₀).left) :
    p • y = 0 := by
  let K := IsLocalRing.ResidueField B
  have : CharP K p := ⟨fun n ↦ by rw [← CharP.cast_eq_zero_iff k p n, ← ((IsLocalRing.residue B).comp
    (algebraMap k B)).injective.eq_iff (b := 0), map_natCast, map_zero]⟩
  let a : Spec (.of K) ⟶ Spec (.of B) := specMap (IsLocalRing.residue B)
  let i₀ : Over.mk (a ≫ (specOver k B).hom) ⟶ specOver k B := Over.homMk a rfl
  let y₀ : Over.mk (a ≫ (specOver k B).hom) ⟶ X.fiber x₀ := i₀ ≫ y
  have ha : specMap (frobenius K p) ≫ a = a ≫ specMap (frobenius B p) := by
    dsimp only [specMap]; rw [← Spec.map_comp, ← Spec.map_comp]; apply Spec.map_inj.mpr; ext x; simp [frobenius_def]
  have hy₀_frob : specMap (frobenius K p) ≫ y₀.left =
      specMap (frobenius K p) ≫ (0 : Over.mk (a ≫ (specOver k B).hom) ⟶ X.fiber x₀).left := by
    change specMap (frobenius K p) ≫ a ≫ y.left = _
    rw [← Category.assoc, ha, Category.assoc, hfrob, ← Category.assoc, ← ha, Category.assoc]
    exact congrArg (specMap (frobenius K p) ≫ Over.Hom.left ·)
      (show i₀ ≫ (0 : specOver k B ⟶ X.fiber x₀) = 0 from AddMonObj.comp_zero i₀).symm
  obtain ⟨V, hV, hy₀_V⟩ := exists_isAffineOpen_landsIn y₀.left
  have h_pt : (0 : Over.mk (a ≫ (specOver k B).hom) ⟶ X.fiber x₀).left (IsLocalRing.closedPoint K) =
      y₀.left (IsLocalRing.closedPoint K) := by
    have h1 := congrArg (fun g : Spec (.of K) ⟶ (X.fiber x₀).left ↦ g (IsLocalRing.closedPoint K)) hy₀_frob
    change y₀.left ((specMap (frobenius K p)) (IsLocalRing.closedPoint K)) =
      (0 : Over.mk (a ≫ (specOver k B).hom) ⟶ X.fiber x₀).left ((specMap (frobenius K p)) (IsLocalRing.closedPoint K)) at h1
    rw [Subsingleton.elim (specMap (frobenius K p) (IsLocalRing.closedPoint K)) (IsLocalRing.closedPoint K)] at h1; exact h1.symm
  obtain ⟨r₁, hr₁⟩ := landsIn_opensRange.mp (hV.opensRange_fromSpec ▸ hy₀_V)
  obtain ⟨r₂, hr₂⟩ := landsIn_opensRange.mp (hV.opensRange_fromSpec ▸ landsIn_iff_mem.mpr (h_pt ▸ landsIn_iff_mem.mp hy₀_V))
  have h_eq : r₁ ≫ ofHom (frobenius K p) = r₂ ≫ ofHom (frobenius K p) := Spec.map_inj.mp
    ((cancel_mono hV.fromSpec).mp (by simp only [Spec.map_comp, Category.assoc, hr₁, hr₂]; exact hy₀_frob))
  have hy₀_zero : y₀ = 0 := OverMorphism.ext (by rw [← hr₁, ← hr₂, CommRingCat.hom_ext
    (RingHom.ext fun x ↦ frobenius_inj K p (ConcreteCategory.congr_hom h_eq x))])
  have h_main : ∀ {x₁ : Spec (.of k) ⟶ X.U_ab.toScheme}, x₁ = 𝟙 _ ≫ x₀ → ∀ (y₁ : specOver k B ⟶ X.fiber x₁),
      (specMap (frobenius B p) ≫ y₁.left = specMap (frobenius B p) ≫ (0 : specOver k B ⟶ X.fiber x₁).left) →
        i₀ ≫ y₁ = 0 → p • y₁ = 0 := by
    rintro _ rfl y₁ hy₁_frob hy₁_zero
    refine rm_eq_zero_of_pairing_eq_zero hT X hx (b := 𝟙 (Spec (.of k))) (p • y₁) 0 a
      (by simpa [i₀, comp_nsmul] using congrArg (p • ·) hy₁_zero) fun T u w ↦ ?_
    rw [comp_nsmul, (rm_fiberBundle_parallelogram X (𝟙 _ ≫ x₀)).pairing_nsmul_left]
    let S_k : Over (Spec (.of k)) := Over.mk (𝟙 (Spec (.of k)))
    let Fr : Over.mk (T.hom ≫ absFrobenius 1 S_k) ⟶ T := Over.homMk (absFrobenius 1 T) (absFrobenius_comm 1 T S_k T.hom)
    have h_frob (v : T ⟶ X.fiber (𝟙 (Spec (.of k)) ≫ x₀)) : p • (X.fiberBundle (𝟙 _ ≫ x₀)).picClass.atPoint v =
        (X.fiberBundle (𝟙 _ ≫ x₀)).picClass.atPoint (Fr ≫ v) := by
      have h := picClass_pull_absFrobenius (l := p) 1 T ((X.embeds.isLinearSystem.pull (X.toFamily (𝟙 _ ≫ x₀)).left).pull v.left)
      rwa [pow_one, ← LineBundle.pull_comp] at h
    have h_Fr_y : Fr ≫ u ≫ y₁ = 0 := OverMorphism.ext (by
      dsimp only [Fr]; simp only [Over.comp_left, Over.homMk_left]
      rw [← Category.assoc, absFrobenius_comm 1 T (specOver k B) u.left, Category.assoc, rm_absFrobenius_specOver,
        hy₁_frob, ← rm_absFrobenius_specOver (k := k), ← Category.assoc, ← absFrobenius_comm 1 T (specOver k B) u.left, Category.assoc]
      exact congrArg Over.Hom.left (show Fr ≫ u ≫ (0 : specOver k B ⟶ _) = 0 by simp))
    simp only [Pic.pairing, smul_add, smul_sub, h_frob, AddMonObj.comp_add, h_Fr_y, zero_add, atPoint_zero, smul_zero, sub_zero, sub_self]
  exact h_main (Category.id_comp x₀).symm y hfrob hy₀_zero

theorem rm_drinfeld_lift_ringChar (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {x₀ : Spec (.of k) ⟶ X.U_ab.toScheme}
    {z z' : Spec (.of (TrivSqZeroExt k k)) ⟶ X.U_ab.toScheme}
    (hq : sqZeroReduction k k ≫ z = x₀) (hq' : sqZeroReduction k k ≫ z' = x₀) :
    ∃ G : X.fiber z ⟶ X.fiber z',
      IsAdditive G ∧
      X.fiberMap hq ≫ G = p • X.fiberMap hq' ∧
      ∀ (T : Over (Spec (.of (TrivSqZeroExt k k)))) (y' : T ⟶ X.fiber z') (y : T ⟶ X.fiber z),
        RMAgreeModEps X hq' hq T y' y → y ≫ G = p • y' := by
  choose V c hV_mem hV using fun a : X.A_U.left ↦ exists_isEtaleChart a X.relDim
  choose D j hj_open hj_mem hj_sub using fun a : ((Over.map z).obj (X.fiber z)).left ↦
    exists_affine_mem_range_and_range_subset (x := a) (U := (X.toFamily z).left ⁻¹ᵁ V ((X.toFamily z).left a)) (hV_mem _)
  obtain ⟨G, hG_add, hG⟩ := exists_hom_of_rel ((p : 𝓞 F) • 𝟙 _) (RMAgreeModEps X hq' hq _)
    (fun g h_agree B b t ↦ h_agree B b (t ≫ g))
    (fun {T} {y₁' y₂' y₁ y₂} h₁ h₂ B b t ↦ by rw [AddGrpObj.comp_sub, map_sub, h₁ B b t, h₂ B b t, AddGrpObj.comp_sub, map_sub, AddGrpObj.comp_sub])
    (fun {T} y' h_agree ↦ by rw [rm_comp_natCast_smul]; exact rm_nsmul_eq_zero_of_agreeModEps X hq' fun B b t ↦ by simpa [AddMonObj.comp_zero] using h_agree B b t)
    (.ofArrows _ j) (zariskiPrecoverage_le_fpqcPrecoverage _ ((Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨fun a ↦ ⟨a, hj_mem a⟩, hj_open⟩))
    fun _ _ ⟨a⟩ ↦ by
      obtain ⟨B, ψ, b, h_sq, hψ, -, h_fac⟩ := exists_isReductionModEps (j a ≫ (X.fiber z).hom)
      have h_base : (Spec.map ψ ≫ j a ≫ (X.toFamily z).left) ≫ X.A_U.hom = Spec.map ψ ≫ (j a ≫ (X.fiber z).hom) ≫ z' := by
        rw [Category.assoc, Category.assoc, Over.w (X.toFamily z), Over.map_obj_hom, ← Category.assoc (j a), ← Category.assoc (Spec.map ψ), h_sq, Category.assoc, hq, ← hq', ← Category.assoc _ _ z', ← h_sq, Category.assoc, Category.assoc]
      obtain ⟨y, ⟨hy_red, -⟩, -⟩ := hV ((X.toFamily z).left a) (t := (j a ≫ (X.fiber z).hom) ≫ z')
        (Spec.map ψ ≫ j a ≫ (X.toFamily z).left) _ (fun _ _ ↦ hj_sub a ⟨_, rfl⟩) h_base (hψ.coe_surjective.comp_left _).choose_spec
      refine ⟨(isGroupBaseChange_counit (O := 𝓞 F) z').pointEquiv.symm y, fun _ _ t ↦ ?_⟩
      obtain ⟨l, hl⟩ := h_fac t.w; ext; simp [IsGroupBaseChange.pointEquiv, ← hl, hy_red]
  have h_val (T : Over (Spec (.of (TrivSqZeroExt k k)))) (y' : T ⟶ X.fiber z') (y : T ⟶ X.fiber z)
      (h_agree : RMAgreeModEps X hq' hq T y' y) : y ≫ G = p • y' := by have h := hG T y' y h_agree; rwa [rm_comp_natCast_smul] at h
  refine ⟨G, hG_add, h_val _ (X.fiberMap hq') (X.fiberMap hq) fun B b t ↦ ?_, h_val⟩
  rw [IsGroupBaseChange.pointEquiv_apply, IsGroupBaseChange.pointEquiv_apply]; ext
  have hl1 : (X.fiberMap hq').left ≫ (X.toFamily z').left = (X.toFamily x₀).left := (isGroupBaseChange_counit (O := 𝓞 F) z').isPullback.lift_fst _ _ _
  have hl2 : (X.fiberMap hq).left ≫ (X.toFamily z).left = (X.toFamily x₀).left := (isGroupBaseChange_counit (O := 𝓞 F) z).isPullback.lift_fst _ _ _
  simp only [Over.comp_left, Over.homMk_left, Over.map_map_left, Category.assoc]
  change t.left ≫ (X.fiberMap hq').left ≫ (X.toFamily z').left = 𝟙 (Spec B) ≫ t.left ≫ (X.fiberMap hq).left ≫ (X.toFamily z).left
  rw [hl1, Category.id_comp, hl2]

theorem rm_isLinear_and_pairing_eq_of_reduction (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {x₀ : Spec (.of k) ⟶ X.U_ab.toScheme}
    {z z' : Spec (.of (TrivSqZeroExt k k)) ⟶ X.U_ab.toScheme}
    (hq : sqZeroReduction k k ≫ z = x₀) (hq' : sqZeroReduction k k ≫ z' = x₀)
    (f : X.fiber z ⟶ X.fiber z') [IsAdditive f] {m : ℕ}
    (hf : X.fiberMap hq ≫ f = m • X.fiberMap hq') :
    IsLinear (R := 𝓞 F) f ∧
    ∀ {s : Spec (.of (TrivSqZeroExt k k)) ⟶ Spec (.of k)},
      s ≫ x₀ = z →
      ∀ ⦃T : Over (Spec (.of (TrivSqZeroExt k k)))⦄ (y w : T ⟶ X.fiber z),
        (X.fiberBundle z').picClass.pairing (y ≫ f) (w ≫ f) =
          (X.fiberBundle z).picClass.pairing (m • y) (m • w) := by
  have h_isog_p : IsIsogeny ((p : 𝓞 F) • 𝟙 (X.fiber z)) := by simpa [Nat.cast_smul_eq_nsmul] using rmConcreteFamily_isIsogeny_nsmul X z (Fact.out : p.Prime).ne_zero
  have : QuasiCompact ((p : 𝓞 F) • 𝟙 (X.fiber z)).left := inferInstance
  refine ⟨⟨fun c ↦ ?_⟩, fun {s} hs T y w ↦ ?_⟩
  · have h_agree : RMAgreeModEps X hq' hq' (X.fiber z) ((c • 𝟙 (X.fiber z)) ≫ f - c • f) 0 := fun B b t ↦ by
      simp [← Category.assoc, (rm_red_of_comp_fiberMap X hq hq' f hf _).1, smul_comm c, AddGrpObj.comp_sub]
    refine (epi_of_epi_left ((p : 𝓞 F) • 𝟙 _)).left_cancellation _ _ (eq_of_sub_eq_zero ?_)
    simpa [← smul_sub, nsmul_comp, Nat.cast_smul_eq_nsmul] using rm_nsmul_eq_zero_of_agreeModEps X hq' h_agree
  · rw [← rm_comp_natCast_smul m y, ← rm_comp_natCast_smul m w]
    refine pairing_eq_of_fpqc_cover (rmConcreteFamily_fiberMap_isGroupBaseChange X hs).isPullback
      ((p : 𝓞 F) • 𝟙 _) f f ((m : 𝓞 F) • 𝟙 _) ((m : 𝓞 F) • 𝟙 _) (fun T₀ y₀ w₀ ↦ ?_) y w
    obtain ⟨Fr, h_frob⟩ := rm_exists_frob_over_sqZero X T₀
    rw [← Category.assoc, rm_comp_natCast_smul p y₀, ← Category.assoc, rm_comp_natCast_smul p y₀, nsmul_comp, nsmul_comp,
      (rm_fiberBundle_parallelogram X z').pairing_nsmul_left, (rm_fiberBundle_parallelogram X z).pairing_nsmul_left, rm_comp_natCast_smul m y₀, rm_comp_natCast_smul m w₀]
    have h0_eq : (Fr ≫ (0 : T₀ ⟶ X.fiber z)) ≫ f = 0 := by simp
    simp only [Pic.pairing, smul_add, smul_sub, h_frob, AddMonObj.comp_add, AddMonObj.comp_zero]
    simp only [← add_comp, ← Category.assoc, ← h0_eq, (rm_red_of_comp_fiberMap X hq hq' f hf _).2, ← smul_add, comp_nsmul, AddMonObj.comp_zero, smul_zero]

theorem rm_eq_of_dualNumber_hom [Fintype (RMLevelIndex P e (r * r * n))]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2)
    {x₀ : Spec (.of k) ⟶ X.U_ab.toScheme} (hx : RMHasSpanningCoords X x₀)
    {z₀ z : Spec (.of (TrivSqZeroExt k k)) ⟶ X.U_ab.toScheme}
    (hz₀ : specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ = z₀)
    (hq₀ : sqZeroReduction k k ≫ z₀ = x₀) (hq : sqZeroReduction k k ≫ z = x₀)
    (h_base : z ≫ X.U_ab.ι ≫ C.scheme.hom = z₀ ≫ X.U_ab.ι ≫ C.scheme.hom)
    (ν : X.fiber z₀ ⟶ X.fiber z) [IsAdditive ν]
    (hν : X.fiberMap hq₀ ≫ ν = X.fiberMap hq) :
    z₀ = z := by
  obtain ⟨_, ν_pair⟩ := rm_isLinear_and_pairing_eq_of_reduction X hq₀ hq ν (m := 1) (by simpa using hν)
  let L : Pic (X.fiber z₀).left := (X.fiberBundle z₀).picClass - (X.fiberBundle z).picClass.pull ν.left
  have h2L : 2 • L = 0 := by
    have h_diag {A₀ : Over (Spec (.of (TrivSqZeroExt k k)))} (z' : _) (v : A₀ ⟶ X.fiber z') :
        (X.fiberBundle z').picClass.pairing v v = 2 • (X.fiberBundle z').picClass.pull v.left := by
      have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) z'
      have h := (rm_picClass_neg_and_pairing_diag P he hn hr hr1 i ιO X (hbc.pointEquiv v)).2
      simp only [Pic.pairing, ← map_add hbc.pointEquiv, ← map_zero hbc.pointEquiv, ← hbc.atPoint_picClass_pull] at h
      rw [atPoint_zero, sub_zero] at h; rw [Pic.pairing, atPoint_zero]
      simpa [RMConcreteFamily.fiberBundle, Pic.atPoint, ← Pic.pull_comp] using h
    have h_p1 := h_diag z₀ (𝟙 (X.fiber z₀)); rw [Over.id_left, Pic.pull_id] at h_p1
    dsimp only [L]; rw [smul_sub, ← h_p1, ← h_diag z ν, show (X.fiberBundle z).picClass.pairing ν ν =
      (X.fiberBundle z₀).picClass.pairing (𝟙 _) (𝟙 _) by simpa using ν_pair hz₀ (𝟙 _) (𝟙 _), sub_self]
  have hpL : p • L = 0 := by
    obtain ⟨Fr₀, h_frob⟩ := rm_exists_frob_over_sqZero X (X.fiber z₀)
    have h_f0 : p • (X.fiberBundle z₀).picClass = (X.fiberBundle z₀).picClass.atPoint Fr₀ := by simpa [Pic.atPoint] using h_frob (𝟙 _)
    have h_f1 : p • (X.fiberBundle z).picClass.pull ν.left = (X.fiberBundle z).picClass.atPoint (Fr₀ ≫ ν) := h_frob ν
    have h_red := (rm_red_of_comp_fiberMap X hq₀ hq ν (m := 1) (by simpa using hν) Fr₀).2
    rw [one_smul] at h_red; dsimp only [L]; rw [smul_sub, h_f0, h_f1]; exact sub_eq_zero.mpr h_red.symm
  have h_cls : (X.fiberBundle z₀).picClass = (X.fiberBundle z).picClass.pull ν.left := sub_eq_zero.mp
    ((nsmul_eq_zero_iff_of_coprime ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h ↦
      hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) (Fact.out : p.Prime).two_le)).symm).mp ⟨h2L, hpL⟩)
  obtain ⟨h_odd, _, h_ndvd2⟩ := rm_odd_and_not_dvd_card hT X x₀
  have h_sec_eq (ω : RMLevelIndex P e (r ^ i * (r * r * n))) : X.fiberSections z₀ ω ≫ ν = X.fiberSections z ω := by
    let d := X.fiberSections z₀ ω ≫ ν - X.fiberSections z ω
    have hd_agree : RMAgreeModEps X hq hq _ d 0 := fun B b t ↦ by
      let u₀ : Over.mk b ⟶ X.fiber x₀ := SemiCartesianMonoidalCategory.toUnit (Over.mk b) ≫ (isGroupBaseChange_counit (O := 𝓞 F) x₀).pullSection (X.σ ω)
      have hu {z' : _} (hq' : sqZeroReduction k k ≫ z' = x₀) : t ≫ X.fiberSections z' ω = (rmConcreteFamily_fiberMap_isGroupBaseChange X hq').pointEquiv u₀ := by
        apply (isGroupBaseChange_counit (O := 𝓞 F) z').pointEquiv.injective; ext
        have hl : (X.fiberMap hq').left ≫ (X.toFamily z').left = (X.toFamily x₀).left := (isGroupBaseChange_counit (O := 𝓞 F) z').isPullback.lift_fst _ _ _
        change (t ≫ X.fiberSections z' ω).left ≫ (X.toFamily z').left = ((rmConcreteFamily_fiberMap_isGroupBaseChange X hq').pointEquiv u₀).left ≫ (X.toFamily z').left
        rw [Over.comp_left, Category.assoc, (isGroupBaseChange_counit (O := 𝓞 F) z').pullSection_comp (X.σ ω),
          show t.left = b ≫ sqZeroReduction k k by simpa using t.w, Category.assoc, ← Category.assoc (sqZeroReduction k k),
          hq', IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left, Category.assoc, hl]
        dsimp [u₀]; rw [Category.assoc, (isGroupBaseChange_counit (O := 𝓞 F) x₀).pullSection_comp]
      have h_red1 := (rm_red_of_comp_fiberMap X hq₀ hq ν (m := 1) (by simpa using hν) (t ≫ X.fiberSections z₀ ω)).1
      simp only [d, AddGrpObj.comp_sub]; rw [← Category.assoc, h_red1, hu hq₀, one_smul, LinearEquiv.symm_apply_apply, ← hu hq, sub_self]; simp
    let K := Nat.card (RMLevelIndex P e (r ^ i * (r * r * n)))
    let σ_hom := AddMonoidHom.mk' X.σ X.σ_add
    have hK_ω : K • X.σ ω = 0 := by rw [show K • X.σ ω = σ_hom (K • ω) from (map_nsmul σ_hom K ω).symm, card_nsmul_eq_zero' (x := ω), map_zero]
    let ν_hom : (𝟙_ (Over (Spec (.of (TrivSqZeroExt k k)))) ⟶ X.fiber z₀) →+ _ := AddMonoidHom.mk' (· ≫ ν) fun _ _ ↦ add_comp _ _ _
    have hKd : K • d = 0 := by
      change K • (ν_hom (X.fiberSections z₀ ω) - X.fiberSections z ω) = 0
      rw [smul_sub, ← map_nsmul ν_hom, RMConcreteFamily.fiberSections, ← map_nsmul, hK_ω, map_zero, map_zero, RMConcreteFamily.fiberSections, ← map_nsmul, hK_ω, map_zero, sub_zero]
    exact sub_eq_zero.mp ((nsmul_eq_zero_iff_of_coprime ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h_ndvd2).symm).mp ⟨hKd, rm_nsmul_eq_zero_of_agreeModEps X hq hd_agree⟩)
  have : IsArtinianRing (TrivSqZeroExt k k) := have : Module.Finite k (TrivSqZeroExt k k) := Module.Finite.equiv (LinearEquiv.symm
    { toFun := fun x ↦ (x.fst, x.snd), invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      left_inv := fun _ ↦ by ext <;> simp, right_inv := fun _ ↦ by ext <;> simp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ by ext <;> simp }); IsArtinianRing.of_finite k _
  obtain ⟨h_const, h_span⟩ := rm_hasSpanningCoords_of_eq X hx hz₀
  obtain ⟨_, h_theta₀⟩ := exists_rm_isThetaStructure P he hn hr hr1 i ιO hT X z₀ (isGroupBaseChange_counit (O := 𝓞 F) z₀)
  obtain ⟨_, h_theta₁⟩ := exists_rm_isThetaStructure P he hn hr hr1 i ιO hT X z (isGroupBaseChange_counit (O := 𝓞 F) z)
  have h_pull : (X.fiberBundle z).pull ν.left = X.fiberBundle z₀ :=
    h_theta₀.pull_eq_of_picClass_eq h_const h_span h_theta₁ h_odd ν (fun _ ↦ h_sec_eq _) h_cls
  refine rm_eq_of_level_coords_eq P he hn hr hr1 i ιO X z₀ z h_base.symm fun ω ↦ ?_
  have h_coord (z' : Spec (.of (TrivSqZeroExt k k)) ⟶ X.U_ab.toScheme) :
      X.N_U.pull (z' ≫ (X.σ ω).left) = (X.fiberBundle z').pull (X.fiberSections z' ω).left := by
    rw [RMConcreteFamily.fiberBundle, ← LineBundle.pull_comp]; dsimp only [RMConcreteFamily.fiberSections]; rw [(isGroupBaseChange_counit (O := 𝓞 F) z').pullSection_comp (X.σ ω)]
  rw [h_coord z₀, h_coord z, ← h_pull, ← LineBundle.pull_comp, ← Over.comp_left, h_sec_eq ω]
end PointRigidity

end Lib.HilbertModularForms.Geometry.Engine
