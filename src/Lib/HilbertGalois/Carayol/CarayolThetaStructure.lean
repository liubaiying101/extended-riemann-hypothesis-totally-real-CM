module

public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
import Lib.Shimura.AbelianScheme.Pairings
import Lib.Shimura.AbelianScheme.TangentCoordinates
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Lemma

/-!
# Carayol class-law adjointness & theta-object rigidity (PEL-free)

Proves the three local rigidity theorems for `CarayolThetaFamily` / `CarayolThetaObject`
(matching `ThetaFamilyRigidity.lean`, zero `New.PEL E`):
* `CarayolClassLaws.pairing_pow_smul_adjoint`: `⟨(β_d - b)^k • y, z⟩ = ⟨y, (star β_d - b)^k • z⟩`,
* `carayol_eq_zero_of_pairing_eq_zero`: `p`-torsion in `K([N])` vanishes under `CarayolHasSpanningCoords`,
* `carayol_eq_of_hom_preserving_pairing_and_level`: an `𝓞 E_d`-linear homomorphism respecting the
  polarization pairing and level points identifies two objects over a Noetherian local ring.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section ThetaRigidity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Adjointness of `(β_d - b)^k` and `(star β_d - b)^k` for `c.pairing` under `CarayolClassLaws`. -/
private lemma CarayolClassLaws.pairing_smul_adjoint {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    {S : Scheme} {A : Over S} [New.AddObj A] [New.ModuleObj (𝓞 (cmCompositum F d)) A]
    {c : New.Pic A.left} (hc : CarayolClassLaws (F := F) (d := d) c)
    (m : ℤ) {T : Over S} (u v : T ⟶ A) :
    c.pairing ((carayolHalfInt F d - m) • u) v =
      c.pairing u ((star (carayolHalfInt F d) - m) • v) := by
  rw [New.Variety.pairing_comm u]
  have neighbors (a : 𝓞 (cmCompositum F d)) (n : ℤ) (u v : T ⟶ A) :
      c.pairing ((a - (n - 1 : ℤ)) • u) v + c.pairing ((a - (n + 1 : ℤ)) • u) v =
        2 • c.pairing ((a - n) • u) v := by
    rw [← hc.1.pairing_add_add_pairing_sub _ u v, Int.cast_sub, Int.cast_add, Int.cast_one]
    congr 2 <;> module
  induction m using Polynomial.Chebyshev.induct with
  | zero =>
    simpa [carayolHalfInt_star, New.Variety.pairing_comm u] using (hc.2 u v).1
  | one =>
    have odd (u v : T ⟶ A) : c.pairing (-u) v = -c.pairing u v :=
      eq_neg_of_add_eq_zero_right (by simpa [New.Pic.pairing.eq_1 _ 0] using
        hc.1.pairing_add_add_pairing_sub 0 u v)
    simp only [Int.cast_one, carayolHalfInt_star, sub_sub_cancel_left,
      ← neg_sub 1 (carayolHalfInt F d), neg_smul, odd]
    rw [New.Variety.pairing_comm ((1 - carayolHalfInt F d) • u), ← (hc.2 v u).1]
  | add_two n h₁ h₀ =>
    have left := neighbors (carayolHalfInt F d) (n + 1) u v
    have right := neighbors (star (carayolHalfInt F d)) (n + 1) v u
    simp only [add_sub_cancel_right, add_assoc, one_add_one_eq_two] at left right
    rw [h₀, h₁] at left
    exact add_left_cancel (left.trans right.symm)
  | neg_add_one n h₀ h₁ =>
    have left := neighbors (carayolHalfInt F d) (-n) u v
    have right := neighbors (star (carayolHalfInt F d)) (-n) v u
    rw [h₁, h₀] at left
    exact add_right_cancel (left.trans right.symm)

/-- Adjointness of `(β_d - b)^k` and `(star β_d - b)^k` for `c.pairing` under `CarayolClassLaws`. -/
theorem CarayolClassLaws.pairing_pow_smul_adjoint {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    {S : Scheme} {A : Over S} [New.AddObj A] [New.ModuleObj (𝓞 (cmCompositum F d)) A]
    {c : New.Pic A.left} (hc : CarayolClassLaws (F := F) (d := d) c)
    (b : ℤ) (k : ℕ) {T : Over S} (y z : T ⟶ A) :
    c.pairing ((carayolHalfInt F d - b) ^ k • y) z =
      c.pairing y ((star (carayolHalfInt F d) - b) ^ k • z) := by
  induction k generalizing y z with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, ih, hc.pairing_smul_adjoint, pow_succ', mul_smul]

section ObjectHelpers

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
  [NumberField.IsCMField (cmCompositum F d)]
  {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
  {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
  {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}

omit [NumberField.IsTotallyReal F] in
private lemma carayol_isProjEmbedding {T : Scheme} (x : CarayolThetaObject X T) :
    x.lineBundle.IsProjEmbedding x.groupScheme.hom :=
  X.embeds.of_isPullback x.isGroupBaseChange.isPullback

omit [NumberField.IsTotallyReal F] in
private lemma carayol_smoothOfRelativeDimension {T : Scheme} (x : CarayolThetaObject X T) :
    SmoothOfRelativeDimension (carayolAbelianDim F) x.groupScheme.hom := by
  simp only [CarayolThetaObject.groupScheme, Over.pullback_obj_left, Over.pullback_obj_hom]
  infer_instance

omit [NumberField.IsTotallyReal F] in
private lemma carayol_hasClassLaws {T : Scheme} (x : CarayolThetaObject X T) :
    CarayolClassLaws (F := F) (d := d) x.lineBundle.picClass := by
  refine ⟨fun U u v ↦ ?_, fun U u v ↦ ?_⟩
  · have h := X.class_laws.1 (x.isGroupBaseChange.pointEquiv u) (x.isGroupBaseChange.pointEquiv v)
    simp only [CarayolThetaObject.lineBundle, x.isGroupBaseChange.atPoint_picClass_pull,
      LinearEquiv.map_add, map_sub x.isGroupBaseChange.pointEquiv, LinearEquiv.map_zero]
    exact h
  · have h := X.class_laws.2 (x.isGroupBaseChange.pointEquiv u) (x.isGroupBaseChange.pointEquiv v)
    simp only [New.Pic.pairing, CarayolThetaObject.lineBundle,
      x.isGroupBaseChange.atPoint_picClass_pull, LinearEquiv.map_add, LinearEquiv.map_smul,
      LinearEquiv.map_zero]
    exact h

omit [NumberField.IsTotallyReal F] in
private lemma carayol_isThetaStructure {R : Type} [CommRing R] [IsLocalRing R]
    (x : CarayolThetaObject X (Spec (CommRingCat.of R))) :
    ∃ c : H → AddChar H R, New.Variety.IsThetaStructure Lg
      (x.levelPoints.toAddMonoidHom.comp inclH)
      (carayol_isProjEmbedding x).isLinearSystem c :=
  X.theta_law x x.isGroupBaseChange

omit [NumberField.IsTotallyReal F] in
private lemma carayol_pullbackMap_comp_toFamily {T₀ T : Scheme}
    {x₀ : CarayolThetaObject X T₀} {x : CarayolThetaObject X T} {f : T₀ ⟶ T} (hf : f ≫ x = x₀) :
    (x.pullbackMap hf).left ≫ x.toFamily.left = x₀.toFamily.left :=
  x.isGroupBaseChange.isPullback.lift_fst _ _ _

omit [NumberField.IsTotallyReal F] in
private lemma carayol_isGroupBaseChange_pullbackMap {T₀ T : Scheme}
    {x₀ : CarayolThetaObject X T₀} {x : CarayolThetaObject X T} {f : T₀ ⟶ T} (hf : f ≫ x = x₀) :
    New.IsGroupBaseChange f (x.pullbackMap hf) := by
  have h_comp := carayol_pullbackMap_comp_toFamily hf
  have h_square : IsPullback ((x.pullbackMap hf).left ≫ x.toFamily.left)
      x₀.groupScheme.hom X.total.hom x₀ := by
    simpa only [h_comp] using x₀.isGroupBaseChange.isPullback
  have hx₀_bc := x₀.isGroupBaseChange
  subst hf
  refine ⟨.of_right h_square (x.pullbackMap rfl).w x.isGroupBaseChange.isPullback, fun {U} ↦ ?_⟩
  let e := hx₀_bc.pointEquiv ≪≫ₗ (x.isGroupBaseChange.pointEquiv (T := (Over.map f).obj U)).symm
  have he u : (Over.map f).map u ≫ x.pullbackMap rfl = e u :=
    x.isGroupBaseChange.pointEquiv.eq_symm_apply.mpr (Over.OverMorphism.ext (u.left ≫= h_comp))
  exact ⟨fun u v ↦ by rw [he, he, he, e.map_add], fun c u ↦ by rw [he, he, e.map_smul]⟩

end ObjectHelpers

/-- **Rigidity kernel-of-polarization criterion** (Carayol version of
`ThetaFamilyRigidity.eq_zero_of_pairing_eq_zero`): over a Noetherian local ring `B` of prime
characteristic `l` with `l ∤ #H`, a point `y : Over.mk t ⟶ w.groupScheme` whose pullback along a
nonempty affine `Spec C ⟶ Spec B` is `l ^ m`-torsion and which lies in the kernel of
`w.lineBundle.picClass.pairing` vanishes under `CarayolHasSpanningCoords`. -/
theorem carayol_eq_zero_of_pairing_eq_zero {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {k B : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {x₀ : CarayolThetaObject X (Spec (CommRingCat.of k))} (hrig : CarayolHasSpanningCoords x₀)
    (hcard_unit : IsUnit (Nat.card H : k))
    {S' : Scheme} {b : S' ⟶ Spec (CommRingCat.of k)}
    {t : Spec (CommRingCat.of B) ⟶ S'}
    (y : Over.mk t ⟶ CarayolThetaObject.groupScheme (X := X) (b ≫ x₀)) (m : ℕ)
    {C : CommRingCat} (a : Spec C ⟶ Spec (CommRingCat.of B)) [Nontrivial C]
    (h_pow_zero : l ^ m • (Over.homMk a : Over.mk (a ≫ t) ⟶ Over.mk t) ≫ y = 0)
    (hpair : ∀ ⦃T' : Over S'⦄ (u : T' ⟶ Over.mk t)
      (w : T' ⟶ CarayolThetaObject.groupScheme (X := X) (b ≫ x₀)),
      (CarayolThetaObject.lineBundle (X := X) (b ≫ x₀)).picClass.pairing (u ≫ y) w = 0) :
    y = 0 := by
  let _ := ‹NumberField.IsTotallyReal F›
  let w : CarayolThetaObject X S' := b ≫ x₀
  let φ : k →+* B := (Scheme.Spec.preimage (t ≫ b)).unop.hom
  have hφ : New.specMap φ ≫ x₀ = t ≫ w := by
    have h_eq : New.specMap φ = t ≫ b := by
      change Scheme.Spec.map (CommRingCat.ofHom (Scheme.Spec.preimage (t ≫ b)).unop.hom).op = t ≫ b
      rw [CommRingCat.ofHom_hom, Quiver.Hom.op_unop, Scheme.Spec.map_preimage]
    rw [h_eq, Category.assoc]
  let x' : CarayolThetaObject X (Spec (CommRingCat.of B)) := New.specMap φ ≫ x₀
  let pmap := w.pullbackMap (x₀ := x') hφ.symm
  have hbc : New.IsGroupBaseChange t pmap := carayol_isGroupBaseChange_pullbackMap hφ.symm
  have h_lb : x'.lineBundle = w.lineBundle.pull pmap.left :=
    (congrArg X.lineBundle.pull (carayol_pullbackMap_comp_toFamily hφ.symm).symm).trans
      (New.LineBundle.pull_comp _ _ _)
  obtain ⟨z, rfl⟩ := (hbc.pointEquiv (T := Over.mk (𝟙 _))).surjective y
  have h_pair : x'.lineBundle.picClass.pairing
      (SemiCartesianMonoidalCategory.toUnit x'.groupScheme ≫ z) (𝟙 x'.groupScheme) = 0 := by
    have h0 := hpair (Over.homMk x'.groupScheme.hom rfl) pmap
    have h_eq1 : hbc.pointEquiv
        (SemiCartesianMonoidalCategory.toUnit x'.groupScheme ≫ z) =
        (Over.homMk x'.groupScheme.hom rfl : (Over.map t).obj x'.groupScheme ⟶ Over.mk t) ≫
          hbc.pointEquiv z :=
      Over.OverMorphism.ext (Category.assoc _ _ _)
    have h_eq2 : hbc.pointEquiv (𝟙 x'.groupScheme) = pmap :=
      Over.OverMorphism.ext (Category.id_comp _)
    rw [h_lb]
    simp only [New.Pic.pairing, hbc.atPoint_picClass_pull, LinearEquiv.map_add,
      LinearEquiv.map_zero, h_eq1, h_eq2]
    exact h0
  obtain ⟨Φ, hΦ⟩ := New.Variety.exists_isTranslationLift_iff.mpr h_pair
  obtain ⟨h_const, h_span⟩ := hrig B φ
  obtain ⟨c', hc'⟩ := carayol_isThetaStructure x'
  have h_card : Nat.card H • z = 0 :=
    hc'.card_nsmul_eq_zero_of_isTranslationLift h_const h_span (carayol_isProjEmbedding x') hΦ
  have h_not_dvd : ¬l ∣ Nat.card H := (CharP.isUnit_natCast_iff hl.out).mp hcard_unit
  let z₀ : Over.mk a ⟶ x'.groupScheme := SemiCartesianMonoidalCategory.toUnit (Over.mk a) ≫ z
  have h_card_fibre : Nat.card H • z₀ = 0 := by simp [z₀, ← New.comp_nsmul, h_card]
  have h_pow_fibre : l ^ m • z₀ = 0 := by
    apply hbc.pointEquiv.injective
    have h_z0 : hbc.pointEquiv z₀ =
        (Over.homMk a : Over.mk (a ≫ t) ⟶ Over.mk t) ≫ hbc.pointEquiv z :=
      Over.OverMorphism.ext (Category.assoc _ _ _)
    rw [map_nsmul, LinearEquiv.map_zero, h_z0]
    exact h_pow_zero
  have h_fibre : z₀ = 0 :=
    (nsmul_eq_zero_iff_of_coprime (hl.out.coprime_pow_of_not_dvd h_not_dvd)).mp
      ⟨h_card_fibre, h_pow_fibre⟩
  exact hbc.pointEquiv.map_eq_zero_iff.mpr <|
    New.Variety.eq_zero_of_nsmul_eq_zero_of_comp_eq_zero
      (carayol_smoothOfRelativeDimension x') hc'.isUnit_card h_card h_fibre

/-- **Carayol theta-object rigidity with family compatibility**: under the hypotheses of
`carayol_eq_of_hom_preserving_pairing_and_level`, both `New.specMap φ ≫ x₀ = y` and
`f.left ≫ y.toFamily.left = (New.specMap φ ≫ x₀).toFamily.left`. -/
theorem carayol_eq_and_toFamily_of_hom {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {k B : Type} [Field k] [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {φ : k →+* B}
    {x₀ : CarayolThetaObject X (Spec (CommRingCat.of k))} (hrig : CarayolHasSpanningCoords x₀)
    {y : CarayolThetaObject X (Spec (CommRingCat.of B))}
    (hbase : (New.specMap φ ≫ x₀) ≫ τ = y ≫ τ)
    (f : CarayolThetaObject.groupScheme (X := X) (New.specMap φ ≫ x₀) ⟶ y.groupScheme)
    [New.IsLinear (R := 𝓞 (cmCompositum F d)) f]
    (hpair : ∀ ⦃T : Over (Spec (CommRingCat.of B))⦄
      (u v : T ⟶ CarayolThetaObject.groupScheme (X := X) (New.specMap φ ≫ x₀)),
      y.lineBundle.picClass.pairing (u ≫ f) (v ≫ f) =
      (CarayolThetaObject.lineBundle (X := X) (New.specMap φ ≫ x₀)).picClass.pairing u v)
    (hlev : ∀ l : Lev,
      CarayolThetaObject.levelPoints (X := X) (New.specMap φ ≫ x₀) l ≫ f = y.levelPoints l) :
    New.specMap φ ≫ x₀ = y ∧
      f.left ≫ y.toFamily.left = (CarayolThetaObject.toFamily (X := X) (New.specMap φ ≫ x₀)).left := by
  let _ := ‹NumberField.IsTotallyReal F›
  let x₁ : CarayolThetaObject X (Spec (CommRingCat.of B)) := New.specMap φ ≫ x₀
  have h_cls : x₁.lineBundle.picClass.atPoint (𝟙 x₁.groupScheme) = y.lineBundle.picClass.atPoint f :=
    calc
      _ = x₁.lineBundle.picClass.pairing (carayolHalfInt F d • 𝟙 x₁.groupScheme) (𝟙 x₁.groupScheme) +
          x₁.lineBundle.picClass.atPoint 0 :=
        ((carayol_hasClassLaws x₁).2 0 (𝟙 _)).2
      _ = y.lineBundle.picClass.pairing (carayolHalfInt F d • f) f +
          y.lineBundle.picClass.atPoint 0 := by
        simpa [x₁] using
          (hpair (carayolHalfInt F d • 𝟙 x₁.groupScheme) (𝟙 x₁.groupScheme)).symm
      _ = _ := ((carayol_hasClassLaws y).2 0 f).2.symm
  obtain ⟨h_const, h_span⟩ := hrig B φ
  obtain ⟨c₁, hc₁⟩ := carayol_isThetaStructure x₁
  obtain ⟨c₂, hc₂⟩ := carayol_isThetaStructure y
  have h_pull : y.lineBundle.pull f.left = x₁.lineBundle :=
    hc₁.pull_eq_of_picClass_eq h_const h_span hc₂ X.odd_card_H f (fun s ↦ hlev (inclH s)) h_cls
  have h_base : x₁ = y := by
    refine X.eq_of_level_coords_eq x₁ y hbase fun l ↦ ?_
    have h_coord (z : CarayolThetaObject X (Spec (CommRingCat.of B))) :
        X.lineBundle.pull (z ≫ (X.levelPoints l).left) = z.lineBundle.pull (z.levelPoints l).left := by
      rw [← z.isGroupBaseChange.pullSection_comp (X.levelPoints l), New.LineBundle.pull_comp]
      rfl
    rw [h_coord x₁, h_coord y, ← h_pull, ← New.LineBundle.pull_comp, ← Over.comp_left, hlev l]
  have h_w : (f.left ≫ y.toFamily.left) ≫ X.total.hom = x₁.toFamily.left ≫ X.total.hom := by
    rw [Category.assoc, y.toFamily.w]
    dsimp only [Over.map_obj_hom]
    rw [← Category.assoc, f.w, ← h_base]
    exact x₁.toFamily.w.symm
  exact ⟨h_base, X.embeds.ext ((New.LineBundle.pull_comp _ _ _).trans h_pull) h_w⟩

/-- **Carayol theta-object rigidity** (Carayol version of
`ThetaFamilyRigidity.eq_and_comp_toFamily_eq_of_hom`): if `x, y` over a Noetherian local `k`-algebra
`B` have the same `𝓞 E_d`-structure map and an `𝓞 E_d`-linear homomorphism `f : A_x ⟶ A_y` respects
the polarization pairing and level points, then `x = y`. -/
theorem carayol_eq_of_hom_preserving_pairing_and_level {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {k B : Type} [Field k] [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {φ : k →+* B}
    {x₀ : CarayolThetaObject X (Spec (CommRingCat.of k))} (hrig : CarayolHasSpanningCoords x₀)
    {y : CarayolThetaObject X (Spec (CommRingCat.of B))}
    (hbase : (New.specMap φ ≫ x₀) ≫ τ = y ≫ τ)
    (f : CarayolThetaObject.groupScheme (X := X) (New.specMap φ ≫ x₀) ⟶ y.groupScheme)
    [New.IsLinear (R := 𝓞 (cmCompositum F d)) f]
    (hpair : ∀ ⦃T : Over (Spec (CommRingCat.of B))⦄
      (u v : T ⟶ CarayolThetaObject.groupScheme (X := X) (New.specMap φ ≫ x₀)),
      y.lineBundle.picClass.pairing (u ≫ f) (v ≫ f) =
      (CarayolThetaObject.lineBundle (X := X) (New.specMap φ ≫ x₀)).picClass.pairing u v)
    (hlev : ∀ l : Lev,
      CarayolThetaObject.levelPoints (X := X) (New.specMap φ ≫ x₀) l ≫ f = y.levelPoints l) :
    New.specMap φ ≫ x₀ = y :=
  (carayol_eq_and_toFamily_of_hom hrig hbase f hpair hlev).1

end ThetaRigidity

end Lib.HilbertGalois.Carayol
