module

public import Lib.AlgebraicGeometry.Degeneration.DVRCompleteExt
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
import Lib.AlgebraicGeometry.Degeneration.ProjectiveCompactGroupExt
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Pullback Geometry, Complex Comparison, and Cusp Locus Bridge for `I_D5_aug`

1. Pullback of `(X.A_U, X.N_U)` along `Spec E' ⟶ X.U_ab` to `𝒜_{E'}`.
2. Complex embeddings `F₁ ↪ ℂ` extending `arc.ι`, `M^(2g)` torsion bounds, and injectivity of `dualLevelSections`.
3. Normalization and reduction to `rmAugCuspLocus C0` from `abstract_D5_aug_dichotomy`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ProjSpace New.ThetaTori New.Variety New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField Pointwise CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

private def postMonoidHom {C' : Type*} [Category C'] [CartesianMonoidalCategory C']
    {X' Y' Z' : C'} [MonObj Y'] [MonObj Z'] (f : Y' ⟶ Z') [IsMonHom f] : (X' ⟶ Y') →* (X' ⟶ Z') where
  toFun x := x ≫ f
  map_one' := by simp only [Hom.one_def, Category.assoc, IsMonHom.one_hom]
  map_mul' x y := by rw [Hom.mul_def, Hom.mul_def, Category.assoc, IsMonHom.mul_hom f, ← Category.assoc, show lift x y ≫ (f ⊗ₘ f) = lift (x ≫ f) (y ≫ f) by ext <;> simp]

section Part1
variable {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left}

/-- Base map `Spec E' ⟶ X.U_ab.toScheme` factoring through `arc.genPoint`. -/
def arcBaseMapE' (arc : RMGenericArc X w₀) (E' : Type) [Field E'] [Algebra arc.E E'] :
    Spec (CommRingCat.of E') ⟶ X.U_ab.toScheme := Spec.algebraMap arc.E E' ≫ arc.genPoint

lemma abVar_baseChange_toOver_eq (arc : RMGenericArc X w₀) (E' : Type) [Field E'] [Algebra arc.E E'] :
    (arc.abelianVariety.baseChange E').toOver =
      (Over.pullback (Spec.algebraMap arc.E E')).obj ((Over.pullback arc.genPoint).obj X.A_U) := by
  rw [AbelianVariety.baseChange_toOver, RMGenericArc.abelianVariety, AbelianScheme.toAbelianVariety_toOver, AbelianScheme.baseChange_toOver]; rfl

section Part1Pull
variable (arc : RMGenericArc X w₀) {V' E' : Type} [CommRing V'] [Field E'] [Algebra V' E'] [Algebra arc.E E']
  {𝒜 : Over (Spec (CommRingCat.of V'))}

/-- Pullback morphism from `𝒜_{E'}` to the universal family `X.A_U`. -/
def genericFibreToFamily (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver) :
    ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).left ⟶ X.A_U.left :=
  eA.hom.left ≫ (eqToHom (abVar_baseChange_toOver_eq arc E')).left ≫
    Limits.pullback.fst ((Over.pullback arc.genPoint).obj X.A_U).hom (Spec.algebraMap arc.E E') ≫ Limits.pullback.fst X.A_U.hom arc.genPoint

/-- `genericFibreToFamily` realizes `𝒜_{E'}` as the pullback of `X.A_U` along `arcBaseMapE'`. -/
theorem isPullback_genericFibreToFamily
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver) :
    IsPullback (genericFibreToFamily arc eA)
      ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom X.A_U.hom (arcBaseMapE' arc E') := by
  let e_tot := eA.hom ≫ eqToHom (abVar_baseChange_toOver_eq arc E')
  have he : IsPullback e_tot.left ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom
      ((Over.pullback (Spec.algebraMap arc.E E')).obj ((Over.pullback arc.genPoint).obj X.A_U)).hom (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact Over.w e_tot⟩
  simpa only [genericFibreToFamily, e_tot, Over.comp_left, arcBaseMapE', Category.id_comp, Category.assoc] using
    he.paste_horiz ((IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback X.A_U.hom arc.genPoint))

/-- Transfer commutativity of multiplication to the `E'`-fibre `𝒜_{E'}`. -/
theorem isCommMonObj_genericFibre [GrpObj 𝒜]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver) [IsMonHom eA.hom] :
    IsCommMonObj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜) := by
  have : IsCommMonObj (arc.abelianVariety.baseChange E').toOver := inferInstance
  refine ⟨(cancel_mono eA.hom).1 ?_⟩
  rw [Category.assoc, IsMonHom.mul_hom eA.hom, ← Category.assoc, ← BraidedCategory.braiding_naturality, Category.assoc, IsCommMonObj.mul_comm]

/-- Smoothness of relative dimension `g = [F : ℚ]` on `𝒜_{E'}`. -/
theorem smoothOfRelativeDimension_genericFibre
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver) :
    SmoothOfRelativeDimension (Module.finrank ℚ F) ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom :=
  (smoothOfRelativeDimension_isStableUnderBaseChange (Module.finrank ℚ F)).of_isPullback (isPullback_genericFibreToFamily arc eA) X.relDim

/-- `L_{E'} := X.N_U.pull (genericFibreToFamily arc eA)` is a projective embedding over `Spec E'`. -/
theorem isProjEmbedding_genericFibre
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver) :
    (X.N_U.pull (genericFibreToFamily arc eA)).IsProjEmbedding ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom :=
  X.embeds.of_isPullback (isPullback_genericFibreToFamily arc eA)

private lemma abVar_baseChange_toOver_grp_eq (arc : RMGenericArc X w₀) (E' : Type) [Field E'] [Algebra arc.E E'] :
    (arc.abelianVariety.baseChange E').toOver =
      ((Over.pullback (Spec.algebraMap arc.E E')).mapGrp.obj ((Over.pullback arc.genPoint).mapGrp.obj (Grp.mk X.abelianScheme.toOver))).X :=
  abVar_baseChange_toOver_eq arc E'

private lemma isoAbVarBaseChangeMonHom (arc : RMGenericArc X w₀) (E' : Type) [Field E'] [Algebra arc.E E'] :
    IsMonHom (eqToHom (abVar_baseChange_toOver_grp_eq arc E')) where
  one_hom := AbelianVariety.baseChange_one arc.abelianVariety E'; mul_hom := AbelianVariety.baseChange_mul arc.abelianVariety E'

private def pushPointToFamilyHom [GrpObj 𝒜] [IsCommMonObj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver) [IsMonHom eA.hom]
    (T : Over (Spec (CommRingCat.of E'))) :
    (T ⟶ (Over.pullback (Spec.algebraMap V' E')).obj 𝒜) →* ((Over.map (arcBaseMapE' arc E')).obj T ⟶ X.abelianScheme.toOver) :=
  let s1 := Spec.algebraMap arc.E E'
  let G1 := (Over.pullback arc.genPoint).mapGrp.obj (Grp.mk X.abelianScheme.toOver)
  let iso1 : (arc.abelianVariety.baseChange E').toOver ⟶ ((Over.pullback s1).mapGrp.obj G1).X := eqToHom (abVar_baseChange_toOver_grp_eq arc E')
  have : IsMonHom iso1 := isoAbVarBaseChangeMonHom arc E'
  let q₁ := TauCeti.GroupScheme.baseChangePointMulEquiv s1 G1 T
  let q₂ := TauCeti.GroupScheme.baseChangePointMulEquiv arc.genPoint (Grp.mk X.abelianScheme.toOver) ((Over.map s1).obj T)
  let eT : (Over.map (arcBaseMapE' arc E')).obj T ⟶ (Over.map arc.genPoint).obj ((Over.map s1).obj T) :=
    Over.homMk (𝟙 T.left) (by dsimp [s1, arcBaseMapE']; rw [Category.id_comp, Category.assoc])
  { toFun x := eT ≫ q₂ (q₁ (postMonoidHom (eA.hom ≫ iso1) x))
    map_one' := by rw [map_one, map_one, map_one, MonObj.comp_one]
    map_mul' x y := by rw [map_mul, map_mul, map_mul, MonObj.comp_mul] }

private lemma picClass_pull_pushPoint [GrpObj 𝒜] [IsCommMonObj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver) [IsMonHom eA.hom]
    {T : Over (Spec (CommRingCat.of E'))} (z : T ⟶ (Over.pullback (Spec.algebraMap V' E')).obj 𝒜) :
    (X.N_U.pull (genericFibreToFamily arc eA)).picClass.pull z.left = X.N_U.picClass.pull (pushPointToFamilyHom arc eA T z).left := by
  have : IsMonHom (eqToHom (abVar_baseChange_toOver_grp_eq arc E')) := isoAbVarBaseChangeMonHom arc E'
  have hleft : (pushPointToFamilyHom arc eA T z).left = z.left ≫ genericFibreToFamily arc eA := by
    have h1 := TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left arc.genPoint (Grp.mk X.abelianScheme.toOver) ((Over.map (Spec.algebraMap arc.E E')).obj T)
      (TauCeti.GroupScheme.baseChangePointMulEquiv (Spec.algebraMap arc.E E') ((Over.pullback arc.genPoint).mapGrp.obj (Grp.mk X.abelianScheme.toOver)) T
        (postMonoidHom (eA.hom ≫ eqToHom (abVar_baseChange_toOver_grp_eq arc E')) z))
    have h2 := TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left (Spec.algebraMap arc.E E')
      ((Over.pullback arc.genPoint).mapGrp.obj (Grp.mk X.abelianScheme.toOver)) T (postMonoidHom (eA.hom ≫ eqToHom (abVar_baseChange_toOver_grp_eq arc E')) z)
    refine (Category.id_comp _).trans (h1.trans ((congrArg (· ≫ _) h2).trans ?_))
    simp only [genericFibreToFamily, postMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left]
    change ((z.left ≫ eA.hom.left ≫ (eqToHom (abVar_baseChange_toOver_eq arc E')).left) ≫
      Limits.pullback.fst ((Over.pullback arc.genPoint).obj X.A_U).hom (Spec.algebraMap arc.E E')) ≫ Limits.pullback.fst X.A_U.hom arc.genPoint = _
    simp only [Category.assoc]
  rw [← New.Pic.pull_picClass, ← New.Pic.pull_comp, hleft]; rfl

/-- Multiplicative parallelogram law for `L_{E'} := X.N_U.pull (genericFibreToFamily arc eA)`. -/
theorem parallelogramLaw_genericFibre [GrpObj 𝒜]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver) [IsMonHom eA.hom]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)] :
    ∀ ⦃T : Over (Spec (CommRingCat.of E'))⦄ (x y : T ⟶ (Over.pullback (Spec.algebraMap V' E')).obj 𝒜),
      (X.N_U.pull (genericFibreToFamily arc eA)).picClass.pull (x * y).left +
        (X.N_U.pull (genericFibreToFamily arc eA)).picClass.pull (x * y⁻¹).left +
        2 • (X.N_U.pull (genericFibreToFamily arc eA)).picClass.pull (1 : T ⟶ (Over.pullback (Spec.algebraMap V' E')).obj 𝒜).left =
      2 • ((X.N_U.pull (genericFibreToFamily arc eA)).picClass.pull x.left + (X.N_U.pull (genericFibreToFamily arc eA)).picClass.pull y.left) := by
  intro T x y; let push := pushPointToFamilyHom arc eA T
  simp only [picClass_pull_pushPoint, map_mul, map_inv, map_one]; exact X.parallelogram (push x) (push y)

/-- `[-1]` symmetry for `L_{E'}`: `L_{E'}.picClass.pull y⁻¹.left = L_{E'}.picClass.pull y.left`. -/
theorem picClass_atPoint_inv_genericFibre [GrpObj 𝒜]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver) [IsMonHom eA.hom]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)]
    {T : Over (Spec (CommRingCat.of E'))} (y : T ⟶ (Over.pullback (Spec.algebraMap V' E')).obj 𝒜) :
    (X.N_U.pull (genericFibreToFamily arc eA)).picClass.pull y⁻¹.left = (X.N_U.pull (genericFibreToFamily arc eA)).picClass.pull y.left := by
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have : Finite (RMLevelIndex P e (r * r * n)) := Finite.of_injective _ (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose_spec.2
  let _ := Fintype.ofFinite (RMLevelIndex P e (r * r * n))
  simp only [picClass_pull_pushPoint, map_inv]; exact (rm_picClass_neg_and_pairing_diag P he hn hr hr1 i ιO X _).1

end Part1Pull
end Part1

section Part2
variable {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left}

/-- Any algebraic extension `F₁ / arc.E` embeds into `ℂ` extending `arc.ι : arc.E →+* ℂ`. -/
theorem exists_ringHom_extend_complex (arc : RMGenericArc X w₀) (F₁ : Type) [Field F₁]
    [Algebra arc.E F₁] [Algebra.IsAlgebraic arc.E F₁] :
    ∃ ι_F₁ : F₁ →+* ℂ, ι_F₁.comp (algebraMap arc.E F₁) = arc.ι := by
  let _ : Algebra arc.E ℂ := arc.ι.toAlgebra
  exact ⟨(IsAlgClosed.lift (R := arc.E) (S := F₁) (M := ℂ)).toRingHom, RingHom.ext fun x ↦ (IsAlgClosed.lift (R := arc.E) (S := F₁) (M := ℂ)).commutes x⟩

/-- `E' / arc.E` is algebraic whenever `V'` is finite over `arc.V` with fraction field `E'`. -/
lemma algebra_isAlgebraic_of_dvr_finite (arc : RMGenericArc X w₀) (V' E' : Type) [CommRing V'] [IsDomain V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E'] [Algebra arc.V V'] [Module.Finite arc.V V']
    [Algebra arc.E E'] [Algebra arc.V E'] [IsScalarTower arc.V V' E'] [IsScalarTower arc.V arc.E E'] : Algebra.IsAlgebraic arc.E E' := by
  rw [Algebra.isAlgebraic_def]; intro x; obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := V') x
  have hint : ∀ v : V', IsIntegral arc.E (algebraMap V' E' v) := fun v ↦ ((Algebra.IsIntegral.of_finite arc.V V').isIntegral v).map (IsScalarTower.toAlgHom arc.V V' E') |>.tower_top
  rw [div_eq_mul_inv]; exact (hint a).isAlgebraic.mul (hint b).isAlgebraic.inv

/-- Base map `Spec F₁ ⟶ X.U_ab.toScheme` over `E'` and `arc.genPoint`. -/
def arcBaseMapF₁ (arc : RMGenericArc X w₀) (E' F₁ : Type) [Field E'] [Field F₁]
    [Algebra arc.E E'] [Algebra E' F₁] : Spec (CommRingCat.of F₁) ⟶ X.U_ab.toScheme := Spec.algebraMap E' F₁ ≫ arcBaseMapE' arc E'

/-- Composing `Spec.map ι_F₁` with `arcBaseMapF₁` recovers `X.ηU X.τ₀`. -/
@[reassoc]
theorem specMap_comp_arcBaseMapF₁ (arc : RMGenericArc X w₀) (E' F₁ : Type) [Field E'] [Field F₁]
    [Algebra arc.E E'] [Algebra E' F₁] [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁]
    (ι_F₁ : F₁ →+* ℂ) (hι : ι_F₁.comp (algebraMap arc.E F₁) = arc.ι) :
    Spec.map (CommRingCat.ofHom ι_F₁) ≫ arcBaseMapF₁ arc E' F₁ = X.ηU X.τ₀ := by
  refine (cancel_mono X.U_ab.ι).1 ?_
  have hcomp : ι_F₁.comp ((algebraMap E' F₁).comp (algebraMap arc.E E')) = arc.ι := by rw [← hι]; ext x; simp [IsScalarTower.algebraMap_apply arc.E E' F₁]
  calc Spec.map (CommRingCat.ofHom ι_F₁) ≫ arcBaseMapF₁ arc E' F₁ ≫ X.U_ab.ι
      = (Spec.map (CommRingCat.ofHom ι_F₁) ≫ Spec.algebraMap E' F₁ ≫ Spec.algebraMap arc.E E') ≫ arc.genPoint ≫ X.U_ab.ι := by simp only [arcBaseMapF₁, arcBaseMapE', Category.assoc]
    _ = Spec.map (CommRingCat.ofHom arc.ι) ≫ Spec.map (CommRingCat.ofHom (algebraMap arc.V arc.E)) ≫ arc.arc := by
          rw [arc.genPoint_comp_ι, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hcomp]
    _ = X.ηU X.τ₀ ≫ X.U_ab.ι := by rw [arc.compat, X.ηU_eq X.τ₀]

private lemma card_torsion_fiber_τ₀ (X : RMConcreteFamily P he hn hr hr1 i ιO C) {M : ℕ} (hM : 0 < M) :
    Nat.card {y : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ X.fiber (X.ηU X.τ₀) // M • y = 0} = M ^ (2 * Module.finrank ℚ F) := by
  have h_dim : Module.finrank ℂ (RMComplexSpace F) = Module.finrank ℚ F := by
    simp only [RMComplexSpace, Module.finrank_pi]; rw [NumberField.IsTotallyReal.finrank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
  rw [(X.u X.τ₀).card_torsion hM.ne', h_dim, mul_comm]

private lemma rmFiber_pow_iff_nsmul (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (b : S' ⟶ X.U_ab.toScheme) (m : ℕ) (a : 𝟙_ (Over S') ⟶ X.fiber b) :
    let _ : GrpObj X.A_U := rmAbelianGrpObj X; let _ : GrpObj (X.fiber b) := Functor.grpObjObj; m • a = 0 ↔ a ^ m = 1 := by
  dsimp only; let _ : GrpObj X.A_U := rmAbelianGrpObj X; let _ : IsCommMonObj X.A_U := ⟨IsCommAddMonObj.add_comm (X := X.A_U)⟩
  let _ : GrpObj (X.fiber b) := Functor.grpObjObj; let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) b
  let G : Grp (Over X.U_ab.toScheme) := ⟨X.A_U⟩; let q := TauCeti.GroupScheme.baseChangePointMulEquiv b G (𝟙_ _); let a' : 𝟙_ (Over S') ⟶ ((Over.pullback b).mapGrp.obj G).X := a
  have h_eq : gbc.pointEquiv a = q a' := Over.OverMorphism.ext <| by rw [gbc.pointEquiv_apply, Over.comp_left]; exact (TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left _ _ _ a').symm
  have h_mul : ∀ k : ℕ, (q a') ^ k = k • q a' := fun k ↦ by induction k with | zero => rfl | succ j ih => rw [pow_succ, succ_nsmul, ih]; rfl
  rw [← gbc.pointEquiv.map_eq_zero_iff, map_nsmul, h_eq, ← h_mul m, show (0 : (Over.map b).obj (𝟙_ (Over S')) ⟶ X.A_U) = (1 : (Over.map b).obj (𝟙_ (Over S')) ⟶ G.X) from rfl, ← map_pow q a' m, q.map_eq_one_iff]; rfl

section Part2Compare
variable (arc : RMGenericArc X w₀) (E' F₁ : Type) [Field E'] [Field F₁] [Algebra arc.E E']
  [Algebra E' F₁] [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁]

/-- `M`-torsion points of `X.fiber (arcBaseMapF₁ arc E' F₁)` have cardinality at most `M^(2g)`. -/
theorem card_torsion_le_pow_two_mul_dim (ι_F₁ : F₁ →+* ℂ) (hι : ι_F₁.comp (algebraMap arc.E F₁) = arc.ι) {M : ℕ} (hM : 0 < M) :
    Finite {p : 𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ X.fiber (arcBaseMapF₁ arc E' F₁) // M • p = 0} ∧
      Nat.card {p : 𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ X.fiber (arcBaseMapF₁ arc E' F₁) // M • p = 0} ≤ M ^ (2 * Module.finrank ℚ F) := by
  let tF := arcBaseMapF₁ arc E' F₁; let _ : GrpObj X.A_U := rmAbelianGrpObj X
  let _ : IsCommMonObj X.A_U := ⟨IsCommAddMonObj.add_comm (X := X.A_U)⟩; let _ : GrpObj (X.fiber tF) := Functor.grpObjObj
  let gbc_ℂ := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU X.τ₀); let T₀ : Over (Spec (CommRingCat.of F₁)) := Over.mk (Spec.map (CommRingCat.ofHom ι_F₁))
  let qF := TauCeti.GroupScheme.baseChangePointMulEquiv tF (Grp.mk X.A_U) T₀
  let e₀ : (Over.map (X.ηU X.τ₀)).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ≅ (Over.map tF).obj T₀ := Over.isoMk (Iso.refl _) (by simpa [T₀] using (specMap_comp_arcBaseMapF₁ arc E' F₁ ι_F₁ hι).trans (Category.id_comp _).symm)
  let pre : ((Over.map tF).obj T₀ ⟶ X.A_U) →* ((Over.map (X.ηU X.τ₀)).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ⟶ X.A_U) := MonoidHom.mk' (fun z ↦ e₀.hom ≫ z) fun z₁ z₂ ↦ MonObj.comp_mul e₀.hom z₁ z₂
  let φ : (T₀ ⟶ X.fiber tF) →* Multiplicative (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ X.fiber (X.ηU X.τ₀)) := (gbc_ℂ.pointEquiv.symm.toAddMonoidHom.toMultiplicative).comp (pre.comp qF.toMonoidHom)
  have hφ : Function.Injective φ := fun _ _ hp ↦ qF.injective ((cancel_epi e₀.hom).1 (gbc_ℂ.pointEquiv.symm.injective (Multiplicative.toAdd.injective hp)))
  have : Finite {b : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ X.fiber (X.ηU X.τ₀) // M • b = 0} := (Nat.card_pos_iff.mp ((card_torsion_fiber_τ₀ X hM).symm ▸ pow_pos hM _)).2
  obtain ⟨hfin, _⟩ := natCard_torsion_le_of_field_embed_add ι_F₁ (X.fiber tF) φ hφ (card_torsion_fiber_τ₀ X hM).le
  have : Finite {a : 𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ X.fiber tF // a ^ M = 1} := hfin
  let e_tor : {p : 𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ X.fiber tF // M • p = 0} ≃ {a : 𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ X.fiber tF // a ^ M = 1} := ⟨fun ⟨a, ha⟩ ↦ ⟨a, (rmFiber_pow_iff_nsmul X tF M a).1 ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, (rmFiber_pow_iff_nsmul X tF M a).2 ha⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  exact ⟨Finite.of_equiv _ e_tor.symm, by rwa [Nat.card_congr e_tor]⟩

/-- Multiplicative `M`-torsion bound transferred across `[IsMonHom eF.hom]`. -/
theorem card_torsion_grp_le_pow_two_mul_dim (ι_F₁ : F₁ →+* ℂ) (hι : ι_F₁.comp (algebraMap arc.E F₁) = arc.ι)
    (A_F₁ : Over (Spec (CommRingCat.of F₁))) [GrpObj A_F₁]
    (eF : A_F₁ ≅ ((Over.pullback (arcBaseMapF₁ arc E' F₁)).mapGrp.obj { X := X.A_U, grp := rmAbelianGrpObj X }).X) [IsMonHom eF.hom] {M : ℕ} (hM : 0 < M) :
    Finite {p : 𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ A_F₁ // p ^ M = 1} ∧
      Nat.card {p : 𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ A_F₁ // p ^ M = 1} ≤ M ^ (2 * Module.finrank ℚ F) := by
  let tF := arcBaseMapF₁ arc E' F₁; let _ : GrpObj X.A_U := rmAbelianGrpObj X; let _ : IsCommMonObj X.A_U := ⟨IsCommAddMonObj.add_comm (X := X.A_U)⟩
  let _ : GrpObj (X.fiber tF) := Functor.grpObjObj
  let q_F : (𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ A_F₁) →* (𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ ((Over.pullback tF).mapGrp.obj { X := X.A_U, grp := rmAbelianGrpObj X }).X) := postMonoidHom eF.hom
  let f_tor : {p : 𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ A_F₁ // p ^ M = 1} → {p : 𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ X.fiber tF // M • p = 0} :=
    fun ⟨p, hp⟩ ↦ ⟨q_F p, (rmFiber_pow_iff_nsmul X tF M (q_F p)).2 ((map_pow q_F p M).symm.trans (by rw [hp, map_one]; rfl))⟩
  have hf_inj : Function.Injective f_tor := fun _ _ h ↦ Subtype.ext ((cancel_mono eF.hom).1 (congrArg Subtype.val h : q_F _ = q_F _))
  obtain ⟨_, _⟩ := card_torsion_le_pow_two_mul_dim arc E' F₁ ι_F₁ hι hM
  have : Finite {p : 𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ A_F₁ // p ^ M = 1} := Finite.of_injective f_tor hf_inj
  let _ := Fintype.ofFinite {p : 𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ A_F₁ // p ^ M = 1}; let _ := Fintype.ofFinite {p : 𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ X.fiber tF // M • p = 0}
  refine ⟨inferInstance, ?_⟩; rw [Nat.card_eq_fintype_card]; exact (Fintype.card_le_of_injective f_tor hf_inj).trans (by rwa [← Nat.card_eq_fintype_card])

/-- The pulled-back level-`r² n` sections `T →+ (𝟙_ _ ⟶ X.fiber (arcBaseMapF₁ arc E' F₁))` are injective. -/
theorem injective_dualLevelSections_pull (ι_F₁ : F₁ →+* ℂ) (hι : ι_F₁.comp (algebraMap arc.E F₁) = arc.ι) :
    Function.Injective ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (arcBaseMapF₁ arc E' F₁)).pullSection.toAddMonoidHom.comp X.dualLevelSections) := by
  let tF := arcBaseMapF₁ arc E' F₁; let gbcF := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) tF
  have ht := specMap_comp_arcBaseMapF₁ arc E' F₁ ι_F₁ hι
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have h_dual (l : RMLevelIndex P e (r * r * n)) : (toUnit (Over.mk (X.ηU X.τ₀)) ≫ X.dualLevelSections l).left =
      ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU X.τ₀)).pointEquiv ((X.u X.τ₀).expMap (rmLevelLift P e (r * r * n) X.τ₀ l))).left := by
    rw [show X.dualLevelSections l = X.σ (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)) l)
      from congrArg X.σ (congrFun (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose_spec.1 l)]
    have hexp : (X.u X.τ₀).expMap (rmLevelLift P e (r ^ i * (r * r * n)) X.τ₀ (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)) l)) =
        (X.u X.τ₀).expMap (rmLevelLift P e (r * r * n) X.τ₀ l) := by
      rw [← sub_eq_zero, ← map_sub]; exact ((X.u X.τ₀).eq_zero_iff _).1 ((X.u_lattice X.τ₀).symm ▸ rmLevelLift_rmLevelIndexMap_sub_mem P e (dvd_mul_left _ _) hM0 X.τ₀ l)
    exact congrArg Over.Hom.left ((X.σ_at _ X.τ₀).trans (congrArg _ hexp))
  intro l₁ l₂ h_eq
  have h_lhs (l : RMLevelIndex P e (r * r * n)) : (toUnit (Over.mk (X.ηU X.τ₀)) ≫ X.dualLevelSections l).left =
      Spec.map (CommRingCat.ofHom ι_F₁) ≫ (gbcF.pullSection (X.dualLevelSections l)).left ≫ (X.toFamily tF).left := by
    rw [Over.comp_left, Over.toUnit_left, gbcF.pullSection_comp, ← Category.assoc]; exact congrArg (· ≫ (X.dualLevelSections l).left) ht.symm
  have h_pt_eq : (toUnit (Over.mk (X.ηU X.τ₀)) ≫ X.dualLevelSections l₁).left = (toUnit (Over.mk (X.ηU X.τ₀)) ≫ X.dualLevelSections l₂).left := by
    rw [h_lhs l₁, h_lhs l₂, show gbcF.pullSection (X.dualLevelSections l₁) = gbcF.pullSection (X.dualLevelSections l₂) from h_eq]
  rw [h_dual l₁, h_dual l₂] at h_pt_eq
  have h_exp := (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU X.τ₀)).pointEquiv.injective (Over.OverMorphism.ext h_pt_eq)
  exact (rmLevelLift_sub_mem_iff P e (r * r * n) X.τ₀ l₁ l₂).1 <| by rw [← X.u_lattice X.τ₀, (X.u X.τ₀).eq_zero_iff, map_sub, h_exp, sub_self]

end Part2Compare
end Part2

section Part3
variable {X : RMConcreteFamily P he hn hr hr1 i ιO C} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
  {C_aug : RMAugLevelClosure C C0} {z₀ : C_aug.scheme.left} (arc : RMGenericArcAug X C_aug z₀)
  {V' E' F₁ : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
  [Algebra arc.toBase.E E'] [Algebra arc.toBase.V V'] [IsLocalHom (algebraMap arc.toBase.V V')]
  [NormedField F₁] [IsUltrametricDist F₁] [NormedAlgebra (DVRFrac V' E') F₁] [Algebra E' F₁] [Algebra arc.toBase.E F₁] [IsScalarTower arc.toBase.E E' F₁]

private lemma cusp_coords_on_unitClosedBall [Finite (RMLevelIndex P e (r * r * n))]
    (h_tower : ∀ a : arc.toBase.V, (dvrToUnitBall V' E' F₁ (algebraMap arc.toBase.V V' a) : F₁) = algebraMap arc.toBase.E F₁ (algebraMap arc.toBase.V arc.toBase.E a))
    {v : RMLevelIndex P e (r * r * n) ⊕ Unit → F₁}
    (hf_coords : ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n) ⊕ Unit)).pull prod.fst).IsHomogeneousCoords (arcBaseMapF₁ arc.toBase E' F₁ ≫ rmAugNullMap X) v)
    (i₀ : RMLevelIndex P e (r * r * n) ⊕ Unit) (hi₀ : v i₀ ≠ 0) (hle : ∀ j, ‖v j‖ ≤ ‖v i₀‖) :
    let R₁ := Subring.unitClosedBall F₁; let w : RMLevelIndex P e (r * r * n) ⊕ Unit → R₁ := fun j ↦
      ⟨v j / v i₀, Subring.mem_unitClosedBall.mpr (by rw [norm_div]; exact div_le_one_of_le₀ (hle j) (norm_nonneg _))⟩
    ∃ q : Spec (CommRingCat.of (IsLocalRing.ResidueField R₁)) ⟶ ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ⨯ Spec (CommRingCat.of O),
      q (IsLocalRing.closedPoint (IsLocalRing.ResidueField R₁)) = (C0.proj ()).left ((rmAugProjNull C_aug).left z₀) ∧
      ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n) ⊕ Unit)).pull prod.fst).IsHomogeneousCoords q (fun j ↦ IsLocalRing.residue R₁ (w j)) := by
  let T := RMLevelIndex P e (r * r * n); let R₁ := Subring.unitClosedBall F₁
  let φ_R₁ : arc.toBase.V →+* R₁ := (dvrToUnitBall V' E' F₁).comp (algebraMap arc.toBase.V V'); have : IsLocalHom φ_R₁ := inferInstance
  let tF := arcBaseMapF₁ arc.toBase E' F₁; let arc_proj : Spec (CommRingCat.of arc.toBase.V) ⟶ ProjSpace (T ⊕ Unit) ⨯ Spec (CommRingCat.of O) := arc.arc ≫ (rmAugProjNull C_aug).left ≫ (C0.proj ()).left
  let f_R₁ := Spec.map (CommRingCat.ofHom φ_R₁) ≫ arc_proj; let j_R₁ := Spec.map (CommRingCat.ofHom R₁.subtype); let q_R₁ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R₁))
  let w : T ⊕ Unit → R₁ := fun j ↦ ⟨v j / v i₀, Subring.mem_unitClosedBall.mpr (by rw [norm_div]; exact div_le_one_of_le₀ (hle j) (norm_nonneg _))⟩
  have hwi₀ : w i₀ = 1 := Subtype.ext (div_self hi₀)
  obtain ⟨g, hg_snd, hg_coords⟩ := New.ProjSpace.exists_isHomogeneousCoords (f_R₁ ≫ prod.snd) (i := i₀) (v := w) (hwi₀ ▸ isUnit_one)
  have hj_f : j_R₁ ≫ f_R₁ = tF ≫ rmAugNullMap X := by
    have h_res_graph : rmAugProj1Res X C_aug ≫ rmAugGraphSection X C_aug = (rmAugOpenAbelianLocus X C_aug).ι := by
      have h_fac : (rmAugOpenAbelianIso X C_aug).inv ≫ (rmAugOpenAbelianLocus X C_aug).ι = rmAugGraphSection X C_aug := IsOpenImmersion.lift_fac _ _ _
      rw [← h_fac, ← Category.assoc]; exact (congrArg (· ≫ (rmAugOpenAbelianLocus X C_aug).ι) (rmAugOpenAbelianIso X C_aug).hom_inv_id).trans (Category.id_comp _)
    let b_E : Spec (CommRingCat.of arc.E) ⟶ (rmAugOpenAbelianLocus X C_aug).toScheme := arc.genPoint
    let b_base : Spec (CommRingCat.of arc.E) ⟶ X.U_ab.toScheme := arc.toBase.genPoint
    have hb_ι : b_E ≫ (rmAugOpenAbelianLocus X C_aug).ι = Spec.algebraMap arc.V arc.E ≫ arc.arc := arc.genPoint_comp_ι
    have h_genPt : b_E ≫ rmAugProj1Res X C_aug = b_base := by
      refine (cancel_mono X.U_ab.ι).1 ?_; rw [Category.assoc, rmAugProj1Res_comp_ι]
      change (b_E ≫ (rmAugOpenAbelianLocus X C_aug).ι) ≫ (rmAugProj1 C_aug).left = _; rw [hb_ι, Category.assoc]; exact (arc.toBase.genPoint_comp_ι).symm
    have h_b_null : Spec.algebraMap arc.V arc.E ≫ arc.arc ≫ (rmAugProjNull C_aug).left ≫ (C0.proj ()).left = b_base ≫ rmAugNullMap X := by
      rw [← Category.assoc, ← hb_ι, Category.assoc b_E, ← h_res_graph, ← Category.assoc b_E, ← Category.assoc b_E, h_genPt, Category.assoc, ← Category.assoc (rmAugGraphSection X C_aug), rmAugGraphSection_comp_projNull, rmAugNullMapToC0_comp_proj]
    have h_arc_null : Spec.algebraMap arc.toBase.V arc.toBase.E ≫ arc_proj = arc.toBase.genPoint ≫ rmAugNullMap X := h_b_null
    have h_ring : R₁.subtype.comp φ_R₁ = (algebraMap arc.toBase.E F₁).comp (algebraMap arc.toBase.V arc.toBase.E) := by ext a; exact h_tower a
    have h_tower_eq : (algebraMap E' F₁).comp (algebraMap arc.toBase.E E') = algebraMap arc.toBase.E F₁ := by ext x; simp [IsScalarTower.algebraMap_apply arc.toBase.E E' F₁]
    calc j_R₁ ≫ f_R₁ = Spec.algebraMap arc.toBase.E F₁ ≫ Spec.algebraMap arc.toBase.V arc.toBase.E ≫ arc_proj := by
            dsimp only [j_R₁, f_R₁]; rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h_ring, CommRingCat.ofHom_comp, Spec.map_comp, Spec.algebraMap, Spec.algebraMap, Category.assoc]
      _ = (Spec.algebraMap E' F₁ ≫ Spec.algebraMap arc.toBase.E E') ≫ arc.toBase.genPoint ≫ rmAugNullMap X := by rw [h_arc_null, Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h_tower_eq]
      _ = tF ≫ rmAugNullMap X := by simp only [tF, arcBaseMapF₁, arcBaseMapE', Category.assoc]
  have hg_j_coords : ((ProjSpace.hyperplaneBundle (T ⊕ Unit)).pull prod.fst).IsHomogeneousCoords (j_R₁ ≫ g) v := by
    rw [show v = v i₀ • ((CommRingCat.ofHom R₁.subtype) ∘ w) from funext fun j ↦ by simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, CommRingCat.hom_ofHom, Subring.coe_subtype, w]; exact (mul_div_cancel₀ _ hi₀).symm]
    exact (hg_coords.map (New.ProjSpace.isLinearSystem_hyperplaneBundle.pull prod.fst) (hwi₀ ▸ isUnit_one) (CommRingCat.ofHom R₁.subtype)).smul hi₀.isUnit
  have hj_eq : j_R₁ ≫ f_R₁ = j_R₁ ≫ g :=
    (New.isProjEmbedding_projSpace (κ := T ⊕ Unit) (S := Spec (CommRingCat.of O))).eq_of_isHomogeneousCoords
      (by rw [Category.assoc j_R₁ f_R₁ prod.snd, Category.assoc j_R₁ g prod.snd, hg_snd]) (hj_f.symm ▸ hf_coords) hg_j_coords ⟨i₀, ((hj_f.symm ▸ hf_coords).landsIn_iff_isUnit i₀).2 hi₀.isUnit⟩
  have h_dense : DenseRange (PrimeSpectrum.comap R₁.subtype) := by rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]; intro x hx; have hx0 : x = 0 := Subtype.ext (by simpa using hx); rw [hx0]; exact zero_mem _
  have h_dom : IsDominant j_R₁ := ⟨by dsimp only [j_R₁]; rw [Spec.map_base]; exact h_dense⟩
  have : IsReduced (Spec (CommRingCat.of R₁)) := inferInstance; have : IsProper (prod.snd : ProjSpace (T ⊕ Unit) ⨯ Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of O)) := (New.isProjEmbedding_projSpace (κ := T ⊕ Unit)).isProper
  let h_fg : f_R₁ = g := ext_of_isDominant_of_isSeparated prod.snd hg_snd.symm j_R₁ hj_eq
  refine ⟨q_R₁ ≫ g, ?_, hg_coords.map (New.ProjSpace.isLinearSystem_hyperplaneBundle.pull prod.fst) (hwi₀ ▸ isUnit_one) (CommRingCat.ofHom (IsLocalRing.residue R₁))⟩
  have hq : q_R₁ (IsLocalRing.closedPoint (IsLocalRing.ResidueField R₁)) = IsLocalRing.closedPoint R₁ := PrimeSpectrum.ext (IsLocalRing.maximalIdeal_comap (IsLocalRing.residue R₁))
  have hφ : Spec.map (CommRingCat.ofHom φ_R₁) (IsLocalRing.closedPoint R₁) = IsLocalRing.closedPoint arc.toBase.V := PrimeSpectrum.ext (IsLocalRing.maximalIdeal_comap φ_R₁)
  rw [← h_fg]; change arc_proj (Spec.map (CommRingCat.ofHom φ_R₁) (q_R₁ (IsLocalRing.closedPoint (IsLocalRing.ResidueField R₁)))) = _; rw [hq, hφ]
  change (C0.proj ()).left ((rmAugProjNull C_aug).left (arc.arc (IsLocalRing.closedPoint arc.V))) = _; rw [arc.arc_closed]

/-- Cusp locus reduction from `abstract_D5_aug_dichotomy` bounds (both signs for `v (Sum.inr ())`). -/
theorem mem_rmAugCuspLocus_of_d5_dichotomy [Fintype (RMLevelIndex P e (r * r * n))]
    (h_tower : ∀ a : arc.toBase.V, (dvrToUnitBall V' E' F₁ (algebraMap arc.toBase.V V' a) : F₁) = algebraMap arc.toBase.E F₁ (algebraMap arc.toBase.V arc.toBase.E a))
    {k : RMLevelIndex P e (r * r * n)} (ht : New.LandsIn (arcBaseMapF₁ arc.toBase E' F₁) (((levelCoordBundle C 0).pull X.U_ab.ι).opens k))
    (E₀ : F₁) (Θ : RMLevelIndex P e (r * r * n) → F₁) (v : RMLevelIndex P e (r * r * n) ⊕ Unit → F₁) {c₀ : F₁ˣ}
    (hv_inl : ∀ s, v (Sum.inl s) = (c₀ : F₁) * (((levelCoordBundle C 0).pull X.U_ab.ι).transition k s (.of F₁) (arcBaseMapF₁ arc.toBase E' F₁) ^ (4 * 2 ^ Module.finrank ℚ F)))
    (hv_inr : v (Sum.inr ()) = (c₀ : F₁) * rmE0PointFn X k (.of F₁) (arcBaseMapF₁ arc.toBase E' F₁))
    (h_match_inl : ∀ s, v (Sum.inl s) = Θ s) (h_match_inr : v (Sum.inr ()) = E₀ ∨ v (Sum.inr ()) = (-1 : F₁) ^ (2 ^ Module.finrank ℚ F) * E₀)
    (hdich : (E₀ ≠ 0 ∧ ∀ s, ‖Θ s‖ < ‖E₀‖) ∨
      (Θ 0 ≠ 0 ∧ ∃ H : AddSubgroup (RMLevelIndex P e (r * r * n)), H ≠ ⊤ ∧ (∀ s, s ∉ H → ‖Θ s‖ < ‖Θ 0‖) ∧
        (∀ s, s ∈ H → ‖Θ s‖ = ‖Θ 0‖ ∧ ‖(Θ s / Θ 0) ^ (2 * Fintype.card (RMLevelIndex P e (r * r * n))) - 1‖ < 1) ∧
        (‖E₀‖ = ‖Θ 0‖ ∧ ‖(E₀ / Θ 0) ^ (8 * Fintype.card (RMLevelIndex P e (r * r * n))) - 1‖ < 1))) :
    (rmAugProjNull C_aug).left z₀ ∈ rmAugCuspLocus C0 := by
  let T := RMLevelIndex P e (r * r * n); let R₁ := Subring.unitClosedBall F₁
  have hf_coords : ((ProjSpace.hyperplaneBundle (T ⊕ Unit)).pull prod.fst).IsHomogeneousCoords (arcBaseMapF₁ arc.toBase E' F₁ ≫ rmAugNullMap X) v := by
    rw [show v = (c₀ : F₁) • fun j ↦ match j with
        | Sum.inl s => ((levelCoordBundle C 0).pull X.U_ab.ι).transition k s (.of F₁) (arcBaseMapF₁ arc.toBase E' F₁) ^ (4 * 2 ^ Module.finrank ℚ F)
        | Sum.inr () => rmE0PointFn X k (.of F₁) (arcBaseMapF₁ arc.toBase E' F₁) from funext fun j ↦ by cases j with | inl s => exact hv_inl s | inr _ => exact hv_inr]
    exact (rmAugNullMap_isHomogeneousCoords X k (.of F₁) (arcBaseMapF₁ arc.toBase E' F₁) ht).smul c₀.isUnit
  have h_norm_inr : ‖v (Sum.inr ())‖ = ‖E₀‖ := by rcases h_match_inr with h | h <;> simp [h]
  rcases hdich with ⟨hE₀, hlt⟩ | ⟨hΘ₀, H, hH_ne, h_out, h_in, hE₀_norm, hE₀_close⟩
  · have hi₀ : v (Sum.inr ()) ≠ 0 := fun h ↦ hE₀ (by simpa [h] using h_norm_inr.symm)
    have hle : ∀ j, ‖v j‖ ≤ ‖v (Sum.inr ())‖ := fun j ↦ by cases j with | inl s => rw [h_match_inl, h_norm_inr]; exact (hlt s).le | inr _ => exact le_rfl
    obtain ⟨q, hq_pt, hq_coords⟩ := cusp_coords_on_unitClosedBall arc h_tower hf_coords (Sum.inr ()) hi₀ hle
    rw [rmAugCuspLocus, Set.mem_preimage, ← hq_pt]; exact Or.inl <| coords_landsIn_rmAugStarClosed q hq_coords
      (fun s ↦ (residue_unitClosedBall_eq_zero_iff _).mpr <| by change ‖v (Sum.inl s) / v (Sum.inr ())‖ < 1; rw [norm_div, div_lt_one (norm_pos_iff.mpr hi₀), h_match_inl, h_norm_inr]; exact hlt s)
      (by change IsLocalRing.residue R₁ ⟨v (Sum.inr ()) / v (Sum.inr ()), _⟩ ≠ 0; rw [show (⟨v (Sum.inr ()) / v (Sum.inr ()), _⟩ : R₁) = 1 from Subtype.ext (div_self hi₀), map_one]; exact one_ne_zero)
  · have hi₀ : v (Sum.inl 0) ≠ 0 := by rwa [h_match_inl]
    have hle : ∀ j, ‖v j‖ ≤ ‖v (Sum.inl 0)‖ := fun j ↦ by rw [h_match_inl]; cases j with | inl s => rw [h_match_inl]; by_cases hs : s ∈ H <;> [exact (h_in s hs).1.le; exact (h_out s hs).le] | inr _ => rw [h_norm_inr, hE₀_norm]
    obtain ⟨q, hq_pt, hq_coords⟩ := cusp_coords_on_unitClosedBall arc h_tower hf_coords (Sum.inl 0) hi₀ hle
    let u : T ⊕ Unit → IsLocalRing.ResidueField R₁ := fun j ↦ IsLocalRing.residue R₁
      ⟨v j / v (Sum.inl 0), Subring.mem_unitClosedBall.mpr (by rw [norm_div]; exact div_le_one_of_le₀ (hle j) (norm_nonneg _))⟩
    have hu0 : u (Sum.inl 0) = 1 := by change IsLocalRing.residue R₁ ⟨v (Sum.inl 0) / v (Sum.inl 0), _⟩ = 1; rw [show (⟨v (Sum.inl 0) / v (Sum.inl 0), _⟩ : R₁) = 1 from Subtype.ext (div_self hi₀), map_one]
    have hu_out : ∀ {k' : T}, k' ∉ (0 : T) +ᵥ (H : Set T) → u (Sum.inl k') = 0 := fun hk' ↦ by
      rw [residue_unitClosedBall_eq_zero_iff]; change ‖v (Sum.inl _) / v (Sum.inl 0)‖ < 1; rw [norm_div, div_lt_one (norm_pos_iff.mpr hi₀), h_match_inl, h_match_inl]; exact h_out _ fun hmem ↦ hk' (by simpa using hmem)
    have hu_in_pow : ∀ h ∈ H, u (Sum.inl h) ^ (2 * Fintype.card T) = 1 := fun h hh ↦ by
      rw [← map_pow, show (1 : IsLocalRing.ResidueField R₁) = IsLocalRing.residue R₁ 1 from (map_one _).symm, residue_unitClosedBall_eq_iff]
      change ‖(v (Sum.inl h) / v (Sum.inl 0)) ^ (2 * Fintype.card T) - 1‖ < 1; rw [h_match_inl, h_match_inl]; exact (h_in h hh).2
    have hvm : ∀ h₁ h₂ : H, (u (Sum.inl (0 + h₁.1)) * u (Sum.inl (0 + h₂.1))) ^ (2 * Fintype.card T) = (u (Sum.inl 0) * u (Sum.inl (0 + (h₁.1 + h₂.1)))) ^ (2 * Fintype.card T) := fun h₁ h₂ ↦ by
      simp only [zero_add, mul_pow, hu_in_pow h₁.1 h₁.2, hu_in_pow h₂.1 h₂.2, hu0, one_pow, hu_in_pow (h₁.1 + h₂.1) (H.add_mem h₁.2 h₂.2)]
    have hvm' : u (Sum.inr ()) ^ (8 * Fintype.card T) = u (Sum.inl 0) ^ (8 * Fintype.card T) := by
      rw [hu0, one_pow, ← map_pow, show (1 : IsLocalRing.ResidueField R₁) = IsLocalRing.residue R₁ 1 from (map_one _).symm, residue_unitClosedBall_eq_iff]
      change ‖(v (Sum.inr ()) / v (Sum.inl 0)) ^ (8 * Fintype.card T) - 1‖ < 1; rw [h_match_inl]; rcases h_match_inr with h | h
      · rwa [h]
      · have hsign : ((-1 : F₁) ^ (2 ^ Module.finrank ℚ F)) ^ (8 * Fintype.card T) = 1 := by rw [← pow_mul]; exact Even.neg_one_pow ⟨2 ^ Module.finrank ℚ F * (4 * Fintype.card T), by ring⟩
        rwa [h, mul_div_assoc, mul_pow, hsign, one_mul]
    rw [rmAugCuspLocus, Set.mem_preimage, ← hq_pt]
    exact Or.inr (Set.mem_iUnion.mpr ⟨H, Set.mem_iUnion.mpr ⟨hH_ne, Set.mem_iUnion.mpr ⟨0, coords_landsIn_augCuspCharClosed (O := O) q hq_coords hu0 hu_out hvm hvm'⟩⟩⟩)

end Part3

end Lib.HilbertModularForms.Geometry.Engine
