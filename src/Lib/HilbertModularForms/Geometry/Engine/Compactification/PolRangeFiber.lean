module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.TorsionUniformization
public import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Coefficientwise Base Change and Fiber Group Helpers

1. Coefficientwise ring homomorphisms `mapPolyannulus` and `mapEntireLaurent` for isometric
   extensions `K →+* L`.
2. Projection `polRange_fiberGrpIso_hom_left_fst` and group/additive compatibility lemmas
   `fiber_add_eq_mul`, `fiber_nsmul_eq_pow` on `X.fiber`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField Pointwise CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section BaseChangeSeries
variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] {g : ℕ}

/-- Coefficientwise ring homomorphism `Polyannulus K g r →+* Polyannulus L g r` when `K →+* L` is isometric. -/
def mapPolyannulus [Algebra K L] (hnorm : ∀ z : K, ‖algebraMap K L z‖ = ‖z‖) (r : PolyannulusRadii g) :
    Polyannulus K g r →+* Polyannulus L g r where
  toFun f := ⟨fun m ↦ algebraMap K L (f.coeff m), by simpa only [hnorm] using f.tendsto_zero⟩
  map_one' := Polyannulus.ext fun m ↦ by
    change algebraMap K L (if m = 0 then 1 else 0) = if m = 0 then 1 else 0; split_ifs <;> simp
  map_mul' f h := Polyannulus.ext fun m ↦ by
    change algebraMap K L (∑' a, f.coeff a * h.coeff (m - a)) =
      ∑' a, algebraMap K L (f.coeff a) * algebraMap K L (h.coeff (m - a))
    have hsum1 : Summable fun a ↦ f.coeff a * h.coeff (m - a) := f.summable_mul_coeff h m
    have htend : Continuous (algebraMap K L) :=
      AddMonoidHomClass.continuous_of_bound (algebraMap K L) 1 fun z ↦ by rw [one_mul, hnorm]
    have hhas : HasSum (fun a ↦ algebraMap K L (f.coeff a * h.coeff (m - a)))
        (algebraMap K L (∑' a, f.coeff a * h.coeff (m - a))) :=
      hsum1.hasSum.map (algebraMap K L).toAddMonoidHom htend
    rw [← hhas.tsum_eq]; exact tsum_congr fun a ↦ map_mul (algebraMap K L) (f.coeff a) (h.coeff (m - a))
  map_zero' := Polyannulus.ext fun _ ↦ map_zero _
  map_add' _ _ := Polyannulus.ext fun _ ↦ map_add _ _ _

/-- Coefficientwise ring homomorphism `EntireLaurent K g →+* EntireLaurent L g`. -/
def mapEntireLaurent [Algebra K L] (hnorm : ∀ z : K, ‖algebraMap K L z‖ = ‖z‖) :
    EntireLaurent K g →+* EntireLaurent L g where
  toFun f := ⟨fun m ↦ algebraMap K L (f.coeff m), fun r ↦ by simpa only [hnorm] using f.tendsto_zero r⟩
  map_one' := EntireLaurent.ext fun m ↦ by
    change algebraMap K L (if m = 0 then 1 else 0) = if m = 0 then 1 else 0; split_ifs <;> simp
  map_mul' f h := EntireLaurent.ext fun m ↦
    congrArg (·.coeff m)
      (map_mul (mapPolyannulus hnorm (PolyannulusRadii.unit g)) (f.toPolyannulus _) (h.toPolyannulus _))
  map_zero' := EntireLaurent.ext fun _ ↦ map_zero _
  map_add' _ _ := EntireLaurent.ext fun _ ↦ map_add _ _ _

lemma mapEntireLaurent_toPolyannulus [Algebra K L] {hnorm : ∀ z : K, ‖algebraMap K L z‖ = ‖z‖}
    (r : PolyannulusRadii g) (f : EntireLaurent K g) :
    (mapEntireLaurent hnorm f).toPolyannulus r = mapPolyannulus hnorm r (f.toPolyannulus r) :=
  Polyannulus.ext fun _ ↦ rfl

lemma eval_mapPolyannulus [NormedAlgebra K L] {hnorm : ∀ z : K, ‖algebraMap K L z‖ = ‖z‖}
    (r : PolyannulusRadii g) (x : Fin g → Lˣ) (hx : ∀ i, r.ρ i ≤ ‖(x i : L)‖ ∧ ‖(x i : L)‖ ≤ r.R i)
    (f : Polyannulus K g r) :
    Polyannulus.eval (L := L) r x hx (mapPolyannulus hnorm r f) = Polyannulus.eval (L := L) r x hx f := by
  rw [Polyannulus.eval_apply, Polyannulus.eval_apply]
  exact tsum_congr fun m ↦ by simp [mapPolyannulus]

end BaseChangeSeries

section FiberIsoHelpers
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left} (arc : RMGenericArc X w₀)
  {V' E' : Type} [CommRing V'] [Field E'] [Algebra V' E'] [Algebra arc.E E']
  {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
  (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver)

lemma polRange_fiberGrpIso_hom_left_fst (F₂ : Type) [Field F₂] [Algebra E' F₂] :
    (fiberGrpIso arc eA (F₁ := F₂)).hom.left ≫ Limits.pullback.fst X.A_U.hom (arcBaseMapF₁ arc E' F₂) =
      Limits.pullback.fst ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom (Spec.algebraMap E' F₂) ≫
        genericFibreToFamily arc eA := by
  let G0 : Grp (Over X.U_ab.toScheme) := { X := X.A_U, grp := rmAbelianGrpObj X }
  have eq1 : Spec.algebraMap E' F₂ ≫ arcBaseMapE' arc E' = arcBaseMapF₁ arc E' F₂ := rfl
  have eq2 : Spec.algebraMap arc.E E' ≫ arc.genPoint = arcBaseMapE' arc E' := rfl
  let f_comp : ((Over.pullback (Spec.algebraMap E' F₂)).obj
      ((Over.pullback arc.genPoint ⋙ Over.pullback (Spec.algebraMap arc.E E')).obj G0.X)) ⟶
      (Over.pullback (arcBaseMapF₁ arc E' F₂)).obj G0.X :=
    (fiberCompGrpIso arc E' F₂).hom.hom.hom
  have hm : ∀ {T₁ T₂ : Grp (Over (Spec (CommRingCat.of E')))} (φ : T₁ ⟶ T₂),
      ((Over.pullback (Spec.algebraMap E' F₂)).mapGrp.map φ).hom.hom =
        (Over.pullback (Spec.algebraMap E' F₂)).map φ.hom.hom := fun _ ↦ rfl
  have hfc : f_comp =
      (Over.pullback (Spec.algebraMap E' F₂)).map ((Over.pullbackCompIsoOfEq eq2).hom.app G0.X) ≫
        (Over.pullbackCompIsoOfEq eq1).hom.app G0.X := by
    dsimp only [f_comp, fiberCompGrpIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
      Functor.mapIso_hom, Grp.comp', Mon.comp_hom']
    rw [hm, Grp.comp', Mon.comp_hom', Functor.mapGrpCompIso_inv_app_hom_hom,
      Functor.mapGrpNatIso_hom_app_hom_hom, Functor.mapGrpCompIso_inv_app_hom_hom,
      Functor.mapGrpNatIso_hom_app_hom_hom]
    erw [Category.id_comp, Category.id_comp]
    rfl
  have h1 : f_comp.left ≫ Limits.pullback.fst X.A_U.hom (arcBaseMapF₁ arc E' F₂) =
      Limits.pullback.fst ((Over.pullback (Spec.algebraMap arc.E E')).obj ((Over.pullback arc.genPoint).obj X.A_U)).hom
        (Spec.algebraMap E' F₂) ≫
      Limits.pullback.fst ((Over.pullback arc.genPoint).obj X.A_U).hom (Spec.algebraMap arc.E E') ≫
      Limits.pullback.fst X.A_U.hom arc.genPoint := by
    rw [hfc, Over.comp_left, Category.assoc]
    have hc1 := Over.pullbackCompIsoOfEq_hom_app_left_fst eq1 G0.X
    have hc2 := Over.pullbackCompIsoOfEq_hom_app_left_fst eq2 G0.X
    have hmap : ((Over.pullback (Spec.algebraMap E' F₂)).map ((Over.pullbackCompIsoOfEq eq2).hom.app G0.X)).left ≫
        Limits.pullback.fst (Limits.pullback.snd G0.X.hom (arcBaseMapE' arc E')) (Spec.algebraMap E' F₂) =
        Limits.pullback.fst ((Over.pullback arc.genPoint ⋙ Over.pullback (Spec.algebraMap arc.E E')).obj G0.X).hom
          (Spec.algebraMap E' F₂) ≫ ((Over.pullbackCompIsoOfEq eq2).hom.app G0.X).left :=
      Limits.pullback.lift_fst _ _ _
    rw [hc1, ← Category.assoc, hmap, Category.assoc, hc2]; rfl
  have h2 : ((Over.pullback (Spec.algebraMap E' F₂)).map (eA.hom ≫ (eqToIso (abVar_baseChange_toOver_eq arc E')).hom)).left ≫
      Limits.pullback.fst ((Over.pullback (Spec.algebraMap arc.E E')).obj ((Over.pullback arc.genPoint).obj X.A_U)).hom
        (Spec.algebraMap E' F₂) =
      Limits.pullback.fst ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom (Spec.algebraMap E' F₂) ≫
        eA.hom.left ≫ (eqToHom (abVar_baseChange_toOver_eq arc E')).left :=
    Limits.pullback.lift_fst _ _ _
  have h0 : (fiberGrpIso arc eA (F₁ := F₂)).hom.left ≫ Limits.pullback.fst X.A_U.hom (arcBaseMapF₁ arc E' F₂) =
      ((Over.pullback (Spec.algebraMap E' F₂)).map (eA.hom ≫ (eqToIso (abVar_baseChange_toOver_eq arc E')).hom)).left ≫
        (f_comp.left ≫ Limits.pullback.fst X.A_U.hom (arcBaseMapF₁ arc E' F₂)) := by
    dsimp only [fiberGrpIso, Iso.trans_hom, Functor.mapIso_hom, Over.comp_left]
    exact Category.assoc _ _ _
  rw [h0, h1, ← Category.assoc _ (Limits.pullback.fst _ _), h2]
  simp only [genericFibreToFamily, Category.assoc]

lemma fiber_add_eq_mul {S' : Scheme.{0}} (b : S' ⟶ X.U_ab.toScheme) (T : Over S') :
    let _ : GrpObj X.A_U := rmAbelianGrpObj X
    let _ : GrpObj (X.fiber b) := ((Over.pullback b).mapGrp.obj ⟨X.A_U⟩).grp
    ∀ (x y : T ⟶ X.fiber b), x + y = x * y := by
  intro instA _ x y
  let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) b
  let G : Grp (Over X.U_ab.toScheme) := ⟨X.A_U⟩
  let q := TauCeti.GroupScheme.baseChangePointMulEquiv b G T
  have heq : ∀ z : T ⟶ X.fiber b, gbc.pointEquiv z = q z := fun z ↦ Over.OverMorphism.ext <| by
    rw [gbc.pointEquiv_apply, Over.comp_left]
    exact (TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left b G T z).symm
  refine gbc.pointEquiv.injective ?_
  calc gbc.pointEquiv (x + y) = gbc.pointEquiv x + gbc.pointEquiv y := map_add _ _ _
    _ = q x + q y := by rw [heq x, heq y]
    _ = q x * q y := rfl
    _ = q (x * y) := (map_mul q x y).symm
    _ = gbc.pointEquiv (x * y) := (heq (x * y)).symm

lemma fiber_nsmul_eq_pow {S' : Scheme.{0}} (b : S' ⟶ X.U_ab.toScheme) (T : Over S') (m : ℕ) :
    let _ : GrpObj X.A_U := rmAbelianGrpObj X
    let _ : GrpObj (X.fiber b) := ((Over.pullback b).mapGrp.obj ⟨X.A_U⟩).grp
    ∀ (x : T ⟶ X.fiber b), m • x = x ^ m := by
  intro instA _ x
  induction m with
  | zero =>
    rw [zero_smul, pow_zero]
    let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) b
    let G : Grp (Over X.U_ab.toScheme) := ⟨X.A_U⟩
    let q := TauCeti.GroupScheme.baseChangePointMulEquiv b G T
    have heq : gbc.pointEquiv (1 : T ⟶ X.fiber b) = q 1 := Over.OverMorphism.ext <| by
      rw [gbc.pointEquiv_apply, Over.comp_left]
      exact (TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left b G T 1).symm
    refine gbc.pointEquiv.injective ?_
    calc gbc.pointEquiv 0 = 0 := map_zero _
      _ = (1 : (Over.map b).obj T ⟶ G.X) := rfl
      _ = q 1 := (map_one q).symm
      _ = gbc.pointEquiv 1 := heq.symm
  | succ m ih => rw [succ_nsmul, pow_succ, ih, fiber_add_eq_mul]

lemma fiber_add_of_isMonHom {S' : Scheme.{0}} (b : S' ⟶ X.U_ab.toScheme)
    (G : Over S') [GrpObj G]
    (f : G ⟶ ((Over.pullback b).mapGrp.obj { X := X.A_U, grp := rmAbelianGrpObj X }).X)
    [IsMonHom f] (T : Over S') (x₁ x₂ : T ⟶ G) :
    (x₁ ≫ f : T ⟶ X.fiber b) + (x₂ ≫ f : T ⟶ X.fiber b) = ((x₁ * x₂) ≫ f : T ⟶ X.fiber b) := by
  let _ : GrpObj (X.fiber b) := ((Over.pullback b).mapGrp.obj { X := X.A_U, grp := rmAbelianGrpObj X }).grp
  let f' : G ⟶ X.fiber b := f
  have hf' : IsMonHom f' := ‹IsMonHom f›
  change (x₁ ≫ f') + (x₂ ≫ f') = (x₁ * x₂) ≫ f'
  rw [fiber_add_eq_mul]
  change CartesianMonoidalCategory.lift (x₁ ≫ f') (x₂ ≫ f') ≫ μ = (CartesianMonoidalCategory.lift x₁ x₂ ≫ μ) ≫ f'
  rw [Category.assoc, hf'.mul_hom, ← Category.assoc]
  congr 1; ext <;> simp

end FiberIsoHelpers
end Lib.HilbertModularForms.Geometry.Engine
