module

public import Lib.HilbertModularForms.Geometry.Engine.RMComplexDense
public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Def
public import Mathlib.Algebra.DualNumber
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import Lib.HilbertModularForms.Geometry.Engine.RMOverPbIso
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open DualNumber Matrix Module New.ProjSpace New.Variety New.Variety.ThetaNull TauCeti.AlgebraicGeometry
open scoped Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

open scoped MonObj in
@[instance_reducible]
def rmModuli2AddGrpObj {S : Scheme.{0}} (A₂ : AbelianScheme S) :
    AddGrpObj A₂.toOver where
  zero := η[A₂.toOver]
  add := μ[A₂.toOver]
  neg := ι[A₂.toOver]
  zero_add := A₂.grpObj.one_mul
  add_zero := A₂.grpObj.mul_one
  add_assoc := A₂.grpObj.mul_assoc
  left_neg := A₂.grpObj.left_inv
  right_neg := A₂.grpObj.right_inv

open scoped MonObj in
theorem rmModuli2IsCommAddMonObj {S : Scheme.{0}} (A₂ : AbelianScheme S)
    [IsCommMonObj A₂.toOver] :
    @IsCommAddMonObj (Over S) _ _ _ A₂.toOver (rmModuli2AddGrpObj A₂).toAddMonObj :=
  @IsCommAddMonObj.mk (Over S) _ _ _ A₂.toOver (rmModuli2AddGrpObj A₂).toAddMonObj (by
    change (β_ A₂.toOver A₂.toOver).hom ≫ μ[A₂.toOver] = μ[A₂.toOver]
    exact IsCommMonObj.mul_comm A₂.toOver)

open scoped MonObj in
@[instance_reducible]
def rmModuli2ModuleObj {S : Scheme.{0}} (A₂ : AbelianScheme S)
    [IsCommMonObj A₂.toOver]
    (act : 𝓞 F →+* End (CommGrp.mk A₂.toOver)) :
    let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
    let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
    ModuleObj (𝓞 F) A₂.toOver :=
  let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
  let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
  { homModule := fun T ↦
      { smul := fun d x ↦ x ≫ (act d).asHom.hom.hom.hom
        one_smul := fun x ↦ by
          change x ≫ (act 1).asHom.hom.hom.hom = x
          rw [map_one]
          exact Category.comp_id x
        mul_smul := fun d₁ d₂ x ↦ by
          change x ≫ (act (d₁ * d₂)).asHom.hom.hom.hom =
            (x ≫ (act d₂).asHom.hom.hom.hom) ≫ (act d₁).asHom.hom.hom.hom
          rw [map_mul, End.mul_asHom]
          exact (Category.assoc _ _ _).symm
        smul_zero := fun d ↦ by
          change (SemiCartesianMonoidalCategory.toUnit T ≫ η[A₂.toOver]) ≫
            (act d).asHom.hom.hom.hom =
            SemiCartesianMonoidalCategory.toUnit T ≫ η[A₂.toOver]
          have : IsMonHom (act d).asHom.hom.hom.hom := inferInstance
          rw [Category.assoc]
          exact congrArg (SemiCartesianMonoidalCategory.toUnit T ≫ ·) (IsMonHom.one_hom _)
        smul_add := fun d x y ↦ by
          change (x * y) ≫ (act d).asHom.hom.hom.hom =
            (x ≫ (act d).asHom.hom.hom.hom) * (y ≫ (act d).asHom.hom.hom.hom)
          have : IsMonHom (act d).asHom.hom.hom.hom := inferInstance
          exact MonObj.mul_comp _ _ _
        add_smul := fun d₁ d₂ x ↦ by
          change x ≫ (act (d₁ + d₂)).asHom.hom.hom.hom =
            (x ≫ (act d₁).asHom.hom.hom.hom) * (x ≫ (act d₂).asHom.hom.hom.hom)
          rw [map_add]
          change x ≫ ((act d₁).asHom + (act d₂).asHom).hom.hom.hom = _
          rw [CommGrp.add_hom_hom_hom]
          exact MonObj.comp_mul _ _ _
        zero_smul := fun x ↦ by
          change x ≫ (act 0).asHom.hom.hom.hom =
            SemiCartesianMonoidalCategory.toUnit T ≫ η[A₂.toOver]
          rw [map_zero]
          have h0 : (0 : End (CommGrp.mk A₂.toOver)).asHom.hom.hom.hom =
              SemiCartesianMonoidalCategory.toUnit A₂.toOver ≫ η[A₂.toOver] := rfl
          rw [h0, ← Category.assoc, SemiCartesianMonoidalCategory.toUnit_unique
            (x ≫ SemiCartesianMonoidalCategory.toUnit A₂.toOver)
            (SemiCartesianMonoidalCategory.toUnit T)] }
    comp_smul := fun _ _ _ ↦ (Category.assoc _ _ _).symm }

@[instance_reducible]
def rmModuli2_isAbelianScheme [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    (act : 𝓞 F →+* End (CommGrp.mk A₂.toOver))
    (h_act_eA : ∀ d : 𝓞 F,
      ((Over.pullback (rmModuli2π Xsh)).map (act d).asHom.hom.hom.hom) ≫ eA.hom =
        eA.hom ≫ (d • 𝟙 Xsh.A_U)) :
    let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
    let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
    let _ : ModuleObj (𝓞 F) A₂.toOver := rmModuli2ModuleObj A₂ act
    New.IsAbelianScheme A₂.toOver := by
  let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
  let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
  let _ : ModuleObj (𝓞 F) A₂.toOver := rmModuli2ModuleObj A₂ act
  dsimp only [rmShiftedAbelianScheme] at eA h_act_eA ⊢
  have : Smooth A₂.toOver.hom := A₂.smooth
  have : IsProper A₂.toOver.hom := A₂.isProper
  refine ⟨fun m hm ↦ ⟨fun y ↦ ?_⟩⟩
  let _ := (rmModuli2_quotient_props Xsh).2.2.1
  obtain ⟨y_pb, hy_pb⟩ := (inferInstance : Surjective (pullback.fst A₂.toOver.hom (rmModuli2π Xsh))).1 y
  obtain ⟨x_U, hx_U⟩ := (Xsh.isAbelian.nsmul_surjective m hm).1 (eA.hom.left y_pb)
  let x_pb := eA.inv.left x_U
  refine ⟨pullback.fst A₂.toOver.hom (rmModuli2π Xsh) x_pb, ?_⟩
  have hm_eq : ((Over.pullback (rmModuli2π Xsh)).map (m • 𝟙 A₂.toOver)) ≫
      (eA.hom : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ⟶ Xsh.A_U) =
      (eA.hom : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ⟶ Xsh.A_U) ≫ (m • 𝟙 Xsh.A_U) := by
    rw [← Nat.cast_smul_eq_nsmul (𝓞 F) m (𝟙 A₂.toOver), ← Nat.cast_smul_eq_nsmul (𝓞 F) m (𝟙 Xsh.A_U)]
    change ((Over.pullback (rmModuli2π Xsh)).map (𝟙 A₂.toOver ≫ (act (m : 𝓞 F)).asHom.hom.hom.hom)) ≫
        (eA.hom : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ⟶ Xsh.A_U) = _
    rw [Category.id_comp]
    exact h_act_eA (m : 𝓞 F)
  have hm_left : ((Over.pullback (rmModuli2π Xsh)).map (m • 𝟙 A₂.toOver)).left ≫
      pullback.fst A₂.toOver.hom (rmModuli2π Xsh) =
      pullback.fst A₂.toOver.hom (rmModuli2π Xsh) ≫ (m • 𝟙 A₂.toOver).left :=
    pullback.lift_fst _ _ _
  have h_inv_hom : ∀ z : ((Over.pullback (rmModuli2π Xsh)).obj A₂.toOver).left,
      eA.inv.left (eA.hom.left (((Over.pullback (rmModuli2π Xsh)).map (m • 𝟙 A₂.toOver)).left z)) =
      ((Over.pullback (rmModuli2π Xsh)).map (m • 𝟙 A₂.toOver)).left z := fun z ↦ by
    rw [← Scheme.Hom.comp_apply eA.hom.left eA.inv.left, ← Over.comp_left, eA.hom_inv_id, Over.id_left]
    rfl
  have h_eA_inv_hom : eA.hom.left (eA.inv.left x_U) = x_U := by
    rw [← Scheme.Hom.comp_apply eA.inv.left eA.hom.left, ← Over.comp_left, eA.inv_hom_id, Over.id_left]
    rfl
  calc (m • 𝟙 A₂.toOver).left (pullback.fst A₂.toOver.hom (rmModuli2π Xsh) x_pb)
      = pullback.fst A₂.toOver.hom (rmModuli2π Xsh)
          (((Over.pullback (rmModuli2π Xsh)).map (m • 𝟙 A₂.toOver)).left x_pb) := by
          rw [← Scheme.Hom.comp_apply, ← hm_left, Scheme.Hom.comp_apply]
    _ = pullback.fst A₂.toOver.hom (rmModuli2π Xsh)
          (eA.inv.left (eA.hom.left
            (((Over.pullback (rmModuli2π Xsh)).map (m • 𝟙 A₂.toOver)).left (eA.inv.left x_U)))) := by
        dsimp only [x_pb]
        exact congrArg (pullback.fst A₂.toOver.hom (rmModuli2π Xsh)) (h_inv_hom (eA.inv.left x_U)).symm
    _ = pullback.fst A₂.toOver.hom (rmModuli2π Xsh)
          (eA.inv.left ((m • 𝟙 Xsh.A_U).left (eA.hom.left (eA.inv.left x_U)))) := by
        have h_conj := congrArg Over.Hom.left hm_eq
        erw [Over.comp_left, Over.comp_left] at h_conj
        change pullback.fst A₂.toOver.hom (rmModuli2π Xsh)
          (eA.inv.left ((((Over.pullback (rmModuli2π Xsh)).map (m • 𝟙 A₂.toOver)).left ≫ eA.hom.left)
            (eA.inv.left x_U))) = _
        rw [h_conj]
        rfl
    _ = pullback.fst A₂.toOver.hom (rmModuli2π Xsh) (eA.inv.left ((m • 𝟙 Xsh.A_U).left x_U)) := by
        rw [h_eA_inv_hom]
    _ = pullback.fst A₂.toOver.hom (rmModuli2π Xsh) y_pb := by
        rw [hx_U, ← Scheme.Hom.comp_apply eA.hom.left eA.inv.left, ← Over.comp_left,
          eA.hom_inv_id, Over.id_left]; rfl
    _ = y := hy_pb

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma pullback_smul_id_eq {S T : Scheme.{0}} (t : T ⟶ S) (A : Over S)
    [AddObj A] [ModuleObj (𝓞 F) A] (d : 𝓞 F) :
    (d • 𝟙 ((Over.pullback t).obj A)) = (Over.pullback t).map (d • 𝟙 A) := by
  let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := A) t
  apply over_pullback_hom_ext
  have h_lhs : (d • 𝟙 ((Over.pullback t).obj A)).left ≫
      ((Over.mapPullbackAdj t).counit.app A).left =
      ((Over.mapPullbackAdj t).counit.app A).left ≫ (d • 𝟙 A).left := by
    let c : (Over.map t).obj ((Over.pullback t).obj A) ⟶ A := (Over.mapPullbackAdj t).counit.app A
    have hl := hbc.linear.map_smul d (𝟙 ((Over.pullback t).obj A))
    have hl' : (Over.map t).map (d • 𝟙 ((Over.pullback t).obj A)) ≫ c = d • c := by
      simpa [IsGroupBaseChange.linear, c] using hl
    have := congrArg Over.Hom.left hl'
    rw [Over.comp_left, Over.map_map_left] at this
    rw [this]
    change (d • c).left = _
    rw [show d • c = c ≫ (d • 𝟙 A) by rw [ModuleObj.comp_smul, Category.comp_id]]
    rfl
  have h_rhs : ((Over.pullback t).map (d • 𝟙 A)).left ≫
      ((Over.mapPullbackAdj t).counit.app A).left =
      ((Over.mapPullbackAdj t).counit.app A).left ≫ (d • 𝟙 A).left :=
    congrArg Over.Hom.left ((Over.mapPullbackAdj t).counit.naturality (d • 𝟙 A))
  exact h_lhs.trans h_rhs.symm

lemma rmModuli2_valuative_arc_lift [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {V : ValuationSubring ℂ} {arc : Spec (.of V) ⟶ rmModuli2 Xsh}
    (h_arc_ext : specMap V.subtype ≫ arc = Xsh.ηU (Xsh.τ₀, 0) ≫ rmModuli2π Xsh) :
    ∃ arc_U : Spec (.of V) ⟶ Xsh.U_sh.toScheme,
      specMap V.subtype ≫ arc_U = Xsh.ηU (Xsh.τ₀, 0) ∧
      arc_U ≫ rmModuli2π Xsh = arc := by
  have : IsFinite (rmModuli2π Xsh) := (rmModuli2_quotient_props Xsh).1
  have huc : UniversallyClosed (rmModuli2π Xsh) := inferInstance
  have h_ex : ValuativeCriterion.Existence (rmModuli2π Xsh) := by
    rw [UniversallyClosed.eq_valuativeCriterion] at huc
    exact huc.1
  let sq : ValuativeCommSq (rmModuli2π Xsh) :=
    { R := V
      K := ℂ
      i₁ := Xsh.ηU (Xsh.τ₀, 0)
      i₂ := arc
      commSq := ⟨h_arc_ext.symm⟩ }
  obtain ⟨l, hl₁, hl₂⟩ := (h_ex sq).exists_lift
  exact ⟨l, hl₁, hl₂⟩

lemma rmModuli2_eA_zero [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    (act : 𝓞 F →+* End (CommGrp.mk A₂.toOver))
    (h_act_eA : ∀ d : 𝓞 F,
      ((Over.pullback (rmModuli2π Xsh)).map (act d).asHom.hom.hom.hom) ≫ eA.hom =
        eA.hom ≫ (d • 𝟙 Xsh.A_U)) :
    let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
    let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
    (AddMonObj.zero : 𝟙_ (Over Xsh.U_sh.toScheme) ⟶ (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver) ≫
      eA.hom = (AddMonObj.zero : 𝟙_ (Over Xsh.U_sh.toScheme) ⟶ Xsh.A_U) := by
  let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
  let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
  let _ : ModuleObj (𝓞 F) A₂.toOver := rmModuli2ModuleObj A₂ act
  dsimp only [rmShiftedAbelianScheme] at eA h_act_eA ⊢
  have h_act0 : (act 0).asHom.hom.hom.hom = (0 : 𝓞 F) • 𝟙 A₂.toOver := by
    change (act 0).asHom.hom.hom.hom = 𝟙 A₂.toOver ≫ (act 0).asHom.hom.hom.hom
    exact (Category.id_comp _).symm
  have h0 := congrArg
    ((AddMonObj.zero : 𝟙_ (Over Xsh.U_sh.toScheme) ⟶
      (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver) ≫ ·) (h_act_eA 0)
  rw [h_act0, ← pullback_smul_id_eq (rmModuli2π Xsh) A₂.toOver 0, ← Category.assoc,
    ModuleObj.comp_smul, zero_smul, ← Category.assoc] at h0
  rw [show (AddMonObj.zero : 𝟙_ (Over Xsh.U_sh.toScheme) ⟶
      (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver) = 0 from by
    rw [Hom.zero_def, SemiCartesianMonoidalCategory.toUnit_unique
      (SemiCartesianMonoidalCategory.toUnit _) (𝟙 _), Category.id_comp]] at h0
  rw [show (AddMonObj.zero : 𝟙_ (Over Xsh.U_sh.toScheme) ⟶
      (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver) = 0 from by
    rw [Hom.zero_def, SemiCartesianMonoidalCategory.toUnit_unique
      (SemiCartesianMonoidalCategory.toUnit _) (𝟙 _), Category.id_comp]]
  rw [show (AddMonObj.zero : 𝟙_ (Over Xsh.U_sh.toScheme) ⟶ Xsh.A_U) = 0 from by
    rw [Hom.zero_def, SemiCartesianMonoidalCategory.toUnit_unique
      (SemiCartesianMonoidalCategory.toUnit _) (𝟙 _), Category.id_comp]]
  exact h0.trans (by rw [ModuleObj.comp_smul, zero_smul])


end Lib.HilbertModularForms.Geometry.Engine
