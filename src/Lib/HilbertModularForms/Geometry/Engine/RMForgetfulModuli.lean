module

public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleSheaf
public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Def
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import Lib.HilbertModularForms.Geometry.Engine.EquivRelDescent
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2DescentDatum
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2FamilyGrp
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2LineBundleCocycle
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth
import TauCeti.CategoryTheory.EffectiveEpi.Descent

/-!
# Forgetful Moduli `rmModuli2 := U♯ / A_{U♯}[2]` and Descended Universal Family

Constructs `rmModuli2` and its descended universal family:
1. Re-exports `rmShiftedAct`, `rmModuli2`, `rmModuli2π`, and `rmModuli2_quotient_props` from
   `RMModuli2Def`;
2. Proves `exists_rmModuli2_descended_family`, descending `A_{U♯}`, its `𝓞_F`-action, and
   `N_{U♯}^{⊗2}` along `rmModuli2π`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
open scoped nonZeroDivisors NumberField MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

theorem exists_rmModuli2_descended_family
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    ∃ (A₂ : AbelianScheme (rmModuli2 Xsh))
      (_ : IsCommMonObj A₂.toOver)
      (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
      (act : 𝓞 F →+* End (CommGrp.mk A₂.toOver))
      (L₂ : InvertibleSheaf A₂.toOver.left),
      PureRelativeDimension (Module.finrank ℚ F) A₂.toOver.hom ∧
      (∀ d : 𝓞 F,
        ((Over.pullback (rmModuli2π Xsh)).map (act d).asHom.hom.hom.hom) ≫ eA.hom =
          eA.hom ≫ (d • 𝟙 Xsh.A_U)) ∧
      (LineBundleClass.pullback (eA.inv.left ≫
          ((Over.mapPullbackAdj (rmModuli2π Xsh)).counit.app A₂.toOver).left)
          (LineBundleClass.mk L₂) =
        (lineBundleToClass Xsh.N_U) ^ 2 *
          (LineBundleClass.pullback
            (toUnit Xsh.A_U ≫ AddMonObj.zero (X := Xsh.A_U)).left
            (lineBundleToClass Xsh.N_U))⁻¹ ^ 2) := by
  have hex := (exists_rmShiftedTwoTorsion_equivRel Xsh).choose_spec
  let π := rmModuli2π Xsh
  have hrel : IsEquivalenceRelation (rmShiftedTwoTorsion Xsh).structureMap (rmShiftedAct Xsh) := hex.2.1
  have := (rmShiftedTwoTorsion Xsh).finite
  have := (rmShiftedTwoTorsion Xsh).flat
  have := (rmShiftedTwoTorsion Xsh).locallyOfFinitePresentation
  have hcov : HasRelStableAffineCover (rmShiftedTwoTorsion Xsh).structureMap (rmShiftedAct Xsh) :=
    hex.2.2.1
  have hprops := rmModuli2_quotient_props Xsh
  have : IsFinite π := hprops.1
  have : Flat π := hprops.2.1
  have : Surjective π := hprops.2.2.1
  have : LocallyOfFinitePresentation π := hprops.2.2.2.1
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  obtain ⟨D, h_one, h_mul, h_smul, h_MX⟩ := exists_rmModuli2_descentDatum Xsh
  obtain ⟨A_Q, e, he_iso⟩ :=
    exists_effective_descent_of_forall_affineOpens_isAffineHom_isProjectiveOver hcov D
      (rmModuli2_family_hproj Xsh)
  let _ : IsIso (e.hom : (Over.pullback π).obj A_Q ⟶ (rmShiftedAbelianScheme Xsh).toOver) := he_iso
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmShiftedAbelianScheme Xsh).toOver.hom :=
    Xsh.relDim
  obtain ⟨Ab_Q, hAb_eq, hsmoothDim, -⟩ :=
    @exists_abelianScheme_of_effective_descent _ _ _ _ _ _ _ _ hcov (Module.finrank ℚ F)
      (rmShiftedAbelianScheme Xsh) inferInstance D A_Q e he_iso h_one h_mul
  have hproper : IsProper A_Q.hom := hAb_eq ▸ Ab_Q.isProper
  have hsmooth : Smooth A_Q.hom := hAb_eq ▸ Ab_Q.smooth
  have hconn : GeometricallyConnected A_Q.hom := hAb_eq ▸ Ab_Q.geometricallyConnected
  have hsmoothDim' : SmoothOfRelativeDimension (Module.finrank ℚ F) A_Q.hom := hAb_eq ▸ hsmoothDim
  let A_Q' : Over (rmModuli2 Xsh) := A_Q
  let e' : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange π A_Q') D := e
  let _ : IsIso e'.hom := he_iso
  have heff : ∀ {Z : Scheme.{0}} (g : Z ⟶ rmModuli2 Xsh), EffectiveEpi (pullback.fst g π) :=
    fun {Z} g ↦ by
      have hpb := (IsPullback.of_hasPullback g π).flip
      have := MorphismProperty.of_isPullback (P := @Surjective) hpb inferInstance
      have := MorphismProperty.of_isPullback (P := @Flat) hpb inferInstance
      have := MorphismProperty.of_isPullback (P := @QuasiCompact) hpb inferInstance
      infer_instance
  have hF_inj : ∀ {U V : Over (rmModuli2 Xsh)} {f₁ f₂ : U ⟶ V},
      (Over.pullback π).map f₁ = (Over.pullback π).map f₂ → f₁ = f₂ :=
    fun {U V _ _} hfg ↦ (TauCeti.DescentDatum.baseChangeHomEquiv π U V).injective
      (TauCeti.DescentDatum.Hom.ext (by simpa using hfg))
  let eIso : (Over.pullback π).obj A_Q' ≅ Xsh.A_U := asIso e'.hom
  obtain ⟨grpQ, heA_one, heA_mul⟩ :=
    rmModuli2_family_grpObj Xsh D h_one h_mul A_Q' e' hF_inj
  let A₂ : AbelianScheme (rmModuli2 Xsh) :=
    { toOver := A_Q', grpObj := grpQ, isProper := hproper,
      smooth := hsmooth, geometricallyConnected := hconn }
  let _ : GrpObj ((Over.pullback π).obj A₂.toOver) :=
    ((Over.pullback π).mapGrp.obj (Grp.mk A₂.toOver)).grp
  let eA : (Over.pullback π).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver := eIso
  have heA_mon : IsMonHom eA.hom := ⟨heA_one, heA_mul⟩
  have heA_inv_mon : IsMonHom eA.inv := rm_isMonHom_inv_iso eA
  let _ : IsCommMonObj A₂.toOver :=
    { mul_comm := hF_inj <| by
        rw [← cancel_epi (Functor.LaxMonoidal.μ (Over.pullback π) A₂.toOver A₂.toOver),
          Functor.map_comp, Functor.LaxBraided.braided_assoc, ← cancel_mono eA.hom,
          Category.assoc]
        change (β_ ((Over.pullback π).obj A₂.toOver) ((Over.pullback π).obj A₂.toOver)).hom ≫
            (μ[(Over.pullback π).obj A₂.toOver] ≫ eA.hom) =
          μ[(Over.pullback π).obj A₂.toOver] ≫ eA.hom
        rw [heA_mon.mul_hom, ← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm] }
  let smulHom (d : 𝓞 F) : TauCeti.DescentDatum.Hom D D :=
    { hom := d • 𝟙 Xsh.A_U, map_act := h_smul d }
  let act_over (d : 𝓞 F) : A₂.toOver ⟶ A₂.toOver := (e'.inv.comp ((smulHom d).comp e')).descend
  have hact_pb (d : 𝓞 F) :
      (Over.pullback π).map (act_over d) ≫ eIso.hom = eIso.hom ≫ (d • 𝟙 Xsh.A_U) := by
    have h := congrArg TauCeti.DescentDatum.Hom.hom
      (TauCeti.DescentDatum.baseChangeHom_descend (p := π) (e'.inv.comp ((smulHom d).comp e')))
    rw [TauCeti.DescentDatum.baseChangeHom_hom, TauCeti.DescentDatum.Hom.comp_hom,
      TauCeti.DescentDatum.Hom.comp_hom, TauCeti.DescentDatum.Hom.inv_hom] at h
    exact (congrArg (· ≫ eIso.hom) h).trans <| by
      change (eIso.hom ≫ (d • 𝟙 Xsh.A_U) ≫ CategoryTheory.inv eIso.hom) ≫ eIso.hom = _
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hact_mon (d : 𝓞 F) : IsMonHom (act_over d) := by
    have hsmul_mon : IsMonHom (d • 𝟙 Xsh.A_U) := ⟨IsAddMonHom.zero_hom _, IsAddMonHom.add_hom _⟩
    refine ⟨hF_inj ?_, hF_inj ?_⟩
    · rw [Functor.map_comp, ← cancel_epi (Functor.LaxMonoidal.ε (Over.pullback π)),
        ← cancel_mono eIso.hom, Category.assoc, Category.assoc, hact_pb d]
      change (Functor.LaxMonoidal.ε (Over.pullback π) ≫ (Over.pullback π).map grpQ.one) ≫
          (eIso.hom ≫ (d • 𝟙 Xsh.A_U)) =
        (Functor.LaxMonoidal.ε (Over.pullback π) ≫ (Over.pullback π).map grpQ.one) ≫ eIso.hom
      rw [← Category.assoc, heA_one, IsMonHom.one_hom]
    · rw [Functor.map_comp, ← cancel_epi (Functor.LaxMonoidal.μ (Over.pullback π) A₂.toOver A₂.toOver),
        ← cancel_mono eIso.hom, Category.assoc, Category.assoc, hact_pb d]
      have h_rhs : Functor.LaxMonoidal.μ (Over.pullback π) A₂.toOver A₂.toOver ≫
          ((Over.pullback π).map (act_over d ⊗ₘ act_over d) ≫
            (Over.pullback π).map μ[A₂.toOver]) ≫ eIso.hom =
          ((Over.pullback π).map (act_over d) ⊗ₘ (Over.pullback π).map (act_over d)) ≫
            (Functor.LaxMonoidal.μ (Over.pullback π) A₂.toOver A₂.toOver ≫
              (Over.pullback π).map μ[A₂.toOver]) ≫ eIso.hom := by
        rw [Category.assoc _ ((Over.pullback π).map μ[A₂.toOver]) eIso.hom,
          ← Functor.LaxMonoidal.μ_natural_assoc, Category.assoc]
      rw [Functor.map_comp, Category.assoc, h_rhs]
      change (Functor.LaxMonoidal.μ (Over.pullback π) A_Q' A_Q' ≫ (Over.pullback π).map grpQ.mul) ≫
          (eIso.hom ≫ (d • 𝟙 Xsh.A_U)) =
        ((Over.pullback π).map (act_over d) ⊗ₘ (Over.pullback π).map (act_over d)) ≫
          (Functor.LaxMonoidal.μ (Over.pullback π) A_Q' A_Q' ≫ (Over.pullback π).map grpQ.mul) ≫ eIso.hom
      rw [← Category.assoc, heA_mul, Category.assoc, IsMonHom.mul_hom, ← Category.assoc,
        MonoidalCategory.tensorHom_comp_tensorHom, ← hact_pb d, ← MonoidalCategory.tensorHom_comp_tensorHom,
        Category.assoc, ← heA_mul]
  let act : 𝓞 F →+* End (CommGrp.mk A₂.toOver) :=
    { toFun d := End.of (CommGrp.homMk (act_over d))
      map_one' := by
        ext1; apply CommGrp.hom_ext
        simp only [End.one_asHom, CommGrp.id_hom, Grp.id_hom_hom, CommGrp.homMk_hom_hom_hom]
        apply hF_inj; rw [← cancel_mono eIso.hom, hact_pb 1, CategoryTheory.Functor.map_id,
          Category.id_comp, one_smul, Category.comp_id]
      map_mul' d₁ d₂ := by
        ext1; apply CommGrp.hom_ext
        simp only [End.mul_asHom, CommGrp.comp_hom, Grp.comp_hom_hom, CommGrp.homMk_hom_hom_hom]
        have h_sc : (d₂ • 𝟙 Xsh.A_U) ≫ (d₁ • 𝟙 Xsh.A_U) = (d₁ * d₂) • 𝟙 Xsh.A_U := by
          rw [ModuleObj.comp_smul, Category.comp_id, ← mul_smul, mul_comm d₁ d₂]
        apply hF_inj; rw [← cancel_mono eIso.hom, Functor.map_comp, Category.assoc, hact_pb d₁,
          ← Category.assoc, hact_pb d₂, Category.assoc, hact_pb (d₁ * d₂), h_sc]
      map_zero' := by
        ext1; apply CommGrp.hom_ext
        simp only [End.zero_asHom, CommGrp.zero_hom_hom_hom, CommGrp.homMk_hom_hom_hom]
        apply hF_inj; rw [← cancel_mono eIso.hom, hact_pb 0, zero_smul]
        have h1 : (1 : A₂.toOver ⟶ A₂.toOver) = toUnit A₂.toOver ≫ η[A₂.toOver] := rfl
        have hε_eq : (Over.pullback π).map η[A₂.toOver] ≫ eIso.hom =
            CategoryTheory.inv (Functor.LaxMonoidal.ε (Over.pullback π)) ≫ η[Xsh.A_U] := by
          rw [← cancel_epi (Functor.LaxMonoidal.ε (Over.pullback π)),
            ← Category.assoc _ (CategoryTheory.inv _), IsIso.hom_inv_id, Category.id_comp,
            ← Category.assoc]
          exact heA_one
        rw [h1, Functor.map_comp, Category.assoc, hε_eq, ← Category.assoc,
          show (Over.pullback π).map (toUnit A₂.toOver) ≫
              CategoryTheory.inv (Functor.LaxMonoidal.ε (Over.pullback π)) = eIso.hom ≫ toUnit Xsh.A_U from
            Subsingleton.elim _ _,
          Category.assoc]
        rfl
      map_add' d₁ d₂ := by
        ext1; apply CommGrp.hom_ext
        simp only [End.add_asHom, CommGrp.add_hom_hom_hom, CommGrp.homMk_hom_hom_hom]
        apply hF_inj; rw [← cancel_mono eIso.hom, hact_pb (d₁ + d₂), add_smul]
        have hmul_pt : (act_over d₁ * act_over d₂) =
            CartesianMonoidalCategory.lift (act_over d₁) (act_over d₂) ≫ μ[A₂.toOver] := rfl
        have hlt : CartesianMonoidalCategory.lift ((Over.pullback π).map (act_over d₁))
              ((Over.pullback π).map (act_over d₂)) ≫ (eIso.hom ⊗ₘ eIso.hom) =
            CartesianMonoidalCategory.lift ((Over.pullback π).map (act_over d₁) ≫ eIso.hom)
              ((Over.pullback π).map (act_over d₂) ≫ eIso.hom) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        have heA_mul' : (Functor.LaxMonoidal.μ (Over.pullback π) A₂.toOver A₂.toOver ≫
              (Over.pullback π).map μ[A₂.toOver]) ≫ eIso.hom =
            (eIso.hom ⊗ₘ eIso.hom) ≫ μ[Xsh.A_U] := heA_mul
        rw [hmul_pt, Functor.map_comp, ← Functor.Monoidal.lift_μ, Category.assoc, Category.assoc,
          ← Category.assoc (Functor.LaxMonoidal.μ (Over.pullback π) A₂.toOver A₂.toOver) _ eIso.hom,
          heA_mul', ← Category.assoc _ (eIso.hom ⊗ₘ eIso.hom) _, hlt, hact_pb d₁, hact_pb d₂]
        change eIso.hom ≫ (d₁ • 𝟙 Xsh.A_U + d₂ • 𝟙 Xsh.A_U) =
          CartesianMonoidalCategory.lift (eIso.hom ≫ (d₁ • 𝟙 Xsh.A_U))
            (eIso.hom ≫ (d₂ • 𝟙 Xsh.A_U)) ≫ μ[Xsh.A_U]
        rw [← CartesianMonoidalCategory.comp_lift, Category.assoc]
        rfl }
  have hact_eq (d : 𝓞 F) : (act d).asHom.hom.hom.hom = act_over d := by
    dsimp only [act, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    exact CommGrp.homMk_hom_hom_hom _
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) A₂.toOver.hom := hsmoothDim'
  obtain ⟨L₂, hL₂⟩ := exists_rmModuli2_lineBundle_descent
    ⟨D, h_one, h_MX, A₂.toOver, eA, e'.map_act.symm⟩
  exact ⟨A₂, inferInstance, eA, act, L₂, inferInstance,
    fun d ↦ by rw [hact_eq d]; exact hact_pb d, hL₂⟩

end Lib.HilbertModularForms.Geometry.Engine
