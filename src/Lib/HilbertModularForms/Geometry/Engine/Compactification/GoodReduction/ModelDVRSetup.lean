module

public import Lib.AlgebraicGeometry.AbelianScheme.PicardLift
public import Lib.AlgebraicGeometry.AbelianScheme.ValuationBridge
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.CanonicalTriv
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.Dictionary
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import TauCeti.AlgebraicGeometry.Fibers
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Lift
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity

/-!
# DVR Abelian-Scheme Model Lifting

Constructs `RMModelBase` and `exists_rmModelBase`: given `X : RMConcreteFamily`,
`arc : RMGenericArc X z₀`, `RMArcGoodReduction arc`, and `hUFD`, lifts `X.fiberBundle` to a line bundle
`ℒ` satisfying the parallelogram law on the DVR model `𝒜 / Spec V'`, together with the generic-fiber
isomorphism `e_gen`, complex base-change pullback `p_ℂ`, `[m]`-equivariance `hp_nsmul`, and the
group homomorphism `pt_of_ℂ` from complex points of `X.fiber (X.ηU X.τ₀)` to `𝒜(ℂ)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  IsLocalRing NumberField Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open Lib.AlgebraicGeometry.AbelianScheme Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  New New.LineBundle New.Variety
open scoped CategoryTheory.MonObj nonZeroDivisors NumberField NNReal

namespace Lib.HilbertModularForms.Geometry.Engine

private lemma add_eq_mul_of_pullback {S S' : Scheme.{0}} (b : S' ⟶ S) (A : Over S)
    [GrpObj A] [AddObj A] (h_am : ∀ (T : Over S) (x y : T ⟶ A), x + y = x * y)
    (T : Over S') (x y : T ⟶ (Over.pullback b).obj A) :
    let x' : T ⟶ ((Over.pullback b).mapGrp.obj (Grp.mk A)).X := x
    let y' : T ⟶ ((Over.pullback b).mapGrp.obj (Grp.mk A)).X := y
    (x + y : T ⟶ (Over.pullback b).obj A) = (x' * y' : T ⟶ ((Over.pullback b).mapGrp.obj (Grp.mk A)).X) := by
  intro x' y'; let φ := baseChangePointMulEquiv b (Grp.mk A) T
  let sum_pb : T ⟶ ((Over.pullback b).mapGrp.obj (Grp.mk A)).X := x + y
  change sum_pb = x' * y'; apply φ.injective
  let E := (Over.mapPullbackAdj b).homEquiv T A
  have hE : ∀ (u v : (Over.map b).obj T ⟶ A), E (u + v) = E u + E v := fun u v ↦ by
    have h_map : (Over.pullback b).map (u + v) = (Over.pullback b).map u + (Over.pullback b).map v := by
      delta New.pullbackAddObj; exact CategoryTheory.Functor.map_add' (Over.pullback b) u v
    dsimp only [E]; rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, h_map, comp_add]
  have hL : φ sum_pb = E.symm x + E.symm y := by
    rw [baseChangePointMulEquiv_apply]; exact (AddEquiv.symm ⟨E, hE⟩).map_add x y
  have hR : φ (x' * y') = E.symm x * E.symm y := by
    rw [map_mul, baseChangePointMulEquiv_apply, baseChangePointMulEquiv_apply]
  rw [hL, h_am, hR]

lemma zero_eq_one_of_add_eq_mul {S : Scheme.{0}} (G : Over S) [GrpObj G] [AddObj G]
    (h_am : ∀ (T : Over S) (x y : T ⟶ G), x + y = x * y) (T : Over S) : (0 : T ⟶ G) = 1 := by
  have h00 := h_am T 0 0; rw [zero_add] at h00
  calc (0 : T ⟶ G) = 0 * 1 := (mul_one _).symm
    _ = 0 * (0 * (0 : T ⟶ G)⁻¹) := by rw [mul_inv_cancel]
    _ = (0 * 0) * (0 : T ⟶ G)⁻¹ := (mul_assoc _ _ _).symm
    _ = 0 * (0 : T ⟶ G)⁻¹ := by rw [← h00]
    _ = 1 := mul_inv_cancel _

private lemma nsmul_id_eq_one_pow {S : Scheme.{0}} (G : Over S) [GrpObj G] [AddObj G]
    (h_am : ∀ (T : Over S) (x y : T ⟶ G), x + y = x * y) : ∀ m : ℕ, m • 𝟙 G = (𝟙 G : G ⟶ G) ^ m
  | 0 => by rw [zero_nsmul, pow_zero, zero_eq_one_of_add_eq_mul G h_am G]
  | k + 1 => by rw [succ_nsmul, pow_succ, h_am, nsmul_id_eq_one_pow G h_am k]

private lemma comp_add_of_isAddMonHom {S : Scheme.{0}} {A B T : Over S} [AddObj A] [AddObj B]
    (f : A ⟶ B) [IsAddMonHom f] (u v : T ⟶ A) : (u + v) ≫ f = u ≫ f + v ≫ f := by
  rw [Hom.add_def, Category.assoc, IsAddMonHom.add_hom, ← Category.assoc,
    CartesianMonoidalCategory.lift_map, Hom.add_def]

private lemma val_isPullback_of_ext {E' : Type} [Field E'] {ι' : E' →+* ℂ}
    {V' : Type} [CommRing V'] [Algebra V' E'] {v : Valuation ℂ NNReal}
    (ψ' : V' →+* v.valuationSubring) (hψ'_eq : ∀ x, (ψ' x : ℂ) = ι' (algebraMap V' E' x))
    {𝒜 : AbelianScheme (Spec (.of V'))}
    {A_ℂ : Over (Spec (.of ℂ))} {p_gen : A_ℂ.left ⟶ (𝒜.baseChange (Spec.algebraMap V' E')).toScheme}
    (h_pb_gen : IsPullback p_gen A_ℂ.hom (𝒜.baseChange (Spec.algebraMap V' E')).toOver.hom
      (Spec.map (CommRingCat.ofHom ι'))) :
    IsPullback (p_gen ≫ genericFiberι V' E' 𝒜.toOver.hom) A_ℂ.hom 𝒜.toOver.hom
      (Spec.map (CommRingCat.ofHom (v.valuationSubring.subtype.comp ψ'))) := by
  have hcomp : Spec.map (CommRingCat.ofHom (v.valuationSubring.subtype.comp ψ')) =
      Spec.map (CommRingCat.ofHom ι') ≫ Spec.algebraMap V' E' := by
    rw [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext x; exact hψ'_eq x
  rw [hcomp]
  exact h_pb_gen.paste_horiz (isPullback_genericFiber V' E' 𝒜.toOver.hom)

/-- DVR abelian-scheme model base data for `X` along `γ` with good reduction. -/
structure RMModelBase
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {z₀ : C.scheme.left} (arc : RMGenericArc X z₀) where
  V' : Type
  [commRingV' : CommRing V']
  [isDomainV' : IsDomain V']
  [isDVRV' : IsDiscreteValuationRing V']
  E' : Type
  [fieldE' : Field E']
  [algebraV'E' : Algebra V' E']
  [isFractionRingV'E' : IsFractionRing V' E']
  [algebraEE' : Algebra arc.E E']
  𝒜 : AbelianScheme (Spec (.of V'))
  [addGrp𝒜 : AddGrpObj 𝒜.toOver]
  [isCommAdd𝒜 : IsCommAddMonObj 𝒜.toOver]
  h_am_𝒜 : ∀ (T : Over (Spec (.of V'))) (x y : T ⟶ 𝒜.toOver),
    let : GrpObj 𝒜.toOver := 𝒜.grpObj
    x + y = x * y
  ι' : E' →+* ℂ
  ψ' : V' →+* arc.v.valuationSubring
  [isLocalHomΨ' : IsLocalHom ψ']
  hψ'_eq : ∀ x, (ψ' x : ℂ) = ι' (algebraMap V' E' x)
  h_base : Spec.map (CommRingCat.ofHom ι') ≫ (Spec.algebraMap arc.E E' ≫ arc.genPoint) = X.ηU X.τ₀
  e_gen : X.fiber (Spec.algebraMap arc.E E' ≫ arc.genPoint) ≅
    (Over.pullback (Spec.algebraMap V' E')).obj 𝒜.toOver
  m_cov : ℕ
  ℒ : New.LineBundle 𝒜.toScheme (Fin m_cov)
  hℒ_pic : (ℒ.pull (genericFiberι V' E' 𝒜.toOver.hom)).picClass =
    ((X.fiberBundle (Spec.algebraMap arc.E E' ≫ arc.genPoint)).pull e_gen.inv.left).picClass
  hℒ_par : ℒ.picClass.ParallelogramLaw
  p_gen : (X.fiber (X.ηU X.τ₀)).left ⟶ ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜.toOver).left
  hp_gen_eq : p_gen = (X.fiberMap h_base).left ≫ e_gen.hom.left
  h_pb_gen : IsPullback p_gen (X.fiber (X.ηU X.τ₀)).hom
    ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜.toOver).hom (Spec.map (CommRingCat.ofHom ι'))
  h_pb_ℂ : IsPullback (p_gen ≫ genericFiberι V' E' 𝒜.toOver.hom) (X.fiber (X.ηU X.τ₀)).hom
    𝒜.toOver.hom (Spec.map (CommRingCat.ofHom (arc.v.valuationSubring.subtype.comp ψ')))
  hp_nsmul : ∀ m : ℕ, (m • 𝟙 (X.fiber (X.ηU X.τ₀))).left ≫
      (p_gen ≫ genericFiberι V' E' 𝒜.toOver.hom) =
    (p_gen ≫ genericFiberι V' E' 𝒜.toOver.hom) ≫ (m • 𝟙 𝒜.toOver).left
  pt_of_ℂ : Multiplicative (𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU X.τ₀)) →*
    (Over.mk (Spec.map (CommRingCat.ofHom (arc.v.valuationSubring.subtype.comp ψ'))) ⟶ 𝒜.toOver)
  h_pt_left : ∀ z,
    (pt_of_ℂ (Multiplicative.ofAdd z)).left = z.left ≫ (p_gen ≫ genericFiberι V' E' 𝒜.toOver.hom)

attribute [instance] RMModelBase.commRingV' RMModelBase.isDomainV' RMModelBase.isDVRV'
  RMModelBase.fieldE' RMModelBase.algebraV'E' RMModelBase.isFractionRingV'E'
  RMModelBase.algebraEE' RMModelBase.addGrp𝒜 RMModelBase.isCommAdd𝒜 RMModelBase.isLocalHomΨ'

/-- Lift `X.fiberBundle` and its parallelogram law to a DVR model `𝒜 / Spec V'`. -/
theorem exists_rmModelBase
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {z₀ : C.scheme.left} (arc : RMGenericArc X z₀)
    (hgr : RMArcGoodReduction arc)
    (hUFD : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
      [IsNoetherianRing R] [IsRegularLocalRing R], UniqueFactorizationMonoid R) :
    Nonempty (RMModelBase X arc) := by
  classical
  obtain ⟨V', _, _, _, _, _, _, _, _, E', _, _, _, _, _, _, _, 𝒜, ⟨e_iso⟩⟩ := hgr
  obtain ⟨ι', hι'⟩ := exists_ringHom_extend_of_finite (V := arc.V) (V' := V') (E := arc.E) (E' := E')
    (K := ℂ) arc.ι
  let ⟨ψ', hψ'_eq, hψ'_local⟩ := extensionValuationSubringHom (V := arc.V) (V' := V') (E := arc.E)
    (E' := E') (K := ℂ) arc.ψ arc.ψ_eq arc.ψ_local ι' hι'
  have : IsLocalHom ψ' := hψ'_local
  let R_v := arc.v.valuationSubring
  let x_E' : Spec (.of E') ⟶ X.U_ab.toScheme := Spec.algebraMap arc.E E' ≫ arc.genPoint
  have h_base : Spec.map (CommRingCat.ofHom ι') ≫ x_E' = X.ηU X.τ₀ :=
    rmGenericArc_ext_specMap_comp arc hι'
  let A_ℂ := X.fiber (X.ηU X.τ₀)
  let A_E' := X.fiber x_E'
  let 𝒜_E' := 𝒜.baseChange (Spec.algebraMap V' E')
  let ι_gen := genericFiberι V' E' 𝒜.toOver.hom
  let : GrpObj 𝒜.toOver := 𝒜.grpObj
  let : GrpObj 𝒜_E'.toOver := 𝒜_E'.grpObj
  let e_iso' : 𝒜_E' ≅ (AbelianScheme.ofAbelianVariety arc.abelianVariety).baseChange
      (Spec.algebraMap arc.E E') :=
    e_iso ≪≫ eqToIso (AbelianScheme.ofAbelianVariety_baseChange arc.abelianVariety E')
  have h_comm_E' : ∀ (T : Over (Spec (.of E'))) (u v : T ⟶ 𝒜_E'.toOver), u * v = v * u := by
    intro T u v
    let f := AbelianScheme.toOverHom e_iso.hom
    let g := AbelianScheme.toOverHom e_iso.inv
    have hfg : f ≫ g = 𝟙 𝒜_E'.toOver := by
      dsimp only [f, g]
      rw [← AbelianScheme.toOverHom_comp, Iso.hom_inv_id, AbelianScheme.toOverHom_id]
    have h_comp_mul (a b : T ⟶ 𝒜_E'.toOver) : (a * b) ≫ f = (a ≫ f) * (b ≫ f) := by
      dsimp only [f]
      rw [Hom.mul_def, Category.assoc, AbelianScheme.mul_hom, ← Category.assoc,
        CartesianMonoidalCategory.lift_map, Hom.mul_def]
    have h_ab : (u ≫ f) * (v ≫ f) = (v ≫ f) * (u ≫ f) := by
      let B_E' := (AbelianScheme.ofAbelianVariety (arc.abelianVariety.baseChange E')).toOver
      have h_br : (β_ B_E' B_E').hom ≫ μ[B_E'] = μ[B_E'] :=
        IsCommMonObj.mul_comm (arc.abelianVariety.baseChange E').toOver
      have h_swap : lift (u ≫ f) (v ≫ f) ≫ (β_ B_E' B_E').hom = lift (v ≫ f) (u ≫ f) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst, lift_fst, lift_snd]
        · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd, lift_snd, lift_fst]
      rw [Hom.mul_def, Hom.mul_def]
      conv_lhs => rw [← h_br, ← Category.assoc, h_swap]
    calc u * v = (u * v) ≫ f ≫ g := by rw [hfg, Category.comp_id]
      _ = ((u ≫ f) * (v ≫ f)) ≫ g := by rw [← Category.assoc, h_comp_mul]
      _ = ((v ≫ f) * (u ≫ f)) ≫ g := by rw [h_ab]
      _ = (v * u) ≫ f ≫ g := by rw [← Category.assoc, h_comp_mul]
      _ = v * u := by rw [hfg, Category.comp_id]
  let : IsCommMonObj 𝒜.toOver := ⟨by
    let x₀ := fst 𝒜.toOver 𝒜.toOver; let y₀ := snd 𝒜.toOver 𝒜.toOver
    have h_xy : x₀ * y₀ = y₀ * x₀ := by
      apply OverMorphism.ext; let b := Spec.algebraMap V' E'
      have : Flat (𝒜.toOver ⊗ 𝒜.toOver).hom := by
        rw [Over.tensorObj_hom]; exact MorphismProperty.comp_mem @Flat _ _ inferInstance inferInstance
      refine ext_of_genericFiberι_eq V' E' (IsFractionRing.injective V' E')
        (𝒜.toOver ⊗ 𝒜.toOver).hom 𝒜.toOver.hom ((x₀ * y₀).w.trans (y₀ * x₀).w.symm) ?_
      let pb (k : 𝒜.toOver ⊗ 𝒜.toOver ⟶ 𝒜.toOver) :
          (Over.pullback b).obj (𝒜.toOver ⊗ 𝒜.toOver) ⟶ ((Over.pullback b).mapGrp.obj (Grp.mk 𝒜.toOver)).X :=
        (Over.pullback b).map k
      have h_pb_comm (k : 𝒜.toOver ⊗ 𝒜.toOver ⟶ 𝒜.toOver) :
          genericFiberι V' E' (𝒜.toOver ⊗ 𝒜.toOver).hom ≫ k.left = (pb k).left ≫ ι_gen :=
        (pullback.lift_fst _ _ _).symm
      rw [h_pb_comm (x₀ * y₀), h_pb_comm (y₀ * x₀)]; congr 1
      have hm1 : pb (x₀ * y₀) = pb x₀ * pb y₀ := Functor.map_mul (Over.pullback b) x₀ y₀
      have hm2 : pb (y₀ * x₀) = pb y₀ * pb x₀ := Functor.map_mul (Over.pullback b) y₀ x₀
      exact congrArg Over.Hom.left (hm1.trans ((h_comm_E' _ (pb x₀) (pb y₀)).trans hm2.symm))
    have h_braid : (β_ 𝒜.toOver 𝒜.toOver).hom = lift y₀ x₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [x₀, y₀]
    change (β_ 𝒜.toOver 𝒜.toOver).hom ≫ μ[𝒜.toOver] = μ[𝒜.toOver]
    rw [h_braid, ← Hom.mul_def, ← h_xy, Hom.mul_def, lift_fst_snd, Category.id_comp]⟩
  let : AddGrpObj 𝒜.toOver :=
    { zero := η[𝒜.toOver], add := μ[𝒜.toOver], neg := ι[𝒜.toOver],
      zero_add := MonObj.one_mul 𝒜.toOver, add_zero := MonObj.mul_one 𝒜.toOver,
      add_assoc := MonObj.mul_assoc 𝒜.toOver, left_neg := GrpObj.left_inv 𝒜.toOver,
      right_neg := GrpObj.right_inv 𝒜.toOver }
  let : IsCommAddMonObj 𝒜.toOver := ⟨IsCommMonObj.mul_comm 𝒜.toOver⟩
  have h_am_𝒜 : ∀ (T : Over (Spec (.of V'))) (x y : T ⟶ 𝒜.toOver), x + y = x * y := fun _ _ _ ↦ rfl
  have h_am_AU : ∀ (T : Over X.U_ab.toScheme) (x y : T ⟶ X.A_U),
      @HAdd.hAdd (T ⟶ X.A_U) (T ⟶ X.A_U) (T ⟶ X.A_U) instHAdd x y =
        @HMul.hMul (T ⟶ X.abelianScheme.toOver) (T ⟶ X.abelianScheme.toOver)
          (T ⟶ X.abelianScheme.toOver) instHMul x y := fun _ _ _ ↦ rfl
  let h_bc_E' := rmConcreteFamily_fiberMap_isGroupBaseChange X
    (rfl : Spec.algebraMap arc.E E' ≫ arc.genPoint = x_E')
  let av_pb := (Over.pullback (Spec.algebraMap arc.E E')).obj arc.abelianVariety.toOver
  let 𝒜_pb := (Over.pullback (Spec.algebraMap V' E')).obj 𝒜.toOver
  let e_fib₀ : A_E' ≅ av_pb :=
    Over.isoMk h_bc_E'.isPullback.isoPullback h_bc_E'.isPullback.isoPullback_hom_snd
  let : AddObj arc.abelianVariety.toOver :=
    inferInstanceAs (AddObj ((Over.pullback arc.genPoint).obj X.A_U))
  let e_ab : av_pb ≅ 𝒜_pb :=
    { hom := AbelianScheme.toOverHom e_iso'.inv, inv := AbelianScheme.toOverHom e_iso'.hom
      hom_inv_id := by erw [← AbelianScheme.toOverHom_comp, Iso.inv_hom_id, AbelianScheme.toOverHom_id]; rfl
      inv_hom_id := by erw [← AbelianScheme.toOverHom_comp, Iso.hom_inv_id, AbelianScheme.toOverHom_id]; rfl }
  let e_gen : A_E' ≅ 𝒜_pb := e_fib₀ ≪≫ e_ab
  have h_am_E : ∀ (U : Over (Spec (.of arc.E))) (u v : U ⟶ arc.abelianVariety.toOver),
      let : GrpObj arc.abelianVariety.toOver := arc.abelianVariety.grpObj; u + v = u * v := fun U u v ↦ by
    let : GrpObj X.A_U := X.abelianScheme.grpObj
    exact add_eq_mul_of_pullback arc.genPoint X.A_U h_am_AU U u v
  have he_fib₀_add : IsAdditive e_fib₀.hom := isAdditive_of_universal <| by
    let : GrpObj arc.abelianVariety.toOver := arc.abelianVariety.grpObj
    let φ := baseChangePointMulEquiv (Spec.algebraMap arc.E E') (Grp.mk arc.abelianVariety.toOver) (A_E' ⊗ A_E')
    apply φ.injective
    have h_eq (u : A_E' ⊗ A_E' ⟶ A_E') : φ (u ≫ e_fib₀.hom) = (Over.map _).map u ≫ X.fiberMap rfl := by
      apply OverMorphism.ext
      rw [baseChangePointMulEquiv_apply_left]; erw [Over.comp_left, Category.assoc]
      exact congrArg (u.left ≫ ·) h_bc_E'.isPullback.isoPullback_hom_fst
    have h_lin : ∀ u v : A_E' ⊗ A_E' ⟶ A_E',
        φ ((u + v) ≫ e_fib₀.hom) = φ (u ≫ e_fib₀.hom) + φ (v ≫ e_fib₀.hom) := fun u v ↦ by
      rw [h_eq, h_eq, h_eq]; exact h_bc_E'.linear.map_add u v
    let x' : A_E' ⊗ A_E' ⟶ ((Over.pullback (Spec.algebraMap arc.E E')).mapGrp.obj
        (Grp.mk arc.abelianVariety.toOver)).X := fst A_E' A_E' ≫ e_fib₀.hom
    let y' : A_E' ⊗ A_E' ⟶ ((Over.pullback (Spec.algebraMap arc.E E')).mapGrp.obj
        (Grp.mk arc.abelianVariety.toOver)).X := snd A_E' A_E' ≫ e_fib₀.hom
    have hR := add_eq_mul_of_pullback (Spec.algebraMap arc.E E') arc.abelianVariety.toOver
      h_am_E (A_E' ⊗ A_E') (fst A_E' A_E' ≫ e_fib₀.hom) (snd A_E' A_E' ≫ e_fib₀.hom)
    let φx := φ x'; let φy := φ y'
    exact (h_lin (fst A_E' A_E') (snd A_E' A_E')).trans (h_am_E _ φx φy) |>.trans
      ((φ.map_mul x' y').symm.trans (congrArg φ hR.symm))
  have he_ab_add : IsAdditive e_ab.hom := isAdditive_of_universal <| by
    have hL := add_eq_mul_of_pullback (Spec.algebraMap arc.E E') arc.abelianVariety.toOver
      h_am_E (av_pb ⊗ av_pb) (fst av_pb av_pb) (snd av_pb av_pb)
    have hR := add_eq_mul_of_pullback (Spec.algebraMap V' E') 𝒜.toOver
      h_am_𝒜 (av_pb ⊗ av_pb) (fst av_pb av_pb ≫ e_ab.hom) (snd av_pb av_pb ≫ e_ab.hom)
    rw [hL, hR]
    let S_E' := ((AbelianScheme.ofAbelianVariety arc.abelianVariety).baseChange
      (Spec.algebraMap arc.E E')).toOver
    change (fst S_E' S_E' * snd S_E' S_E') ≫ AbelianScheme.toOverHom e_iso'.inv =
      (fst S_E' S_E' ≫ AbelianScheme.toOverHom e_iso'.inv) *
      (snd S_E' S_E' ≫ AbelianScheme.toOverHom e_iso'.inv)
    rw [Hom.mul_def, Category.assoc, AbelianScheme.mul_hom, ← Category.assoc,
      CartesianMonoidalCategory.lift_map, Hom.mul_def]
  have he_gen_add : IsAdditive e_gen.hom := isAdditive_of_universal <| by
    have := he_fib₀_add; have := he_ab_add
    change (fst A_E' A_E' + snd A_E' A_E') ≫ e_fib₀.hom ≫ e_ab.hom = _
    rw [← Category.assoc, comp_add_of_isAddMonHom e_fib₀.hom, comp_add_of_isAddMonHom e_ab.hom,
      Category.assoc, Category.assoc]; rfl
  have he_gen_inv_add : IsAdditive e_gen.inv := isAdditive_of_universal <| by
    have := he_gen_add
    rw [← cancel_mono e_gen.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      comp_add_of_isAddMonHom e_gen.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.comp_id]
  obtain ⟨m_cov, ℒ, hℒ_pic⟩ := lift_newLineBundle_from_genericFiber V' E' hUFD 𝒜
    ((X.fiberBundle x_E').pull e_gen.inv.left)
  have hℒ_par : ℒ.picClass.ParallelogramLaw := by
    refine newPic_parallelogramLaw_of_genericFiber V' E' hUFD 𝒜.toOver ℒ.picClass ?_
    rw [New.Pic.pull_picClass ℒ (genericFiberι V' E' 𝒜.toOver.hom), hℒ_pic]
    intro T u v
    have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) x_E'
    have h_at (w : T ⟶ 𝒜_pb) : ((X.fiberBundle x_E').pull e_gen.inv.left).picClass.atPoint w =
        X.N_U.picClass.atPoint (hbc.pointEquiv (w ≫ e_gen.inv)) := by
      rw [← hbc.atPoint_picClass_pull (N := X.N_U), New.Pic.atPoint, New.Pic.atPoint]
      simp only [New.Pic.pull_picClass, Over.comp_left]; rfl
    have := he_gen_inv_add
    have h0 : (0 : T ⟶ 𝒜_pb) ≫ e_gen.inv = 0 :=
      add_eq_left.mp (by rw [← comp_add_of_isAddMonHom e_gen.inv, zero_add])
    have h_neg (a : T ⟶ 𝒜_pb) : (-a) ≫ e_gen.inv = -(a ≫ e_gen.inv) :=
      eq_neg_of_add_eq_zero_left <| by rw [← comp_add_of_isAddMonHom e_gen.inv, neg_add_cancel, h0]
    rw [h_at, h_at, h_at, h_at, h_at, comp_add_of_isAddMonHom e_gen.inv, sub_eq_add_neg,
      comp_add_of_isAddMonHom e_gen.inv, h_neg, ← sub_eq_add_neg, h0, map_add, map_sub, map_zero]
    exact X.parallelogram _ _
  let p_gen : A_ℂ.left ⟶ 𝒜_pb.left := (X.fiberMap h_base).left ≫ e_gen.hom.left
  let p_ℂ : A_ℂ.left ⟶ 𝒜.toScheme := p_gen ≫ ι_gen
  have h_pb_gen : IsPullback p_gen A_ℂ.hom 𝒜_pb.hom (Spec.map (CommRingCat.ofHom ι')) := by
    have h_iso_pb : IsPullback e_gen.hom.left A_E'.hom 𝒜_pb.hom (𝟙 (Spec (.of E'))) :=
      IsPullback.of_horiz_isIso ⟨e_gen.hom.w.trans (Category.comp_id _).symm⟩
    simpa only [Category.comp_id] using
      (rmConcreteFamily_fiberMap_isGroupBaseChange X h_base).isPullback.paste_horiz h_iso_pb
  have h_pb_ℂ := val_isPullback_of_ext ψ' hψ'_eq h_pb_gen
  have hp_nsmul (m : ℕ) : (m • 𝟙 A_ℂ).left ≫ p_ℂ = p_ℂ ≫ (m • 𝟙 𝒜.toOver).left := by
    have h2 : (m • 𝟙 A_E').left ≫ e_gen.hom.left = e_gen.hom.left ≫ (m • 𝟙 𝒜_pb).left := by
      have := he_gen_add
      rw [← Over.comp_left, ← Over.comp_left]; congr 1
      induction m with
      | zero =>
        rw [zero_nsmul, zero_nsmul]
        exact (add_eq_left.mp (by rw [← comp_add_of_isAddMonHom e_gen.hom, zero_add] :
          (0 : A_E' ⟶ A_E') ≫ e_gen.hom + (0 : A_E' ⟶ A_E') ≫ e_gen.hom = _)).trans (AddMonObj.comp_zero _).symm
      | succ k ih =>
        rw [succ_nsmul, succ_nsmul, comp_add_of_isAddMonHom e_gen.hom, AddMonObj.comp_add, ih,
          Category.id_comp, Category.comp_id]
    have h3 : (m • 𝟙 𝒜_pb).left ≫ ι_gen = ι_gen ≫ (m • 𝟙 𝒜.toOver).left := by
      let : GrpObj 𝒜_pb := ((Over.pullback (Spec.algebraMap V' E')).mapGrp.obj (Grp.mk 𝒜.toOver)).grp
      have h_am_E' : ∀ (T : Over (Spec (.of E'))) (u v : T ⟶ 𝒜_pb), u + v = u * v :=
        fun T u v ↦ add_eq_mul_of_pullback _ _ h_am_𝒜 T u v
      clear h2
      rw [nsmul_id_eq_one_pow 𝒜_pb h_am_E' m, nsmul_id_eq_one_pow 𝒜.toOver h_am_𝒜 m]
      induction m with
      | zero =>
        simp only [pow_zero]
        erw [pullback_mapGrp_one_left_fst, Hom.one_def, Over.comp_left, ← Limits.pullback.condition_assoc]; rfl
      | succ k ih =>
        rw [pow_succ, pow_succ]
        refine (pullback_mapGrp_mul_left_fst (Spec.algebraMap V' E') (Grp.mk 𝒜.toOver)
          𝒜_pb ((𝟙 𝒜_pb) ^ k) (𝟙 𝒜_pb)).trans ?_
        have h_lift : Limits.pullback.lift (((𝟙 𝒜_pb) ^ k).left ≫ ι_gen)
            (Over.Hom.left (𝟙 𝒜_pb) ≫ ι_gen)
            (by dsimp [ι_gen]; rw [Category.assoc, pullback.condition, ← Category.assoc]; erw [Over.w]
                rw [Category.assoc, pullback.condition, ← Category.assoc, Category.id_comp]; rfl) =
            ι_gen ≫ Limits.pullback.lift (f := 𝒜.toOver.hom) (g := 𝒜.toOver.hom)
              ((𝟙 𝒜.toOver) ^ k).left (Over.Hom.left (𝟙 𝒜.toOver)) (by rw [Over.w, Over.w]) :=
          Limits.pullback.hom_ext (by simp [ih]) (by simp)
        erw [h_lift, Category.assoc]
    have h12 : (m • 𝟙 A_ℂ).left ≫ p_gen = p_gen ≫ (m • 𝟙 𝒜_pb).left := by
      dsimp only [p_gen]; rw [← Category.assoc, (rmConcreteFamily_fiberMap_isGroupBaseChange X h_base).nsmul_id_comp m, Category.assoc, h2, ← Category.assoc]
    dsimp only [p_ℂ]; erw [← Category.assoc, h12, Category.assoc, h3, ← Category.assoc]
  let T_E' := (Over.map (Spec.map (CommRingCat.ofHom ι'))).obj (𝟙_ (Over (Spec (.of ℂ))))
  let φ_base := baseChangePointMulEquiv (Spec.algebraMap V' E') (Grp.mk 𝒜.toOver) T_E'
  let e_base : Over.mk (Spec.map (CommRingCat.ofHom (R_v.subtype.comp ψ'))) ≅
      (Over.map (Spec.algebraMap V' E')).obj T_E' :=
    Over.isoMk (Iso.refl (Spec (.of ℂ))) (by
      change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom ι') ≫ Spec.algebraMap V' E' = _
      rw [Category.id_comp, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; ext x; exact (hψ'_eq x).symm)
  let addToE' : (𝟙_ (Over (Spec (.of ℂ))) ⟶ A_ℂ) →+ (T_E' ⟶ 𝒜_pb) :=
    let g_lin : (𝟙_ (Over (Spec (.of ℂ))) ⟶ A_ℂ) →+ (T_E' ⟶ A_E') :=
      AddMonoidHom.mk' (fun u ↦ (Over.map (Spec.map (CommRingCat.ofHom ι'))).map u ≫ X.fiberMap h_base)
        (rmConcreteFamily_fiberMap_isGroupBaseChange X h_base).linear.map_add
    have := he_gen_add
    AddMonoidHom.mk' (fun u ↦ g_lin u ≫ e_gen.hom) fun a b ↦ by rw [map_add, comp_add_of_isAddMonHom e_gen.hom]
  let pt_of_ℂ : Multiplicative (𝟙_ (Over (Spec (.of ℂ))) ⟶ A_ℂ) →*
      (Over.mk (Spec.map (CommRingCat.ofHom (R_v.subtype.comp ψ'))) ⟶ 𝒜.toOver) :=
    { toFun := fun z ↦ e_base.hom ≫ φ_base (addToE' (Multiplicative.toAdd z))
      map_one' := by
        let z1 : T_E' ⟶ ((Over.pullback (Spec.algebraMap V' E')).mapGrp.obj (Grp.mk 𝒜.toOver)).X := (0 : T_E' ⟶ 𝒜_pb)
        have h0 : z1 = 1 :=
          @zero_eq_one_of_add_eq_mul _ 𝒜_pb ((Over.pullback (Spec.algebraMap V' E')).mapGrp.obj (Grp.mk 𝒜.toOver)).grp
            _ (fun T u v ↦ add_eq_mul_of_pullback _ _ h_am_𝒜 T u v) T_E'
        change e_base.hom ≫ φ_base (addToE' 0) = 1
        rw [map_zero]; exact (congrArg (fun u ↦ e_base.hom ≫ φ_base u) h0).trans (by rw [map_one, MonObj.comp_one])
      map_mul' := fun x y ↦ by
        let u₁ : T_E' ⟶ ((Over.pullback (Spec.algebraMap V' E')).mapGrp.obj (Grp.mk 𝒜.toOver)).X := addToE' (Multiplicative.toAdd x)
        let u₂ : T_E' ⟶ ((Over.pullback (Spec.algebraMap V' E')).mapGrp.obj (Grp.mk 𝒜.toOver)).X := addToE' (Multiplicative.toAdd y)
        have h_add := (map_add addToE' (Multiplicative.toAdd x) (Multiplicative.toAdd y)).trans
          (add_eq_mul_of_pullback (Spec.algebraMap V' E') 𝒜.toOver h_am_𝒜 T_E' u₁ u₂)
        change e_base.hom ≫ φ_base (addToE' (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
          (e_base.hom ≫ φ_base u₁) * (e_base.hom ≫ φ_base u₂)
        rw [h_add, map_mul, MonObj.comp_mul] }
  have h_pt_left (z : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A_ℂ) :
      (pt_of_ℂ (Multiplicative.ofAdd z)).left = z.left ≫ p_ℂ := by
    let x : T_E' ⟶ ((Over.pullback (Spec.algebraMap V' E')).mapGrp.obj (Grp.mk 𝒜.toOver)).X := addToE' z
    have h1 : (pt_of_ℂ (Multiplicative.ofAdd z)).left = (φ_base x).left := Category.id_comp _
    exact h1.trans ((baseChangePointMulEquiv_apply_left _ _ _ x).trans rfl)
  exact ⟨⟨V', E', 𝒜, h_am_𝒜, ι', ψ', hψ'_eq, h_base, e_gen, m_cov, ℒ, hℒ_pic, hℒ_par, p_gen, rfl, h_pb_gen, h_pb_ℂ, hp_nsmul, pt_of_ℂ, h_pt_left⟩⟩

end Lib.HilbertModularForms.Geometry.Engine
