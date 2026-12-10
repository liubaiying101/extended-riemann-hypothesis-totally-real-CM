module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Geometry.Engine.RMConnectedAbelian
import Lib.HilbertModularForms.Geometry.Engine.RMTorsionTwoFlatAux
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Global `[m]`-Isogeny and Finite Locally Free 2-Torsion `A_U[2]` on `RMConcreteFamily`

Packages `X.A_U` as `rmAbelianScheme X : AbelianScheme X.U_ab.toScheme`, proves global finiteness,
flatness, and surjectivity of `[m]` (`m ≠ 0`), constructs `rmTwoTorsion X` (`A_U[2]`) as a
`FiniteFlatCommGroupScheme` of constant rank `2 ^ (2 * g)`, and proves it is reduced with dense
complex 2-torsion points.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField
namespace Lib.HilbertModularForms.Geometry.Engine
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- The commutative group-object structure on `X.A_U` derived from `X.isAbelian`. -/
@[instance_reducible]
def rmAbelianGrpObj (X : RMConcreteFamily P he hn hr hr1 i ιO C) : GrpObj X.A_U where
  one := AddMonObj.zero (X := X.A_U)
  mul := AddMonObj.add (X := X.A_U)
  inv := AddGrpObj.neg (X := X.A_U)
  one_mul := AddMonObj.zero_add (X := X.A_U)
  mul_one := AddMonObj.add_zero (X := X.A_U)
  mul_assoc := AddMonObj.add_assoc (X := X.A_U)
  left_inv := AddGrpObj.left_neg (X := X.A_U)
  right_inv := AddGrpObj.right_neg (X := X.A_U)

/-- `X.A_U` as a `TauCeti.AlgebraicGeometry.AbelianScheme` over `X.U_ab.toScheme`. -/
def rmAbelianScheme (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    AbelianScheme X.U_ab.toScheme where
  toOver := X.A_U
  grpObj := rmAbelianGrpObj X
  isProper := X.embeds.isProper
  smooth := X.isAbelian.toSmooth
  geometricallyConnected := geometricallyConnected_of_isAbelianScheme

instance rmAbelianScheme_isCommMonObj (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    IsCommMonObj (rmAbelianScheme X).toOver where
  mul_comm := IsCommAddMonObj.add_comm (X := X.A_U)

/-- `X.A_U` as a `CommGrp` object in `Over X.U_ab.toScheme`. -/
def rmCommGrp (X : RMConcreteFamily P he hn hr hr1 i ιO C) : CommGrp (Over X.U_ab.toScheme) :=
  CommGrp.mk (rmAbelianScheme X).toOver

/-- Multiplication by `m : ℕ` on `rmAbelianScheme X` as an endomorphism of abelian schemes. -/
def rmNSMulHom (X : RMConcreteFamily P he hn hr hr1 i ιO C) (m : ℕ) :
    rmAbelianScheme X ⟶ rmAbelianScheme X :=
  AbelianScheme.homMk ((m : 𝓞 F) • 𝟙 X.A_U) (IsAddMonHom.zero_hom ((m : 𝓞 F) • 𝟙 X.A_U))
    (IsAddMonHom.add_hom ((m : 𝓞 F) • 𝟙 X.A_U))

private lemma rmNSMulHom_toOverHom (X : RMConcreteFamily P he hn hr hr1 i ιO C) (m : ℕ) :
    (AbelianScheme.toOverHom (rmNSMulHom X m) : X.A_U ⟶ X.A_U) = m • 𝟙 X.A_U := by
  have h : AbelianScheme.toOverHom (rmNSMulHom X m) =
      (((m : 𝓞 F) • 𝟙 X.A_U : X.A_U ⟶ X.A_U) :
        (rmAbelianScheme X).toOver ⟶ (rmAbelianScheme X).toOver) :=
    AbelianScheme.toOverHom_homMk (A := rmAbelianScheme X) (B := rmAbelianScheme X)
      ((m : 𝓞 F) • 𝟙 X.A_U) (IsAddMonHom.zero_hom ((m : 𝓞 F) • 𝟙 X.A_U))
      (IsAddMonHom.add_hom ((m : 𝓞 F) • 𝟙 X.A_U))
  exact h.trans (Nat.cast_smul_eq_nsmul (𝓞 F) m (𝟙 X.A_U))

private lemma rmNSMulHom_comp (X : RMConcreteFamily P he hn hr hr1 i ιO C) (m : ℕ)
    {Y : Over X.U_ab.toScheme} (h : Y ⟶ X.A_U) :
    (h : Y ⟶ (rmAbelianScheme X).toOver) ≫ AbelianScheme.toOverHom (rmNSMulHom X m) = m • h := by
  have h1 : h ≫ (m • 𝟙 X.A_U) = m • h := by rw [comp_nsmul, Category.comp_id]
  exact (congrArg (fun k : X.A_U ⟶ X.A_U ↦ h ≫ k) (rmNSMulHom_toOverHom X m)).trans h1

private lemma rmNSMulHom_kernel_eq (X : RMConcreteFamily P he hn hr hr1 i ιO C) (m : ℕ)
    {Y : Over X.U_ab.toScheme} (h₁ : Y ⟶ (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X)
    (h₂ : Y ⟶ X.A_U) (heq : h₁.left = h₂.left) (hw : m • h₂ = 0) :
    h₁ ≫ (AbelianScheme.toGrpFunctor.map (rmNSMulHom X m)).hom.hom =
      toUnit Y ≫ MonObj.one := by
  have h_left : (h₁ ≫ (AbelianScheme.toGrpFunctor.map (rmNSMulHom X m)).hom.hom).left =
      (h₂ ≫ (m • 𝟙 X.A_U)).left := by
    rw [Over.comp_left, Over.comp_left, AbelianScheme.toGrpFunctor_map_hom_hom,
      show (AbelianScheme.toOverHom (rmNSMulHom X m)).left = (m • 𝟙 X.A_U).left from
        congrArg Over.Hom.left (rmNSMulHom_toOverHom X m), heq]
    rfl
  have h_zero : h₂ ≫ (m • 𝟙 X.A_U) = toUnit Y ≫ (AddMonObj.zero : 𝟙_ _ ⟶ X.A_U) := by
    rw [comp_nsmul, Category.comp_id, hw]; exact (AddMonObj.comp_zero _).symm
  apply Over.OverMorphism.ext
  exact (h_left.trans (congrArg Over.Hom.left h_zero)).trans rfl

theorem rmNSMulHom_isIsogeny (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {m : ℕ} (hm : m ≠ 0) : AbelianScheme.IsIsogeny (rmNSMulHom X m) := by
  rw [AbelianScheme.isIsogeny_iff_isFinite_and_surjective]
  have h_fin : IsFinite (m • 𝟙 X.A_U).left := by
    have : IsProper X.A_U.hom := X.embeds.isProper
    have : IsProper ((m • 𝟙 X.A_U).left ≫ X.A_U.hom) := by rw [Over.w]; exact X.embeds.isProper
    refine (IsFinite.iff_isProper_and_locallyQuasiFinite _).mpr ⟨IsProper.of_comp _ X.A_U.hom, ?_⟩
    refine LocallyQuasiFinite.of_fiberToSpecResidueField _ fun y ↦ ?_
    let t₁ := X.A_U.left.fromSpecResidueField y; let t := t₁ ≫ X.A_U.hom
    have : IsFinite (m • 𝟙 (X.fiber t)).left := (rmConcreteFamily_isIsogeny_nsmul X t hm).toIsFinite
    have h_gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t
    have h_pb1 : IsPullback (X.toFamily t).left (m • 𝟙 (X.fiber t)).left
        (m • 𝟙 X.A_U).left (X.toFamily t).left :=
      IsPullback.of_bot (by simp_rw [Over.w, h_gbc.isPullback])
        (h_gbc.nsmul_id_comp m).symm h_gbc.isPullback
    let u : Spec (X.A_U.left.residueField y) ⟶ (X.fiber t).left := pullback.lift t₁ (𝟙 _) rfl
    have h_pb2 : IsPullback (pullback.fst (m • 𝟙 (X.fiber t)).left u)
        (pullback.snd (m • 𝟙 (X.fiber t)).left u) (m • 𝟙 (X.fiber t)).left u :=
      IsPullback.of_hasPullback _ _
    have h_pb : IsPullback (pullback.fst (m • 𝟙 (X.fiber t)).left u ≫ (X.toFamily t).left)
        (pullback.snd (m • 𝟙 (X.fiber t)).left u) (m • 𝟙 X.A_U).left t₁ :=
      (pullback.lift_fst t₁ (𝟙 _) rfl : u ≫ (X.toFamily t).left = t₁) ▸
        (h_pb2.flip.paste_vert h_pb1.flip).flip
    have : IsFinite (pullback.snd (m • 𝟙 (X.fiber t)).left u) :=
      MorphismProperty.of_isPullback h_pb2 inferInstance
    let : IsFinite ((m • 𝟙 X.A_U).left.fiberToSpecResidueField y) := by
      change IsFinite (pullback.snd (m • 𝟙 X.A_U).left t₁)
      rw [(Iso.eq_inv_comp h_pb.isoPullback).mpr h_pb.isoPullback_hom_snd]
      exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    exact inferInstance
  have h_eq : (AbelianScheme.toOverHom (rmNSMulHom X m) : X.A_U ⟶ X.A_U).left = (m • 𝟙 X.A_U).left :=
    congrArg Over.Hom.left (rmNSMulHom_toOverHom X m)
  exact ⟨h_eq ▸ h_fin, h_eq ▸ X.isAbelian.nsmul_surjective m hm⟩

theorem isFinite_rmNSMulHom (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0) :
    IsFinite (AbelianScheme.toGrpFunctor.map (rmNSMulHom X m)).hom.hom.left :=
  (rmNSMulHom_isIsogeny X hm).isFinite

theorem flat_rmNSMulHom (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0) :
    Flat (AbelianScheme.toGrpFunctor.map (rmNSMulHom X m)).hom.hom.left :=
  (rmNSMulHom_isIsogeny X hm).flat

theorem locallyOfFinitePresentation_rmNSMulHom (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {m : ℕ} (hm : m ≠ 0) :
    LocallyOfFinitePresentation (AbelianScheme.toGrpFunctor.map (rmNSMulHom X m)).hom.hom.left :=
  let _ := hm
  AbelianScheme.locallyOfFinitePresentation_toOverHom_left (rmNSMulHom X m)

/-- The finite locally free 2-torsion group scheme `A_U[2]` over `X.U_ab.toScheme`. -/
def rmTwoTorsion (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    FiniteFlatCommGroupScheme X.U_ab.toScheme :=
  letI : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X :=
    rmAbelianScheme_isCommMonObj X
  letI := isFinite_rmNSMulHom X two_ne_zero; letI := flat_rmNSMulHom X two_ne_zero
  letI := locallyOfFinitePresentation_rmNSMulHom X two_ne_zero
  FiniteFlatCommGroupScheme.ofKernel (AbelianScheme.toGrpFunctor.map (rmNSMulHom X 2))

/-- Canonical inclusion `A_U[2] ↪ A_U` over `X.U_ab.toScheme`. -/
def rmTwoTorsionι (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    (rmTwoTorsion X).toOver ⟶ X.A_U :=
  letI : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X :=
    rmAbelianScheme_isCommMonObj X
  letI := isFinite_rmNSMulHom X two_ne_zero; letI := flat_rmNSMulHom X two_ne_zero
  letI := locallyOfFinitePresentation_rmNSMulHom X two_ne_zero
  (FiniteFlatCommGroupScheme.ofKernelι (AbelianScheme.toGrpFunctor.map (rmNSMulHom X 2))).hom.hom

theorem mono_rmTwoTorsionι (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    Mono (rmTwoTorsionι X) := by
  let : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X :=
    rmAbelianScheme_isCommMonObj X
  let := isFinite_rmNSMulHom X two_ne_zero; let := flat_rmNSMulHom X two_ne_zero
  let := locallyOfFinitePresentation_rmNSMulHom X two_ne_zero
  have : Mono (FiniteFlatCommGroupScheme.ofKernelι
      (AbelianScheme.toGrpFunctor.map (rmNSMulHom X 2))) :=
    Limits.mono_of_isLimit_fork (FiniteFlatCommGroupScheme.isLimitOfKernelι _)
  exact (Grp.forget (Over X.U_ab.toScheme)).map_mono
    (FiniteFlatCommGroupScheme.ofKernelι (AbelianScheme.toGrpFunctor.map (rmNSMulHom X 2)))

theorem rmTwoTorsionι_two_smul (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    (2 : ℕ) • rmTwoTorsionι X = 0 := by
  let : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X :=
    rmAbelianScheme_isCommMonObj X
  let := isFinite_rmNSMulHom X two_ne_zero; let := flat_rmNSMulHom X two_ne_zero
  let := locallyOfFinitePresentation_rmNSMulHom X two_ne_zero
  let f := AbelianScheme.toGrpFunctor.map (rmNSMulHom X 2)
  have h := congrArg (fun g ↦ g.hom.hom) (FiniteFlatCommGroupScheme.ofKernelι_comp f)
  rw [Grp.comp_hom_hom] at h
  change _ = toUnit (rmTwoTorsion X).toOver ≫ (AddMonObj.zero : 𝟙_ _ ⟶ X.A_U) at h
  have h_lhs : (FiniteFlatCommGroupScheme.ofKernelι f).hom.hom ≫ f.hom.hom =
      (2 : ℕ) • rmTwoTorsionι X := by
    change rmTwoTorsionι X ≫ f.hom.hom = _
    rw [AbelianScheme.toGrpFunctor_map_hom_hom]
    exact rmNSMulHom_comp X 2 (rmTwoTorsionι X)
  exact h_lhs.symm.trans (h.trans (AddMonObj.comp_zero _))

private lemma rmTwoTorsion_lift_exists (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {Y : Over X.U_ab.toScheme} (w : Y ⟶ X.A_U) (hw : (2 : ℕ) • w = 0) :
    ∃ u : Y ⟶ (rmTwoTorsion X).toOver, u ≫ rmTwoTorsionι X = w := by
  let : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X :=
    rmAbelianScheme_isCommMonObj X
  let := isFinite_rmNSMulHom X two_ne_zero; let := flat_rmNSMulHom X two_ne_zero
  let := locallyOfFinitePresentation_rmNSMulHom X two_ne_zero
  let f := AbelianScheme.toGrpFunctor.map (rmNSMulHom X 2)
  let e_ker := (FiniteFlatCommGroupScheme.isLimitOfKernelι f).conePointUniqueUpToIso
    (limit.isLimit (parallelPair f 0))
  have he_ker : e_ker.inv.hom.hom ≫ rmTwoTorsionι X = (Limits.kernel.ι f).hom.hom :=
    congrArg (fun g ↦ g.hom.hom)
      ((FiniteFlatCommGroupScheme.isLimitOfKernelι f).conePointUniqueUpToIso_inv_comp
        (limit.isLimit (parallelPair f 0)) .zero)
  let w' : Y ⟶ (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X := Over.homMk w.left w.w
  have hw' : w' ≫ f.hom.hom = toUnit Y ≫ MonObj.one :=
    rmNSMulHom_kernel_eq X 2 w' w (by rfl) hw
  let u := TauCeti.GroupScheme.kernelLift (f := f) w' hw'
  refine ⟨u ≫ e_ker.inv.hom.hom, ?_⟩
  have h1 : (u ≫ e_ker.inv.hom.hom) ≫ rmTwoTorsionι X =
      u ≫ (e_ker.inv.hom.hom ≫ rmTwoTorsionι X) := Category.assoc _ _ _
  have h2 : u ≫ (e_ker.inv.hom.hom ≫ rmTwoTorsionι X) = u ≫ (Limits.kernel.ι f).hom.hom :=
    congrArg (fun k : (kernel f).X ⟶
      (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X ↦ u ≫ k) he_ker
  exact h1.trans (h2.trans ((TauCeti.GroupScheme.kernelLift_ι w' hw').trans
    (Over.OverMorphism.ext rfl)))

private lemma rmTwoTorsion_baseChange_etale (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    Etale (Limits.pullback.snd (rmTwoTorsion X).structureMap (X.ηU X.τ₀)) := by
  let Gℂ := (Over.pullback (X.ηU X.τ₀)).obj (rmTwoTorsion X).toOver
  have hpb := IsPullback.of_hasPullback (rmTwoTorsion X).structureMap (X.ηU X.τ₀)
  have : Flat Gℂ.hom := MorphismProperty.of_isPullback hpb (rmTwoTorsion X).flat
  have : LocallyOfFinitePresentation Gℂ.hom :=
    MorphismProperty.of_isPullback hpb (rmTwoTorsion X).locallyOfFinitePresentation
  have : FormallyUnramified Gℂ.hom := by
    refine FormallyUnramified.of_hom_ext Gℂ.hom fun R S φ hφ_surj hφ_sq g₁ g₂ hg_red hg_base ↦ ?_
    let t := g₁ ≫ Gℂ.hom; let ιℂ := (Over.pullback (X.ηU X.τ₀)).map (rmTwoTorsionι X)
    have := mono_rmTwoTorsionι X; have : Mono ιℂ := (Over.pullback _).map_mono _
    let x₁ : Over.mk t ⟶ Gℂ := Over.homMk g₁ rfl
    let x₂ : Over.mk t ⟶ Gℂ := Over.homMk g₂ hg_base.symm
    let y : Over.mk t ⟶ X.fiber (X.ηU X.τ₀) := x₁ ≫ ιℂ - x₂ ≫ ιℂ
    have h_gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU X.τ₀)
    have h_nat : (Over.map (X.ηU X.τ₀)).map ιℂ ≫ X.toFamily (X.ηU X.τ₀) =
        ((Over.mapPullbackAdj (X.ηU X.τ₀)).counit.app (rmTwoTorsion X).toOver) ≫ rmTwoTorsionι X :=
      (Over.mapPullbackAdj (X.ηU X.τ₀)).counit.naturality (rmTwoTorsionι X)
    have h_two_pt (x : Over.mk t ⟶ Gℂ) : (2 : ℕ) • (x ≫ ιℂ) = 0 := h_gbc.pointEquiv.injective <| by
      rw [map_nsmul, map_zero, h_gbc.pointEquiv_apply, (Over.map _).map_comp, Category.assoc,
        h_nat, ← Category.assoc, ← comp_nsmul, rmTwoTorsionι_two_smul X, AddMonObj.comp_zero]
    have hy2 : (2 : ℕ) • y = 0 := by dsimp only [y]; rw [smul_sub, h_two_pt, h_two_pt, sub_self]
    have : New.IsSqZeroExt φ := ⟨hφ_surj, fun {a b} ha hb ↦ by
      have hab : a * b ∈ RingHom.ker φ.hom ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul ha hb
      rwa [hφ_sq] at hab⟩
    have hy_inf : New.IsInfinitesimal φ y := by
      rw [New.IsInfinitesimal, AddGrpObj.comp_sub, sub_eq_zero]
      apply Over.OverMorphism.ext; simp [x₁, x₂, reassoc_of% hg_red]
    have h2_unit : IsUnit ((2 : ℕ) : R) := by
      simpa only [map_natCast] using (by norm_num : IsUnit ((2 : ℕ) : ℂ)).map
        (Scheme.Spec.preimage t).unop.hom
    have hy0 : y = 0 := (hy_inf.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero
      (rmConcreteFamily_fiber_smoothOfRelativeDimension X (X.ηU X.τ₀)) (toUnit _) 2).1 h2_unit hy2
    exact congrArg CommaMorphism.left ((cancel_mono ιℂ).1 (sub_eq_zero.mp hy0))
  exact Etale.of_formallyUnramified_of_flat Gℂ.hom

theorem rmTwoTorsion_finrank (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (t : X.U_ab.toScheme) :
    (rmTwoTorsion X).structureMap.finrank t = 2 ^ (2 * Module.finrank ℚ F) := by
  have h_lc := (rmTwoTorsion X).structureMap.isLocallyConstant_finrank
  have h_dense : (rmTwoTorsion X).structureMap.finrank (X.ηU X.τ₀ (IsLocalRing.closedPoint ℂ)) =
      (rmTwoTorsion X).structureMap.finrank t := by
    obtain ⟨_, h_mem⟩ := X.τ₀_dense.exists_mem_open
      (h_lc.isOpen_fiber ((rmTwoTorsion X).structureMap.finrank t)) ⟨t, rfl⟩
    exact h_mem
  rw [← h_dense]
  let Gℂ := (Over.pullback (X.ηU X.τ₀)).obj (rmTwoTorsion X).toOver
  have := (rmTwoTorsion X).finite; have := (rmTwoTorsion X).flat
  have h_pb_fin : (rmTwoTorsion X).structureMap.finrank (X.ηU X.τ₀ (IsLocalRing.closedPoint ℂ)) =
      Gℂ.hom.finrank (IsLocalRing.closedPoint ℂ) :=
    (Scheme.Hom.finrank_pullback_snd (rmTwoTorsion X).structureMap (X.ηU X.τ₀) _).symm
  rw [h_pb_fin]
  have : IsFinite Gℂ.hom := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (rmTwoTorsion X).structureMap (X.ηU X.τ₀)) (rmTwoTorsion X).finite
  have : Etale Gℂ.hom := rmTwoTorsion_baseChange_etale X
  have h_card_et : Nat.card (𝟙_ (Over (Spec (.of ℂ))) ⟶ Gℂ) =
      Gℂ.hom.finrank (IsLocalRing.closedPoint ℂ) :=
    natCard_eq_finrank_of_isFinite_of_etale_complex Gℂ.hom
  rw [← h_card_et]
  let ιℂ : Gℂ ⟶ X.fiber (X.ηU X.τ₀) := (Over.pullback (X.ηU X.τ₀)).map (rmTwoTorsionι X)
  have := mono_rmTwoTorsionι X; have : Mono ιℂ := (Over.pullback _).map_mono _
  let h_gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU X.τ₀)
  have h_nat : (Over.map (X.ηU X.τ₀)).map ιℂ ≫ X.toFamily (X.ηU X.τ₀) =
      ((Over.mapPullbackAdj (X.ηU X.τ₀)).counit.app (rmTwoTorsion X).toOver) ≫ rmTwoTorsionι X :=
    (Over.mapPullbackAdj (X.ηU X.τ₀)).counit.naturality (rmTwoTorsionι X)
  have h_aux (g : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Gℂ) : h_gbc.pointEquiv (g ≫ ιℂ) =
      ((Over.mapPullbackAdj (X.ηU X.τ₀)).homEquiv _ _).symm g ≫ rmTwoTorsionι X := by
    rw [h_gbc.pointEquiv_apply, (Over.map _).map_comp, Category.assoc, h_nat, ← Category.assoc]
    erw [← (Over.mapPullbackAdj (X.ηU X.τ₀)).homEquiv_symm_apply]; rfl
  let inv_pt (w : {w : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU X.τ₀) // (2 : ℕ) • w = 0}) :
      𝟙_ (Over (Spec (.of ℂ))) ⟶ Gℂ :=
    ((Over.mapPullbackAdj (X.ηU X.τ₀)).homEquiv _ _)
      (Classical.choose (rmTwoTorsion_lift_exists X (h_gbc.pointEquiv w.1)
        (by rw [← map_nsmul, w.2, map_zero])))
  have h_inv_pt (w : {w : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU X.τ₀) // (2 : ℕ) • w = 0}) :
      inv_pt w ≫ ιℂ = w.1 := by
    apply h_gbc.pointEquiv.injective
    rw [h_aux]; dsimp only [inv_pt]; erw [Equiv.symm_apply_apply]
    exact Classical.choose_spec (rmTwoTorsion_lift_exists X (h_gbc.pointEquiv w.1)
      (by rw [← map_nsmul, w.2, map_zero]))
  let eqv : (𝟙_ (Over (Spec (.of ℂ))) ⟶ Gℂ) ≃
      {w : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU X.τ₀) // (2 : ℕ) • w = 0} :=
    { toFun z := ⟨z ≫ ιℂ, h_gbc.pointEquiv.injective <| by
        rw [map_nsmul, map_zero, h_aux, ← comp_nsmul, rmTwoTorsionι_two_smul X, AddMonObj.comp_zero]⟩
      invFun := inv_pt
      left_inv z := (cancel_mono ιℂ).1 (h_inv_pt _)
      right_inv w := Subtype.ext (h_inv_pt w) }
  rw [Nat.card_congr eqv, (X.u X.τ₀).card_torsion two_ne_zero]
  have h_dim : Module.finrank ℂ (RMComplexSpace F) = Module.finrank ℚ F := by
    simp only [RMComplexSpace, Module.finrank_pi]
    rw [NumberField.IsTotallyReal.finrank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
  rw [h_dim, mul_comm]

theorem rmTwoTorsion_isReduced_and_dense [IsNoetherianRing O]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    IsReduced (rmTwoTorsion X).carrier ∧
      ∃ (I : Type) (pts : I → (Spec (CommRingCat.of ℂ) ⟶ (rmTwoTorsion X).carrier)),
        IsDenseFamily pts ∧
          ∀ j : I, ∃ τ : HilbertHalfSpace F, pts j ≫ (rmTwoTorsion X).structureMap = X.ηU τ := by
  have : IsReduced X.U_ab.toScheme :=
    have : IsReduced C.scheme.left := C.isSeparatingFamily.1
    isReduced_of_isOpenImmersion X.U_ab.ι
  have h_et := rmTwoTorsion_baseChange_etale X
  have : Smooth (Limits.pullback.snd (rmTwoTorsion X).structureMap (X.ηU X.τ₀)) := inferInstance
  have h_fib_red := (Limits.pullback.snd (rmTwoTorsion X).structureMap (X.ηU X.τ₀)).isReduced_of_smooth
  refine ⟨isReduced_of_flat_of_isDense_fibre (rmTwoTorsion X).structureMap X.τ₀_dense h_fib_red, ?_⟩
  exact ⟨{ y : Spec (CommRingCat.of ℂ) ⟶ (rmTwoTorsion X).carrier //
      y ≫ (rmTwoTorsion X).structureMap = X.ηU X.τ₀ },
    Subtype.val, X.τ₀_dense.of_fibres _ (rmTwoTorsion X).structureMap.isOpenMap
      fun _ y hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun j ↦ ⟨X.τ₀, j.prop⟩⟩

end Lib.HilbertModularForms.Geometry.Engine
