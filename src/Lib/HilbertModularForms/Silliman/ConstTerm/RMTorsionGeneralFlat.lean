module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Geometry.Engine.RMTorsionTwoFlat
import Lib.HilbertModularForms.Geometry.Engine.RMTorsionTwoFlatAux
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# General `m`-Torsion `A_U[m]` (`m ≠ 0`, Even and Odd) and `𝓞_F`-Action

Generalizes `RMTorsionTwoFlat.lean` from `m = 2` to every nonzero `m : ℕ` (covering both even and
odd `𝔫`):
1. `rmMTorsion X hm : FiniteFlatCommGroupScheme X.U_ab.toScheme`, canonical monomorphism
   `rmMTorsionι X hm : (rmMTorsion X hm).toOver ⟶ X.A_U`, `rmMTorsionι_nsmul`, and universal
   lifting `rmMTorsion_lift`.
2. `rmMTorsion_baseChange_etale_of_charZero`: over any `CharZero` field point `t : Spec K ⟶ X.U_ab`
   (including `X.ηU τ` over `ℂ` and the generic point `Spec K(Y)`), the base change of
   `rmMTorsion X hm` is finite étale.
3. `rmMTorsion_finrank`: constant fibre rank `m ^ (2 * [F : ℚ])`.
4. `rmMTorsion_isReduced_and_dense`: reducedness and dense complex torsion points.
5. `rmMTorsion_pointEquiv_of_charZero`: explicit bijection between `K`-points of the base-changed
   `m`-torsion and `m`-torsion `K`-points of `X.fiber t`.
6. `rmMTorsionAct X hm a`: canonical `𝓞_F`-endomorphism of `rmMTorsion X hm` compatible with
   `a • 𝟙 X.A_U` on `X.A_U`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section GeneralMTorsion

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

private lemma rmNSMulHom_toOverHom' (X : RMConcreteFamily P he hn hr hr1 i ιO C) (m : ℕ) :
    (AbelianScheme.toOverHom (rmNSMulHom X m) : X.A_U ⟶ X.A_U) = m • 𝟙 X.A_U := by
  have h : AbelianScheme.toOverHom (rmNSMulHom X m) =
      (((m : 𝓞 F) • 𝟙 X.A_U : X.A_U ⟶ X.A_U) :
        (rmAbelianScheme X).toOver ⟶ (rmAbelianScheme X).toOver) :=
    AbelianScheme.toOverHom_homMk (A := rmAbelianScheme X) (B := rmAbelianScheme X)
      ((m : 𝓞 F) • 𝟙 X.A_U) (IsAddMonHom.zero_hom ((m : 𝓞 F) • 𝟙 X.A_U))
      (IsAddMonHom.add_hom ((m : 𝓞 F) • 𝟙 X.A_U))
  exact h.trans (Nat.cast_smul_eq_nsmul (𝓞 F) m (𝟙 X.A_U))

private lemma rmNSMulHom_comp' (X : RMConcreteFamily P he hn hr hr1 i ιO C) (m : ℕ)
    {Y : Over X.U_ab.toScheme} (h : Y ⟶ X.A_U) :
    (h : Y ⟶ (rmAbelianScheme X).toOver) ≫ AbelianScheme.toOverHom (rmNSMulHom X m) = m • h := by
  have h1 : h ≫ (m • 𝟙 X.A_U) = m • h := by rw [comp_nsmul, Category.comp_id]
  exact (congrArg (fun k : X.A_U ⟶ X.A_U ↦ h ≫ k) (rmNSMulHom_toOverHom' X m)).trans h1

private lemma rmNSMulHom_kernel_eq' (X : RMConcreteFamily P he hn hr hr1 i ιO C) (m : ℕ)
    {Y : Over X.U_ab.toScheme} (h₁ : Y ⟶ (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X)
    (h₂ : Y ⟶ X.A_U) (heq : h₁.left = h₂.left) (hw : m • h₂ = 0) :
    h₁ ≫ (AbelianScheme.toGrpFunctor.map (rmNSMulHom X m)).hom.hom =
      toUnit Y ≫ MonObj.one := by
  have h_left : (h₁ ≫ (AbelianScheme.toGrpFunctor.map (rmNSMulHom X m)).hom.hom).left =
      (h₂ ≫ (m • 𝟙 X.A_U)).left := by
    rw [Over.comp_left, Over.comp_left, AbelianScheme.toGrpFunctor_map_hom_hom,
      show (AbelianScheme.toOverHom (rmNSMulHom X m)).left = (m • 𝟙 X.A_U).left from
        congrArg Over.Hom.left (rmNSMulHom_toOverHom' X m), heq]
    rfl
  have h_zero : h₂ ≫ (m • 𝟙 X.A_U) = toUnit Y ≫ (AddMonObj.zero : 𝟙_ _ ⟶ X.A_U) := by
    rw [comp_nsmul, Category.comp_id, hw]; exact (AddMonObj.comp_zero _).symm
  apply Over.OverMorphism.ext
  exact (h_left.trans (congrArg Over.Hom.left h_zero)).trans rfl

/-- The finite locally free `m`-torsion group scheme `A_U[m]` over `X.U_ab.toScheme` for ANY
`m ≠ 0` (even or odd). -/
def rmMTorsion (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0) :
    FiniteFlatCommGroupScheme X.U_ab.toScheme :=
  letI : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X :=
    rmAbelianScheme_isCommMonObj X
  letI := isFinite_rmNSMulHom X hm; letI := flat_rmNSMulHom X hm
  letI := locallyOfFinitePresentation_rmNSMulHom X hm
  FiniteFlatCommGroupScheme.ofKernel (AbelianScheme.toGrpFunctor.map (rmNSMulHom X m))

/-- Canonical monomorphism `A_U[m] ↪ A_U` over `X.U_ab.toScheme`. -/
def rmMTorsionι (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0) :
    (rmMTorsion X hm).toOver ⟶ X.A_U :=
  letI : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X :=
    rmAbelianScheme_isCommMonObj X
  letI := isFinite_rmNSMulHom X hm; letI := flat_rmNSMulHom X hm
  letI := locallyOfFinitePresentation_rmNSMulHom X hm
  (FiniteFlatCommGroupScheme.ofKernelι (AbelianScheme.toGrpFunctor.map (rmNSMulHom X m))).hom.hom

theorem mono_rmMTorsionι (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0) :
    Mono (rmMTorsionι X hm) := by
  let : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X :=
    rmAbelianScheme_isCommMonObj X
  let := isFinite_rmNSMulHom X hm; let := flat_rmNSMulHom X hm
  let := locallyOfFinitePresentation_rmNSMulHom X hm
  have : Mono (FiniteFlatCommGroupScheme.ofKernelι
      (AbelianScheme.toGrpFunctor.map (rmNSMulHom X m))) :=
    Limits.mono_of_isLimit_fork (FiniteFlatCommGroupScheme.isLimitOfKernelι _)
  exact (Grp.forget (Over X.U_ab.toScheme)).map_mono
    (FiniteFlatCommGroupScheme.ofKernelι (AbelianScheme.toGrpFunctor.map (rmNSMulHom X m)))

theorem rmMTorsionι_nsmul (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0) :
    m • rmMTorsionι X hm = 0 := by
  let : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X :=
    rmAbelianScheme_isCommMonObj X
  let := isFinite_rmNSMulHom X hm; let := flat_rmNSMulHom X hm
  let := locallyOfFinitePresentation_rmNSMulHom X hm
  let f := AbelianScheme.toGrpFunctor.map (rmNSMulHom X m)
  have h := congrArg (fun g ↦ g.hom.hom) (FiniteFlatCommGroupScheme.ofKernelι_comp f)
  rw [Grp.comp_hom_hom] at h
  change _ = toUnit (rmMTorsion X hm).toOver ≫ (AddMonObj.zero : 𝟙_ _ ⟶ X.A_U) at h
  have h_lhs : (FiniteFlatCommGroupScheme.ofKernelι f).hom.hom ≫ f.hom.hom =
      m • rmMTorsionι X hm := by
    change rmMTorsionι X hm ≫ f.hom.hom = _
    rw [AbelianScheme.toGrpFunctor_map_hom_hom]
    exact rmNSMulHom_comp' X m (rmMTorsionι X hm)
  exact h_lhs.symm.trans (h.trans (AddMonObj.comp_zero _))

/-- Universal lifting into `rmMTorsion X hm` for any `m`-torsion morphism `w : Y ⟶ X.A_U`. -/
theorem rmMTorsion_lift_exists (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0)
    {Y : Over X.U_ab.toScheme} (w : Y ⟶ X.A_U) (hw : m • w = 0) :
    ∃ u : Y ⟶ (rmMTorsion X hm).toOver, u ≫ rmMTorsionι X hm = w := by
  let : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X :=
    rmAbelianScheme_isCommMonObj X
  let := isFinite_rmNSMulHom X hm; let := flat_rmNSMulHom X hm
  let := locallyOfFinitePresentation_rmNSMulHom X hm
  let f := AbelianScheme.toGrpFunctor.map (rmNSMulHom X m)
  let e_ker := (FiniteFlatCommGroupScheme.isLimitOfKernelι f).conePointUniqueUpToIso
    (limit.isLimit (parallelPair f 0))
  have he_ker : e_ker.inv.hom.hom ≫ rmMTorsionι X hm = (Limits.kernel.ι f).hom.hom :=
    congrArg (fun g ↦ g.hom.hom)
      ((FiniteFlatCommGroupScheme.isLimitOfKernelι f).conePointUniqueUpToIso_inv_comp
        (limit.isLimit (parallelPair f 0)) .zero)
  let w' : Y ⟶ (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X := Over.homMk w.left w.w
  have hw' : w' ≫ f.hom.hom = toUnit Y ≫ MonObj.one :=
    rmNSMulHom_kernel_eq' X m w' w (by rfl) hw
  let u := TauCeti.GroupScheme.kernelLift (f := f) w' hw'
  refine ⟨u ≫ e_ker.inv.hom.hom, ?_⟩
  have h1 : (u ≫ e_ker.inv.hom.hom) ≫ rmMTorsionι X hm =
      u ≫ (e_ker.inv.hom.hom ≫ rmMTorsionι X hm) := Category.assoc _ _ _
  have h2 : u ≫ (e_ker.inv.hom.hom ≫ rmMTorsionι X hm) = u ≫ (Limits.kernel.ι f).hom.hom :=
    congrArg (fun k : (kernel f).X ⟶
      (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X ↦ u ≫ k) he_ker
  exact h1.trans (h2.trans ((TauCeti.GroupScheme.kernelLift_ι w' hw').trans
    (Over.OverMorphism.ext rfl)))

/-- Unique lifting into `rmMTorsion X hm` for any `m`-torsion morphism `w : Y ⟶ X.A_U`. -/
def rmMTorsionLift (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0)
    {Y : Over X.U_ab.toScheme} (w : Y ⟶ X.A_U) (hw : m • w = 0) :
    Y ⟶ (rmMTorsion X hm).toOver :=
  Classical.choose (rmMTorsion_lift_exists X hm w hw)

@[simp]
theorem rmMTorsionLift_comp (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0)
    {Y : Over X.U_ab.toScheme} (w : Y ⟶ X.A_U) (hw : m • w = 0) :
    rmMTorsionLift X hm w hw ≫ rmMTorsionι X hm = w :=
  Classical.choose_spec (rmMTorsion_lift_exists X hm w hw)

/-- Over ANY `CharZero` field point `t : Spec K ⟶ X.U_ab.toScheme`, the base change of
`rmMTorsion X hm` is étale (hence finite étale). -/
theorem rmMTorsion_baseChange_etale_of_charZero (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {m : ℕ} (hm : m ≠ 0) {K : Type} [Field K] [CharZero K]
    (t₀ : Spec (.of K) ⟶ X.U_ab.toScheme) :
    Etale (Limits.pullback.snd (rmMTorsion X hm).structureMap t₀) := by
  let G_K := (Over.pullback t₀).obj (rmMTorsion X hm).toOver
  have hpb := IsPullback.of_hasPullback (rmMTorsion X hm).structureMap t₀
  have : Flat G_K.hom := MorphismProperty.of_isPullback hpb (rmMTorsion X hm).flat
  have : LocallyOfFinitePresentation G_K.hom :=
    MorphismProperty.of_isPullback hpb (rmMTorsion X hm).locallyOfFinitePresentation
  have : FormallyUnramified G_K.hom := by
    refine FormallyUnramified.of_hom_ext G_K.hom fun R S φ hφ_surj hφ_sq g₁ g₂ hg_red hg_base ↦ ?_
    let t := g₁ ≫ G_K.hom; let ι_K := (Over.pullback t₀).map (rmMTorsionι X hm)
    have := mono_rmMTorsionι X hm; have : Mono ι_K := (Over.pullback _).map_mono _
    let x₁ : Over.mk t ⟶ G_K := Over.homMk g₁ rfl
    let x₂ : Over.mk t ⟶ G_K := Over.homMk g₂ hg_base.symm
    let y : Over.mk t ⟶ X.fiber t₀ := x₁ ≫ ι_K - x₂ ≫ ι_K
    have h_gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t₀
    have h_nat : (Over.map t₀).map ι_K ≫ X.toFamily t₀ =
        ((Over.mapPullbackAdj t₀).counit.app (rmMTorsion X hm).toOver) ≫ rmMTorsionι X hm :=
      (Over.mapPullbackAdj t₀).counit.naturality (rmMTorsionι X hm)
    have h_m_pt (x : Over.mk t ⟶ G_K) : m • (x ≫ ι_K) = 0 := h_gbc.pointEquiv.injective <| by
      rw [map_nsmul, map_zero, h_gbc.pointEquiv_apply, (Over.map _).map_comp, Category.assoc,
        h_nat, ← Category.assoc, ← comp_nsmul, rmMTorsionι_nsmul X hm, AddMonObj.comp_zero]
    have hy_m : m • y = 0 := by dsimp only [y]; rw [smul_sub, h_m_pt, h_m_pt, sub_self]
    have : New.IsSqZeroExt φ := ⟨hφ_surj, fun {a b} ha hb ↦ by
      have hab : a * b ∈ RingHom.ker φ.hom ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul ha hb
      rwa [hφ_sq] at hab⟩
    have hy_inf : New.IsInfinitesimal φ y := by
      rw [New.IsInfinitesimal, AddGrpObj.comp_sub, sub_eq_zero]
      apply Over.OverMorphism.ext; simp [x₁, x₂, reassoc_of% hg_red]
    have hm_unit : IsUnit ((m : ℕ) : R) := by
      simpa only [map_natCast] using (Nat.cast_ne_zero.mpr hm : (m : K) ≠ 0).isUnit.map
        (Scheme.Spec.preimage t).unop.hom
    have hy0 : y = 0 := (hy_inf.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero
      (rmConcreteFamily_fiber_smoothOfRelativeDimension X t₀) (toUnit _) m).1 hm_unit hy_m
    exact congrArg CommaMorphism.left ((cancel_mono ι_K).1 (sub_eq_zero.mp hy0))
  exact Etale.of_formallyUnramified_of_flat G_K.hom

/-- Over ANY scheme point `t₀ : S ⟶ X.U_ab.toScheme`, sections of the base-changed `m`-torsion
`A_U[m] ×_{U_ab} S` are canonically equivalent to `m`-torsion sections of `X.fiber t₀`. -/
def rmMTorsion_sectionEquiv (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0)
    {S : Scheme.{0}} (t₀ : S ⟶ X.U_ab.toScheme) :
    (𝟙_ (Over S) ⟶ (Over.pullback t₀).obj (rmMTorsion X hm).toOver) ≃
      {w : 𝟙_ (Over S) ⟶ X.fiber t₀ // m • w = 0} :=
  let G_S := (Over.pullback t₀).obj (rmMTorsion X hm).toOver
  let ι_S : G_S ⟶ X.fiber t₀ := (Over.pullback t₀).map (rmMTorsionι X hm)
  letI := mono_rmMTorsionι X hm
  letI : Mono ι_S := (Over.pullback _).map_mono _
  let h_gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t₀
  have h_nat : (Over.map t₀).map ι_S ≫ X.toFamily t₀ =
      ((Over.mapPullbackAdj t₀).counit.app (rmMTorsion X hm).toOver) ≫ rmMTorsionι X hm :=
    (Over.mapPullbackAdj t₀).counit.naturality (rmMTorsionι X hm)
  have h_aux (g : 𝟙_ (Over S) ⟶ G_S) : h_gbc.pointEquiv (g ≫ ι_S) =
      ((Over.mapPullbackAdj t₀).homEquiv _ _).symm g ≫ rmMTorsionι X hm := by
    rw [h_gbc.pointEquiv_apply, (Over.map _).map_comp, Category.assoc, h_nat, ← Category.assoc]
    erw [← (Over.mapPullbackAdj t₀).homEquiv_symm_apply]; rfl
  let inv_pt (w : {w : 𝟙_ (Over S) ⟶ X.fiber t₀ // m • w = 0}) : 𝟙_ (Over S) ⟶ G_S :=
    ((Over.mapPullbackAdj t₀).homEquiv _ _)
      (rmMTorsionLift X hm (h_gbc.pointEquiv w.1) (by rw [← map_nsmul, w.2, map_zero]))
  have h_inv_pt (w : {w : 𝟙_ (Over S) ⟶ X.fiber t₀ // m • w = 0}) : inv_pt w ≫ ι_S = w.1 := by
    apply h_gbc.pointEquiv.injective
    rw [h_aux]; dsimp only [inv_pt]; erw [Equiv.symm_apply_apply]
    exact rmMTorsionLift_comp X hm _ _
  { toFun := fun z ↦ ⟨z ≫ ι_S, h_gbc.pointEquiv.injective <| by
      rw [map_nsmul, map_zero, h_aux, ← comp_nsmul, rmMTorsionι_nsmul X hm, AddMonObj.comp_zero]⟩
    invFun := inv_pt
    left_inv := fun z ↦ (cancel_mono ι_S).1 (h_inv_pt _)
    right_inv := fun w ↦ Subtype.ext (h_inv_pt w) }

/-- Constant fibre rank of `rmMTorsion X hm` is `m ^ (2 * [F : ℚ])`. -/
theorem rmMTorsion_finrank (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0)
    (t : X.U_ab.toScheme) :
    (rmMTorsion X hm).structureMap.finrank t = m ^ (2 * Module.finrank ℚ F) := by
  have h_lc := (rmMTorsion X hm).structureMap.isLocallyConstant_finrank
  have h_dense : (rmMTorsion X hm).structureMap.finrank (X.ηU X.τ₀ (IsLocalRing.closedPoint ℂ)) =
      (rmMTorsion X hm).structureMap.finrank t := by
    obtain ⟨_, h_mem⟩ := X.τ₀_dense.exists_mem_open
      (h_lc.isOpen_fiber ((rmMTorsion X hm).structureMap.finrank t)) ⟨t, rfl⟩
    exact h_mem
  rw [← h_dense]
  let Gℂ := (Over.pullback (X.ηU X.τ₀)).obj (rmMTorsion X hm).toOver
  have := (rmMTorsion X hm).finite; have := (rmMTorsion X hm).flat
  have h_pb_fin : (rmMTorsion X hm).structureMap.finrank (X.ηU X.τ₀ (IsLocalRing.closedPoint ℂ)) =
      Gℂ.hom.finrank (IsLocalRing.closedPoint ℂ) :=
    (Scheme.Hom.finrank_pullback_snd (rmMTorsion X hm).structureMap (X.ηU X.τ₀) _).symm
  rw [h_pb_fin]
  have : IsFinite Gℂ.hom := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (rmMTorsion X hm).structureMap (X.ηU X.τ₀)) (rmMTorsion X hm).finite
  have : Etale Gℂ.hom := rmMTorsion_baseChange_etale_of_charZero X hm (X.ηU X.τ₀)
  rw [← natCard_eq_finrank_of_isFinite_of_etale_complex Gℂ.hom]
  change Nat.card (𝟙_ (Over (Spec (.of ℂ))) ⟶ Gℂ) = _
  rw [Nat.card_congr (rmMTorsion_sectionEquiv X hm (X.ηU X.τ₀)), (X.u X.τ₀).card_torsion hm]
  have h_dim : Module.finrank ℂ (RMComplexSpace F) = Module.finrank ℚ F := by
    simp only [RMComplexSpace, Module.finrank_pi]
    rw [NumberField.IsTotallyReal.finrank,
      NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
  rw [h_dim, mul_comm]

/-- `rmMTorsion X hm` is reduced with a dense family of complex points lying over `X.ηU τ`. -/
theorem rmMTorsion_isReduced_and_dense [IsNoetherianRing O]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0) :
    IsReduced (rmMTorsion X hm).carrier ∧
      ∃ (I : Type) (pts : I → (Spec (CommRingCat.of ℂ) ⟶ (rmMTorsion X hm).carrier)),
        IsDenseFamily pts ∧
          ∀ j : I, ∃ τ : HilbertHalfSpace F,
            pts j ≫ (rmMTorsion X hm).structureMap = X.ηU τ := by
  have : IsReduced X.U_ab.toScheme :=
    have : IsReduced C.scheme.left := C.isSeparatingFamily.1
    isReduced_of_isOpenImmersion X.U_ab.ι
  have h_et := rmMTorsion_baseChange_etale_of_charZero X hm (X.ηU X.τ₀)
  have : Smooth (Limits.pullback.snd (rmMTorsion X hm).structureMap (X.ηU X.τ₀)) := inferInstance
  have h_fib_red :=
    (Limits.pullback.snd (rmMTorsion X hm).structureMap (X.ηU X.τ₀)).isReduced_of_smooth
  refine ⟨isReduced_of_flat_of_isDense_fibre (rmMTorsion X hm).structureMap X.τ₀_dense h_fib_red,
    ?_⟩
  exact ⟨{ y : Spec (CommRingCat.of ℂ) ⟶ (rmMTorsion X hm).carrier //
      y ≫ (rmMTorsion X hm).structureMap = X.ηU X.τ₀ },
    Subtype.val, X.τ₀_dense.of_fibres _ (rmMTorsion X hm).structureMap.isOpenMap
      fun _ y hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun j ↦ ⟨X.τ₀, j.prop⟩⟩

/-- Canonical `𝓞_F`-endomorphism `a • -` on `rmMTorsion X hm` over `X.U_ab.toScheme`, characterized
uniquely by commuting with `rmMTorsionι X hm`. -/
def rmMTorsionAct (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0) (a : 𝓞 F) :
    (rmMTorsion X hm).toOver ⟶ (rmMTorsion X hm).toOver :=
  rmMTorsionLift X hm (a • rmMTorsionι X hm) (by
    rw [← Nat.cast_smul_eq_nsmul (𝓞 F), smul_comm, Nat.cast_smul_eq_nsmul (𝓞 F),
      rmMTorsionι_nsmul X hm, smul_zero])

@[simp]
theorem rmMTorsionAct_comp_ι (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0)
    (a : 𝓞 F) : rmMTorsionAct X hm a ≫ rmMTorsionι X hm = a • rmMTorsionι X hm :=
  rmMTorsionLift_comp X hm _ _

theorem rmMTorsionAct_one (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0) :
    rmMTorsionAct X hm 1 = 𝟙 _ := by
  have := mono_rmMTorsionι X hm
  exact (cancel_mono (rmMTorsionι X hm)).1 (by simp)

theorem rmMTorsionAct_mul (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0)
    (a b : 𝓞 F) : rmMTorsionAct X hm (a * b) = rmMTorsionAct X hm b ≫ rmMTorsionAct X hm a := by
  have := mono_rmMTorsionι X hm
  refine (cancel_mono (rmMTorsionι X hm)).1 ?_
  rw [rmMTorsionAct_comp_ι, Category.assoc, rmMTorsionAct_comp_ι, ModuleObj.comp_smul,
    rmMTorsionAct_comp_ι, mul_smul]

end GeneralMTorsion

end Lib.HilbertModularForms.Silliman.ConstTerm
