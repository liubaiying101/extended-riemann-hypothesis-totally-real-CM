module

public import Lib.HilbertModularForms.Geometry.Engine.RMHomogFrob
public import Lib.HilbertModularForms.Geometry.Engine.RMLagrangianTheta
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMShiftedTwoTorsionAction
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

lemma xsh_Spec_map_powRingHom (R : CommRingCat.{0}) (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) :
    specMap (xshPowRingHom R p hR) =
      xshFrobenius (Spec R) p (by simpa using congr((Scheme.ΓSpecIso R).inv $hR)) := by
  let hSpecR : (p : Γ(Spec R, ⊤)) = 0 := by simpa using congr((Scheme.ΓSpecIso R).inv $hR)
  rw [← Spec.map_preimage (xshFrobenius (Spec R) p hSpecR)]
  refine congrArg Spec.map (CommRingCat.hom_ext <| RingHom.ext fun s ↦ ?_)
  have hnat := Scheme.ΓSpecIso_naturality (Spec.preimage (xshFrobenius (Spec R) p hSpecR))
  have hs := congrArg (fun φ : Γ(Spec R, ⊤) ⟶ R ↦ φ ((Scheme.ΓSpecIso R).inv s)) hnat
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, Spec.map_preimage] at hs
  have h_iso (x : R) : (Scheme.ΓSpecIso R).hom ((Scheme.ΓSpecIso R).inv x) = x :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).inv_hom_id x
  rw [show (xshFrobenius (Spec R) p hSpecR).appTop ((Scheme.ΓSpecIso R).inv s) =
      ((Scheme.ΓSpecIso R).inv s) ^ p from rfl, ← map_pow, h_iso s, h_iso (s ^ p)] at hs
  exact hs

lemma xsh_comp_absFrobenius {k : Type} {l : ℕ} [Field k] [CharP k l] [Fact l.Prime]
    {X : Over (Spec (.of k))} {B : CommRingCat} (t : Spec B ⟶ X.left) :
    t ≫ xshFrobenius X.left l (xsh_over_charP X) =
      specMap (xshPowRingHom B l (xsh_frob_natCast_eq_zero_of_over (t ≫ X.hom))) ≫ t := by
  have hB := xsh_frob_natCast_eq_zero_of_over (l := l) (t ≫ X.hom)
  rw [xsh_Spec_map_powRingHom B l hB]
  exact (xsh_frobenius_naturality _ _ t).symm

lemma xsh_picClass_pull_frob {k : Type} {l : ℕ} [Field k] [CharP k l] [Fact l.Prime]
    (X : Over (Spec (.of k))) {ι : Type} {L : LineBundle X.left ι} (hL : L.IsLinearSystem) :
    l • L.picClass = (L.pull (xshFrobenius X.left l (xsh_over_charP X))).picClass := by
  let Fr := xshFrobenius X.left l (xsh_over_charP X)
  have h_opens (a : ι) : (L.pull Fr).opens a = L.opens a := rfl
  refine (picClass_pow ..).symm.trans <| picClass_eq_of_le (fun a _ ↦ a)
    (fun a ↦ le_iInf fun _ ↦ (h_opens a).le) fun a b A t ht ↦ ?_
  have h_frob : L.transition a b A (t ≫ Fr) = L.transition a b A t ^ l := by
    rw [xsh_comp_absFrobenius t]
    exact hL.isRegularOn_transition a b _ t (h_opens a ▸ ht)
  simpa [LineBundle.pow] using h_frob


omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma isReduced_uSh
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    IsReduced Xsh.U_sh.toScheme := by
  have : IsReduced Csh.scheme.left := Csh.isSeparatingFamily.1
  exact isReduced_of_isOpenImmersion Xsh.U_sh.ι

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma isProjEmbedding_pi_rmShiftedLevelCoordBundle [IsNoetherianRing O]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO) :
    (LineBundle.pi (levelCoordBundle Csh)).IsProjEmbedding Csh.scheme.hom := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have : IsProper Csh.scheme.hom :=
    (rmShiftedLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO Csh).1
  exact isProjEmbedding_pi Csh.proj (fun _ ↦ isProjEmbedding_projSpace) Csh.hom_ext

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma isHomogeneousCoords_rmShiftedClosure_point
    (Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO)
    (p : HilbertHalfSpace F × RMTwoTorsionIndex P)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
    (levelCoordBundle Csh ω).IsHomogeneousCoords (Csh.point p).left
      (fun s ↦ rmShiftedThetaCoord P e n r p.1 p.2 s
        (rmLevelLift P e (r ^ i * (r * r * n)) p.1 ω)) := by
  rw [levelCoordBundle, IsHomogeneousCoords.pull_iff, ← Over.comp_left, Csh.point_comp_proj]
  exact (Classical.choose_spec (ProjSpace.exists_isHomogeneousCoords
    (v := fun s ↦ rmShiftedThetaCoord P e n r p.1 p.2 s
      (rmLevelLift P e (r ^ i * (r * r * n)) p.1 ω))
    (Spec.map (CommRingCat.ofHom ιO)) (Classical.choose_spec
      (exists_rmShiftedThetaCoord_ne_zero P he hn hr hr1 p.1 p.2
        (rmLevelLift P e (r ^ i * (r * r * n)) p.1 ω))).isUnit)).2

abbrev xshFiber (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {S : Scheme} (t : S ⟶ Xsh.U_sh.toScheme) : Over S :=
  (Over.pullback t).obj Xsh.A_U

abbrev xshToFamily (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {S : Scheme} (t : S ⟶ Xsh.U_sh.toScheme) :
    (Over.map t).obj (xshFiber Xsh t) ⟶ Xsh.A_U :=
  (Over.mapPullbackAdj t).counit.app Xsh.A_U

abbrev xshFiberBundle (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {S : Scheme} (t : S ⟶ Xsh.U_sh.toScheme) :
    LineBundle (xshFiber Xsh t).left (RMLevelIndex P e (r * r * n)) :=
  Xsh.N_U.pull (xshToFamily Xsh t).left

abbrev xshFiberSections (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {S : Scheme} (t : S ⟶ Xsh.U_sh.toScheme)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) : 𝟙_ (Over S) ⟶ xshFiber Xsh t :=
  (isGroupBaseChange_counit (O := 𝓞 F) t).pullSection (Xsh.σ ω)

def xshFiberMap (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {S' S : Scheme} {b : S' ⟶ S} {t' : S' ⟶ Xsh.U_sh.toScheme}
    {t : S ⟶ Xsh.U_sh.toScheme} (h : b ≫ t = t') :
    (Over.map b).obj (xshFiber Xsh t') ⟶ xshFiber Xsh t :=
  (isGroupBaseChange_counit (O := 𝓞 F) t).pointEquiv.symm
    (Over.homMk (xshToFamily Xsh t').left (by simp [h, pullback.condition]))

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xshFiberMap_comp_toFamily (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {S' S : Scheme} {b : S' ⟶ S} {t' : S' ⟶ Xsh.U_sh.toScheme}
    {t : S ⟶ Xsh.U_sh.toScheme} (h : b ≫ t = t') :
    (xshFiberMap Xsh h).left ≫ (xshToFamily Xsh t).left = (xshToFamily Xsh t').left :=
  congrArg CommaMorphism.left <| (isGroupBaseChange_counit (O := 𝓞 F) t).pointEquiv.apply_symm_apply
    (Over.homMk (U := (Over.map t).obj ((Over.map b).obj (xshFiber Xsh t'))) (V := Xsh.A_U)
      (xshToFamily Xsh t').left (by simp [h, pullback.condition]))

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xshFiberBundle_pull (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {S' S : Scheme} {b : S' ⟶ S} {t' : S' ⟶ Xsh.U_sh.toScheme}
    {t : S ⟶ Xsh.U_sh.toScheme} (h : b ≫ t = t') :
    (xshFiberBundle Xsh t).pull (xshFiberMap Xsh h).left = xshFiberBundle Xsh t' := by
  rw [← LineBundle.pull_comp, xshFiberMap_comp_toFamily Xsh h]

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xshFiber_smoothOfRelativeDimension
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) {S : Scheme} (t : S ⟶ Xsh.U_sh.toScheme) :
    SmoothOfRelativeDimension (Module.finrank ℚ F) (xshFiber Xsh t).hom :=
  (smoothOfRelativeDimension_isStableUnderBaseChange (Module.finrank ℚ F)).of_isPullback
    (isGroupBaseChange_counit (O := 𝓞 F) t).isPullback Xsh.relDim

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xshFiberMap_isGroupBaseChange (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {S' S : Scheme} {b : S' ⟶ S} {t' : S' ⟶ Xsh.U_sh.toScheme}
    {t : S ⟶ Xsh.U_sh.toScheme} (h : b ≫ t = t') :
    IsGroupBaseChange (R := 𝓞 F) b (xshFiberMap Xsh h) := by
  rcases h with rfl
  have ht := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) t
  have ht' := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (b ≫ t)
  have h_left := xshFiberMap_comp_toFamily Xsh (rfl : b ≫ t = b ≫ t)
  refine ⟨IsPullback.of_right (by simpa only [h_left] using ht'.isPullback)
    (xshFiberMap Xsh rfl).w ht.isPullback, fun {U} ↦ ?_⟩
  let eIso : (Over.map t).obj ((Over.map b).obj U) ≅ (Over.map (b ≫ t)).obj U :=
    Over.isoMk (Iso.refl _) (by simp)
  have h_eq (u : U ⟶ xshFiber Xsh (b ≫ t)) :
      ht.pointEquiv ((Over.map b).map u ≫ xshFiberMap Xsh rfl) = eIso.hom ≫ ht'.pointEquiv u := by
    apply OverMorphism.ext
    change u.left ≫ (xshFiberMap Xsh rfl).left ≫ (xshToFamily Xsh t).left =
      𝟙 _ ≫ u.left ≫ (xshToFamily Xsh (b ≫ t)).left
    rw [h_left, Category.id_comp]
  exact ⟨fun u v ↦ ht.pointEquiv.injective <| by
      simp only [h_eq, ht'.pointEquiv.map_add, comp_add, ht.pointEquiv.map_add],
    fun c u ↦ ht.pointEquiv.injective <| by
      simp only [h_eq, ht'.pointEquiv.map_smul, ModuleObj.comp_smul, ht.pointEquiv.map_smul]⟩

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xshFiberBundle_parallelogram (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {S : Scheme} (t : S ⟶ Xsh.U_sh.toScheme) : (xshFiberBundle Xsh t).picClass.ParallelogramLaw :=
  fun _ u v ↦ by
    have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) t
    simpa [hbc.atPoint_picClass_pull, LinearEquiv.map_add, map_sub, LinearEquiv.map_zero] using
      Xsh.parallelogram (hbc.pointEquiv u) (hbc.pointEquiv v)

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xsh_isIsogeny_nsmul (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {S : Scheme} (t : S ⟶ Xsh.U_sh.toScheme) {m : ℕ} (hm : m ≠ 0) :
    IsIsogeny (m • 𝟙 (xshFiber Xsh t)) := by
  have hisog := rmShiftedNSMulHom_isIsogeny Xsh hm
  have hto : (AbelianScheme.toOverHom (rmShiftedNSMulHom Xsh m)).left = (m • 𝟙 Xsh.A_U).left :=
    congrArg Over.Hom.left
      ((AbelianScheme.toOverHom_homMk _ _ _ :
          AbelianScheme.toOverHom (rmShiftedNSMulHom Xsh m) = (m : 𝓞 F) • 𝟙 Xsh.A_U).trans
        (Nat.cast_smul_eq_nsmul (𝓞 F) m (𝟙 Xsh.A_U)))
  have hfin : IsFinite (m • 𝟙 Xsh.A_U).left := hto ▸ hisog.isFinite
  have hfl : Flat (m • 𝟙 Xsh.A_U).left := hto ▸ hisog.flat
  have hsurj : Surjective (m • 𝟙 Xsh.A_U).left := hto ▸ hisog.surjective
  have ht := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) t
  have hcomm : (m • 𝟙 (xshFiber Xsh t)).left ≫ (xshToFamily Xsh t).left =
      (xshToFamily Xsh t).left ≫ (m • 𝟙 Xsh.A_U).left := by
    simpa using ht.nsmul_id_comp m
  have hpb_outer : IsPullback (xshToFamily Xsh t).left
      ((m • 𝟙 (xshFiber Xsh t)).left ≫ (xshFiber Xsh t).hom)
      ((m • 𝟙 Xsh.A_U).left ≫ Xsh.A_U.hom) t := by
    rw [Over.w, Over.w]
    exact ht.isPullback
  have hpb : IsPullback (xshToFamily Xsh t).left (m • 𝟙 (xshFiber Xsh t)).left
      (m • 𝟙 Xsh.A_U).left (xshToFamily Xsh t).left :=
    IsPullback.of_bot hpb_outer hcomm.symm ht.isPullback
  have : IsAdditive (m • 𝟙 (xshFiber Xsh t)) := isAdditive_of_universal (by simp [comp_nsmul, smul_add])
  have : IsFinite (m • 𝟙 (xshFiber Xsh t)).left := MorphismProperty.of_isPullback hpb hfin
  have : Flat (m • 𝟙 (xshFiber Xsh t)).left := MorphismProperty.of_isPullback hpb hfl
  have : Surjective (m • 𝟙 (xshFiber Xsh t)).left := MorphismProperty.of_isPullback hpb hsurj
  exact ⟨⟩

def xshDualLevelSections (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    RMLevelIndex P e (r * r * n) →+ (𝟙_ (Over Xsh.U_sh.toScheme) ⟶ Xsh.A_U) :=
  let hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  let hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  let ι_map := (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose
  AddMonoidHom.comp (AddMonoidHom.mk' Xsh.σ Xsh.σ_add) ι_map

abbrev xshExpPoint (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (p : HilbertHalfSpace F × RMTwoTorsionIndex P) (z : RMComplexSpace F) :
    (Over.map (Xsh.ηU p)).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ Xsh.A_U :=
  (isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p)).pointEquiv ((Xsh.u p).expMap z)

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xshExpPoint_isHomogeneousCoords (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (p : HilbertHalfSpace F × RMTwoTorsionIndex P) (z : RMComplexSpace F) :
    Xsh.N_U.IsHomogeneousCoords (xshExpPoint Xsh p z).left
      (fun k ↦ rmShiftedThetaCoord P e n r p.1 p.2 k z) := by
  have h := (Xsh.u_theta p).hasFieldCoords z
  rw [IsHomogeneousCoords.pull_iff, atGeneric_eq] at h
  rw [xshExpPoint, IsGroupBaseChange.pointEquiv_apply, Over.comp_left]; exact h

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xsh_toUnit_comp_sigma_rmLevelIndexMap
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (p : HilbertHalfSpace F × RMTwoTorsionIndex P) (l : RMLevelIndex P e (r * r * n)) :
    (toUnit (Over.mk (Xsh.ηU p)) ≫ Xsh.σ (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)) l)).left =
      (xshExpPoint Xsh p (rmLevelLift P e (r * r * n) p.1 l)).left := by
  have hM0 : r ^ i * (r * r * n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero i hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have hsub : rmLevelLift P e (r ^ i * (r * r * n)) p.1
        (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)) l) -
      rmLevelLift P e (r * r * n) p.1 l ∈ (Xsh.u p).lattice :=
    (Xsh.u_lattice p).symm ▸ rmLevelLift_rmLevelIndexMap_sub_mem P e (dvd_mul_left _ _) hM0 p.1 l
  have hexp : (Xsh.u p).expMap (rmLevelLift P e (r ^ i * (r * r * n)) p.1
        (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)) l)) =
      (Xsh.u p).expMap (rmLevelLift P e (r * r * n) p.1 l) := by
    rw [← sub_eq_zero, ← map_sub]; exact ((Xsh.u p).eq_zero_iff _).1 hsub
  exact congrArg (fun f : Over.mk (Xsh.ηU p) ⟶ Xsh.A_U ↦ f.left)
    ((Xsh.σ_at _ p).trans (congrArg _ hexp))

include he hn hr in
omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma rmShiftedThetaCoord_eval_shift_unit
    (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P)
    (s : RMLevelIndex P e (r * r * n)) (sg : ℤˣ) (z : RMComplexSpace F) :
    ∃ u : ℂ, IsUnit u ∧ ∀ k : RMLevelIndex P e (r * r * n),
      rmShiftedThetaCoord P e n r τ δ k ((sg : ℤ) • z + rmLevelLift P e (r * r * n) τ s) =
        u * (rmLevelBicharacterVal P e n r s k *
          rmShiftedThetaCoord P e n r τ δ ((sg : ℤ) • (s + k)) z) := by
  let N := r * r * n; let B := rmAutomorphyForm e N τ
  let a := rmTwoTorsionLift P τ δ; let ls := rmLevelLift P e N τ s
  have h_lvl (w : RMComplexSpace F) (ηε : ℤˣ) :
      ∃ u₀ : ℂ, IsUnit u₀ ∧ ∀ k : RMLevelIndex P e N,
        rmLevelThetaCoord P e n r τ k ((ηε : ℤ) • w + ls) =
          u₀ * (rmLevelBicharacterVal P e n r s k *
            rmLevelThetaCoord P e n r τ ((ηε : ℤ) • (s + k)) w) := by
    let u₀ : ℂ := Complex.exp (B ls ((ηε : ℤ) • w) + B ls ls / 2) * rmRescaledMult P e n r τ ls
    refine ⟨u₀, IsUnit.mk0 u₀ (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (Complex.exp_ne_zero _))),
      fun k ↦ ?_⟩
    have hshift := congrFun (rmLevelThetaCoord_thetaShift P he hn hr τ s k) ((ηε : ℤ) • w)
    rw [thetaShift_apply_apply, Pi.smul_apply, smul_eq_mul,
      ← rmLevelBicharacterVal_eq_riemannForm P he hn hr τ s k] at hshift
    have hpar : rmLevelThetaCoord P e n r τ (s + k) ((ηε : ℤ) • w) =
        rmLevelThetaCoord P e n r τ ((ηε : ℤ) • (s + k)) w := by
      rcases Int.units_eq_one_or ηε with rfl | rfl
      · simp
      · simp only [Units.val_neg, Units.val_one, neg_smul, one_smul,
          rmLevelThetaCoord_neg_arg P he hn hr τ]
    rw [hpar] at hshift
    have hexp : Complex.exp (B ls ((ηε : ℤ) • w) + B ls ls / 2) *
        Complex.exp (-(B ls ((ηε : ℤ) • w) + B ls ls / 2)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc rmLevelThetaCoord P e n r τ k ((ηε : ℤ) • w + ls)
        = Complex.exp (B ls ((ηε : ℤ) • w) + B ls ls / 2) *
            (Complex.exp (-(B ls ((ηε : ℤ) • w) + B ls ls / 2)) *
              rmLevelThetaCoord P e n r τ k ((ηε : ℤ) • w + ls)) := by
            rw [← mul_assoc, hexp, one_mul]
      _ = u₀ * (rmLevelBicharacterVal P e n r s k *
            rmLevelThetaCoord P e n r τ ((ηε : ℤ) • (s + k)) w) := by
            rw [hshift]; dsimp only [u₀]; ring
  rcases Int.units_eq_one_or sg with rfl | rfl
  · obtain ⟨u₀, hu₀, h_eq⟩ := h_lvl (z + a) 1
    let c : ℂ := Complex.exp (-B a (z + ls) + B a z) * u₀
    refine ⟨c, ((Complex.exp_ne_zero _).isUnit).mul hu₀, fun k ↦ ?_⟩
    simp only [Units.val_one, one_zsmul, rmShiftedThetaCoord]
    simp only [Units.val_one, one_zsmul] at h_eq
    rw [show z + ls + a = z + a + ls by abel, h_eq k]
    calc Complex.exp (-B a (z + ls)) * (u₀ * (rmLevelBicharacterVal P e n r s k *
            rmLevelThetaCoord P e n r τ (s + k) (z + a)))
        = (Complex.exp (-B a (z + ls) + B a z) * Complex.exp (-B a z)) *
            (u₀ * (rmLevelBicharacterVal P e n r s k *
              rmLevelThetaCoord P e n r τ (s + k) (z + a))) := by
            rw [← Complex.exp_add]; congr 2; ring
      _ = _ := by dsimp [c]; ring
  · obtain ⟨u₀, hu₀, h_eq⟩ := h_lvl (z + a) (-1)
    let l₀ := (2 : ℕ) • a
    have hl₀ : l₀ ∈ rmLattice P τ := two_smul_rmTwoTorsionLift_mem P τ δ
    let c_lat : ℂ := rmMultiplier e N τ l₀ * Complex.exp (B l₀ (-(z + a) + ls) + B l₀ l₀ / 2)
    let c : ℂ := Complex.exp (-B a (-z + ls) + B a z) * c_lat * u₀
    refine ⟨c, (((Complex.exp_ne_zero _).isUnit).mul
      ((by simp [c_lat, rmMultiplier] : c_lat ≠ 0).isUnit)).mul hu₀, fun k ↦ ?_⟩
    have hlat := (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ k).2 l₀ hl₀ (-(z + a) + ls)
    have hsum : -z + ls + a = -(z + a) + ls + l₀ := by dsimp [l₀]; rw [two_smul]; abel
    simp only [Units.val_neg, Units.val_one, neg_smul, one_zsmul, rmShiftedThetaCoord]
    rw [hsum, hlat]
    have h_eqk := h_eq k
    simp only [Units.val_neg, Units.val_one, neg_smul, one_zsmul] at h_eqk
    rw [h_eqk]
    calc Complex.exp (-B a (-z + ls)) *
          (rmMultiplier e N τ l₀ * Complex.exp (B l₀ (-(z + a) + ls) + B l₀ l₀ / 2) *
            (u₀ * (rmLevelBicharacterVal P e n r s k *
              rmLevelThetaCoord P e n r τ (-(s + k)) (z + a))))
        = (Complex.exp (-B a (-z + ls) + B a z) * Complex.exp (-B a z)) *
            (c_lat * (u₀ * (rmLevelBicharacterVal P e n r s k *
              rmLevelThetaCoord P e n r τ (-(s + k)) (z + a)))) := by
            rw [← Complex.exp_add]; congr 2; ring
      _ = _ := by dsimp [c, c_lat]; ring


end Lib.HilbertModularForms.Geometry.Engine
