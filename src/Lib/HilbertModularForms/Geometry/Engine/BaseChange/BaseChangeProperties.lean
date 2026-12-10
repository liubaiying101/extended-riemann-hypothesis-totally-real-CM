module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugMinCompact
public import Lib.HilbertModularForms.Geometry.Engine.GRingMvPolyPadic
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactProps
public import Lib.HilbertModularForms.Geometry.Engine.RMKeyFormulaBridge
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
import Lib.HilbertModularForms.Geometry.Engine.GRingSurjective
import Lib.HilbertModularForms.Geometry.Engine.ProjSpaceSymBridge
import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactGRing
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Ext

/-!
# Base Change Properties of `rmMinCompactAug` (`IsProper`, `Flat`, `IsAmple`, `U_ab^{norm}`, `IsGRing`)

Ports and generalizes the `O_glob → O_unr` base-change infrastructure for `Y_{O_glob} := rmMinCompactAug X C_aug`:
- `flat_rmMinBase`: `Y_{O_glob} ⟶ Spec O_glob` is flat over any Dedekind domain `O_glob`;
- `isProper_baseChange_rmMinCompactAug` & `flat_baseChange_rmMinCompactAug` for `Y_{O_unr} ⟶ Spec O_unr`;
- `two_le_coheight_baseChange_rmMinCompactAug_boundary`: `codim(Y_{O_unr} \ U_{O_unr}) ≥ 2` for any flat `O_glob →+* O_unr`;
- `exists_finite_to_abelian_baseChange`: `IsFinite (q : U_{O_unr} ⟶ U_ab_unr)` with zero `[IsNormalScheme X.U_ab]`;
- `isAmple_baseChange_rmMinCompactAugThetaLine`: `p^* L_Y` is ample on `Y_{O_unr}`;
- `isGRing_stalk_baseChange_padic`: every stalk of `Y_{O_unr}` over a finite DVR `O_unr / ℤ_[p]` is a G-ring.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits MonoidalCategory NumberField Order Over
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.Ring
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange

section S2BaseChange

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
  {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O_glob : Type} [CommRing O_glob] [IsDedekindDomain O_glob]
  {ιO : O_glob →+* ℂ}
  {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- Structure morphism `rmMinCompactAug X C_aug ⟶ Spec O_glob`. -/
abbrev rmMinBase (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) :
    rmMinCompactAug X C_aug ⟶ Spec (.of O_glob) :=
  rmMinCompactAugBase X C_aug

/-- Canonical abelian open `ν_aug⁻¹(C0 \ cusps)` inside `rmMinCompactAug X C_aug`. -/
abbrev rmMinOpen (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) :
    (rmMinCompactAug X C_aug).Opens :=
  rmMinCompactAugOpen X C_aug

/-- Theta-null line bundle `L_Y` on `rmMinCompactAug X C_aug`. -/
abbrev rmMinThetaLine (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) :
    InvertibleSheaf (rmMinCompactAug X C_aug) :=
  rmMinCompactAugThetaLine X C_aug

private theorem stalk_Spec_dedekind_isDomain_and_valuationRing (O : Type) [CommRing O]
    [IsDedekindDomain O] (y : Spec (.of O)) :
    IsDomain ((Spec (.of O)).presheaf.stalk y) ∧ ValuationRing ((Spec (.of O)).presheaf.stalk y) := by
  let U : (Spec (.of O)).Opens := ⊤
  have hU : IsAffineOpen U := isAffineOpen_top (Spec (.of O))
  have hy : y ∈ U := trivial
  have hloc := hU.isLocalization_stalk ⟨y, hy⟩
  let R := Γ(Spec (.of O), U)
  let p := (hU.primeIdealOf ⟨y, hy⟩).asIdeal
  let eO : O ≃+* R := (Scheme.ΓSpecIso (.of O)).symm.commRingCatIsoToRingEquiv
  let pO : Ideal O := p.comap eO.toRingHom
  have hpO : pO.IsPrime := Ideal.IsPrime.comap _
  have heq : pO.primeCompl.map eO.toRingHom = p.primeCompl := by
    ext x
    refine ⟨fun ⟨a, ha, hax⟩ hx ↦ ha (by show eO.toRingHom a ∈ p; rw [hax]; exact hx),
      fun hx ↦ ⟨eO.symm x, fun h ↦ hx (by simpa [pO] using h), eO.apply_symm_apply x⟩⟩
  let _ := (Spec (.of O)).presheaf.algebra_section_stalk ⟨y, hy⟩
  let e_loc : Localization.AtPrime pO ≃+* ((Spec (.of O)).presheaf.stalk y) :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime pO)
      ((Spec (.of O)).presheaf.stalk y) eO heq
  have hdom_loc : IsDomain (Localization.AtPrime pO) :=
    IsLocalization.isDomain_localization pO.primeCompl_le_nonZeroDivisors
  have hval_loc : ValuationRing (Localization.AtPrime pO) := by
    by_cases hp0 : pO = ⊥
    · rw [ValuationRing.iff_dvd_total]
      refine ⟨fun a b ↦ ?_⟩
      by_cases ha : a = 0
      · exact Or.inr ⟨0, by simp [ha]⟩
      · rcases IsLocalization.mk'_surjective pO.primeCompl a with ⟨⟨r, s⟩, hsr⟩
        dsimp only at hsr
        have hr0 : r ≠ 0 := fun h0 ↦ ha (by rw [← hsr, h0, IsLocalization.mk'_zero])
        have hrp : r ∈ pO.primeCompl := fun hr ↦ hr0 (by simpa [hp0] using hr)
        have hu_r : IsUnit (algebraMap O (Localization.AtPrime pO) r) :=
          IsLocalization.map_units _ ⟨r, hrp⟩
        have hs_unit : IsUnit (IsLocalization.mk' (Localization.AtPrime pO) (1 : O) s) :=
          IsUnit.of_mul_eq_one (algebraMap O (Localization.AtPrime pO) s.1)
            ((IsLocalization.mk'_spec (Localization.AtPrime pO) (1 : O) s).trans (map_one _))
        have ha_unit : IsUnit a := by
          rw [← hsr, IsLocalization.mk'_eq_mul_mk'_one]
          exact hu_r.mul hs_unit
        exact Or.inl ha_unit.dvd
    · have : IsDiscreteValuationRing (Localization.AtPrime pO) :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O hp0 _
      exact inferInstance
  have hdom : IsDomain ((Spec (.of O)).presheaf.stalk y) :=
    e_loc.symm.toMulEquiv.isDomain (Localization.AtPrime pO)
  have hval : ValuationRing ((Spec (.of O)).presheaf.stalk y) := by
    rw [ValuationRing.iff_dvd_total]
    refine ⟨fun a b ↦ ?_⟩
    rcases (ValuationRing.iff_dvd_total.mp hval_loc).total (e_loc.symm a) (e_loc.symm b) with
        h | h
    · exact Or.inl (by simpa using map_dvd e_loc.toRingHom h)
    · exact Or.inr (by simpa using map_dvd e_loc.toRingHom h)
  exact ⟨hdom, hval⟩

/-- Over a Dedekind domain `O_glob`, `rmMinBase X C_aug : Y_glob ⟶ Spec O_glob` is flat. -/
theorem flat_rmMinBase (hιO : Function.Injective ιO)
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    Flat (rmMinBase X C_aug) := by
  have : AlgebraicGeometry.IsIntegral (rmMinCompactAug X C_aug) := isIntegral_rmMinCompactAug X C_aug
  have : IsDominant (rmMinBase X C_aug) := by
    have : IsDominant (rmMinCompactAugToNull X C_aug) := (rmAugMinCompactData X C_aug).isDominant_toLo
    have h_inj : IsDominant (Spec.map (CommRingCat.ofHom ιO)) :=
      ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
        (by simp [(RingHom.injective_iff_ker_eq_bot _).mp hιO])⟩
    let g0 := rmAugEtaU X C_aug X.τ₀ ≫ (rmAugOpenAbelianLocus X C_aug).ι ≫ (rmAugProjNull C_aug).left
    have h_comp : g0 ≫ C0.scheme.hom = Spec.map (CommRingCat.ofHom ιO) := by
      dsimp only [g0]
      rw [Category.assoc, Category.assoc, Over.w (rmAugProjNull C_aug),
        ← Category.assoc, rmAugEtaU_comp_ι, (C_aug.point X.τ₀).w]
      rfl
    have : IsDominant (g0 ≫ C0.scheme.hom) := by rw [h_comp]; exact h_inj
    have : IsDominant C0.scheme.hom := IsDominant.of_comp g0 C0.scheme.hom
    exact ⟨(IsDominant.denseRange (f := C0.scheme.hom)).comp
      (IsDominant.denseRange (f := rmMinCompactAugToNull X C_aug)) C0.scheme.hom.continuous⟩
  have h1 : ∀ y : Spec (.of O_glob), IsDomain ((Spec (.of O_glob)).presheaf.stalk y) := fun y ↦
    (stalk_Spec_dedekind_isDomain_and_valuationRing O_glob y).1
  have h2 : ∀ y : Spec (.of O_glob), ValuationRing ((Spec (.of O_glob)).presheaf.stalk y) := fun y ↦
    (stalk_Spec_dedekind_isDomain_and_valuationRing O_glob y).2
  exact AlgebraicGeometry.Scheme.Hom.flat_of_isDominant_of_valuationRing (rmMinBase X C_aug)

section BaseChangedScheme

variable {O_unr : Type} [CommRing O_unr] (φ : O_glob →+* O_unr)

/-- Base change `Y_{O_unr} := Y_{glob} ×_{Spec O_glob} Spec O_unr`. -/
abbrev rmMinCompactAugBaseChange (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : Scheme.{0} :=
  pullback (rmMinBase X C_aug) (Spec.map (CommRingCat.ofHom φ))

/-- Properness transfers from `Y_glob` to `Y_{O_unr}`. -/
theorem isProper_baseChange_rmMinCompactAug [IsUniversallyJapanese O_glob]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) :
    IsProper (pullback.snd (rmMinBase X C_aug) (Spec.map (CommRingCat.ofHom φ))) := by
  have : IsProper (rmMinBase X C_aug) := (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).2
  infer_instance

/-- Flatness transfers from `Y_glob ⟶ Spec O_glob` (`O_glob` Dedekind) to `Y_{O_unr} ⟶ Spec O_unr`. -/
theorem flat_baseChange_rmMinCompactAug (hιO : Function.Injective ιO)
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    Flat (pullback.snd (rmMinBase X C_aug) (Spec.map (CommRingCat.ofHom φ))) := by
  have : Flat (rmMinBase X C_aug) := flat_rmMinBase hιO X C_aug
  infer_instance

theorem flat_fst_baseChange_rmMinCompactAug (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hφ : φ.Flat) :
    Flat (pullback.fst (rmMinBase X C_aug) (Spec.map (CommRingCat.ofHom φ))) := by
  have : Flat (Spec.map (CommRingCat.ofHom φ)) := by
    rw [Flat.SpecMap_iff]
    exact hφ
  infer_instance

/-- Boundary codimension `2 ≤ Order.coheight x` transfers from `Y_glob` to `Y_{O_unr}` for any
flat `φ : O_glob →+* O_unr`. -/
theorem two_le_coheight_baseChange_rmMinCompactAug_boundary
    [IsUniversallyJapanese O_glob]
    (hιO : Function.Injective ιO) (hg : 2 ≤ Module.finrank ℚ F)
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug)
    (hφ : φ.Flat) :
    let p := pullback.fst (rmMinBase X C_aug) (Spec.map (CommRingCat.ofHom φ))
    ∀ x ∉ p ⁻¹ᵁ rmMinOpen X C_aug, 2 ≤ Order.coheight x := by
  intro p x hx
  have hp_flat : Flat p := flat_fst_baseChange_rmMinCompactAug φ X C_aug hφ
  have hp_gen : GeneralizingMap p := Flat.generalizingMap p
  have hle : Order.coheight (p x) ≤ Order.coheight x :=
    hp_gen.coheight_apply_le_coheight p.continuous x
  exact (two_le_coheight_rmMinCompactAug_boundary hιO hg X C_aug hA3 (not_not.mp hx)).trans hle

/-- Base-changed `U_ab^{norm}` has a finite morphism to `(X.U_ab)_{O_unr}` with zero
`[IsNormalScheme X.U_ab.toScheme]`. -/
theorem exists_finite_to_abelian_baseChange
    [IsUniversallyJapanese O_glob]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) :
    let p := pullback.fst (rmMinBase X C_aug) (Spec.map (CommRingCat.ofHom φ))
    let U_unr := p ⁻¹ᵁ rmMinOpen X C_aug
    let U_ab_unr := pullback (X.U_ab.ι ≫ C.scheme.hom) (Spec.map (CommRingCat.ofHom φ))
    ∃ q : U_unr.toScheme ⟶ U_ab_unr, IsFinite q := by
  intro p U_unr U_ab_unr
  obtain ⟨q0, hq0_fin, hq0_comp⟩ := exists_finite_to_abelian_of_rmMinCompactAug X C_aug hA3
  have h_ab_base : rmAugNullMapToC0 X C0 ≫ C0.scheme.hom = X.U_ab.ι ≫ C.scheme.hom := by
    rw [← Over.w (C0.proj ()), ← Category.assoc, rmAugNullMapToC0_comp_proj]
    exact rmAugNullMap_snd X
  have hq0_base : q0 ≫ X.U_ab.ι ≫ C.scheme.hom =
      (rmMinOpen X C_aug).ι ≫ rmMinBase X C_aug := by
    rw [← h_ab_base, ← Category.assoc, hq0_comp.1, Category.assoc]
  let toU : U_unr.toScheme ⟶ (rmMinOpen X C_aug).toScheme :=
    IsOpenImmersion.lift (rmMinOpen X C_aug).ι (U_unr.ι ≫ p)
      (fun _ ⟨y, hy⟩ ↦ hy ▸ ⟨⟨p y.1, y.2⟩, rfl⟩)
  have htoU : toU ≫ (rmMinOpen X C_aug).ι = U_unr.ι ≫ p :=
    IsOpenImmersion.lift_fac _ _ _
  let q : U_unr.toScheme ⟶ U_ab_unr :=
    pullback.lift (toU ≫ q0) (U_unr.ι ≫ pullback.snd _ _) (by
      rw [Category.assoc, hq0_base, ← Category.assoc, htoU, Category.assoc,
        pullback.condition, Category.assoc])
  let gCone (s : PullbackCone q0 (pullback.fst (X.U_ab.ι ≫ C.scheme.hom)
      (Spec.map (CommRingCat.ofHom φ)))) :
      s.pt ⟶ pullback (rmMinBase X C_aug) (Spec.map (CommRingCat.ofHom φ)) :=
    pullback.lift (s.fst ≫ (rmMinOpen X C_aug).ι) (s.snd ≫ pullback.snd _ _) (by
      rw [Category.assoc, ← hq0_base, ← Category.assoc, s.condition, Category.assoc,
        pullback.condition, Category.assoc])
  have hgCone_rng (s : PullbackCone q0 (pullback.fst (X.U_ab.ι ≫ C.scheme.hom)
      (Spec.map (CommRingCat.ofHom φ)))) :
      Set.range (gCone s) ⊆ U_unr.ι.opensRange :=
    fun _ ⟨x, hx_eq⟩ ↦ hx_eq ▸ ⟨⟨gCone s x, by
      change p (gCone s x) ∈ rmMinOpen X C_aug
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]
      exact (s.fst x).2⟩, rfl⟩
  let liftCone (s : PullbackCone q0 (pullback.fst (X.U_ab.ι ≫ C.scheme.hom)
      (Spec.map (CommRingCat.ofHom φ)))) : s.pt ⟶ U_unr.toScheme :=
    IsOpenImmersion.lift U_unr.ι (gCone s) (hgCone_rng s)
  have hliftCone (s : PullbackCone q0 (pullback.fst (X.U_ab.ι ≫ C.scheme.hom)
      (Spec.map (CommRingCat.ofHom φ)))) : liftCone s ≫ U_unr.ι = gCone s :=
    IsOpenImmersion.lift_fac U_unr.ι (gCone s) (hgCone_rng s)
  have hliftCone_fst (s : PullbackCone q0 (pullback.fst (X.U_ab.ι ≫ C.scheme.hom)
      (Spec.map (CommRingCat.ofHom φ)))) : liftCone s ≫ toU = s.fst := by
    rw [← cancel_mono (rmMinOpen X C_aug).ι, Category.assoc, htoU,
      ← Category.assoc, hliftCone, pullback.lift_fst]
  have hq_pb : IsPullback toU q q0 (pullback.fst (X.U_ab.ι ≫ C.scheme.hom)
      (Spec.map (CommRingCat.ofHom φ))) := by
    refine ⟨⟨by simp [q]⟩, ⟨PullbackCone.IsLimit.mk _ liftCone hliftCone_fst (fun s ↦ ?_)
      (fun s m hm1 hm2 ↦ ?_)⟩⟩
    · apply pullback.hom_ext
      · simp only [q, Category.assoc, pullback.lift_fst]
        rw [← Category.assoc, hliftCone_fst, s.condition]
      · simp only [q, Category.assoc, pullback.lift_snd]
        rw [← Category.assoc, hliftCone, pullback.lift_snd]
    · rw [← cancel_mono U_unr.ι, hliftCone]
      apply pullback.hom_ext
      · rw [Category.assoc, ← htoU, ← Category.assoc, hm1, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd]
        have h_snd := congrArg (· ≫ pullback.snd _ _) hm2
        simpa [q, Category.assoc] using h_snd
  exact ⟨q, MorphismProperty.of_isPullback hq_pb hq0_fin⟩

/-- Ampleness of `p^* L_Y` on `Y_{O_unr}` transfers from `exists_projSpace_closedImmersion_rmMinCompactAug`. -/
theorem isAmple_baseChange_rmMinCompactAugThetaLine
    [IsUniversallyJapanese O_glob]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) :
    let p := pullback.fst (rmMinBase X C_aug) (Spec.map (CommRingCat.ofHom φ))
    (LineBundleClass.mk ((InvertibleSheaf.pullback p).obj (rmMinThetaLine X C_aug))).IsAmple := by
  intro p
  obtain ⟨T', _, d, hd, j, hj_cl, hj_snd, hLd, _⟩ :=
    exists_projSpace_closedImmersion_rmMinCompactAug X C_aug hA3
  let Y_unr := rmMinCompactAugBaseChange φ X C_aug
  let toBase_unr := pullback.snd (rmMinBase X C_aug) (Spec.map (CommRingCat.ofHom φ))
  let j_unr : Y_unr ⟶ New.ProjSpace T' ⨯ Spec (.of O_unr) :=
    Limits.prod.lift (p ≫ j ≫ Limits.prod.fst) toBase_unr
  have hj_pb : IsPullback j_unr p (Limits.prod.map (𝟙 _) (Spec.map (CommRingCat.ofHom φ))) j := by
    refine ⟨⟨Limits.prod.hom_ext (by simp [j_unr]) (by
      simp only [j_unr, toBase_unr, Category.assoc, Limits.prod.map_snd,
        Limits.prod.lift_snd_assoc]
      rw [← pullback.condition]; exact congrArg (p ≫ ·) hj_snd.symm)⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s ↦ pullback.lift s.snd (s.fst ≫ Limits.prod.snd) (by
        have h1 := congrArg (· ≫ Limits.prod.snd) s.condition
        simp only [Category.assoc, Limits.prod.map_snd] at h1
        change s.snd ≫ rmMinCompactAugToNull X C_aug ≫ C0.scheme.hom =
          (s.fst ≫ Limits.prod.snd) ≫ Spec.map (CommRingCat.ofHom φ)
        rw [← hj_snd, Category.assoc, ← h1]))
      (fun s ↦ Limits.prod.hom_ext (by
        have h1 := congrArg (· ≫ Limits.prod.fst) s.condition
        simpa [p, j_unr, Category.assoc, pullback.lift_fst_assoc] using h1.symm)
        (by
          simp only [j_unr, toBase_unr, Category.assoc, Limits.prod.lift_snd]
          exact pullback.lift_snd _ _ _))
      (fun s ↦ pullback.lift_fst _ _ _)
      (fun s m hm1 hm2 ↦ pullback.hom_ext (by simpa using hm2) (by
        have h1 := congrArg (· ≫ Limits.prod.snd) hm1
        simpa [j_unr, toBase_unr] using h1))⟩⟩
  have hj_unr_cl : IsClosedImmersion j_unr := MorphismProperty.of_isPullback hj_pb.flip hj_cl
  have heq : LineBundleClass.mk (TauCeti.tensorPow ((InvertibleSheaf.pullback p).obj
        (rmMinThetaLine X C_aug)) d) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (projSymImmersionExplicit O_unr T' j_unr)).obj
        ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O_unr (T' →₀ O_unr)) 1,
          inferInstance⟩) := by
    obtain ⟨hLd'⟩ := hLd
    obtain ⟨h_sym⟩ := pullback_projSymImmersionExplicit_twistingSheaf_iso O_unr T' j_unr
    have hpow : LineBundleClass.mk (TauCeti.tensorPow ((InvertibleSheaf.pullback p).obj
          (rmMinThetaLine X C_aug)) d) =
        LineBundleClass.mk ((InvertibleSheaf.pullback p).obj
          (TauCeti.tensorPow (rmMinThetaLine X C_aug) d)) :=
      LineBundleClass.mk_eq_mk_iff.mpr
        ⟨(InvertibleSheaf.nonempty_pullback_tensorPow_iso p (rmMinThetaLine X C_aug) d).some.symm⟩
    rw [hpow]
    have h1 : LineBundleClass.mk ((InvertibleSheaf.pullback p).obj
          (TauCeti.tensorPow (rmMinThetaLine X C_aug) d)) =
        LineBundleClass.mk ((InvertibleSheaf.pullback (p ≫ j ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne T')) := by
      rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff.mpr ⟨hLd'⟩]
      simp only [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
    have hcomp : p ≫ j ≫ Limits.prod.fst = j_unr ≫ Limits.prod.fst := by simp [j_unr]
    rw [h1, hcomp]
    exact LineBundleClass.mk_eq_mk_iff.mpr ⟨h_sym.symm⟩
  exact LineBundleClass.IsAmple.of_pow hd (by
    rw [← LineBundleClass.mk_tensorPow, heq]
    exact isAmple_pullback_twistingSheaf_of_closedImmersion O_unr (T' →₀ O_unr)
      (projSymImmersionExplicit O_unr T' j_unr))

/-- Every stalk of `Y_{O_unr}` over any finite DVR `O_unr / ℤ_[p]` is a G-ring. -/
theorem isGRing_stalk_baseChange_padic (p : ℕ) [Fact p.Prime]
    [IsUniversallyJapanese O_glob]
    [IsDomain O_unr] [IsDiscreteValuationRing O_unr] [IsAdicComplete (maximalIdeal O_unr) O_unr]
    [Algebra ℤ_[p] O_unr] [Module.Finite ℤ_[p] O_unr]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug)
    (x : rmMinCompactAugBaseChange φ X C_aug) :
    IsGRing ((rmMinCompactAugBaseChange φ X C_aug).presheaf.stalk x) := by
  have : IsGRing O_unr := isGRing_of_isCompleteDVR O_unr
  have : IsProper (pullback.snd (rmMinBase X C_aug) (Spec.map (CommRingCat.ofHom φ))) :=
    isProper_baseChange_rmMinCompactAug φ X C_aug hA3
  have : LocallyOfFiniteType
      (pullback.snd (rmMinBase X C_aug) (Spec.map (CommRingCat.ofHom φ))) :=
    inferInstance
  obtain ⟨U, hU, hxU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : (rmMinCompactAugBaseChange φ X C_aug).Opens))
      (TopologicalSpace.Opens.mem_top x)
  let toBase_unr := pullback.snd (rmMinBase X C_aug) (Spec.map (CommRingCat.ofHom φ))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : CommRingCat.of O_unr ⟶ Γ(rmMinCompactAugBaseChange φ X C_aug, U),
      Spec.map ψ = hU.fromSpec ≫ toBase_unr := Spec.map_surjective _
  have h_lft : LocallyOfFiniteType (Spec.map ψ) := by rw [hψ]; infer_instance
  have hψ_ft : ψ.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := ψ)).mp h_lft
  have : IsGRing Γ(rmMinCompactAugBaseChange φ X C_aug, U) := by
    let _ : Algebra O_unr Γ(rmMinCompactAugBaseChange φ X C_aug, U) := ψ.hom.toAlgebra
    have : Algebra.FiniteType O_unr Γ(rmMinCompactAugBaseChange φ X C_aug, U) :=
      RingHom.finiteType_algebraMap.mp hψ_ft
    exact isGRing_of_finiteType_of_mvPolynomial (isGRing_mvPolynomial_of_finite_padicInt p O_unr)
  let _ := (rmMinCompactAugBaseChange φ X C_aug).presheaf.algebra_section_stalk ⟨x, hxU⟩
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  exact IsGRing.of_isLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl

end BaseChangedScheme

end S2BaseChange

end Lib.HilbertModularForms.Geometry.Engine.BaseChange
