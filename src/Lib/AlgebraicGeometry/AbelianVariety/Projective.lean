module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import Lib.AlgebraicGeometry.AbelianVariety.AmpleProjective
import Lib.AlgebraicGeometry.AbelianVariety.RegularFactorial
import Lib.AlgebraicGeometry.AbelianVariety.Square
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-! # Projectivity of Abelian Varieties

Proves that every abelian variety over an algebraically closed field carries a symmetric ample
line bundle (`exists_isAmple_symm_of_abelianVariety`), is projective over the ground field
(`isProjectiveOver_of_abelianVariety`), and embeds into projective space via a symmetric very
ample line bundle satisfying the quadratic pullback law
(`exists_closedImmersion_proj_symm_of_abelianVariety`). -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Lib.AlgebraicGeometry.AbelianVariety

private lemma idealSheaf_vanishingIdeal_compl_one_mem {X : Scheme.{0}} (V₀ : X.Opens) :
    (1 : Γ(X, V₀)) ∈
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨(V₀ : Set X)ᶜ, V₀.isOpen.isClosed_compl⟩).sections V₀ := by
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨(V₀ : Set X)ᶜ, V₀.isOpen.isClosed_compl⟩
  refine I.mem_sections_of_forall_ideal_eq_span fun W hWV ↦ ?_
  rw [map_one, Ideal.span_singleton_one, Scheme.IdealSheafData.vanishingIdeal_ideal,
    Closeds.coe_mk, eq_top_iff]
  intro a _
  generalize_proofs hW
  rw [PrimeSpectrum.mem_vanishingIdeal]
  intro p hp
  exfalso
  apply hp
  apply hWV
  exact (Set.ext_iff.mp hW.range_fromSpec _).mp ⟨p, rfl⟩

private lemma notMem_basicOpen_of_mem_vanishingIdeal_compl {X : Scheme.{0}} (V₀ : X.Opens)
    {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hxU : x ∈ U) (hxV : x ∉ V₀)
    {f : Γ(X, U)}
    (hf : f ∈ (Scheme.IdealSheafData.vanishingIdeal
      ⟨(V₀ : Set X)ᶜ, V₀.isOpen.isClosed_compl⟩).ideal ⟨U, hU⟩) :
    x ∉ X.basicOpen f := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, Closeds.coe_mk,
    PrimeSpectrum.mem_vanishingIdeal] at hf
  have hx_mem : hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) = x :=
    hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  have hf_mem : f ∈ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hf (hU.primeIdealOf ⟨x, hxU⟩)
      (by change hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) ∈ (V₀ : Set X)ᶜ; rw [hx_mem]; exact hxV)
  intro hxb
  have hunit : IsUnit (X.presheaf.germ U x hxU f) := (X.mem_basicOpen f x hxU).mp hxb
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  have hmax : algebraMap Γ(X, U) (X.presheaf.stalk x) f ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal
      (hU.primeIdealOf ⟨x, hxU⟩).asIdeal (X.presheaf.stalk x)]
    exact Ideal.mem_map_of_mem _ hf_mem
  rw [X.presheaf.stalk_open_algebraMap (U := U) ⟨x, hxU⟩] at hmax
  exact (IsLocalRing.notMem_maximalIdeal.mpr hunit) hmax

private lemma exists_invertibleSheaf_nonvanishingLocus_eq_affineOpen
    {K : Type} [Field K] (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    {V₀ : A.toScheme.Opens} (hV₀ : IsAffineOpen V₀) (hne : Nonempty V₀) :
    ∃ (L₀ : InvertibleSheaf A.toScheme) (s₀ : Γ(L₀.obj, ⊤)),
      L₀.obj.nonvanishingLocus s₀ = V₀ := by
  let X := A.toScheme
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨(V₀ : Set X)ᶜ, V₀.isOpen.isClosed_compl⟩
  have hI : I.IsEffectiveCartier := isEffectiveCartier_compl_of_smooth A.toOver.hom hV₀ hne
  let M : InvertibleSheaf X := hI.toInvertibleSheaf
  let eI : M.obj ≅ I.sheaf :=
    eqToIso (Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj hI)
  let ι_M : M.obj ⟶ 𝟙_ X.Modules := eI.hom ≫ I.sheafι
  let L₀ : InvertibleSheaf X := InvertibleSheaf.dual M
  let eD : (ihom M.obj).obj (𝟙_ X.Modules) ≅ L₀.obj :=
    (eqToIso (InvertibleSheaf.dual_obj M)).symm
  let s₀' : 𝟙_ X.Modules ⟶ L₀.obj :=
    MonoidalClosed.curry ((ρ_ M.obj).hom ≫ ι_M) ≫ eD.hom
  let s₀ : Γ(L₀.obj, ⊤) := L₀.obj.unitHomEquivTop s₀'
  have hcomp : (ρ_ M.obj).inv ≫ (M.obj ◁ s₀') ≫ (InvertibleSheaf.evaluationDualIso M).hom =
      ι_M := by
    have hs₀ : s₀' ≫ eD.inv = MonoidalClosed.curry ((ρ_ M.obj).hom ≫ ι_M) := by
      dsimp only [s₀']
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have heq : (eqToIso (congrArg (M.obj ⊗ ·) (InvertibleSheaf.dual_obj M))).hom =
        M.obj ◁ eD.inv := by
      exact (eqToHom_map (tensorLeft M.obj) (InvertibleSheaf.dual_obj M)).symm
    rw [InvertibleSheaf.evaluationDualIso_hom, InvertibleSheaf.evaluationDualIsoSheaf_hom]
    calc (ρ_ M.obj).inv ≫ (M.obj ◁ s₀') ≫
          (eqToIso (congrArg (M.obj ⊗ ·) (InvertibleSheaf.dual_obj M))).hom ≫
          (ihom.ev M.obj).app (SheafOfModules.unit X.ringCatSheaf)
        = (ρ_ M.obj).inv ≫ ((M.obj ◁ s₀') ≫ (M.obj ◁ eD.inv)) ≫
            (ihom.ev M.obj).app (𝟙_ X.Modules) := by
          rw [heq]; rfl
      _ = (ρ_ M.obj).inv ≫ (M.obj ◁ (s₀' ≫ eD.inv)) ≫
            (ihom.ev M.obj).app (𝟙_ X.Modules) := by
          rw [← whiskerLeft_comp]
      _ = (ρ_ M.obj).inv ≫
            (M.obj ◁ MonoidalClosed.curry ((ρ_ M.obj).hom ≫ ι_M)) ≫
            (ihom.ev M.obj).app (𝟙_ X.Modules) := by rw [hs₀]
      _ = (ρ_ M.obj).inv ≫
            MonoidalClosed.uncurry (MonoidalClosed.curry ((ρ_ M.obj).hom ≫ ι_M)) := rfl
      _ = ι_M := by rw [MonoidalClosed.uncurry_curry, Iso.inv_hom_id_assoc]
  have hloc (U : X.Opens) (m : Γ(M.obj, U)) :
      X.basicOpen (ι_M.app U m) =
        M.obj.nonvanishingLocus m ⊓
          L₀.obj.nonvanishingLocus (L₀.obj.presheaf.map U.leTop.op s₀) := by
    let oneU : Γ(𝟙_ X.Modules, U) := (1 : Γ(X, U))
    have hsU : L₀.obj.presheaf.map U.leTop.op s₀ = s₀'.app U oneU := by
      have h := L₀.obj.unitHomEquivTop_symm_val_app s₀ U 1
      rw [one_smul] at h
      exact h.symm.trans (by dsimp [s₀]; erw [Equiv.symm_apply_apply]; rfl)
    have heval : (InvertibleSheaf.evaluationDualIso M).hom.app U
        (Scheme.Modules.tmulRight M.obj (L₀.obj.presheaf.map U.leTop.op s₀) m) =
        ι_M.app U m := by
      rw [hsU, ← Scheme.Modules.whiskerLeft_app_tmulRight,
        ← Scheme.Modules.rightUnitor_inv_app_eq_tmulRight]
      have h1 := congrArg (fun φ : M.obj ⟶ 𝟙_ X.Modules ↦ φ.app U m) hcomp
      simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using h1
    have hunit_loc : (𝟙_ X.Modules).nonvanishingLocus (ι_M.app U m) = X.basicOpen (ι_M.app U m) :=
      Scheme.Modules.nonvanishingLocus_unit (ι_M.app U m)
    rw [← hunit_loc, ← heval,
      Scheme.Modules.nonvanishingLocus_hom_app, Scheme.Modules.nonvanishingLocus_tmulRight]
  refine ⟨L₀, s₀, le_antisymm ?_ ?_⟩
  · intro x hx
    by_contra hxV
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    obtain ⟨m, hxm⟩ := Scheme.Modules.exists_mem_nonvanishingLocus_of_isAffineOpen M.obj hU hxU
    have hmem : x ∈ M.obj.nonvanishingLocus m ⊓
        L₀.obj.nonvanishingLocus (L₀.obj.presheaf.map U.leTop.op s₀) := by
      refine ⟨hxm, ?_⟩
      rw [Scheme.Modules.nonvanishingLocus_map]
      exact ⟨hxU, hx⟩
    rw [← hloc U m] at hmem
    have hf : ι_M.app U m ∈ I.ideal ⟨U, hU⟩ := by
      rw [← I.sections_eq_ideal ⟨U, hU⟩]
      exact I.sheafι_app_mem U (eI.hom.app U m)
    exact notMem_basicOpen_of_mem_vanishingIdeal_compl V₀ hU hxU hxV hf hmem
  · have h1 := idealSheaf_vanishingIdeal_compl_one_mem V₀
    let m : Γ(M.obj, V₀) := eI.inv.app V₀ (I.sectionMk (1 : Γ(X, V₀)) h1)
    have hιm : ι_M.app V₀ m = (1 : Γ(X, V₀)) := by
      dsimp only [ι_M, m]
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply (eI.inv.app V₀) (eI.hom.app V₀),
        ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id, Scheme.Modules.Hom.id_app]
      exact I.sheafι_app_sectionMk (1 : Γ(X, V₀)) h1
    have hV₀_le : V₀ ≤ M.obj.nonvanishingLocus m ⊓
        L₀.obj.nonvanishingLocus (L₀.obj.presheaf.map V₀.leTop.op s₀) := by
      rw [← hloc V₀ m, hιm, X.basicOpen_one]
    exact hV₀_le.trans (inf_le_right.trans (by
      rw [Scheme.Modules.nonvanishingLocus_map]; exact inf_le_right))

private lemma zeroPoint_inv_eq {K : Type} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    ι[A.toOver].left A.zeroPoint = A.zeroPoint := by
  have h : η[A.toOver] ≫ ι[A.toOver] = η[A.toOver] := GrpObj.one_inv (G := A.toOver)
  have h1 := congrArg (fun φ : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver ↦
    φ.left (by dsimp [Over.tensorUnit_left]; exact IsLocalRing.closedPoint K)) h
  rw [AbelianVariety.zeroPoint_def]
  exact h1

private lemma inv_left_inv_left {K : Type} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    ι[A.toOver].left ≫ ι[A.toOver].left = 𝟙 A.toScheme := by
  have h : ι[A.toOver] ≫ ι[A.toOver] = 𝟙 A.toOver := by
    simp
  rw [← Over.comp_left, h, Over.id_left]

private lemma inv_left_preimage_symm {K : Type} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) (V₀ : A.toScheme.Opens) :
    ι[A.toOver].left ⁻¹ᵁ (V₀ ⊓ (ι[A.toOver].left ⁻¹ᵁ V₀)) =
      V₀ ⊓ (ι[A.toOver].left ⁻¹ᵁ V₀) := by
  rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, inv_left_inv_left,
    Scheme.Hom.id_preimage, inf_comm]

private lemma isCommMonObj_mul_point {K : Type} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (x y : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    x * y = y * x := by
  calc x * y = lift x y ≫ μ[A.toOver] := rfl
    _ = lift x y ≫ (β_ A.toOver A.toOver).hom ≫ μ[A.toOver] := by
        rw [IsCommMonObj.mul_comm A.toOver]
    _ = (lift x y ≫ (β_ A.toOver A.toOver).hom) ≫ μ[A.toOver] := by rw [Category.assoc]
    _ = lift y x ≫ μ[A.toOver] := by
        congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
    _ = y * x := rfl

private lemma comp_leftTranslation_hom_unit {K : Type} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (f x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    f ≫ (TauCeti.leftTranslation x).hom = x * f := by
  rw [TauCeti.comp_leftTranslation_hom,
    Subsingleton.elim (toUnit (𝟙_ (Over (Spec (.of K))))) (𝟙 _), Category.id_comp]

private lemma isIso_leftTranslation_left {K : Type} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    IsIso (TauCeti.leftTranslation x).hom.left :=
  ⟨⟨(TauCeti.leftTranslation x).inv.left,
    by rw [← Over.comp_left, Iso.hom_inv_id, Over.id_left],
    by rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]⟩⟩

/-- Every abelian variety over an algebraically closed field carries a symmetric ample line
bundle. -/
theorem exists_isAmple_symm_of_abelianVariety {K : Type} [Field K] [IsAlgClosed K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    ∃ L : InvertibleSheaf A.toScheme, (LineBundleClass.mk L).IsAmple ∧
      LineBundleClass.pullback ι[A.toOver].left (LineBundleClass.mk L) =
        LineBundleClass.mk L := by
  let X := A.toScheme
  have : IsSeparated A.toOver.hom := inferInstance
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated A.toOver.hom
  obtain ⟨V₀, hV₀, hzV₀, -⟩ :=
    exists_isAffineOpen_mem_and_subset (Opens.mem_top A.zeroPoint)
  obtain ⟨L₀, s₀, hs₀⟩ :=
    exists_invertibleSheaf_nonvanishingLocus_eq_affineOpen A hV₀ ⟨⟨A.zeroPoint, hzV₀⟩⟩
  let invL₀ : InvertibleSheaf X := (InvertibleSheaf.pullback ι[A.toOver].left).obj L₀
  let L : InvertibleSheaf X := L₀ ⊗ invL₀
  let inv_s₀ : Γ(invL₀.obj, ⊤) := ι[A.toOver].left.pullbackSections L₀.obj ⊤ s₀
  let s : Γ(L.obj, ⊤) := Scheme.Modules.tmulRight L₀.obj inv_s₀ s₀
  let V : X.Opens := L.obj.nonvanishingLocus s
  have hV_eq : V = V₀ ⊓ (ι[A.toOver].left ⁻¹ᵁ V₀) := by
    change (L₀.obj ⊗ invL₀.obj).nonvanishingLocus
      (Scheme.Modules.tmulRight L₀.obj inv_s₀ s₀) = _
    rw [Scheme.Modules.nonvanishingLocus_tmulRight]
    change L₀.obj.nonvanishingLocus s₀ ⊓
      ((Scheme.Modules.pullback ι[A.toOver].left).obj L₀.obj).nonvanishingLocus
        (ι[A.toOver].left.pullbackSections L₀.obj ⊤ s₀) = _
    rw [Scheme.Hom.nonvanishingLocus_pullbackSections, hs₀]
  have hzV : A.zeroPoint ∈ V := by
    rw [hV_eq]
    exact ⟨hzV₀, by
      change ι[A.toOver].left A.zeroPoint ∈ V₀; rw [zeroPoint_inv_eq]; exact hzV₀⟩
  have hV_aff : IsAffineOpen V := by
    rw [hV_eq]
    have : IsIso ι[A.toOver].left := ⟨⟨ι[A.toOver].left, inv_left_inv_left A, inv_left_inv_left A⟩⟩
    exact hV₀.inf (hV₀.preimage ι[A.toOver].left)
  have hsymm : LineBundleClass.pullback ι[A.toOver].left (LineBundleClass.mk L) =
      LineBundleClass.mk L := by
    have hL : LineBundleClass.mk L =
        LineBundleClass.mk L₀ * LineBundleClass.pullback ι[A.toOver].left (LineBundleClass.mk L₀) := by
      simp [L, invL₀, LineBundleClass.mk_tensorObj, LineBundleClass.pullback_mk]
    rw [hL, LineBundleClass.pullback_mul, LineBundleClass.pullback_comp, inv_left_inv_left,
      LineBundleClass.pullback_id, mul_comm]
  refine ⟨L, (LineBundleClass.isAmple_pow_iff (k := 2) (by norm_num)).mp ?_, hsymm⟩
  have : CompactSpace X := A.compactSpace_toScheme
  rw [LineBundleClass.isAmple_iff_forall_isClosed_singleton]
  intro z hz
  let z_hom : Spec (.of K) ⟶ X := pointOfClosedPoint A.toOver.hom z hz
  have hz_comp : z_hom ≫ A.toOver.hom = 𝟙 _ := pointOfClosedPoint_comp A.toOver.hom z hz
  have hz_pt : z_hom (IsLocalRing.closedPoint K) = z :=
    pointOfClosedPoint_apply A.toOver.hom z hz _
  let zpt : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := Over.homMk z_hom hz_comp
  let U₁ : X.Opens := (TauCeti.leftTranslation zpt).hom.left ⁻¹ᵁ V
  let U₂ : X.Opens := (TauCeti.leftTranslation zpt⁻¹).hom.left ⁻¹ᵁ V
  have hU₁_ne : (U₁ : Set X).Nonempty := by
    refine ⟨(TauCeti.leftTranslation zpt).inv.left A.zeroPoint, ?_⟩
    change ((TauCeti.leftTranslation zpt).inv ≫ (TauCeti.leftTranslation zpt).hom).left
      A.zeroPoint ∈ V
    rw [Iso.inv_hom_id, Over.id_left]; exact hzV
  have hU₂_ne : (U₂ : Set X).Nonempty := by
    refine ⟨(TauCeti.leftTranslation zpt⁻¹).inv.left A.zeroPoint, ?_⟩
    change ((TauCeti.leftTranslation zpt⁻¹).inv ≫ (TauCeti.leftTranslation zpt⁻¹).hom).left
      A.zeroPoint ∈ V
    rw [Iso.inv_hom_id, Over.id_left]; exact hzV
  have hU_ne : ((U₁ ⊓ U₂ : X.Opens) : Set X).Nonempty :=
    (U₂.isOpen.dense hU₂_ne).inter_open_nonempty U₁ U₁.isOpen hU₁_ne
  obtain ⟨a_hom, ha_comp, ha_mem⟩ :=
    (U₁ ⊓ U₂).isOpen.isLocallyClosed.exists_rationalPoint_mem A.toOver.hom hU_ne
  let a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := Over.homMk a_hom ha_comp
  let pt : (𝟙_ (Over (Spec (.of K)))).left :=
    by dsimp [Over.tensorUnit_left]; exact IsLocalRing.closedPoint K
  have hzpt_pt : zpt.left pt = z := hz_pt
  have ha1 : z ∈ (TauCeti.leftTranslation a).hom.left ⁻¹ᵁ V := by
    have hcomp : zpt ≫ (TauCeti.leftTranslation a).hom = a ≫ (TauCeti.leftTranslation zpt).hom := by
      rw [comp_leftTranslation_hom_unit, comp_leftTranslation_hom_unit]
      exact isCommMonObj_mul_point A a zpt
    have hmem1 : (a ≫ (TauCeti.leftTranslation zpt).hom).left pt ∈ V := ha_mem.1
    rw [← hcomp, Over.comp_left, Scheme.Hom.comp_apply, hzpt_pt] at hmem1
    exact hmem1
  have ha2 : z ∈ (TauCeti.leftTranslation a⁻¹).hom.left ⁻¹ᵁ V := by
    have hcomp : zpt ≫ (TauCeti.leftTranslation a⁻¹).hom =
        (a ≫ (TauCeti.leftTranslation zpt⁻¹).hom) ≫ ι[A.toOver] := by
      rw [comp_leftTranslation_hom_unit, comp_leftTranslation_hom_unit]
      change a⁻¹ * zpt = (zpt⁻¹ * a)⁻¹
      rw [mul_inv_rev, inv_inv, isCommMonObj_mul_point A a⁻¹ zpt]
    have hmem2 : (a ≫ (TauCeti.leftTranslation zpt⁻¹).hom).left pt ∈ V := ha_mem.2
    have hmem2' : ((a ≫ (TauCeti.leftTranslation zpt⁻¹).hom) ≫ ι[A.toOver]).left pt ∈ V := by
      have hsym : ι[A.toOver].left ⁻¹ᵁ V = V := by rw [hV_eq]; exact inv_left_preimage_symm A V₀
      rw [Over.comp_left, Scheme.Hom.comp_apply]
      change (a ≫ (TauCeti.leftTranslation zpt⁻¹).hom).left pt ∈ ι[A.toOver].left ⁻¹ᵁ V
      rw [hsym]; exact hmem2
    rw [← hcomp, Over.comp_left, Scheme.Hom.comp_apply, hzpt_pt] at hmem2'
    exact hmem2'
  let M₁ := (InvertibleSheaf.pullback (TauCeti.leftTranslation a).hom.left).obj L
  let M₂ := (InvertibleSheaf.pullback (TauCeti.leftTranslation a⁻¹).hom.left).obj L
  let M := M₁ ⊗ M₂
  let ta : Γ(M₁.obj, ⊤) := (TauCeti.leftTranslation a).hom.left.pullbackSections L.obj ⊤ s
  let tai : Γ(M₂.obj, ⊤) := (TauCeti.leftTranslation a⁻¹).hom.left.pullbackSections L.obj ⊤ s
  let t : Γ(M.obj, ⊤) := Scheme.Modules.tmulRight M₁.obj tai ta
  have hM_class : LineBundleClass.mk M = (LineBundleClass.mk L ^ 2) ^ 1 := by
    rw [pow_one, show LineBundleClass.mk M = LineBundleClass.mk M₁ * LineBundleClass.mk M₂ from
      LineBundleClass.mk_tensorObj M₁ M₂]
    dsimp only [M₁, M₂]
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk]
    have hsq := theorem_of_the_square_leftTranslation A a a⁻¹ (LineBundleClass.mk L)
    rw [mul_inv_cancel, show (1 : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) = η[A.toOver] from rfl] at hsq
    conv_rhs at hsq => rw [TauCeti.leftTranslation_hom]
    rw [show (toUnit A.toOver ≫ η[A.toOver] : A.toOver ⟶ A.toOver) = 1 from rfl,
      _root_.one_mul, Over.id_left, LineBundleClass.pullback_id, ← sq] at hsq
    exact hsq
  have ht_loc : M.obj.nonvanishingLocus t =
      ((TauCeti.leftTranslation a).hom.left ⁻¹ᵁ V) ⊓
        ((TauCeti.leftTranslation a⁻¹).hom.left ⁻¹ᵁ V) := by
    change (M₁.obj ⊗ M₂.obj).nonvanishingLocus (Scheme.Modules.tmulRight M₁.obj tai ta) = _
    rw [Scheme.Modules.nonvanishingLocus_tmulRight]
    change ((Scheme.Modules.pullback (TauCeti.leftTranslation a).hom.left).obj L.obj).nonvanishingLocus
        ((TauCeti.leftTranslation a).hom.left.pullbackSections L.obj ⊤ s) ⊓
      ((Scheme.Modules.pullback (TauCeti.leftTranslation a⁻¹).hom.left).obj L.obj).nonvanishingLocus
        ((TauCeti.leftTranslation a⁻¹).hom.left.pullbackSections L.obj ⊤ s) = _
    rw [Scheme.Hom.nonvanishingLocus_pullbackSections,
      Scheme.Hom.nonvanishingLocus_pullbackSections]
  have := isIso_leftTranslation_left A a
  have := isIso_leftTranslation_left A a⁻¹
  refine ⟨1, Nat.one_pos, M, hM_class, t, ht_loc ▸ ⟨ha1, ha2⟩, ?_⟩
  rw [ht_loc]
  exact (hV_aff.preimage _).inf (hV_aff.preimage _)

/-- Every abelian variety over an algebraically closed field is projective over the ground field. -/
theorem isProjectiveOver_of_abelianVariety {K : Type} [Field K] [IsAlgClosed K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    A.toScheme.IsProjectiveOver K := by
  have : IsProper (A.toScheme ↘ Spec (CommRingCat.of K)) := A.isProper
  obtain ⟨L, hL, -⟩ := exists_isAmple_symm_of_abelianVariety A
  exact isProjectiveOver_of_exists_isAmple A.toScheme ⟨LineBundleClass.mk L, hL⟩

/-- An abelian variety over an algebraically closed field embeds into projective space as a
closed subscheme whose `𝒪(1)` pullback is symmetric and satisfies the quadratic pullback law. -/
theorem exists_closedImmersion_proj_symm_of_abelianVariety {K : Type} [Field K] [IsAlgClosed K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    ∃ (N : ℕ) (i : A.toScheme ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (N + 1) → K))),
      IsClosedImmersion i ∧ i.IsOver (Spec (CommRingCat.of K)) ∧
      let c := LineBundleClass.mk
        ⟨(Scheme.Modules.pullback i).obj (Proj.twistingSheaf _ 1), inferInstance⟩
      LineBundleClass.pullback ι[A.toOver].left c = c ∧
      ∀ m : ℕ, LineBundleClass.pullback (A.mulBy (m : ℤ)).hom.hom.hom.hom.left c = c ^ (m ^ 2) := by
  have : IsProper (A.toScheme ↘ Spec (CommRingCat.of K)) := A.isProper
  obtain ⟨L, hL, hsymm⟩ := exists_isAmple_symm_of_abelianVariety A
  obtain ⟨n, _, N, i, hi, hiOver, hpull⟩ :=
    exists_closedImmersion_proj_of_isAmple (K := K) A.toScheme L hL
  refine ⟨N, i, hi, hiOver, ?_⟩
  let c := LineBundleClass.mk
    ⟨(Scheme.Modules.pullback i).obj (Proj.twistingSheaf _ 1), inferInstance⟩
  have hc_eq : c = LineBundleClass.mk L ^ n := by
    rw [← hpull, LineBundleClass.pullback_mk]
    rfl
  have hc_symm : LineBundleClass.pullback ι[A.toOver].left c = c := by
    rw [hc_eq, LineBundleClass.pullback_pow, hsymm]
  exact ⟨hc_symm, fun m ↦ pullback_mulBy_nat_of_symm A c hc_symm m⟩

end Lib.AlgebraicGeometry.AbelianVariety
