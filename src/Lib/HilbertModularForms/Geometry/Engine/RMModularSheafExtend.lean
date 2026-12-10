module

public import Lib.HilbertModularForms.Geometry.Engine.HartogsExtension
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Modules.Restriction.Pushforward
import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Extending Modular Sheaves, Tensor-Power Isomorphisms, and Ampleness Across Codimension-`≥ 2` Cusps
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  MonoidalCategory Order TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Engine

section PushforwardInvertible

private lemma eqToIso_inv_ι {Y : Scheme.{0}} {A B : Y.Opens} (h : A = B) :
    (eqToIso (congrArg (fun O : Y.Opens ↦ (O : Scheme.{0})) h)).inv ≫ A.ι = B.ι := by subst h; simp

private lemma restrict_pushforward_iso_unit_of_trivial {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsNormalScheme Y] (U W : Y.Opens) (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ω : InvertibleSheaf U.toScheme)
    (eW : ((InvertibleSheaf.pullback (U.ι ⁻¹ᵁ W).ι).obj ω).obj ≅ 𝟙_ (U.ι ⁻¹ᵁ W).toScheme.Modules) :
    Nonempty (((Scheme.Modules.pushforward U.ι).obj ω.obj).restrict W.ι ≅ 𝟙_ W.toScheme.Modules) := by
  let WU := W ⊓ U; let iW := Y.homOfLE (inf_le_left : WU ≤ W); let jW := Y.homOfLE (inf_le_right : WU ≤ U); let V := U.ι ⁻¹ᵁ W
  have himg : U.ι ''ᵁ V = WU := by rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
  let eWU := (eqToIso (congrArg (fun O : Y.Opens ↦ (O : Scheme.{0})) himg)).symm ≪≫ (U.ι.isoImage V).symm
  have hjW : eWU.hom ≫ V.ι = jW := by
    rw [← cancel_mono U.ι, Category.assoc]
    calc eWU.hom ≫ (V.ι ≫ U.ι)
        = (eqToIso (congrArg (fun O : Y.Opens ↦ (O : Scheme.{0})) himg)).inv ≫ ((U.ι.isoImage V).inv ≫ V.ι ≫ U.ι) := by simp [eWU]
      _ = WU.ι := by rw [U.ι.isoImage_inv_ι V, eqToIso_inv_ι himg]
      _ = jW ≫ U.ι := (Y.homOfLE_ι inf_le_right).symm
  have := isIso_restrictFunctor_map_pushforwardRestriction_app (U := W) (V := U) (W := WU) inf_le_right le_rfl ω.obj
  let iso_ω : ω.obj.restrict jW ≅ (𝟙_ W.toScheme.Modules).restrict iW :=
    (restrictFunctorCongr hjW.symm).app ω.obj ≪≫ (restrictFunctorComp eWU.hom V.ι).app ω.obj ≪≫
      (restrictFunctor eWU.hom).mapIso ((restrictFunctorIsoPullback V.ι).app ω.obj ≪≫ eW) ≪≫ restrictUnitIso eWU.hom ≪≫ (restrictUnitIso iW).symm
  have hcodimW : ∀ x ∉ iW.opensRange, 2 ≤ Order.coheight x := fun x hx ↦ by
    rw [← coheight_eq_of_isOpenImmersion W.ι]
    exact hcodim (W.ι x) fun hmem ↦ hx (by rw [Scheme.opensRange_homOfLE]; exact ⟨(W.ι_apply x).symm ▸ x.2, hmem⟩)
  have : IsLocallyNoetherian W.toScheme := isLocallyNoetherian_of_isOpenImmersion W.ι
  have : IsNormalScheme W.toScheme := IsNormalScheme.opens W
  have := hartogs_isIso_restrictAdjunction_of_isInvertible (⟨𝟙_ W.toScheme.Modules, inferInstance⟩ : InvertibleSheaf W.toScheme) iW hcodimW
  exact ⟨asIso ((restrictFunctor W.ι).map ((pushforwardRestriction jW U.ι WU.ι (Y.homOfLE_ι inf_le_right)).app ω.obj)) ≪≫
    (restrictFunctor W.ι).mapIso ((pushforward WU.ι).mapIso iso_ω ≪≫
      (pushforwardCongr (Y.homOfLE_ι inf_le_left).symm).app _ ≪≫ (pushforwardComp iW W.ι).symm.app _) ≪≫
    (restrictFunctorAdjCounitIso W.ι).app ((pushforward iW).obj ((𝟙_ W.toScheme.Modules).restrict iW)) ≪≫
    (asIso ((restrictAdjunction iW).unit.app (𝟙_ W.toScheme.Modules))).symm⟩

section
variable {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y] (U : Y.Opens)
  (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ω : InvertibleSheaf U.toScheme)
  (htriv : ∀ c ∉ U, ∃ W : Y.Opens, c ∈ W ∧
    Nonempty (((InvertibleSheaf.pullback (U.ι ⁻¹ᵁ W).ι).obj ω).obj ≅ 𝟙_ (U.ι ⁻¹ᵁ W).toScheme.Modules))
include U hcodim ω htriv

/-- Pushforward of an invertible sheaf from a codimension-`≥ 2` open is invertible if locally trivial near the boundary. -/
theorem isInvertible_pushforward_of_locally_trivial_codimTwo :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y ((Scheme.Modules.pushforward U.ι).obj ω.obj) := by
  classical
  choose W hWmem hWtriv using fun c : {x : Y // x ∉ U} ↦ htriv c.1 c.2
  have hVcov : TopologicalSpace.IsOpenCover (fun i : Option {x : Y // x ∉ U} ↦ Option.elim i U W) :=
    TopologicalSpace.IsOpenCover.mk (top_unique fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr
      (by by_cases hy : y ∈ U; exact ⟨none, hy⟩; exact ⟨some ⟨y, hy⟩, hWmem ⟨y, hy⟩⟩))
  refine (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_forall_restrict (Y.openCoverOfIsOpenCover _ hVcov) _).2 ?_
  rintro (_ | c)
  · exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible U.toScheme).prop_of_iso ((restrictFunctorAdjCounitIso U.ι).app ω.obj).symm ω.property
  · obtain ⟨e⟩ := restrict_pushforward_iso_unit_of_trivial U (W c) hcodim ω (hWtriv c).some
    exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (W c).toScheme).prop_of_iso e.symm inferInstance

/-- The invertible sheaf on `Y` extending `ω` via `U.ι_*`. -/
def invertibleExtensionOfLocallyTrivial : InvertibleSheaf Y :=
  ⟨(Scheme.Modules.pushforward U.ι).obj ω.obj, isInvertible_pushforward_of_locally_trivial_codimTwo U hcodim ω htriv⟩

/-- Pulling back `invertibleExtensionOfLocallyTrivial` to `U` recovers `ω`. -/
theorem pullback_invertibleExtension_iso :
    Nonempty (((InvertibleSheaf.pullback U.ι).obj (invertibleExtensionOfLocallyTrivial U hcodim ω htriv)).obj ≅ ω.obj) :=
  ⟨((restrictFunctorIsoPullback U.ι).symm.app ((Scheme.Modules.pushforward U.ι).obj ω.obj)) ≪≫ (restrictFunctorAdjCounitIso U.ι).app ω.obj⟩

/-- Tensor powers of `invertibleExtensionOfLocallyTrivial` pull back to tensor powers of `ω`. -/
theorem tensorPow_invertibleExtension_iso (k : ℕ) :
    Nonempty (((InvertibleSheaf.pullback U.ι).obj
      (TauCeti.tensorPow (invertibleExtensionOfLocallyTrivial U hcodim ω htriv) k)).obj ≅ (TauCeti.tensorPow ω k).obj) :=
  ⟨(InvertibleSheaf.nonempty_pullback_tensorPow_iso U.ι (invertibleExtensionOfLocallyTrivial U hcodim ω htriv) k).some ≪≫
    (InvertibleSheaf.nonempty_tensorPow_obj_iso (pullback_invertibleExtension_iso U hcodim ω htriv) k).some⟩

/-- Restriction gives a `Γ(Y, ⊤)`-linear equivalence on global sections of tensor powers. -/
def globalSections_invertibleExtension_equiv (k : ℕ) :
    letI : Module Γ(Y, ⊤) Γ((TauCeti.tensorPow ω k).obj, ⊤) := Module.compHom _ U.ι.appTop.hom
    Γ((TauCeti.tensorPow (invertibleExtensionOfLocallyTrivial U hcodim ω htriv) k).obj, ⊤) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ω k).obj, ⊤) := by
  let L := TauCeti.tensorPow (invertibleExtensionOfLocallyTrivial U hcodim ω htriv) k
  let iso_eq := (L.obj.presheaf.mapIso (eqToIso (Scheme.Opens.ι_image_top U)).op) ≪≫ (L.obj.restrictAppIso U.ι ⊤).symm
  let iso_res := (restrictFunctorIsoPullback U.ι).app L.obj ≪≫ (tensorPow_invertibleExtension_iso U hcodim ω htriv k).some
  let e1 := AddEquiv.ofBijective (L.obj.presheaf.map U.leTop.op).hom (hartogs_sections_bijective_of_isInvertible L U hcodim)
  let e2 := AddEquiv.ofBijective iso_eq.hom.hom ((ConcreteCategory.isIso_iff_bijective iso_eq.hom).1 inferInstance)
  let e3 := AddEquiv.ofBijective (iso_res.hom.app ⊤).hom ((ConcreteCategory.isIso_iff_bijective (iso_res.hom.app ⊤)).1 inferInstance)
  letI : Module Γ(Y, ⊤) Γ((TauCeti.tensorPow ω k).obj, ⊤) := Module.compHom _ U.ι.appTop.hom
  refine { e1.trans (e2.trans e3) with map_smul' := fun r x ↦ ?_ }
  simp only [AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe, AddEquiv.trans_apply, RingHom.id_apply,
    e1, e2, e3, AddEquiv.ofBijective_apply, iso_eq, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, ConcreteCategory.comp_apply]
  rw [L.obj.map_smul, L.obj.map_smul]
  have hs := ConcreteCategory.congr_hom (L.obj.smul_restrictAppIso_inv U.ι ⊤
    (Y.presheaf.map (eqToHom (Scheme.Opens.ι_image_top U)).op (Y.presheaf.map U.leTop.op r)))
    (L.obj.presheaf.map (eqToHom (Scheme.Opens.ι_image_top U)).op (L.obj.presheaf.map U.leTop.op x))
  simp only [ConcreteCategory.comp_apply, Scheme.Modules.smul_apply] at hs
  change iso_res.hom.app ⊤ ((L.obj.restrictAppIso U.ι ⊤).inv _) = _
  rw [hs, iso_res.hom.app_smul]; congr 1
  simp only [Scheme.Opens.ι_appIso, Iso.refl_hom, ← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp, ← op_comp, Scheme.Opens.ι_appTop]
  rw [Subsingleton.elim (eqToHom (Scheme.Opens.ι_image_top U) ≫ U.leTop) (homOfLE le_top)]; rfl

end
end PushforwardInvertible

section CoprimeWeight

private lemma isoUnit_of_nonvanishingLocus_eq_top {Z : Scheme.{0}} (N : InvertibleSheaf Z)
    {s : Γ(N.obj, ⊤)} (hs : N.obj.nonvanishingLocus s = ⊤) : Nonempty (N.obj ≅ 𝟙_ Z.Modules) := by
  let f (V : Z.Opens) : Γ(Z, V) →+ Γ(N.obj, V) :=
    { toFun := fun r ↦ r • N.obj.presheaf.map V.leTop.op s, map_zero' := zero_smul _ _, map_add' := fun a b ↦ add_smul a b _ }
  let φ : SheafOfModules.unit Z.ringCatSheaf ⟶ N.obj := ⟨PresheafOfModules.homMk
    { app := fun V ↦ AddCommGrpCat.ofHom (f V.unop)
      naturality := fun {U V} i ↦ by
        cases U with | op U => cases V with | op V =>
        ext r
        have h1 := N.obj.map_smul i.unop (show Γ(Z, U) from r) (N.obj.presheaf.map U.leTop.op s)
        have h2 : N.obj.presheaf.map i.unop.op (N.obj.presheaf.map U.leTop.op s) = N.obj.presheaf.map V.leTop.op s := by
          rw [← ConcreteCategory.comp_apply, ← N.obj.presheaf.map_comp, ← op_comp, Subsingleton.elim (i.unop ≫ U.leTop) V.leTop]
        rw [h2] at h1; exact h1.symm }
    (fun V r x ↦ by
      cases V with | op V =>
      change ((show Γ(Z, V) from r) * (show Γ(Z, V) from x)) • N.obj.presheaf.map V.leTop.op s =
        (show Γ(Z, V) from r) • ((show Γ(Z, V) from x) • N.obj.presheaf.map V.leTop.op s)
      exact mul_smul _ _ _)⟩
  have : IsIso φ := Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun V ↦ (ConcreteCategory.isIso_iff_bijective _).2 <|
    (Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 ⊤)).mp (le_of_eq hs.symm) V V.leTop
  exact ⟨(asIso φ).symm⟩

/-- Isomorphism identifying `(ω^{⊗ k})^{⊗ M}` with the restriction of `(ℒ^{⊗ a})^{⊗ k}` to `U`. -/
def powTransportIso {Y : Scheme.{0}} (U : Y.Opens) (ω : InvertibleSheaf U.toScheme) (ℒ : InvertibleSheaf Y)
    (M a k : ℕ) (ePow : (TauCeti.tensorPow ω M).obj ≅ ((InvertibleSheaf.pullback U.ι).obj (TauCeti.tensorPow ℒ a)).obj) :
    (TauCeti.tensorPow (TauCeti.tensorPow ω k) M).obj ≅ ((TauCeti.tensorPow (TauCeti.tensorPow ℒ a) k).obj).restrict U.ι :=
  (LineBundleClass.mk_eq_mk_iff.mp (by simp [← pow_mul, mul_comm])).some ≪≫ (InvertibleSheaf.nonempty_tensorPow_obj_iso ⟨ePow⟩ k).some ≪≫
    (InvertibleSheaf.nonempty_pullback_tensorPow_iso U.ι (TauCeti.tensorPow ℒ a) k).some.symm ≪≫ (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app _

/-- Hartogs extension of `s^{⊗ M}` (transported along `ePow`) across a codimension-`≥ 2` complement. -/
def hartogsExtendPowSection {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (U : Y.Opens) (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ω : InvertibleSheaf U.toScheme) (ℒ : InvertibleSheaf Y) (M a k : ℕ)
    (ePow : (TauCeti.tensorPow ω M).obj ≅ ((InvertibleSheaf.pullback U.ι).obj (TauCeti.tensorPow ℒ a)).obj)
    (s : Γ((TauCeti.tensorPow ω k).obj, ⊤)) : Γ((TauCeti.tensorPow (TauCeti.tensorPow ℒ a) k).obj, ⊤) :=
  let ℒk := TauCeti.tensorPow (TauCeti.tensorPow ℒ a) k; let e0 := eqToIso (InvertibleSheaf.tensorPow_obj (TauCeti.tensorPow ω k) M).symm
  (hartogs_extend_section_unique ℒk U hcodim (ℒk.obj.presheaf.map (eqToHom (Scheme.Opens.ι_image_top U).symm).op
    ((ℒk.obj.restrictAppIso U.ι ⊤).hom ((powTransportIso U ω ℒ M a k ePow).hom.app ⊤ (e0.hom.app ⊤ (Scheme.Modules.tensorPowSection s M)))))).choose

/-- Preimage of the nonvanishing locus of `hartogsExtendPowSection` to `U` equals that of `s`. -/
theorem preimage_nonvanishingLocus_hartogsExtendPowSection {Y : Scheme.{0}}
    [IsLocallyNoetherian Y] [IsNormalScheme Y] (U : Y.Opens) (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x)
    (ω : InvertibleSheaf U.toScheme) (ℒ : InvertibleSheaf Y) {M : ℕ} (hM : 0 < M) (a k : ℕ)
    (ePow : (TauCeti.tensorPow ω M).obj ≅ ((InvertibleSheaf.pullback U.ι).obj (TauCeti.tensorPow ℒ a)).obj)
    (s : Γ((TauCeti.tensorPow ω k).obj, ⊤)) :
    U.ι ⁻¹ᵁ (TauCeti.tensorPow (TauCeti.tensorPow ℒ a) k).obj.nonvanishingLocus
      (hartogsExtendPowSection U hcodim ω ℒ M a k ePow s) = (TauCeti.tensorPow ω k).obj.nonvanishingLocus s := by
  let ℒk := TauCeti.tensorPow (TauCeti.tensorPow ℒ a) k
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y ℒk.obj := ℒk.property
  let iso := powTransportIso U ω ℒ M a k ePow
  let e0 := eqToIso (InvertibleSheaf.tensorPow_obj (TauCeti.tensorPow ω k) M).symm
  let sRes := iso.hom.app ⊤ (e0.hom.app ⊤ (Scheme.Modules.tensorPowSection s M))
  let sU := ℒk.obj.presheaf.map (eqToHom (Scheme.Opens.ι_image_top U).symm).op ((ℒk.obj.restrictAppIso U.ι ⊤).hom sRes)
  have hres_eq : (ℒk.obj.restrictAppIso U.ι ⊤).inv (ℒk.obj.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op
      (hartogsExtendPowSection U hcodim ω ℒ M a k ePow s)) = sRes := by
    have hfac : (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤) : U.ι ''ᵁ ⊤ ⟶ ⊤) = eqToHom (Scheme.Opens.ι_image_top U) ≫ U.leTop := Subsingleton.elim _ _
    dsimp only [hartogsExtendPowSection]
    rw [hfac, op_comp, ℒk.obj.presheaf.map_comp, ConcreteCategory.comp_apply, (hartogs_extend_section_unique ℒk U hcodim sU).choose_spec.1]
    dsimp [sU]; rw [← ConcreteCategory.comp_apply (ℒk.obj.presheaf.map _) (ℒk.obj.presheaf.map _), ← ℒk.obj.presheaf.map_comp,
      ← op_comp, eqToHom_trans, eqToHom_refl, op_id, ℒk.obj.presheaf.map_id, ConcreteCategory.id_apply, Iso.hom_inv_id_apply]
  have hloc := (@Scheme.Hom.nonvanishingLocus_restrictAppIso_inv _ _ U.ι inferInstance ℒk.obj ℒk.property ⊤
    (ℒk.obj.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op (hartogsExtendPowSection U hcodim ω ℒ M a k ePow s))).symm
  rw [hres_eq] at hloc
  refine (Eq.trans ?_ hloc).trans ?_
  · refine TopologicalSpace.Opens.ext (Set.ext fun x ↦ ?_)
    change U.ι x ∈ (TauCeti.tensorPow (TauCeti.tensorPow ℒ a) k).obj.nonvanishingLocus
        (hartogsExtendPowSection U hcodim ω ℒ M a k ePow s) ↔
      U.ι x ∈ @Scheme.Modules.nonvanishingLocus Y ℒk.obj ℒk.property _
        (ℒk.obj.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op (hartogsExtendPowSection U hcodim ω ℒ M a k ePow s))
    rw [Scheme.Modules.mem_nonvanishingLocus_iff, @Scheme.Modules.mem_nonvanishingLocus_iff Y ℒk.obj ℒk.property]
    have hximg : U.ι x ∈ U.ι ''ᵁ ⊤ := ⟨x, trivial, rfl⟩
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hximg, by rwa [TopCat.Presheaf.germ_res_apply]⟩,
      fun ⟨_, h⟩ ↦ ⟨trivial, by rwa [TopCat.Presheaf.germ_res_apply] at h⟩⟩
  · dsimp [sRes]
    rw [Scheme.Modules.nonvanishingLocus_hom_app iso, Scheme.Modules.nonvanishingLocus_hom_app e0, Scheme.Modules.nonvanishingLocus_tensorPowSection _ hM]

/-- Coprime-weight nonvanishing Hartogs sections yield a local trivialization of `ω` near `c ∉ U`. -/
theorem nonempty_iso_of_pow_iso_and_coprime_nonvanishing {Y : Scheme.{0}}
    [IsLocallyNoetherian Y] [IsNormalScheme Y] (U : Y.Opens) (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x)
    (ω : InvertibleSheaf U.toScheme) (ℒ : InvertibleSheaf Y) {M : ℕ} (hM : 0 < M) (a k : ℕ)
    (ePow : (TauCeti.tensorPow ω M).obj ≅ ((InvertibleSheaf.pullback U.ι).obj (TauCeti.tensorPow ℒ a)).obj)
    (c : Y) (_hcU : c ∉ U) (s₁ : Γ((TauCeti.tensorPow ω k).obj, ⊤)) (s₂ : Γ((TauCeti.tensorPow ω (k + 1)).obj, ⊤))
    (hc₁ : c ∈ (TauCeti.tensorPow (TauCeti.tensorPow ℒ a) k).obj.nonvanishingLocus (hartogsExtendPowSection U hcodim ω ℒ M a k ePow s₁))
    (hc₂ : c ∈ (TauCeti.tensorPow (TauCeti.tensorPow ℒ a) (k + 1)).obj.nonvanishingLocus (hartogsExtendPowSection U hcodim ω ℒ M a (k + 1) ePow s₂)) :
    ∃ W : Y.Opens, c ∈ W ∧ Nonempty (((InvertibleSheaf.pullback (U.ι ⁻¹ᵁ W).ι).obj ω).obj ≅ 𝟙_ (U.ι ⁻¹ᵁ W).toScheme.Modules) := by
  let W := (TauCeti.tensorPow (TauCeti.tensorPow ℒ a) k).obj.nonvanishingLocus (hartogsExtendPowSection U hcodim ω ℒ M a k ePow s₁) ⊓
    (TauCeti.tensorPow (TauCeti.tensorPow ℒ a) (k + 1)).obj.nonvanishingLocus (hartogsExtendPowSection U hcodim ω ℒ M a (k + 1) ePow s₂)
  refine ⟨W, ⟨hc₁, hc₂⟩, ?_⟩; let V := U.ι ⁻¹ᵁ W; let ωV := (InvertibleSheaf.pullback V.ι).obj ω
  have hmk_triv : ∀ r (s : Γ((TauCeti.tensorPow ω r).obj, ⊤)),
      V ≤ (TauCeti.tensorPow ω r).obj.nonvanishingLocus s → LineBundleClass.mk (TauCeti.tensorPow ωV r) = 1 := fun r s hrV ↦ by
    let Nr := (InvertibleSheaf.pullback V.ι).obj (TauCeti.tensorPow ω r)
    let eR := (Scheme.Modules.restrictFunctorIsoPullback V.ι).app (TauCeti.tensorPow ω r).obj
    let sr0 := (((TauCeti.tensorPow ω r).obj.restrictAppIso V.ι ⊤).inv ((TauCeti.tensorPow ω r).obj.presheaf.map (homOfLE le_top).op s))
    have hsr : Nr.obj.nonvanishingLocus (eR.hom.app ⊤ sr0) = ⊤ := by
      change ((Scheme.Modules.pullback V.ι).obj (TauCeti.tensorPow ω r).obj).nonvanishingLocus (eR.hom.app ⊤ sr0) = ⊤
      rw [Scheme.Modules.nonvanishingLocus_hom_app eR]; dsimp [sr0]
      rw [Scheme.Hom.nonvanishingLocus_restrictAppIso_inv, Scheme.Modules.nonvanishingLocus_map]
      exact top_unique fun x _ ↦ ⟨⟨x, trivial, rfl⟩, hrV x.2⟩
    obtain ⟨eN⟩ := isoUnit_of_nonvanishingLocus_eq_top Nr hsr
    obtain ⟨ep⟩ := InvertibleSheaf.nonempty_pullback_tensorPow_iso V.ι ω r
    rw [← LineBundleClass.mk_eq_mk_iff.mpr ⟨ep⟩, LineBundleClass.mk_eq_one_iff.mpr ⟨eN⟩]
  have h1 : LineBundleClass.mk ωV ^ k = 1 := by
    rw [← LineBundleClass.mk_tensorPow]
    exact hmk_triv k s₁ (preimage_nonvanishingLocus_hartogsExtendPowSection U hcodim ω ℒ hM a k ePow s₁ ▸ Scheme.Hom.preimage_mono U.ι inf_le_left)
  have h2 : LineBundleClass.mk ωV ^ (k + 1) = 1 := by
    rw [← LineBundleClass.mk_tensorPow]
    exact hmk_triv (k + 1) s₂ (preimage_nonvanishingLocus_hartogsExtendPowSection U hcodim ω ℒ hM a (k + 1) ePow s₂ ▸ Scheme.Hom.preimage_mono U.ι inf_le_right)
  rw [pow_succ, h1, one_mul] at h2; exact LineBundleClass.mk_eq_one_iff.mp h2

end CoprimeWeight

section AmpleExtension

/-- Extending `ω_Y^{⊗ m} ≅ ℒ^{⊗ d}` across codimension-`≥ 2` transfers ampleness and boundary triviality. -/
theorem isAmple_and_extend_pow_iso_of_codimTwo {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (U : Y.Opens) (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ω_Y ℒ : InvertibleSheaf Y) {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hU : Nonempty (((InvertibleSheaf.pullback U.ι).obj (TauCeti.tensorPow ω_Y m)).obj ≅
      ((InvertibleSheaf.pullback U.ι).obj (TauCeti.tensorPow ℒ d)).obj)) (hℒ : (LineBundleClass.mk ℒ).IsAmple) :
    Nonempty ((TauCeti.tensorPow ω_Y m).obj ≅ (TauCeti.tensorPow ℒ d).obj) ∧ (LineBundleClass.mk ω_Y).IsAmple ∧
      (∀ {Z : Scheme.{0}} (iBdry : Z ⟶ Y), Nonempty ((InvertibleSheaf.pullback iBdry).obj ℒ ≅ InvertibleSheaf.trivial Z) →
        Nonempty ((InvertibleSheaf.pullback iBdry).obj (TauCeti.tensorPow ω_Y m) ≅ InvertibleSheaf.trivial Z)) := by
  obtain ⟨eU⟩ := hU
  obtain ⟨eY⟩ := hartogs_extend_iso_invertible (TauCeti.tensorPow ω_Y m) (TauCeti.tensorPow ℒ d) U.ι
    (by simpa [Scheme.Opens.opensRange_ι] using hcodim)
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app _ ≪≫ eU ≪≫ ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app _).symm)
  have hmk : LineBundleClass.mk ω_Y ^ m = LineBundleClass.mk ℒ ^ d := by
    rw [← LineBundleClass.mk_tensorPow, ← LineBundleClass.mk_tensorPow]; exact LineBundleClass.mk_eq_mk_iff.mpr ⟨eY⟩
  refine ⟨⟨eY⟩, LineBundleClass.IsAmple.of_pow hm (hmk ▸ hℒ.pow hd), fun {Z} iBdry ⟨eBdry⟩ ↦ ?_⟩
  have hclass : LineBundleClass.mk ((InvertibleSheaf.pullback iBdry).obj (TauCeti.tensorPow ω_Y m)) = LineBundleClass.mk (InvertibleSheaf.trivial Z) := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorPow, hmk, LineBundleClass.pullback_pow,
      LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff.mpr ⟨((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z).ι.mapIso eBdry)⟩,
      LineBundleClass.mk_trivial, one_pow]
  exact ⟨ObjectProperty.isoMk _ (LineBundleClass.mk_eq_mk_iff.mp hclass).some⟩

end AmpleExtension

section SpecialFiberExtension

private lemma isUnit_of_notMem_height_one {A : Type*} [CommRing A] [IsNoetherianRing A] [IsDomain A]
    [IsIntegrallyClosed A] {f : A} (hf : f ≠ 0) (hP : ∀ P : Ideal A, P.IsPrime → P.height = 1 → f ∉ P) : IsUnit f := by
  have hS := TauCeti.satisfiesSerreS_two_of_forall_isIntegrallyClosed (TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed A)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp <| hS.mem_span_singleton_of_forall_height_eq_one
    (mem_nonZeroDivisors_of_ne_zero hf) fun P hPp hP1 ↦ ⟨f, hP P hPp hP1, by rw [mul_one]; exact Ideal.subset_span rfl⟩
  exact ⟨⟨f, r, mul_comm r f ▸ hr, hr⟩, rfl⟩

private lemma unique_codimOne_of_irreducible_specialFiber {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O]
    [Ring.DimensionLEOne O] {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsIntegral Y] (toBase : Y ⟶ Spec (.of O))
    (hη : toBase (genericPoint Y) ≠ IsLocalRing.closedPoint O) (hirr : IsIrreducible (toBase ⁻¹' {IsLocalRing.closedPoint O}))
    {ξ x : Y} (hξ1 : toBase ξ = IsLocalRing.closedPoint O) (hξc : Order.coheight ξ = 1)
    (hx1 : toBase x = IsLocalRing.closedPoint O) (hxc : Order.coheight x = 1) : x = ξ := by
  have hR := toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη
  obtain ⟨g, hg⟩ := QuasiSober.sober hirr ((isClosed_singleton_closedPoint O).preimage toBase.continuous)
  have hmax_ξ := (toBase.maximal_base_eq_closedPoint_iff hR hη).2 ⟨hξ1, hξc⟩
  have hmax_x := (toBase.maximal_base_eq_closedPoint_iff hR hη).2 ⟨hx1, hxc⟩
  exact (Inseparable.eq (inseparable_iff_specializes_and.mpr ⟨hmax_x.2 hg.mem (hg.specializes hx1), hg.specializes hx1⟩)).trans
    (Inseparable.eq (inseparable_iff_specializes_and.mpr ⟨hmax_ξ.2 hg.mem (hg.specializes hξ1), hg.specializes hξ1⟩)).symm

private lemma isUnit_germ_top_of_isUnit_germ {Y : Scheme.{0}} (V : Y.Opens) {x : Y} (hxV : x ∈ V)
    (fV : Γ(V.toScheme, ⊤)) (hu : IsUnit (V.toScheme.presheaf.germ ⊤ ⟨x, hxV⟩ trivial fV)) :
    IsUnit (Y.presheaf.germ V x hxV (V.topIso.hom fV)) := by
  let xV : V.toScheme := ⟨x, hxV⟩
  have hmap : (V.stalkIso xV).hom (V.toScheme.presheaf.germ ⊤ xV trivial fV) = Y.presheaf.germ V x hxV (V.topIso.hom fV) :=
    (ConcreteCategory.congr_hom (V.germ_stalkIso_hom xV trivial) fV).trans (TopCat.Presheaf.germ_res_apply Y.presheaf (eqToHom V.ι_image_top.symm) x hxV fV).symm
  exact hmap ▸ hu.map (V.stalkIso xV).hom.hom

private lemma isUnit_germ_of_isIso_stalk {V : Scheme.{0}} {fV : Γ(V, ⊤)} {xV : V}
    {φV : 𝟙_ V.Modules ⟶ 𝟙_ V.Modules} (hφV : φV = (𝟙_ V.Modules).globalSectionsSmul fV)
    (hiso : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat xV).map φV.mapPresheaf)) : IsUnit (V.presheaf.germ ⊤ xV trivial fV) := by
  have hsurj := (ConcreteCategory.bijective_of_isIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat xV).map φV.mapPresheaf)).2
  obtain ⟨a, ha⟩ := hsurj ((𝟙_ V.Modules).presheaf.germ ⊤ xV trivial (1 : Γ(V, ⊤)))
  rw [hφV] at ha; obtain ⟨W, hxW, r, rfl⟩ := (𝟙_ V.Modules).presheaf.exists_germ_eq a
  have hst := TopCat.Presheaf.stalkFunctor_map_germ_apply W xV hxW ((𝟙_ V.Modules).globalSectionsSmul fV).mapPresheaf r
  obtain ⟨W', hxW', k, k', hk⟩ := (𝟙_ V.Modules).presheaf.germ_eq xV hxW trivial _ _ (hst.symm.trans ha)
  change (𝟙_ V.Modules).presheaf.map k.op (((𝟙_ V.Modules).globalSectionsSmul fV).app W r) = (𝟙_ V.Modules).presheaf.map k'.op (1 : Γ(V, ⊤)) at hk
  rw [Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.smul_apply] at hk
  let r0 : Γ(V, W) := r
  have hk' : V.presheaf.map k.op (V.presheaf.map W.leTop.op fV * r0) = V.presheaf.map k'.op (1 : Γ(V, ⊤)) := hk
  rw [map_mul] at hk'; have hgk := congrArg (V.presheaf.germ W' xV hxW') hk'
  rw [map_mul] at hgk; simp only [TopCat.Presheaf.germ_res_apply] at hgk; rw [map_one] at hgk
  exact ⟨⟨_, V.presheaf.germ W xV hxW r0, hgk, by rw [mul_comm]; exact hgk⟩, rfl⟩

/-- A morphism of invertible sheaves on a normal integral scheme over a DVR that is an isomorphism
on the generic fiber and at the generic point `ξ` of an irreducible special fiber is an isomorphism. -/
theorem extend_iso_across_irreducible_specialFiber {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ_mem : ϖ ∈ IsLocalRing.maximalIdeal O) (hϖ_ne : ϖ ≠ 0)
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y] [IsIntegral Y]
    (toBase : Y ⟶ Spec (.of O)) (hη : toBase (genericPoint Y) ≠ IsLocalRing.closedPoint O)
    (hirr : IsIrreducible (toBase ⁻¹' {IsLocalRing.closedPoint O}))
    (ξ : Y) (hξ_mem : toBase ξ = IsLocalRing.closedPoint O) (hξ_codim : Order.coheight ξ = 1)
    (ℒ₁ ℒ₂ : InvertibleSheaf Y) (φ : ℒ₁.obj ⟶ ℒ₂.obj)
    (hgen : IsIso ((Scheme.Modules.restrictFunctor (Y.basicOpen (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))).ι).map φ))
    (hξ_iso : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat ξ).map φ.mapPresheaf)) : IsIso φ := by
  let D := Y.basicOpen (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))
  choose V hVaff hyV htriv using fun y : Y ↦ Scheme.Modules.exists_isAffineOpen_mem_trivializations ℒ₁.obj ℒ₂.obj y
  refine (Scheme.Modules.isIso_iff_of_isOpenCover (TopologicalSpace.IsOpenCover.mk
    (top_unique fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hyV y⟩)) φ).2 fun y ↦ ?_
  refine (NatIso.isIso_map_iff (restrictFunctorIsoPullback (V y).ι) φ).mp ?_
  obtain ⟨e₁⟩ := (htriv y).1; obtain ⟨e₂⟩ := (htriv y).2
  let e₁' : 𝟙_ (V y).toScheme.Modules ≅ ℒ₁.obj.restrict (V y).ι := e₁; let e₂' : 𝟙_ (V y).toScheme.Modules ≅ ℒ₂.obj.restrict (V y).ι := e₂
  let ψ : 𝟙_ (V y).toScheme.Modules ⟶ 𝟙_ (V y).toScheme.Modules := e₁'.hom ≫ (restrictFunctor (V y).ι).map φ ≫ e₂'.inv
  obtain ⟨fV, hfV, -⟩ := Scheme.Modules.existsUnique_globalSectionsSmul_eq (𝟙_ (V y).toScheme.Modules) ψ
  let f : Γ(Y, V y) := (V y).topIso.hom fV; let W0 : (V y).toScheme.Opens := (V y).ι ⁻¹ᵁ D
  have hψ0 : IsIso (ψ.app W0) := by
    let W' := D.ι ⁻¹ᵁ ((V y).ι ''ᵁ W0)
    have himg' : D.ι ''ᵁ W' = (V y).ι ''ᵁ W0 := by rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr ((V y).ι.image_preimage_le D)]
    have h1 : IsIso (φ.app (D.ι ''ᵁ W')) := Scheme.Modules.Hom.isIso_iff_isIso_app.mp hgen W'
    have hD_iso : IsIso (((restrictFunctor (V y).ι).map φ).app W0) := by change IsIso (φ.app ((V y).ι ''ᵁ W0)); rwa [← himg']
    change IsIso (e₁'.hom.app W0 ≫ ((restrictFunctor (V y).ι).map φ).app W0 ≫ e₂'.inv.app W0); infer_instance
  rw [← hfV] at hψ0
  obtain ⟨r0, hr0⟩ := (ConcreteCategory.bijective_of_isIso (((𝟙_ (V y).toScheme.Modules).globalSectionsSmul fV).app W0)).2 (1 : Γ((V y).toScheme, W0))
  have hfV_ne : fV ≠ 0 := fun h0 ↦ by
    have hηV : genericPoint Y ∈ V y := by
      by_contra h
      exact ((isClosed_compl_iff.mpr (V y).isOpen).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h) (by rw [genericPoint_spec Y]; exact Set.mem_univ _)) (hyV y)
    let w0 : (V y).toScheme := ⟨genericPoint Y, hηV⟩
    have hw0 : w0 ∈ W0 := by
      rw [Scheme.Hom.mem_preimage, Scheme.Opens.ι_apply]
      exact Scheme.genericPoint_mem_basicOpen (toBase.appTop_ΓSpecIso_inv_ne_zero hη hϖ_mem hϖ_ne)
    rw [h0, Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.smul_apply, map_zero, zero_smul] at hr0
    have h01 : (0 : Γ((V y).toScheme, W0)) = 1 := hr0
    have hg := congrArg ((V y).toScheme.presheaf.germ W0 w0 hw0) h01
    rw [map_zero, map_one] at hg; exact zero_ne_one hg
  have hf_ne : f ≠ 0 := fun h0 ↦ hfV_ne <| by have h1 : fV = (V y).topIso.inv f := (Iso.hom_inv_id_apply (V y).topIso fV).symm; rw [h1, h0, map_zero]
  have : IsNoetherianRing Γ(Y, V y) := IsLocallyNoetherian.component_noetherian ⟨V y, hVaff y⟩
  have : Nonempty (V y : Type) := ⟨⟨y, hyV y⟩⟩; have : IsDomain Γ(Y, V y) := IsIntegral.component_integral (V y)
  have : IsIntegrallyClosed Γ(Y, V y) := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen (hVaff y)
  have hf_unit : IsUnit f := isUnit_of_notMem_height_one hf_ne fun P hPp hP1 hfP ↦ by
    let q : PrimeSpectrum Γ(Y, V y) := ⟨P, hPp⟩; let x : Y := (hVaff y).fromSpec q
    have hxV : x ∈ V y := (hVaff y).range_fromSpec.subset ⟨q, rfl⟩
    have hx_not_basic : x ∉ Y.basicOpen f := fun hmem ↦ by
      have h1 : q ∈ (hVaff y).fromSpec ⁻¹ᵁ Y.basicOpen f := hmem; rw [(hVaff y).fromSpec_preimage_basicOpen] at h1; exact h1 hfP
    have hx_notD : x ∉ D := fun hxD ↦ by
      let xV : (V y).toScheme := ⟨x, hxV⟩
      have hxW0 : xV ∈ W0 := by rw [Scheme.Hom.mem_preimage, Scheme.Opens.ι_apply]; exact hxD
      rw [Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.smul_apply] at hr0
      have hr0' : (V y).toScheme.presheaf.map W0.leTop.op fV * (show Γ((V y).toScheme, W0) from r0) = 1 := hr0
      have hunitW0 : IsUnit ((V y).toScheme.presheaf.map W0.leTop.op fV) := ⟨⟨_, (show Γ((V y).toScheme, W0) from r0), hr0', by rw [mul_comm]; exact hr0'⟩, rfl⟩
      exact hx_not_basic ((Y.mem_basicOpen f x hxV).mpr (isUnit_germ_top_of_isUnit_germ (V y) hxV fV <| by
        rw [← TopCat.Presheaf.germ_res_apply (V y).toScheme.presheaf W0.leTop xV hxW0 fV]; exact hunitW0.map _))
    have hx_codim : Order.coheight x = 1 := (coheight_eq_of_isOpenImmersion (hVaff y).fromSpec).trans ((idealHeight_eq_coheight Γ(Y, V y) q).symm.trans hP1)
    let xV : (V y).toScheme := ⟨x, hxV⟩
    have hx_eq : x = ξ := unique_codimOne_of_irreducible_specialFiber toBase hη hirr hξ_mem hξ_codim
      ((toBase.base_eq_closedPoint_iff_mem_zeroLocus hϖ_mem hϖ_ne x).2 (by simpa [D, Scheme.zeroLocus_singleton] using hx_notD)) hx_codim
    have hxV_iso : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat xV).map ((Scheme.Modules.toPresheaf _).map ((restrictFunctor (V y).ι).map φ))) :=
      (NatIso.isIso_map_iff (restrictStalkNatIso (V y).ι xV) φ).2 (((Scheme.Opens.ι_apply (V y) xV).trans hx_eq) ▸ hξ_iso)
    have hψ_iso : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat xV).map ψ.mapPresheaf) := by
      change IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat xV).map ((Scheme.Modules.toPresheaf _).map (e₁'.hom ≫ (restrictFunctor (V y).ι).map φ ≫ e₂'.inv)))
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (@IsIso.comp_isIso _ _ _ _ _ _ _ hxV_iso inferInstance)
    exact hx_not_basic ((Y.mem_basicOpen f x hxV).mpr (isUnit_germ_top_of_isUnit_germ (V y) hxV fV (isUnit_germ_of_isIso_stalk hfV.symm hψ_iso)))
  have hfV_unit : IsUnit fV := ((Iso.hom_inv_id_apply (V y).topIso fV).symm) ▸ hf_unit.map (V y).topIso.inv.hom
  have hmul : ∀ a b : Γ((V y).toScheme, ⊤), (𝟙_ (V y).toScheme.Modules).globalSectionsSmul a ≫
      (𝟙_ (V y).toScheme.Modules).globalSectionsSmul b = (𝟙_ (V y).toScheme.Modules).globalSectionsSmul (a * b) := fun a b ↦ by ext W s; simp [smul_smul, mul_comm]
  have hψ_iso : IsIso ψ := by
    rw [← hfV, ← hfV_unit.unit_spec]
    refine ⟨(𝟙_ (V y).toScheme.Modules).globalSectionsSmul (↑hfV_unit.unit⁻¹ : Γ((V y).toScheme, ⊤)), ?_, ?_⟩
    · rw [hmul, Units.mul_inv, globalSectionsSmul_one]
    · rw [hmul, Units.inv_mul, globalSectionsSmul_one]
  have : IsIso ((restrictFunctor (V y).ι).map φ ≫ e₂'.inv) := @IsIso.of_isIso_comp_left _ _ _ _ _ e₁'.hom _ inferInstance hψ_iso
  exact IsIso.of_isIso_comp_right ((restrictFunctor (V y).ι).map φ) e₂'.inv

end SpecialFiberExtension
end Lib.HilbertModularForms.Geometry.Engine
