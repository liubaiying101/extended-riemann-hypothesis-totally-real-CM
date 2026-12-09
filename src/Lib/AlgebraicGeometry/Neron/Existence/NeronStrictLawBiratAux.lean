module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupLaw
public import Lib.AlgebraicGeometry.Neron.Existence.InvariantDiffForm
public import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawCodim1
import Lib.AlgebraicGeometry.Neron.Existence.InvariantDiffFormMin
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.CategoryTheory.Comma.Over

/-! # Auxiliary Lemmas for Minimal-Order Irreducible Birational Group Law (BLR §§4.3–4.4, 5.1) -/
@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped CategoryTheory.MonObj

universe u
namespace Lib.AlgebraicGeometry.Neron.Existence.BiratAux

/-! ### 1. Open restrictions, `S`-density, stalk-isomorphism spreading, and graph slices -/
section Helpers

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {A : TauCeti.AlgebraicGeometry.AbelianVariety K}

abbrev gFMap {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of R)} {fY : Y ⟶ Spec (.of R)}
    (u : X ⟶ Y) (hu : u ≫ fY = fX) : (TauCeti.genericFiber R K fX).left ⟶ (TauCeti.genericFiber R K fY).left :=
  ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk u hu : Over.mk fX ⟶ Over.mk fY)).left

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma gFMap_ι {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of R)} {fY : Y ⟶ Spec (.of R)}
    (u : X ⟶ Y) (hu : u ≫ fY = fX) :
    gFMap (K := K) u hu ≫ TauCeti.genericFiberι R K fY = TauCeti.genericFiberι R K fX ≫ u :=
  pullback.lift_fst ..

lemma isOpenImmersion_gFMap {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of R)} {fY : Y ⟶ Spec (.of R)}
    (u : X ⟶ Y) [IsOpenImmersion u] (hu : u ≫ fY = fX) : IsOpenImmersion (gFMap (K := K) u hu) := by
  have : IsOpenImmersion (TauCeti.genericFiberι R K fX) := TauCeti.isOpenImmersion_genericFiberι R K fX
  have : IsOpenImmersion (TauCeti.genericFiberι R K fY) := TauCeti.isOpenImmersion_genericFiberι R K fY
  have : IsOpenImmersion (gFMap (K := K) u hu ≫ TauCeti.genericFiberι R K fY) := by rw [gFMap_ι]; infer_instance
  exact IsOpenImmersion.of_comp _ (TauCeti.genericFiberι R K fY)

lemma ext_of_generic_mark {Z : Scheme.{u}} (fZ : Z ⟶ Spec (.of R)) [Flat fZ]
    (M : SmoothGenericModel R K A) [IsSeparated (M.W ↘ Spec (.of R))]
    {u v : Z ⟶ M.W} (hu : u ≫ (M.W ↘ Spec (.of R)) = fZ) (hv : v ≫ (M.W ↘ Spec (.of R)) = fZ)
    (heq : (Over.pullback (Spec.algebraMap R K)).map (Over.homMk u hu : Over.mk fZ ⟶ Over.mk (M.W ↘ Spec (.of R))) ≫
        M.genericIso.hom ≫ Over.homMk M.U.ι rfl =
      (Over.pullback (Spec.algebraMap R K)).map (Over.homMk v hv : Over.mk fZ ⟶ Over.mk (M.W ↘ Spec (.of R))) ≫
        M.genericIso.hom ≫ Over.homMk M.U.ι rfl) : u = v := by
  refine TauCeti.ext_of_genericFiberι_eq R K (IsFractionRing.injective R K) fZ (M.W ↘ Spec (.of R)) (hu.trans hv.symm) ?_
  have h1 := congrArg Over.Hom.left heq; simp only [Over.comp_left, Over.homMk_left] at h1
  have : IsIso M.genericIso.hom.left := ((Over.forget _).mapIso M.genericIso).isIso_hom
  have h2 : gFMap (K := K) u hu = gFMap (K := K) v hv :=
    (cancel_mono M.genericIso.hom.left).mp ((cancel_mono M.U.ι).mp (by simpa only [Category.assoc] using h1))
  rw [← gFMap_ι u hu, ← gFMap_ι v hv, h2]

def restrictOpenAny (M : SmoothGenericModel R K A) (V : M.W.Opens)
    (hV : (V : Set M.W).Nonempty) : SmoothGenericModel R K A :=
  letI : IsOpenImmersion (gFMap (K := K) (fX := V.ι ≫ (M.W ↘ Spec (.of R))) V.ι rfl) := isOpenImmersion_gFMap V.ι rfl
  letI : IsIso M.genericIso.hom.left := ((Over.forget _).mapIso M.genericIso).isIso_hom
  let jV : (TauCeti.genericFiber R K (V.ι ≫ (M.W ↘ Spec (.of R)))).left ⟶ A.toScheme :=
    gFMap (K := K) V.ι rfl ≫ M.genericIso.hom.left ≫ M.U.ι
  haveI : IsOpenImmersion jV := inferInstance
  have hne : Nonempty (TauCeti.genericFiber R K (V.ι ≫ (M.W ↘ Spec (.of R)))).left := by
    obtain ⟨_, hyV, z, hz⟩ := M.isDominant_genericFiberι.denseRange.inter_open_nonempty V V.isOpen hV
    obtain ⟨v, hv⟩ : TauCeti.genericFiberι R K (M.W ↘ Spec (.of R)) z ∈ Set.range V.ι := by rw [Scheme.Opens.range_ι, hz]; exact hyV
    obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback v ((TauCeti.genericFiber R K (M.W ↘ Spec (.of R))).hom z) (by
      rw [Scheme.Hom.comp_apply, hv, ← Scheme.Hom.comp_apply, TauCeti.genericFiberι_toBase, Scheme.Hom.comp_apply])
    exact ⟨w⟩
  { W := V.toScheme, over := ⟨V.ι ≫ M.W ↘ Spec (.of R)⟩
    smoothDim := by
      change SmoothOfRelativeDimension (Module.finrank K A.TangentSpace) (V.ι ≫ M.W ↘ Spec (.of R))
      have : SmoothOfRelativeDimension (0 + Module.finrank K A.TangentSpace) (V.ι ≫ M.W ↘ Spec (.of R)) := inferInstance
      simpa only [Nat.zero_add] using this
    U := jV.opensRange, nonempty_U := ⟨⟨jV hne.some, ⟨hne.some, rfl⟩⟩⟩
    genericIso := Over.isoMk jV.isoOpensRange (by
      change jV.isoOpensRange.hom ≫ jV.opensRange.ι ≫ A.toOver.hom = _
      rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]; dsimp only [jV]
      have hw : M.genericIso.hom.left ≫ M.U.ι ≫ A.toOver.hom = (TauCeti.genericFiber R K (M.W ↘ Spec (.of R))).hom := Over.w M.genericIso.hom
      rw [Category.assoc, Category.assoc, hw]; exact Over.w _) }

lemma restrictOpenAny_mark (M : SmoothGenericModel R K A) (V : M.W.Opens) (hV : (V : Set M.W).Nonempty) :
    (restrictOpenAny M V hV).genericIso.hom.left ≫ (restrictOpenAny M V hV).U.ι =
      gFMap (K := K) (fX := V.ι ≫ (M.W ↘ Spec (.of R))) V.ι rfl ≫ M.genericIso.hom.left ≫ M.U.ι := by
  have h1 : IsOpenImmersion (gFMap (K := K) (fX := V.ι ≫ (M.W ↘ Spec (.of R))) V.ι rfl) := isOpenImmersion_gFMap V.ι rfl
  have h2 : IsIso M.genericIso.hom.left := ((Over.forget _).mapIso M.genericIso).isIso_hom
  exact @Scheme.Hom.isoOpensRange_hom_ι _ _ (gFMap (K := K) (fX := V.ι ≫ (M.W ↘ Spec (.of R))) V.ι rfl ≫ M.genericIso.hom.left ≫ M.U.ι)
    (MorphismProperty.comp_mem _ _ _ h1 (MorphismProperty.comp_mem _ _ _ inferInstance inferInstance))

lemma diffFormOrder_restrictOpenAny (M : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A)
    (V : M.W.Opens) (hV : (V : Set M.W).Nonempty)
    {y : V.toScheme} (hy : IsGenericPointOfSpecialFiber ((restrictOpenAny M V hV).W ↘ Spec (.of R)) y)
    (hy' : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) (V.ι y)) :
    diffFormOrder (restrictOpenAny M V hV) ω y hy = diffFormOrder M ω (V.ι y) hy' := by
  let M' := restrictOpenAny M V hV; let j : M'.W ⟶ M.W := V.ι
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion V.ι); have : j.IsOver (Spec (.of R)) := ⟨rfl⟩
  refine diffFormOrder_of_isOpenImmersion M' M ω j (fun x ↦ ?_) hy hy'
  have : Nonempty M'.W := ⟨y⟩; have : Nonempty V.toScheme := ⟨y⟩; have : IrreducibleSpace V.toScheme := inferInstanceAs (IrreducibleSpace M'.W)
  have : IsOpenImmersion (TauCeti.genericFiberι R K (M'.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _
  have : IsOpenImmersion (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _
  have : IsOpenImmersion (gFMap (K := K) (fX := M'.W ↘ Spec (.of R)) j rfl) := isOpenImmersion_gFMap j rfl
  have : IsIntegral (Over.mk (M.U.ι ≫ A.toOver.hom)).left := M.isIntegral_U; have : IsIntegral (Over.mk (M'.U.ι ≫ A.toOver.hom)).left := M'.isIntegral_U
  have : IsDominant j := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty j
  have : IsDominant (gFMap (K := K) (fX := M'.W ↘ Spec (.of R)) j rfl) := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty _
  have h1 : M'.U.ι.functionFieldMap ≫ M'.genericIso.hom.left.functionFieldMap =
      M.U.ι.functionFieldMap ≫ M.genericIso.hom.left.functionFieldMap ≫ (gFMap (K := K) (fX := M'.W ↘ Spec (.of R)) j rfl).functionFieldMap := by
    rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]
    exact functionFieldMap_congr (restrictOpenAny_mark M V hV)
  have h2 : (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))).functionFieldMap ≫ (gFMap (K := K) (fX := M'.W ↘ Spec (.of R)) j rfl).functionFieldMap =
      j.functionFieldMap ≫ (TauCeti.genericFiberι R K (M'.W ↘ Spec (.of R))).functionFieldMap := by
    rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]; exact functionFieldMap_congr (gFMap_ι j rfl)
  have hinv (N : SmoothGenericModel R K A) :
      have : IsOpenImmersion (TauCeti.genericFiberι R K (N.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _
      have : IsIntegral (Over.mk (N.U.ι ≫ A.toOver.hom)).left := N.isIntegral_U
      N.functionFieldIso.hom ≫ N.U.ι.functionFieldMap ≫ N.genericIso.hom.left.functionFieldMap = (TauCeti.genericFiberι R K (N.W ↘ Spec (.of R))).functionFieldMap := by
    have : IsOpenImmersion (TauCeti.genericFiberι R K (N.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _
    have : IsIntegral (Over.mk (N.U.ι ≫ A.toOver.hom)).left := N.isIntegral_U
    have hgi : N.genericIso.inv.left.functionFieldMap ≫ N.genericIso.hom.left.functionFieldMap = 𝟙 _ := by
      rw [← Scheme.Hom.functionFieldMap_comp]; convert Scheme.Hom.functionFieldMap_id; rw [← Over.comp_left, N.genericIso.hom_inv_id]; rfl
    change ((TauCeti.genericFiberι R K (N.W ↘ Spec (.of R))).functionFieldMap ≫ N.genericIso.inv.left.functionFieldMap ≫ inv N.U.ι.functionFieldMap) ≫ _ = _
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, hgi, Category.comp_id]
  have hcat : j.functionFieldMap ≫ M'.functionFieldIso.hom = M.functionFieldIso.hom := by
    rw [← cancel_mono (M'.U.ι.functionFieldMap ≫ M'.genericIso.hom.left.functionFieldMap), Category.assoc, hinv M', ← h2, ← hinv M, Category.assoc, Category.assoc, ← h1]
  exact ConcreteCategory.congr_hom hcat x

lemma isSDense_of_irreducible_fibers {Z : Scheme.{u}} (f : Z ⟶ Spec (.of R)) [Smooth f]
    [IrreducibleSpace (TauCeti.genericFiber R K f).left] [IrreducibleSpace (TauCeti.specialFiber R f).left]
    (U : Z.Opens) {z : Z} (hzU : z ∈ U) (hz : f z = closedPoint R) : IsSDense f U := by
  intro s; rcases eq_closedPoint_or_mem_opensRange_specAlgebraMap R K s with rfl | ⟨y, hy⟩
  · have : IrreducibleSpace (f.fiber (closedPoint R)) := (TauCeti.specialFiberIsoFiberClosedPoint (.of R) f).hom.homeomorph.irreducibleSpace_iff.mp inferInstance
    obtain ⟨w, hw⟩ : z ∈ Set.range (TauCeti.specialFiberι R f) := by rw [TauCeti.range_specialFiberι]; exact hz
    refine (U.isOpen.preimage (f.fiberι _).continuous).dense ⟨(TauCeti.specialFiberIsoFiberClosedPoint (.of R) f).hom w, ?_⟩
    change f.fiberι _ _ ∈ U; rw [← Scheme.Hom.comp_apply, TauCeti.specialFiberIsoFiberClosedPoint_hom_fiberι, hw]; exact hzU
  · have hs_eq : s = genericPoint (Spec (.of R)) := by rw [← hy, Subsingleton.elim y (closedPoint K), genericPoint_spec_eq_specAlgebraMap R K]
    subst hs_eq; have : IrreducibleSpace (f.fiber (genericPoint (Spec (.of R)))) := (TauCeti.genericFiberIsoFiberGenericPoint (K := K) f).hom.homeomorph.irreducibleSpace_iff.mp inferInstance
    obtain ⟨_, hyU, w, hw⟩ := (SmoothGenericModel.isDominant_genericFiberι_of_flat (K := K) f).denseRange.inter_open_nonempty U U.isOpen ⟨z, hzU⟩
    refine (U.isOpen.preimage (f.fiberι _).continuous).dense ⟨(TauCeti.genericFiberIsoFiberGenericPoint (K := K) f).hom w, ?_⟩
    change f.fiberι _ _ ∈ U; rw [← Scheme.Hom.comp_apply, TauCeti.genericFiberIsoFiberGenericPoint_hom_fiberι, hw]; exact hyU

lemma ringEquiv_of_isLocalHom_dvr {O₁ F₁ O₂ F₂ : Type*}
    [CommRing O₁] [IsDomain O₁] [IsDiscreteValuationRing O₁] [Field F₁] [Algebra O₁ F₁] [IsFractionRing O₁ F₁]
    [CommRing O₂] [IsDomain O₂] [IsDiscreteValuationRing O₂] [Field F₂] [Algebra O₂ F₂] [IsFractionRing O₂ F₂]
    (φ : O₂ →+* O₁) [IsLocalHom φ] (eF : F₂ ≃+* F₁) (hcomm : ∀ a : O₂, eF (algebraMap O₂ F₂ a) = algebraMap O₁ F₁ (φ a)) : Function.Bijective φ := by
  refine ⟨fun a b hab ↦ IsFractionRing.injective O₂ F₂ (eF.injective (by rw [hcomm, hcomm, hab])), fun y ↦ ?_⟩
  by_cases hy : y = 0; · exact ⟨0, hy ▸ map_zero φ⟩
  let x : F₂ := eF.symm (algebraMap O₁ F₁ y)
  rcases ValuationRing.isInteger_or_isInteger (R := O₂) x with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact ⟨a, IsFractionRing.injective O₁ F₁ (by rw [← hcomm, ha, eF.apply_symm_apply])⟩
  · have hxy : x ≠ 0 := fun hx0 ↦ hy (IsFractionRing.injective O₁ F₁ (by simpa [x, map_zero] using congrArg eF hx0))
    have hmul : φ b * y = 1 := IsFractionRing.injective O₁ F₁ (by rw [map_mul, map_one, ← hcomm, hb, ← eF.apply_symm_apply (algebraMap O₁ F₁ y), ← eF.map_mul, inv_mul_cancel₀ hxy, map_one])
    rcases isUnit_of_map_unit φ b (isUnit_iff_exists_inv.mpr ⟨y, hmul⟩) with ⟨u, rfl⟩
    refine ⟨(u⁻¹ : O₂ˣ), IsFractionRing.injective O₁ F₁ ?_⟩
    rw [← hcomm, ← eF.apply_symm_apply (algebraMap O₁ F₁ y)]; congr 1
    apply mul_left_cancel₀ (inv_ne_zero hxy); rw [inv_mul_cancel₀ hxy, ← hb, ← map_mul]; change algebraMap O₂ F₂ ↑(u * u⁻¹) = 1; rw [mul_inv_cancel, Units.val_one, map_one]

lemma openIso_of_isIso_stalkMap {Z₁ Z₂ : Scheme.{u}} [IsIntegral Z₁] [IsIntegral Z₂]
    [IsLocallyNoetherian Z₁] [IsLocallyNoetherian Z₂] (f : Z₁ ⟶ Z₂) [LocallyOfFiniteType f] (x : Z₁) [IsIso (f.stalkMap x)] :
    ∃ (U : Z₁.Opens) (V : Z₂.Opens), x ∈ U ∧ f x ∈ V ∧ ∃ e : U.toScheme ≅ V.toScheme, e.hom ≫ V.ι = U.ι ≫ f := by
  let φ : Spec (Z₂.presheaf.stalk (f x)) ⟶ Z₁ := Spec.map (inv (f.stalkMap x)) ≫ Z₁.fromSpecStalk x
  have hφ : φ ≫ f = Z₂.fromSpecStalk (f x) ≫ 𝟙 Z₂ := by rw [Category.comp_id, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  obtain ⟨V₀, hV₀, g₀, hg₀_sp, hg₀_f⟩ := spread_out_of_isGermInjective' (𝟙 Z₂) f φ hφ; rw [Category.comp_id] at hg₀_f
  let U₀ : Z₁.Opens := f ⁻¹ᵁ V₀; have hU₀ : x ∈ U₀ := hV₀; let f₀ : U₀.toScheme ⟶ V₀.toScheme := f ∣_ V₀; let x₀ : U₀.toScheme := ⟨x, hU₀⟩
  have hfg_sp : U₀.toScheme.fromSpecStalk x₀ ≫ (f₀ ≫ g₀) = U₀.toScheme.fromSpecStalk x₀ ≫ U₀.ι := by
    have hsp : U₀.fromSpecStalkOfMem x hU₀ ≫ f₀ = Spec.map (f.stalkMap x) ≫ V₀.fromSpecStalkOfMem (f x) hV₀ := by
      rw [← cancel_mono V₀.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkMap_fromSpecStalk]
    have hsp2 : U₀.fromSpecStalkOfMem x hU₀ ≫ f₀ ≫ g₀ = U₀.fromSpecStalkOfMem x hU₀ ≫ U₀.ι := by
      rw [← Category.assoc, hsp, Category.assoc, ← hg₀_sp]; dsimp only [φ]; rw [← Spec.map_comp_assoc, IsIso.inv_hom_id, Spec.map_id, Category.id_comp, Scheme.Opens.fromSpecStalkOfMem_ι]
    let hU₀' : U₀.ι x₀ ∈ U₀ := hU₀
    have hsp3 : U₀.fromSpecStalkOfMem (U₀.ι x₀) hU₀' ≫ f₀ ≫ g₀ = U₀.fromSpecStalkOfMem (U₀.ι x₀) hU₀' ≫ U₀.ι := hsp2
    have hfrom : U₀.toScheme.fromSpecStalk x₀ = Spec.map (U₀.ι.stalkMap x₀) ≫ U₀.fromSpecStalkOfMem (U₀.ι x₀) hU₀' := by
      rw [← cancel_mono U₀.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, ← Scheme.SpecMap_stalkMap_fromSpecStalk]
    rw [hfrom, Category.assoc (Spec.map _), Category.assoc (Spec.map _), hsp3]
  have : U₀.toScheme.IsGermInjectiveAt x₀ := (isGermInjectiveAt_iff_of_isOpenImmersion (f := U₀.ι)).mp inferInstance
  obtain ⟨U₁, hU₁, hU₁_eq⟩ := spread_out_unique_of_isGermInjective' (f₀ ≫ g₀) U₀.ι hfg_sp
  let U : Z₁.Opens := U₀.ι ''ᵁ U₁; let V' : V₀.toScheme.Opens := g₀ ⁻¹ᵁ U; let V : Z₂.Opens := V₀.ι ''ᵁ V'
  have : IsLocalHom (inv (f.stalkMap x)).hom := ⟨fun a ha ↦ by
    have h := ha.map (f.stalkMap x).hom
    rwa [show (f.stalkMap x).hom ((inv (f.stalkMap x)).hom a) = a from congrArg (fun g : Z₁.presheaf.stalk x ⟶ Z₁.presheaf.stalk x ↦ g.hom a) (IsIso.inv_hom_id (f.stalkMap x))] at h⟩
  have hg₀_pt : g₀ ⟨f x, hV₀⟩ = x := by
    let c : Spec (Z₂.presheaf.stalk (f x)) := closedPoint _
    have hptV : V₀.fromSpecStalkOfMem (f x) hV₀ c = ⟨f x, hV₀⟩ := V₀.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply _ _ c, Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.fromSpecStalk_closedPoint]; rfl)
    have h := congrArg (· c) hg₀_sp; dsimp only [φ] at h; rw [Scheme.Hom.comp_apply _ _ c, Scheme.Hom.comp_apply _ _ c, hptV, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint] at h; exact h.symm
  let u := IsOpenImmersion.lift V.ι (U.ι ≫ f) fun _ ⟨w, hw⟩ ↦ by
    rw [← hw, Scheme.Opens.range_ι]; obtain ⟨x₀', hx₁, hx₀⟩ := w.2; let xu₁ : U₁.toScheme := ⟨x₀', hx₁⟩
    have h1 : g₀ (f₀ x₀') = U₀.ι x₀' := by have h := congrArg (· xu₁) hU₁_eq; rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h; exact h
    have h2 : (U.ι ≫ f) w = V₀.ι (f₀ x₀') := by rw [Scheme.Hom.comp_apply, show U.ι w = U₀.ι x₀' from hx₀.symm, ← Scheme.Hom.comp_apply U₀.ι f x₀', ← morphismRestrict_ι f V₀, Scheme.Hom.comp_apply]
    exact ⟨f₀ x₀', ⟨x₀', hx₁, h1.symm⟩, h2.symm⟩
  let v := IsOpenImmersion.lift U.ι ((V₀.ι.isoImage V').inv ≫ V'.ι ≫ g₀) fun _ ⟨y, hy⟩ ↦ by rw [← hy, Scheme.Opens.range_ι]; exact ((V₀.ι.isoImage V').inv y).2
  have hu : u ≫ V.ι = U.ι ≫ f := IsOpenImmersion.lift_fac ..; have hv : v ≫ U.ι = (V₀.ι.isoImage V').inv ≫ V'.ι ≫ g₀ := IsOpenImmersion.lift_fac ..
  refine ⟨U, V, ⟨x₀, hU₁, rfl⟩, ⟨⟨f x, hV₀⟩, ⟨x₀, hU₁, by change U₀.ι x₀ = g₀ ⟨f x, hV₀⟩; exact hg₀_pt.symm⟩, rfl⟩, ⟨u, v, ?_, ?_⟩, hu⟩
  · rw [← cancel_mono U.ι, Category.assoc, hv, Category.id_comp]
    have hu_V' : u ≫ (V₀.ι.isoImage V').inv ≫ V'.ι = (U₀.ι.isoImage U₁).inv ≫ U₁.ι ≫ f₀ := by
      rw [← cancel_mono V₀.ι, Category.assoc, Category.assoc, Scheme.Hom.isoImage_inv_ι, hu, Category.assoc, Category.assoc U₁.ι, morphismRestrict_ι, Scheme.Hom.isoImage_inv_ι_assoc]
    calc u ≫ (V₀.ι.isoImage V').inv ≫ V'.ι ≫ g₀ = (U₀.ι.isoImage U₁).inv ≫ U₁.ι ≫ f₀ ≫ g₀ := by simpa only [Category.assoc] using congrArg (· ≫ g₀) hu_V'
      _ = (U₀.ι.isoImage U₁).inv ≫ U₁.ι ≫ U₀.ι := by rw [hU₁_eq]
      _ = U.ι := Scheme.Hom.isoImage_inv_ι U₀.ι U₁
  · rw [← cancel_mono V.ι, Category.assoc, hu, Category.id_comp, ← Category.assoc v, hv, Category.assoc, Category.assoc, hg₀_f]; exact Scheme.Hom.isoImage_inv_ι V₀.ι V'

lemma range_leftGraph {S : Scheme.{u}} (X : Over S) (a : S ⟶ X.left) (ha : a ≫ X.hom = 𝟙 S) :
    let γ : X.left ⟶ (X ⊗ X).left := pullback.lift (X.hom ≫ a) (𝟙 X.left) (by rw [Category.assoc, ha, Category.comp_id, Category.id_comp])
    Set.range γ = prodFst X ⁻¹' Set.range a := by
  intro γ; have hγ₁ : γ ≫ prodFst X = X.hom ≫ a := pullback.lift_fst ..; have hγ₂ : γ ≫ prodSnd X = 𝟙 X.left := pullback.lift_snd ..
  have hsnd : prodSnd X ≫ X.hom = prodFst X ≫ X.hom := (Over.w (snd X X)).trans (Over.w (fst X X)).symm
  have hpb : IsPullback γ X.hom (prodFst X) a := ⟨⟨hγ₁⟩, ⟨PullbackCone.IsLimit.mk _ (·.fst ≫ prodSnd X)
    (fun s ↦ pullback.hom_ext (by simp only [Category.assoc, ← Over.fst_left]; rw [hγ₁, ← Category.assoc (prodSnd X), hsnd, Category.assoc, reassoc_of% s.condition, ← Category.assoc a X.hom a, ha, Category.id_comp, s.condition])
      (by rw [Category.assoc, show pullback.snd X.hom X.hom = prodSnd X from rfl, hγ₂, Category.comp_id]))
    (fun s ↦ by rw [Category.assoc, hsnd, reassoc_of% s.condition, ha, Category.comp_id])
    (fun s m hm _ ↦ by rw [← hm, Category.assoc, hγ₂, Category.comp_id])⟩⟩
  calc Set.range γ = Set.range (hpb.isoPullback.hom ≫ pullback.fst (prodFst X) a) := by rw [IsPullback.isoPullback_hom_fst]
    _ = Set.range (pullback.fst (prodFst X) a) := hpb.isoPullback.hom.surjective.range_comp _
    _ = prodFst X ⁻¹' Set.range a := Scheme.Pullback.range_fst _ _

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma exists_section_leftGraph_mem [TauCeti.IsStrictlyHenselianLocalRing R]
    (X : Over (Spec (.of R))) [Smooth X.hom] (η₀ : X.left) (hsp₀ : ∀ y : X.left, X.hom y = closedPoint R → η₀ ⤳ y)
    (O : (X ⊗ X).left.Opens) {ξ : (X ⊗ X).left} (hξO : ξ ∈ O) (hξ : (X ⊗ X).hom ξ = closedPoint R) :
    ∃ (x : Spec (.of R) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 (Spec (.of R))),
      pullback.lift (X.hom ≫ x) (𝟙 X.left) (by rw [Category.assoc, hx, Category.comp_id, Category.id_comp]) η₀ ∈ O := by
  have : Smooth (prodFst X) := inferInstanceAs (Smooth (pullback.fst X.hom X.hom))
  have : UniversallyOpen (prodFst X) := UniversallyOpen.of_flat (prodFst X)
  let cR : Spec (.of R) := closedPoint R
  let pr₁O : X.left.Opens := ⟨prodFst X '' (O : Set (X ⊗ X).left), (prodFst X).isOpenMap _ O.isOpen⟩
  have hne : ((TauCeti.specialFiberι R X.hom) ⁻¹ᵁ pr₁O).carrier.Nonempty := by
    obtain ⟨w, hw⟩ : prodFst X ξ ∈ Set.range (TauCeti.specialFiberι R X.hom) := by
      rw [TauCeti.range_specialFiberι]; change (prodFst X ≫ X.hom) ξ = _; rw [Over.w]; exact hξ
    exact ⟨w, show TauCeti.specialFiberι R X.hom w ∈ pr₁O from hw.symm ▸ ⟨ξ, hξO, rfl⟩⟩
  obtain ⟨_, hx_mem, x, hx, hx_eq⟩ := (dense_specialFiber_sections_of_smooth X.hom).inter_open_nonempty
    (TauCeti.specialFiberι R X.hom ⁻¹ᵁ pr₁O).carrier (TauCeti.specialFiberι R X.hom ⁻¹ᵁ pr₁O).isOpen hne
  let γ : X.left ⟶ (X ⊗ X).left := pullback.lift (X.hom ≫ x) (𝟙 X.left) (by rw [Category.assoc, hx, Category.comp_id, Category.id_comp])
  have hγ_over : γ ≫ (X ⊗ X).hom = X.hom := by change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ X.hom = _; rw [pullback.lift_fst_assoc, Category.assoc, hx, Category.comp_id]
  obtain ⟨w, hwO, hwp⟩ := show x cR ∈ pr₁O from hx_eq ▸ hx_mem
  obtain ⟨y, hy⟩ : w ∈ Set.range γ := by dsimp only [γ]; rw [range_leftGraph X x hx]; exact ⟨cR, hwp.symm⟩
  have hy_sp : X.hom y = closedPoint R := by
    rw [← hγ_over, Scheme.Hom.comp_apply, hy, ← show prodFst X ≫ X.hom = (X ⊗ X).hom from Over.w (fst X X),
      Scheme.Hom.comp_apply, hwp, ← Scheme.Hom.comp_apply, hx]; rfl
  exact ⟨x, hx, (hsp₀ y hy_sp).mem_open (γ ⁻¹ᵁ O).isOpen (show γ y ∈ O from hy ▸ hwO)⟩

end Helpers

/-! ### 2. Irreducible minimal-order model and product irreducibility -/
section IrredModel

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TauCeti.IsStrictlyHenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {A : TauCeti.AlgebraicGeometry.AbelianVariety K}

lemma exists_irred_minOrder_model (C : SmoothProperCoverData R K A) (ω : InvariantKaehlerBasis K A) :
    ∃ (M₀ : SmoothGenericModel R K A) (n₀ : ℤ) (η₀ : M₀.W) (hη₀ : IsGenericPointOfSpecialFiber (M₀.W ↘ Spec (.of R)) η₀),
      IsSeparated (M₀.W ↘ Spec (.of R)) ∧ QuasiCompact (M₀.W ↘ Spec (.of R)) ∧
      IrreducibleSpace (TauCeti.specialFiber R (M₀.W ↘ Spec (.of R))).left ∧
      (∀ y : M₀.W, (M₀.W ↘ Spec (.of R)) y = closedPoint R → η₀ ⤳ y) ∧
      (∀ (y : C.M.W) (hy : IsGenericPointOfSpecialFiber (C.M.W ↘ Spec (.of R)) y), n₀ ≤ diffFormOrder C.M ω y hy) ∧
      diffFormOrder M₀ ω η₀ hη₀ = n₀ := by
  classical
  have : CompactSpace C.M.W := QuasiCompact.compactSpace_of_compactSpace (C.M.W ↘ Spec (.of R))
  obtain ⟨_, s₀, hs₀, -⟩ := C.section_lift η[A.toOver]; let cR : Spec (.of R) := closedPoint R
  obtain ⟨n₀, hn₀_le, η₀C, hη₀C, hη₀_ord⟩ := exists_min_diffFormOrder C.M ω ⟨s₀ cR, by rw [← Scheme.Hom.comp_apply, hs₀]; rfl⟩
  let S : Set C.M.W := {y : C.M.W | IsGenericPointOfSpecialFiber (C.M.W ↘ Spec (.of R)) y ∧ y ≠ η₀C}
  let V₀ : C.M.W.Opens := ⟨(⋃ y ∈ S, closure ({y} : Set C.M.W))ᶜ,
    (((finite_isGenericPointOfSpecialFiber C.M).subset (t := S) fun _ h ↦ h.1).isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl⟩
  have hV₀K : ∀ x : C.M.W, (C.M.W ↘ Spec (.of R)) x ≠ closedPoint R → x ∈ V₀ := fun x hx hmem ↦ by
    obtain ⟨y, ⟨hy, _⟩, hxcl⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hmem
    exact hx ((closure_minimal (Set.singleton_subset_iff.mpr hy.1) ((isClosed_singleton_closedPoint R).preimage (C.M.W ↘ Spec (.of R)).continuous)) hxcl)
  have hη₀V₀ : η₀C ∈ V₀ := fun hmem ↦ by
    obtain ⟨y, ⟨hy, hne⟩, hcl⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hmem
    exact hne (hη₀C.2 y (specializes_iff_mem_closure.mpr hcl) hy.1)
  let M₀ := C.M.restrictOpen V₀ hV₀K; let η₀ : M₀.W := ⟨η₀C, hη₀V₀⟩
  have hη₀ : IsGenericPointOfSpecialFiber (M₀.W ↘ Spec (.of R)) η₀ :=
    ⟨hη₀C.1, fun z hz hfz ↦ V₀.ι.isOpenEmbedding.injective (hη₀C.2 _ (hz.map V₀.ι.continuous) hfz)⟩
  have hsp : ∀ y : M₀.W, (M₀.W ↘ Spec (.of R)) y = closedPoint R → η₀ ⤳ y := fun y hy ↦ by
    obtain ⟨y', hy', hy'y⟩ := exists_isGenericPointOfSpecialFiber_specializes (C.M.W ↘ Spec (.of R)) hy
    have hy'_eq : y' = η₀C := by_contra fun hne ↦ y.2 (Set.mem_biUnion ⟨hy', hne⟩ (specializes_iff_mem_closure.mp hy'y))
    exact V₀.ι.isOpenEmbedding.isInducing.specializes_iff.mp (by change η₀C ⤳ V₀.ι y; rwa [← hy'_eq])
  have hSep : IsSeparated (M₀.W ↘ Spec (.of R)) := MorphismProperty.comp_mem _ V₀.ι (C.M.W ↘ Spec (.of R)) inferInstance C.separated_W
  have hQC : QuasiCompact (M₀.W ↘ Spec (.of R)) := by
    have : IsNoetherian (Spec (.of R)) := inferInstance
    have : IsNoetherian C.M.W := { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (C.M.W ↘ Spec (.of R)), toCompactSpace := inferInstance }
    have : NoetherianSpace C.M.W := AlgebraicGeometry.IsNoetherian.noetherianSpace
    exact ⟨fun _ _ _ ↦ V₀.ι.isOpenEmbedding.isEmbedding.isCompact_iff.mpr (NoetherianSpace.isCompact _)⟩
  have hIrr : IrreducibleSpace (TauCeti.specialFiber R (M₀.W ↘ Spec (.of R))).left := by
    obtain ⟨η₀s, hη₀s⟩ : η₀ ∈ Set.range (TauCeti.specialFiberι R (M₀.W ↘ Spec (.of R))) := by rw [TauCeti.range_specialFiberι]; exact hη₀.1
    have : Nonempty (TauCeti.specialFiber R (M₀.W ↘ Spec (.of R))).left := ⟨η₀s⟩
    have : PreirreducibleSpace (TauCeti.specialFiber R (M₀.W ↘ Spec (.of R))).left := ⟨fun U₁ U₂ hU₁ hU₂ ⟨x₁, _, hx₁⟩ ⟨x₂, _, hx₂⟩ ↦ by
      have hsf := (TauCeti.isClosedImmersion_specialFiberι R (M₀.W ↘ Spec (.of R))).isClosedEmbedding.isInducing
      exact ⟨η₀s, trivial, (hsf.specializes_iff.mp (hη₀s.symm ▸ hsp _ ((TauCeti.range_specialFiberι R _).le ⟨x₁, rfl⟩))).mem_open hU₁ hx₁,
        (hsf.specializes_iff.mp (hη₀s.symm ▸ hsp _ ((TauCeti.range_specialFiberι R _).le ⟨x₂, rfl⟩))).mem_open hU₂ hx₂⟩⟩
    exact ⟨inferInstance⟩
  exact ⟨M₀, n₀, η₀, hη₀, hSep, hQC, hIrr, hsp, hn₀_le, (diffFormOrder_restrictOpen C.M ω V₀ hV₀K hη₀ hη₀C).trans hη₀_ord⟩

lemma irreducible_prod_fibers (M₀ : SmoothGenericModel R K A)
    [IrreducibleSpace (TauCeti.specialFiber R (M₀.W ↘ Spec (.of R))).left] :
    let X₀ := Over.mk (M₀.W ↘ Spec (.of R))
    GeometricallyConnected (TauCeti.specialFiber R X₀.hom).hom ∧
    IrreducibleSpace (TauCeti.specialFiber R (X₀ ⊗ X₀).hom).left ∧
    IrreducibleSpace (TauCeti.genericFiber R K (X₀ ⊗ X₀).hom).left ∧
    IsIntegral (X₀ ⊗ X₀).left ∧
    ∃ ξ : (X₀ ⊗ X₀).left, IsGenericPointOfSpecialFiber (X₀ ⊗ X₀).hom ξ ∧
      ∀ y : (X₀ ⊗ X₀).left, (X₀ ⊗ X₀).hom y = closedPoint R → ξ ⤳ y := by
  let X₀ := Over.mk (M₀.W ↘ Spec (.of R)); let Y := (X₀ ⊗ X₀).left; let fY := (X₀ ⊗ X₀).hom
  have : Smooth X₀.hom := M₀.smooth; have : Smooth fY := inferInstanceAs (Smooth (pullback.fst X₀.hom X₀.hom ≫ X₀.hom))
  let resSpec := Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))); let M₀_s := TauCeti.specialFiber R X₀.hom
  have : IrreducibleSpace M₀_s.left := inferInstanceAs (IrreducibleSpace (TauCeti.specialFiber R (M₀.W ↘ Spec (.of R))).left)
  have : Smooth M₀_s.hom := by rw [TauCeti.specialFiber_hom]; infer_instance
  have : UniversallyOpen M₀_s.hom := UniversallyOpen.of_flat M₀_s.hom
  obtain ⟨_, -, s₀, hs₀, -⟩ := (dense_specialFiber_sections_of_smooth X₀.hom).inter_open_nonempty (Set.univ : Set M₀_s.left) isOpen_univ Set.univ_nonempty
  let s₀_s : Spec (.of (ResidueField R)) ⟶ M₀_s.left := pullback.lift (resSpec ≫ s₀) (𝟙 _) (by change resSpec ≫ s₀ ≫ X₀.hom = _; rw [hs₀, Category.comp_id, Category.id_comp])
  have hGC : GeometricallyConnected M₀_s.hom := TauCeti.geometricallyConnected_of_section (s := s₀_s) (pullback.lift_snd ..)
  have : ConnectedSpace (M₀_s ⊗ M₀_s).left := by change ConnectedSpace ↥(pullback M₀_s.hom M₀_s.hom); infer_instance
  let μ_s := (Functor.LaxMonoidal.μ (Over.pullback resSpec) X₀ X₀).left
  have : IsIso μ_s := ((Over.forget _).mapIso (asIso (Functor.LaxMonoidal.μ (Over.pullback resSpec) X₀ X₀))).isIso_hom
  have : ConnectedSpace (TauCeti.specialFiber R fY).left := μ_s.homeomorph.connectedSpace_iff.mp (inferInstanceAs (ConnectedSpace (M₀_s ⊗ M₀_s).left))
  have : Smooth (TauCeti.specialFiber R fY).hom := by rw [TauCeti.specialFiber_hom]; infer_instance
  have : IsLocallyNoetherian (TauCeti.specialFiber R fY).left := LocallyOfFiniteType.isLocallyNoetherian (TauCeti.specialFiber R fY).hom
  have hIrr_s : IrreducibleSpace (TauCeti.specialFiber R fY).left :=
    TauCeti.AlgebraicGeometry.irreducibleSpace_of_connected_of_isDomain_stalk _ fun x ↦ by
      have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (TauCeti.specialFiber R fY).hom x; infer_instance
  let F := Over.pullback (Spec.algebraMap R K); let j₀ : F.obj X₀ ⟶ A.toOver := M₀.genericIso.hom ≫ Over.homMk M₀.U.ι rfl
  let jY : F.obj (X₀ ⊗ X₀) ⟶ A.toOver ⊗ A.toOver := inv (Functor.LaxMonoidal.μ F X₀ X₀) ≫ (j₀ ⊗ₘ j₀)
  have : IsOpenImmersion j₀.left := by have : IsIso M₀.genericIso.hom.left := ((Over.forget _).mapIso M₀.genericIso).isIso_hom; change IsOpenImmersion (M₀.genericIso.hom.left ≫ M₀.U.ι); infer_instance
  have : IsOpenImmersion (j₀ ⊗ₘ j₀).left := by have : (j₀ ⊗ₘ j₀).left = pullback.map _ _ _ _ j₀.left j₀.left (𝟙 _) (by simp [Over.w]) (by simp [Over.w]) := rfl; rw [this]; infer_instance
  have : IsIso (inv (Functor.LaxMonoidal.μ F X₀ X₀)).left := ((Over.forget _).mapIso (asIso (inv (Functor.LaxMonoidal.μ F X₀ X₀)))).isIso_hom
  have : IsOpenImmersion jY.left := by change IsOpenImmersion ((inv (Functor.LaxMonoidal.μ F X₀ X₀)).left ≫ (j₀ ⊗ₘ j₀).left); infer_instance
  have hne_K : Nonempty (TauCeti.genericFiber R K fY).left := by
    let u := M₀.genericIso.inv.left M₀.nonempty_U.some
    obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := (F.obj X₀).hom) (g := (F.obj X₀).hom) u u (Subsingleton.elim _ _)
    exact ⟨(Functor.LaxMonoidal.μ F X₀ X₀).left w⟩
  have : IsIntegral (A.toOver ⊗ A.toOver).left := show IsIntegral (pullback A.toOver.hom A.toOver.hom) from TauCeti.AlgebraicGeometry.AbelianVariety.prod_toScheme A A ▸ inferInstance
  have hInt_K : IsIntegral (TauCeti.genericFiber R K fY).left := isIntegral_of_isOpenImmersion jY.left
  have hIrr_K : IrreducibleSpace (TauCeti.genericFiber R K fY).left := inferInstance
  have hInt_Y : IsIntegral Y := by
    have hdom := SmoothGenericModel.isDominant_genericFiberι_of_flat (K := K) fY; have : Nonempty Y := hne_K.map (TauCeti.genericFiberι R K fY)
    have : PreirreducibleSpace Y := ⟨by rw [← hdom.denseRange.closure_eq, ← Set.image_univ]; exact (PreirreducibleSpace.isPreirreducible_univ.image _ (TauCeti.genericFiberι R K fY).continuous.continuousOn).closure⟩
    have : IrreducibleSpace Y := ⟨inferInstance⟩; have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian fY
    have : ∀ y : Y, IsReduced (Y.presheaf.stalk y) := fun y ↦ by have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth fY y; infer_instance
    have : IsReduced Y := isReduced_of_isReduced_stalk Y
    exact isIntegral_of_irreducibleSpace_of_isReduced Y
  let ξs := genericPoint (TauCeti.specialFiber R fY).left; let ξ := TauCeti.specialFiberι R fY ξs
  have hξ_sp : ∀ y : Y, fY y = closedPoint R → ξ ⤳ y := fun y hy ↦ by
    obtain ⟨ys, rfl⟩ : y ∈ Set.range (TauCeti.specialFiberι R fY) := by rw [TauCeti.range_specialFiberι]; exact hy
    exact (genericPoint_specializes ys).map (TauCeti.specialFiberι R fY).continuous
  exact ⟨hGC, hIrr_s, hIrr_K, hInt_Y, ξ, ⟨(TauCeti.range_specialFiberι R fY).le ⟨ξs, rfl⟩, fun z hz hfz ↦ (hξ_sp z hfz).antisymm hz |>.eq.symm⟩, hξ_sp⟩

end IrredModel
end Lib.AlgebraicGeometry.Neron.Existence.BiratAux
