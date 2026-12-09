module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupLaw
public import Lib.AlgebraicGeometry.Neron.Existence.InvariantDiffForm
public import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawCodim1
import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawBiratAux
import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawBiratMul
import Mathlib.Tactic.Lemma
import TauCeti.CategoryTheory.Comma.Over

/-! # Minimal-Order Irreducible Model with Birational Group Law (BLR §§4.3–4.4, 5.1) -/
@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped CategoryTheory.MonObj

universe u
namespace Lib.AlgebraicGeometry.Neron.Existence
open BiratAux

/-! ### 1. Output structure -/

/-- A smooth separated quasi-compact model `M` of an abelian variety `A / K` with geometrically
connected irreducible special fibre, equipped with a `Spec R`-birational group law `L` generically
compatible with `μ[A.toOver]`. -/
structure BiratModelData (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) where
  M : SmoothGenericModel R K A
  separated_W : IsSeparated (M.W ↘ Spec (.of R))
  quasiCompact_W : QuasiCompact (M.W ↘ Spec (.of R))
  irreducible_specialFiber : IrreducibleSpace (TauCeti.specialFiber R (M.W ↘ Spec (.of R))).left
  geometricallyConnected_specialFiber : GeometricallyConnected (TauCeti.specialFiber R (M.W ↘ Spec (.of R))).hom
  L : BirationalGroupLaw (Over.mk (M.W ↘ Spec (.of R)))
  mul_generic_compat :
    letI X := Over.mk (M.W ↘ Spec (.of R))
    letI F := Over.pullback (Spec.algebraMap R K)
    letI j : F.obj X ⟶ A.toOver := M.genericIso.hom ≫ Over.homMk M.U.ι rfl
    F.map (Over.homMk L.mulHom L.mulOver : Over.mk (L.mulDom.ι ≫ (X ⊗ X).hom) ⟶ X) ≫ j =
      (F.map (Over.homMk (L.mulDom.ι ≫ prodFst X) (by rw [Category.assoc, Over.w]; rfl) :
          Over.mk (L.mulDom.ι ≫ (X ⊗ X).hom) ⟶ X) ≫ j) *
      (F.map (Over.homMk (L.mulDom.ι ≫ prodSnd X) (by rw [Category.assoc, Over.w]; rfl) :
          Over.mk (L.mulDom.ι ≫ (X ⊗ X).hom) ⟶ X) ≫ j)
  C : SmoothProperCoverData R K A
  ω : InvariantKaehlerBasis K A
  n₀ : ℤ
  diffFormOrder_C_ge : ∀ (y : C.M.W) (hy : IsGenericPointOfSpecialFiber (C.M.W ↘ Spec (.of R)) y), n₀ ≤ diffFormOrder C.M ω y hy
  diffFormOrder_M_eq : ∀ (y : M.W) (hy : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) y), diffFormOrder M ω y hy = n₀

attribute [instance] BiratModelData.separated_W BiratModelData.quasiCompact_W
  BiratModelData.irreducible_specialFiber BiratModelData.geometricallyConnected_specialFiber

/-! ### 2. Right shear, associativity domain, and `exists_biratModelData` -/
section MainConstruction

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TauCeti.IsStrictlyHenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {A : TauCeti.AlgebraicGeometry.AbelianVariety K}

private def conjSwap {S : Scheme.{u}} {X : Over S} (e : SBirationalIso (X ⊗ X) (X ⊗ X)) : SBirationalIso (X ⊗ X) (X ⊗ X) :=
  let sw := (β_ X X).hom.left; let swi := (β_ X X).inv.left
  have hhi : sw ≫ swi = 𝟙 (X ⊗ X).left := by rw [← Over.comp_left, Iso.hom_inv_id]; rfl
  have hih : swi ≫ sw = 𝟙 (X ⊗ X).left := by rw [← Over.comp_left, Iso.inv_hom_id]; rfl
  let swU (U : (X ⊗ X).left.Opens) : (sw ⁻¹ᵁ U).toScheme ≅ U.toScheme :=
    let f := IsOpenImmersion.lift U.ι ((sw ⁻¹ᵁ U).ι ≫ sw) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2)
    let g := IsOpenImmersion.lift (sw ⁻¹ᵁ U).ι (U.ι ≫ swi) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; change sw (swi (U.ι u)) ∈ U; rw [← Scheme.Hom.comp_apply, hih]; exact u.2)
    have hf : f ≫ U.ι = (sw ⁻¹ᵁ U).ι ≫ sw := IsOpenImmersion.lift_fac ..
    have hg : g ≫ (sw ⁻¹ᵁ U).ι = U.ι ≫ swi := IsOpenImmersion.lift_fac ..
    { hom := f, inv := g
      hom_inv_id := by rw [← cancel_mono (sw ⁻¹ᵁ U).ι, Category.assoc, hg, ← Category.assoc, hf, Category.assoc, hhi, Category.comp_id, Category.id_comp]
      inv_hom_id := by rw [← cancel_mono U.ι, Category.assoc, hf, ← Category.assoc, hg, Category.assoc, hih, Category.comp_id, Category.id_comp] }
  { source := sw ⁻¹ᵁ e.source, sDense_source := e.sDense_source.preimage_of_universallyOpen (Over.w (β_ X X).hom)
    target := sw ⁻¹ᵁ e.target, sDense_target := e.sDense_target.preimage_of_universallyOpen (Over.w (β_ X X).hom)
    iso := swU e.source ≪≫ e.iso ≪≫ (swU e.target).symm
    over := by
      have hf1 : (swU e.source).hom ≫ e.source.ι = (sw ⁻¹ᵁ e.source).ι ≫ sw := IsOpenImmersion.lift_fac ..
      have hg2 : (swU e.target).inv ≫ (sw ⁻¹ᵁ e.target).ι = e.target.ι ≫ swi := IsOpenImmersion.lift_fac ..
      dsimp only [Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Category.assoc, ← Category.assoc (swU e.target).inv, hg2, Category.assoc, Over.w (β_ X X).inv, e.over, ← Category.assoc, hf1, Category.assoc, Over.w (β_ X X).hom] }

private lemma conjSwap_hom_ι {S : Scheme.{u}} {X : Over S} (e : SBirationalIso (X ⊗ X) (X ⊗ X)) :
    ∃ h, (conjSwap e).iso.hom ≫ (conjSwap e).target.ι =
      IsOpenImmersion.lift e.source.ι ((conjSwap e).source.ι ≫ (β_ X X).hom.left) h ≫
        e.iso.hom ≫ e.target.ι ≫ (β_ X X).inv.left :=
  ⟨by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2,
    by dsimp only [conjSwap, Iso.trans_hom, Iso.symm_hom]; rw [Category.assoc, Category.assoc]; congr 2; exact IsOpenImmersion.lift_fac ..⟩

private lemma exists_assoc_open_of_comm {S : Scheme.{u}} {X : Over S} [Smooth X.hom]
    (U_sym : (X ⊗ X).left.Opens) (hmul : IsSDense (X ⊗ X).hom U_sym)
    (m : U_sym.toScheme ⟶ X.left) (hm_over : m ≫ X.hom = U_sym.ι ≫ (X ⊗ X).hom)
    (hsw_inv : (β_ X X).hom.left ⁻¹ᵁ U_sym = U_sym)
    (swSym : U_sym.toScheme ⟶ U_sym.toScheme) (hswSym_ι : swSym ≫ U_sym.ι = U_sym.ι ≫ (β_ X X).hom.left) (hswSym_m : swSym ≫ m = m)
    (ls : SBirationalIso (X ⊗ X) (X ⊗ X)) (hls_le : ls.source ≤ U_sym)
    (hls_snd : ls.iso.hom ≫ ls.target.ι ≫ prodSnd X = (X ⊗ X).left.homOfLE hls_le ≫ m) :
    let T := (X ⊗ X) ⊗ X
    ∃ (assocDom : T.left.Opens) (_ : IsSDense T.hom assocDom)
      (hL : Set.range (assocDom.ι ≫ (fst (X ⊗ X) X).left) ⊆ Set.range U_sym.ι)
      (hR : Set.range (assocDom.ι ≫ (α_ X X X).hom.left ≫ (snd X (X ⊗ X)).left) ⊆ Set.range U_sym.ι),
      Set.range (pullback.lift (IsOpenImmersion.lift U_sym.ι (assocDom.ι ≫ (fst (X ⊗ X) X).left) hL ≫ m)
        (assocDom.ι ≫ (snd (X ⊗ X) X).left) (by rw [Category.assoc, hm_over, IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w, Category.assoc, Over.w])) ⊆ Set.range U_sym.ι ∧
      Set.range (pullback.lift (assocDom.ι ≫ (α_ X X X).hom.left ≫ (fst X (X ⊗ X)).left)
        (IsOpenImmersion.lift U_sym.ι (assocDom.ι ≫ (α_ X X X).hom.left ≫ (snd X (X ⊗ X)).left) hR ≫ m)
        (by symm; rw [Category.assoc, hm_over, IsOpenImmersion.lift_fac_assoc, Category.assoc, Category.assoc, Over.w, Category.assoc, Over.w, Category.assoc, Over.w, Over.w])) ⊆ Set.range U_sym.ι := by
  intro T; let sw := (β_ X X).hom.left
  let p12 := (fst (X ⊗ X) X).left; let p3 := (snd (X ⊗ X) X).left
  let p1 := (α_ X X X).hom.left ≫ (fst X (X ⊗ X)).left; let p23 := (α_ X X X).hom.left ≫ (snd X (X ⊗ X)).left
  have hp12 : p12 ≫ (X ⊗ X).hom = T.hom := Over.w (fst (X ⊗ X) X); have hp3 : p3 ≫ X.hom = T.hom := Over.w (snd (X ⊗ X) X)
  have hp23 : p23 ≫ (X ⊗ X).hom = T.hom := by change ((α_ X X X).hom ≫ snd X (X ⊗ X)).left ≫ (X ⊗ X).hom = T.hom; exact Over.w _
  have : Smooth p12 := inferInstanceAs (Smooth (pullback.fst (X ⊗ X).hom X.hom))
  have : Smooth p23 := by
    have : IsIso (α_ X X X).hom.left := ((Over.forget S).mapIso (α_ X X X)).isIso_hom
    have : Smooth (snd X (X ⊗ X)).left := inferInstanceAs (Smooth (pullback.snd X.hom (X ⊗ X).hom))
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hls_inv_over : ls.iso.inv ≫ ls.source.ι ≫ (X ⊗ X).hom = ls.target.ι ≫ (X ⊗ X).hom := ls.symm.over
  let W₁ := p12 ⁻¹ᵁ ls.source; let W₁' := p12 ⁻¹ᵁ ls.target
  let φ₁_T : W₁.toScheme ⟶ T.left := pullback.lift ((p12 ∣_ ls.source) ≫ ls.iso.hom ≫ ls.target.ι) (W₁.ι ≫ p3)
    (by rw [Category.assoc, Category.assoc, ls.over, morphismRestrict_ι_assoc, hp12, Category.assoc, hp3])
  let φ₁i_T : W₁'.toScheme ⟶ T.left := pullback.lift ((p12 ∣_ ls.target) ≫ ls.iso.inv ≫ ls.source.ι) (W₁'.ι ≫ p3)
    (by rw [Category.assoc, Category.assoc, hls_inv_over, morphismRestrict_ι_assoc, hp12, Category.assoc, hp3])
  let φ₁ : W₁.toScheme ⟶ W₁'.toScheme := IsOpenImmersion.lift W₁'.ι φ₁_T (by
    rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; change p12 (φ₁_T w) ∈ ls.target
    rw [← Scheme.Hom.comp_apply, show φ₁_T ≫ p12 = _ from pullback.lift_fst .., Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact (ls.iso.hom ((p12 ∣_ ls.source) w)).2)
  let φ₁i : W₁'.toScheme ⟶ W₁.toScheme := IsOpenImmersion.lift W₁.ι φ₁i_T (by
    rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; change p12 (φ₁i_T w) ∈ ls.source
    rw [← Scheme.Hom.comp_apply, show φ₁i_T ≫ p12 = _ from pullback.lift_fst .., Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact (ls.iso.inv ((p12 ∣_ ls.target) w)).2)
  have hφ₁_ι : φ₁ ≫ W₁'.ι = φ₁_T := IsOpenImmersion.lift_fac ..; have hφ₁i_ι : φ₁i ≫ W₁.ι = φ₁i_T := IsOpenImmersion.lift_fac ..
  have : IsIso φ₁ := ⟨⟨φ₁i,
    by rw [← cancel_mono W₁.ι, Category.assoc, hφ₁i_ι, Category.id_comp]; apply pullback.hom_ext
       · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, show φ₁ ≫ (p12 ∣_ ls.target) = (p12 ∣_ ls.source) ≫ ls.iso.hom by rw [← cancel_mono ls.target.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hφ₁_ι, show φ₁_T ≫ p12 = _ from pullback.lift_fst .., Category.assoc], Category.assoc, Iso.hom_inv_id_assoc, morphismRestrict_ι]; rfl
       · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hφ₁_ι]; exact pullback.lift_snd ..,
    by rw [← cancel_mono W₁'.ι, Category.assoc, hφ₁_ι, Category.id_comp]; apply pullback.hom_ext
       · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, show φ₁i ≫ (p12 ∣_ ls.source) = (p12 ∣_ ls.target) ≫ ls.iso.inv by rw [← cancel_mono ls.source.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hφ₁i_ι, show φ₁i_T ≫ p12 = _ from pullback.lift_fst .., Category.assoc], Category.assoc, Iso.inv_hom_id_assoc, morphismRestrict_ι]; rfl
       · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hφ₁i_ι]; exact pullback.lift_snd ..⟩⟩
  let g₁ : W₁.toScheme ⟶ (X ⊗ X).left := φ₁ ≫ W₁'.ι ≫ p23
  have hg₁_over : g₁ ≫ (X ⊗ X).hom = W₁.ι ≫ T.hom := by
    change φ₁ ≫ W₁'.ι ≫ p23 ≫ (X ⊗ X).hom = W₁.ι ≫ T.hom
    rw [hp23, ← Category.assoc φ₁, hφ₁_ι, ← hp3, ← Category.assoc φ₁_T, show φ₁_T ≫ p3 = W₁.ι ≫ p3 from pullback.lift_snd .., Category.assoc, hp3]
  have hg₁_fst : g₁ ≫ prodFst X = (p12 ∣_ ls.source) ≫ (X ⊗ X).left.homOfLE hls_le ≫ m := by
    have hp23_1 : p23 ≫ prodFst X = p12 ≫ prodSnd X := congrArg Over.Hom.left (associator_hom_snd_fst X X X)
    change φ₁ ≫ W₁'.ι ≫ p23 ≫ prodFst X = _; rw [hp23_1, ← Category.assoc φ₁, hφ₁_ι, ← Category.assoc φ₁_T, show φ₁_T ≫ p12 = _ from pullback.lift_fst .., Category.assoc, Category.assoc, hls_snd]
  have hg₁_snd : g₁ ≫ prodSnd X = W₁.ι ≫ p3 := by
    have hp23_2 : p23 ≫ prodSnd X = p3 := congrArg Over.Hom.left (associator_hom_snd_snd X X X)
    change φ₁ ≫ W₁'.ι ≫ p23 ≫ prodSnd X = _; rw [hp23_2, ← Category.assoc φ₁, hφ₁_ι]; exact pullback.lift_snd ..
  let Ω₁ : T.left.Opens := W₁.ι ''ᵁ (g₁ ⁻¹ᵁ U_sym)
  have hΩ₁ : IsSDense T.hom Ω₁ := (ls.sDense_source.preimage_of_universallyOpen hp12).image_of_isSDense (hmul.preimage_of_universallyOpen hg₁_over)
  let rev : T ≅ T := α_ X X X ≪≫ β_ X (X ⊗ X) ≪≫ whiskerRightIso (β_ X X) X
  have hrev_p12 : rev.hom.left ≫ p12 = p23 ≫ sw := by
    have hO : rev.hom ≫ fst (X ⊗ X) X = (α_ X X X).hom ≫ snd X (X ⊗ X) ≫ (β_ X X).hom := by
      dsimp only [rev, Iso.trans_hom]
      rw [Category.assoc, Category.assoc, whiskerRightIso_hom, whiskerRight_fst, braiding_hom_fst_assoc]
    have hL := congrArg Over.Hom.left hO; simpa only [Over.comp_left, p12, p23, sw, Category.assoc] using hL
  have hrev_p3 : rev.hom.left ≫ p3 = p1 := by
    have hO : rev.hom ≫ snd (X ⊗ X) X = (α_ X X X).hom ≫ fst X (X ⊗ X) := by
      dsimp only [rev, Iso.trans_hom]
      rw [Category.assoc, Category.assoc, whiskerRightIso_hom, whiskerRight_snd, braiding_hom_snd]
    simpa only [Over.comp_left, p3, p1, Category.assoc] using congrArg Over.Hom.left hO
  have : IsIso rev.hom.left := ((Over.forget S).mapIso rev).isIso_hom
  let Ω₂ : T.left.Opens := rev.hom.left ⁻¹ᵁ Ω₁
  have hΩ₂ : IsSDense T.hom Ω₂ := hΩ₁.preimage_of_universallyOpen (Over.w rev.hom)
  let assocDom := Ω₁ ⊓ Ω₂
  have hA1 : assocDom ≤ W₁ := inf_le_left.trans fun _ ⟨u, _, hx⟩ ↦ hx ▸ u.2
  have hL : Set.range (assocDom.ι ≫ p12) ⊆ Set.range U_sym.ι := by rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; exact hls_le (hA1 w.2)
  have hA2 : Set.range (assocDom.ι ≫ rev.hom.left) ⊆ Set.range W₁.ι := by
    rintro _ ⟨w, rfl⟩; obtain ⟨u, _, hu⟩ := w.2.2; rw [Scheme.Opens.range_ι]; exact hu ▸ u.2
  have hR : Set.range (assocDom.ι ≫ p23) ⊆ Set.range U_sym.ι := by
    rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨u, _, hu⟩ := w.2.2
    have hsw : sw (p23 (assocDom.ι w)) ∈ U_sym := by
      rw [← Scheme.Hom.comp_apply, ← hrev_p12, Scheme.Hom.comp_apply]
      change p12 (rev.hom.left (assocDom.ι w)) ∈ U_sym
      rw [show rev.hom.left (assocDom.ι w) = W₁.ι u from hu.symm]; exact hls_le u.2
    exact hsw_inv ▸ show p23 (assocDom.ι w) ∈ sw ⁻¹ᵁ U_sym from hsw
  have hp1 : p1 ≫ X.hom = T.hom := by change ((α_ X X X).hom ≫ fst X (X ⊗ X)).left ≫ X.hom = T.hom; exact Over.w _
  refine ⟨assocDom, hΩ₁.inf hΩ₂, hL, hR, ?_, ?_⟩
  · have hEq1 : pullback.lift (IsOpenImmersion.lift U_sym.ι (assocDom.ι ≫ p12) hL ≫ m) (assocDom.ι ≫ p3)
        (by rw [Category.assoc, hm_over, IsOpenImmersion.lift_fac_assoc, Category.assoc, hp12, Category.assoc, hp3]) = T.left.homOfLE hA1 ≫ g₁ := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, show g₁ ≫ pullback.fst X.hom X.hom = (p12 ∣_ ls.source) ≫ (X ⊗ X).left.homOfLE hls_le ≫ m from hg₁_fst,
          ← Category.assoc, ← Category.assoc]; congr 1
        rw [← cancel_mono U_sym.ι, IsOpenImmersion.lift_fac, Category.assoc, Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
      · rw [pullback.lift_snd, Category.assoc, show g₁ ≫ pullback.snd X.hom X.hom = W₁.ι ≫ p3 from hg₁_snd, Scheme.homOfLE_ι_assoc]
    rw [hEq1]; rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨u, hu, hwu⟩ := w.2.1
    have : T.left.homOfLE hA1 w = u := W₁.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hwu.symm)
    rw [Scheme.Hom.comp_apply, this]; exact hu
  · let r := IsOpenImmersion.lift W₁.ι (assocDom.ι ≫ rev.hom.left) hA2
    have hr_ι : r ≫ W₁.ι = assocDom.ι ≫ rev.hom.left := IsOpenImmersion.lift_fac ..
    have hEq2 : pullback.lift (assocDom.ι ≫ p1) (IsOpenImmersion.lift U_sym.ι (assocDom.ι ≫ p23) hR ≫ m)
        (by symm; rw [Category.assoc, hm_over, IsOpenImmersion.lift_fac_assoc, Category.assoc, hp23, Category.assoc, hp1]) = r ≫ g₁ ≫ sw := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, Category.assoc, show sw ≫ pullback.fst X.hom X.hom = prodSnd X from congrArg Over.Hom.left (braiding_hom_fst X X),
          hg₁_snd, ← Category.assoc r W₁.ι p3, hr_ι, Category.assoc, hrev_p3]
      · have hL_eq : IsOpenImmersion.lift U_sym.ι (assocDom.ι ≫ p23) hR ≫ swSym =
            r ≫ (p12 ∣_ ls.source) ≫ (X ⊗ X).left.homOfLE hls_le := by
          rw [← cancel_mono U_sym.ι, Category.assoc, hswSym_ι, IsOpenImmersion.lift_fac_assoc]
          simp only [Category.assoc]
          rw [Scheme.homOfLE_ι, morphismRestrict_ι, ← Category.assoc r W₁.ι p12, hr_ι, Category.assoc assocDom.ι, hrev_p12]
        rw [pullback.lift_snd]
        calc IsOpenImmersion.lift U_sym.ι (assocDom.ι ≫ p23) hR ≫ m
            = (IsOpenImmersion.lift U_sym.ι (assocDom.ι ≫ p23) hR ≫ swSym) ≫ m := by rw [Category.assoc, hswSym_m]
          _ = (r ≫ (p12 ∣_ ls.source) ≫ (X ⊗ X).left.homOfLE hls_le) ≫ m := by rw [hL_eq]
          _ = r ≫ g₁ ≫ sw ≫ pullback.snd X.hom X.hom := by
            rw [Category.assoc, Category.assoc, show sw ≫ pullback.snd X.hom X.hom = prodFst X from congrArg Over.Hom.left (braiding_hom_snd X X),
              hg₁_fst]
    rw [hEq2]; rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨u, hu, hwu⟩ := w.2.2
    have hru : r w = u := W₁.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hr_ι, Scheme.Hom.comp_apply]; exact hwu.symm)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hru]
    change sw (g₁ u) ∈ U_sym; dsimp only [sw]
    exact (hsw_inv.symm ▸ hu : g₁ u ∈ (β_ X X).hom.left ⁻¹ᵁ U_sym)

/-- Every abelian variety over the fraction field of a strictly Henselian DVR admits a smooth
separated quasi-compact model with irreducible special fibre and a `Spec R`-birational group law
generically compatible with the group law on `A` (BLR §§4.3–4.4, 5.1). -/
theorem exists_biratModelData (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    Nonempty (BiratModelData R K A) := by
  obtain ⟨C⟩ := exists_smoothProperCoverData R K A; obtain ⟨ω⟩ := exists_invariantKaehlerBasis K A
  obtain ⟨M₀, n₀, η₀, hη₀, hSep, hQC, hIrr₀, hsp₀, hn₀_le, hord₀⟩ := exists_irred_minOrder_model C ω
  obtain ⟨hGC₀, hIrr_s, hIrr_K, hInt_Y, ξ, hξ, hξ_sp⟩ := irreducible_prod_fibers M₀
  obtain ⟨x₁K, U_sym, hξ_sym, m, hm_over, hsw_inv, hm_compat, swSym, hswSym_ι, hswSym_m⟩ :=
    exists_symm_mul C ω M₀ n₀ η₀ hη₀ hsp₀ hn₀_le hord₀ ξ hξ hξ_sp
  obtain ⟨leftShear, hls_le, hls_fst, hls_snd⟩ := leftShear_of_symm_mul ω M₀ x₁K n₀ η₀ hη₀ hsp₀ hord₀ ξ hξ hξ_sp U_sym hξ_sym m hm_over hm_compat
  let X₀ := Over.mk (M₀.W ↘ Spec (.of R)); let Y := (X₀ ⊗ X₀).left; let fY := (X₀ ⊗ X₀).hom
  let M₁ := M₀.translate x₁K⁻¹; let F := Over.pullback (Spec.algebraMap R K); let j₁ : F.obj X₀ ⟶ A.toOver := M₁.genericIso.hom ≫ Over.homMk M₁.U.ι rfl
  have : Smooth X₀.hom := M₀.smooth; have : Smooth fY := inferInstanceAs (Smooth (pullback.fst X₀.hom X₀.hom ≫ X₀.hom))
  have hm_over' : m ≫ X₀.hom = U_sym.ι ≫ fY := hm_over
  let ls : SBirationalIso (X₀ ⊗ X₀) (X₀ ⊗ X₀) := leftShear
  let rightShear := conjSwap ls; have hrs_le : rightShear.source ≤ U_sym := fun z hz ↦ hsw_inv ▸ hls_le hz
  have hbi_fst : (β_ X₀ X₀).inv.left ≫ prodFst X₀ = prodSnd X₀ := congrArg Over.Hom.left (braiding_inv_fst X₀ X₀)
  have hbi_snd : (β_ X₀ X₀).inv.left ≫ prodSnd X₀ = prodFst X₀ := congrArg Over.Hom.left (braiding_inv_snd X₀ X₀)
  obtain ⟨wcs, hcs⟩ := conjSwap_hom_ι ls
  have hrs_fst : rightShear.iso.hom ≫ rightShear.target.ι ≫ prodFst X₀ = Y.homOfLE hrs_le ≫ m := by
    have hL : IsOpenImmersion.lift ls.source.ι ((conjSwap ls).source.ι ≫ (β_ X₀ X₀).hom.left) wcs ≫ Y.homOfLE hls_le ≫ swSym =
        Y.homOfLE hrs_le := by
      rw [← cancel_mono U_sym.ι, Category.assoc, Scheme.homOfLE_ι, Category.assoc, hswSym_ι, Scheme.homOfLE_ι_assoc,
        ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc,
        show (β_ X₀ X₀).hom.left ≫ (β_ X₀ X₀).hom.left = 𝟙 Y from congrArg Over.Hom.left (SymmetricCategory.symmetry X₀ X₀), Category.comp_id]
    calc rightShear.iso.hom ≫ rightShear.target.ι ≫ prodFst X₀
        = (IsOpenImmersion.lift ls.source.ι ((conjSwap ls).source.ι ≫ (β_ X₀ X₀).hom.left) wcs ≫ Y.homOfLE hls_le) ≫ m := by
          rw [← Category.assoc, hcs, Category.assoc, Category.assoc, Category.assoc ls.target.ι, hbi_fst, hls_snd, ← Category.assoc]
      _ = (IsOpenImmersion.lift ls.source.ι ((conjSwap ls).source.ι ≫ (β_ X₀ X₀).hom.left) wcs ≫ Y.homOfLE hls_le ≫ swSym) ≫ m := by
          rw [Category.assoc, Category.assoc, Category.assoc, hswSym_m]
      _ = Y.homOfLE hrs_le ≫ m := by rw [hL]
  have hrs_snd : rightShear.iso.hom ≫ rightShear.target.ι ≫ prodSnd X₀ = rightShear.source.ι ≫ prodSnd X₀ := by
    rw [← Category.assoc, hcs, Category.assoc, Category.assoc, Category.assoc ls.target.ι, hbi_snd, hls_fst, IsOpenImmersion.lift_fac_assoc, Category.assoc,
      show (β_ X₀ X₀).hom.left ≫ prodFst X₀ = prodSnd X₀ from congrArg Over.Hom.left (braiding_hom_fst X₀ X₀)]
  obtain ⟨assocDom, hA_sd, hA_L, hA_R, hA_OL, hA_OR⟩ := exists_assoc_open_of_comm U_sym
    (isSDense_of_irreducible_fibers (K := K) fY U_sym hξ_sym hξ.1) m hm_over' hsw_inv swSym hswSym_ι hswSym_m ls hls_le hls_snd
  have : Smooth ((X₀ ⊗ X₀) ⊗ X₀).hom := by change Smooth (pullback.fst fY X₀.hom ≫ fY); infer_instance
  have hAssoc : IsOpenImmersion.lift U_sym.ι (pullback.lift (IsOpenImmersion.lift U_sym.ι (assocDom.ι ≫ (fst (X₀ ⊗ X₀) X₀).left) hA_L ≫ m) (assocDom.ι ≫ (snd (X₀ ⊗ X₀) X₀).left) _) hA_OL ≫ m =
      IsOpenImmersion.lift U_sym.ι (pullback.lift (assocDom.ι ≫ (α_ X₀ X₀ X₀).hom.left ≫ (fst X₀ (X₀ ⊗ X₀)).left) (IsOpenImmersion.lift U_sym.ι (assocDom.ι ≫ (α_ X₀ X₀ X₀).hom.left ≫ (snd X₀ (X₀ ⊗ X₀)).left) hA_R ≫ m) _) hA_OR ≫ m := by
    let lL := IsOpenImmersion.lift U_sym.ι (assocDom.ι ≫ (fst (X₀ ⊗ X₀) X₀).left) hA_L
    let lR := IsOpenImmersion.lift U_sym.ι (assocDom.ι ≫ (α_ X₀ X₀ X₀).hom.left ≫ (snd X₀ (X₀ ⊗ X₀)).left) hA_R
    have hlL_ov : lL ≫ U_sym.ι ≫ fY = assocDom.ι ≫ ((X₀ ⊗ X₀) ⊗ X₀).hom := by rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w]
    have hlR_ov : lR ≫ U_sym.ι ≫ fY = assocDom.ι ≫ ((X₀ ⊗ X₀) ⊗ X₀).hom := by rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, Category.assoc, Over.w, Over.w]
    let lOL := IsOpenImmersion.lift U_sym.ι (pullback.lift (lL ≫ m) (assocDom.ι ≫ (snd (X₀ ⊗ X₀) X₀).left) (by rw [Category.assoc, hm_over', hlL_ov, Category.assoc, Over.w])) hA_OL
    let lOR := IsOpenImmersion.lift U_sym.ι (pullback.lift (assocDom.ι ≫ (α_ X₀ X₀ X₀).hom.left ≫ (fst X₀ (X₀ ⊗ X₀)).left) (lR ≫ m) (by symm; rw [Category.assoc, hm_over', hlR_ov, Category.assoc, Category.assoc, Over.w, Over.w])) hA_OR
    have hlOL_snd : lOL ≫ U_sym.ι ≫ prodSnd X₀ = assocDom.ι ≫ (snd (X₀ ⊗ X₀) X₀).left := by
      rw [IsOpenImmersion.lift_fac_assoc]; exact pullback.lift_snd ..
    have hlOR_fst : lOR ≫ U_sym.ι ≫ prodFst X₀ = assocDom.ι ≫ (α_ X₀ X₀ X₀).hom.left ≫ (fst X₀ (X₀ ⊗ X₀)).left := by
      rw [IsOpenImmersion.lift_fac_assoc]; exact pullback.lift_fst ..
    have hlOL_ov : lOL ≫ U_sym.ι ≫ fY = assocDom.ι ≫ ((X₀ ⊗ X₀) ⊗ X₀).hom := by
      rw [show fY = prodSnd X₀ ≫ X₀.hom from (Over.w (snd X₀ X₀)).symm, reassoc_of% hlOL_snd, Over.w]
    have hlOR_ov : lOR ≫ U_sym.ι ≫ fY = assocDom.ι ≫ ((X₀ ⊗ X₀) ⊗ X₀).hom := by
      rw [show fY = prodFst X₀ ≫ X₀.hom from (Over.w (fst X₀ X₀)).symm, reassoc_of% hlOR_fst,
        ← Category.assoc ((α_ X₀ X₀ X₀).hom.left),
        show ((α_ X₀ X₀ X₀).hom.left ≫ (fst X₀ (X₀ ⊗ X₀)).left) ≫ X₀.hom = ((X₀ ⊗ X₀) ⊗ X₀).hom from Over.w ((α_ X₀ X₀ X₀).hom ≫ fst X₀ (X₀ ⊗ X₀))]
    change lOL ≫ m = lOR ≫ m
    refine @ext_of_generic_mark R K _ _ _ _ _ _ A _ (assocDom.ι ≫ ((X₀ ⊗ X₀) ⊗ X₀).hom) inferInstance M₁ hSep _ _
      (by change (lOL ≫ m) ≫ X₀.hom = _; rw [Category.assoc, hm_over', hlOL_ov])
      (by change (lOR ≫ m) ≫ X₀.hom = _; rw [Category.assoc, hm_over', hlOR_ov]) ?_
    have hstep : ∀ {Z : Over (Spec (.of R))} (ψ : Z ⟶ Over.mk (U_sym.ι ≫ fY)),
        F.map (ψ ≫ (Over.homMk m hm_over' : Over.mk (U_sym.ι ≫ fY) ⟶ X₀)) ≫ j₁ =
          (F.map (ψ ≫ (Over.homMk (U_sym.ι ≫ prodFst X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_sym.ι ≫ fY) ⟶ X₀)) ≫ j₁) *
          (F.map (ψ ≫ (Over.homMk (U_sym.ι ≫ prodSnd X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_sym.ι ≫ fY) ⟶ X₀)) ≫ j₁) := fun ψ ↦ by
      rw [F.map_comp, Category.assoc, hm_compat, MonObj.comp_mul, ← Category.assoc (F.map _), ← F.map_comp, ← Category.assoc (F.map _), ← F.map_comp]
    let ψOL : Over.mk (assocDom.ι ≫ ((X₀ ⊗ X₀) ⊗ X₀).hom) ⟶ Over.mk (U_sym.ι ≫ fY) := Over.homMk lOL hlOL_ov
    let ψL : Over.mk (assocDom.ι ≫ ((X₀ ⊗ X₀) ⊗ X₀).hom) ⟶ Over.mk (U_sym.ι ≫ fY) := Over.homMk lL hlL_ov
    let ψOR : Over.mk (assocDom.ι ≫ ((X₀ ⊗ X₀) ⊗ X₀).hom) ⟶ Over.mk (U_sym.ι ≫ fY) := Over.homMk lOR hlOR_ov
    let ψR : Over.mk (assocDom.ι ≫ ((X₀ ⊗ X₀) ⊗ X₀).hom) ⟶ Over.mk (U_sym.ι ≫ fY) := Over.homMk lR hlR_ov
    change F.map (ψOL ≫ (Over.homMk m hm_over' : Over.mk (U_sym.ι ≫ fY) ⟶ X₀)) ≫ j₁ = F.map (ψOR ≫ (Over.homMk m hm_over' : Over.mk (U_sym.ι ≫ fY) ⟶ X₀)) ≫ j₁
    rw [hstep ψOL, hstep ψOR,
      show ψOL ≫ (Over.homMk (U_sym.ι ≫ prodFst X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_sym.ι ≫ fY) ⟶ X₀) =
        ψL ≫ (Over.homMk m hm_over' : Over.mk (U_sym.ι ≫ fY) ⟶ X₀) from Over.OverMorphism.ext (by change lOL ≫ U_sym.ι ≫ prodFst X₀ = lL ≫ m; rw [IsOpenImmersion.lift_fac_assoc]; exact pullback.lift_fst ..),
      show ψOR ≫ (Over.homMk (U_sym.ι ≫ prodSnd X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_sym.ι ≫ fY) ⟶ X₀) =
        ψR ≫ (Over.homMk m hm_over' : Over.mk (U_sym.ι ≫ fY) ⟶ X₀) from Over.OverMorphism.ext (by change lOR ≫ U_sym.ι ≫ prodSnd X₀ = lR ≫ m; rw [IsOpenImmersion.lift_fac_assoc]; exact pullback.lift_snd ..),
      hstep ψL, hstep ψR, _root_.mul_assoc]
    congr 1
    · congr 2; apply Over.OverMorphism.ext
      change lL ≫ U_sym.ι ≫ prodFst X₀ = lOR ≫ U_sym.ι ≫ prodFst X₀
      rw [IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc, show pullback.lift _ _ _ ≫ prodFst X₀ = _ from pullback.lift_fst .., Category.assoc]
      exact congrArg (assocDom.ι ≫ ·) (congrArg Over.Hom.left (associator_hom_fst X₀ X₀ X₀)).symm
    · congr 1
      · congr 2; apply Over.OverMorphism.ext; simp only [ψL, ψR, lL, lR, Over.comp_left, Over.homMk_left, IsOpenImmersion.lift_fac_assoc, Category.assoc]
        exact congrArg (assocDom.ι ≫ ·) (congrArg Over.Hom.left (associator_hom_snd_fst X₀ X₀ X₀)).symm
      · congr 2; apply Over.OverMorphism.ext
        change lOL ≫ U_sym.ι ≫ prodSnd X₀ = lR ≫ U_sym.ι ≫ prodSnd X₀
        have hlR_snd : lR ≫ U_sym.ι ≫ prodSnd X₀ = (assocDom.ι ≫ (α_ X₀ X₀ X₀).hom.left ≫ (snd X₀ (X₀ ⊗ X₀)).left) ≫ prodSnd X₀ := IsOpenImmersion.lift_fac_assoc ..
        rw [hlOL_snd, hlR_snd, Category.assoc, Category.assoc]
        exact congrArg (assocDom.ι ≫ ·) (congrArg Over.Hom.left (associator_hom_snd_snd X₀ X₀ X₀)).symm
  exact ⟨⟨M₁, hSep, hQC, hIrr₀, hGC₀,
    { mulDom := U_sym, sDense_mulDom := isSDense_of_irreducible_fibers (K := K) fY U_sym hξ_sym hξ.1
      mulHom := m, mulOver := hm_over, leftShear := leftShear, leftShear_le := hls_le, leftShear_fst := hls_fst, leftShear_snd := hls_snd
      rightShear := rightShear, rightShear_le := hrs_le, rightShear_fst := hrs_fst, rightShear_snd := hrs_snd
      assocDom := assocDom, sDense_assocDom := hA_sd, assocLeftIn := hA_L, assocRightIn := hA_R
      assocOuterLeftIn := hA_OL, assocOuterRightIn := hA_OR, assoc_eq := hAssoc }, hm_compat, C, ω, n₀, hn₀_le,
    fun y hy ↦ by have heq : y = η₀ := (hy.2 η₀ (hsp₀ y hy.1) hη₀.1).symm; subst heq; exact (diffFormOrder_translate M₀ ω x₁K⁻¹ y hy).trans hord₀⟩⟩

end MainConstruction
end Lib.AlgebraicGeometry.Neron.Existence
