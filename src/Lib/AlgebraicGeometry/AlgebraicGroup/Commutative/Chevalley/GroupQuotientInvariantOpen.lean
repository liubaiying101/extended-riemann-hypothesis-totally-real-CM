module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.FormalCocycle
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientSlice
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientSliceAux
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Generic Finiteness and `H`-Invariant Open with Finite Étale Slice (`GroupQuotientInvariantOpen`)

Proves:
1. `exists_finite_etale_open_of_etale_dominant`: an étale separated finite-presentation morphism
   `f : X ⟶ Y` between integral schemes is finite, étale, and surjective over a nonempty open
   `W₁ : Y.Opens`, via Zariski's Main Theorem.
2. `exists_finite_etale_invariant_slice`: combines `exists_etale_transverse_slice` and (1) to obtain
   a nonempty `H`-invariant open `W ⊆ G` and an open `U_S ⊆ S'` of the transverse slice such that
   the restricted multiplication `H × U_S ⟶ W` is finite, étale, and surjective.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

universe u

@[reassoc (attr := simp)]
private lemma liftToOpen_comp_ι' {S : Scheme.{u}} {X Y : Over S} (W : Y.left.Opens)
    (f : X ⟶ Y) (hf : ∀ x, f.left x ∈ W) : liftToOpen W f hf ≫ openι W = f := by
  ext1; simp [liftToOpen, openι, IsOpenImmersion.lift_fac]

private lemma eq_genericPoint_of_fromNormalization_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [IsSeparated f] [IsIntegral X] [IsIntegral Y] [IsDominant f]
    {z : f.normalization} (hz : f.fromNormalization z = genericPoint Y) :
    z = genericPoint f.normalization := by
  let g := f.fromNormalization
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (genericPoint Y))
  let V : f.normalization.Opens := g ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage g
  have hzV : z ∈ V := by change g z ∈ U; rw [hz]; exact hyU
  have hgenV : genericPoint f.normalization ∈ V :=
    ((genericPoint_spec f.normalization).mem_open_set_iff V.isOpen).mpr ⟨z, trivial, hzV⟩
  have hgen_eq : g (genericPoint f.normalization) = genericPoint Y := by
    have : IsDominant g := by
      have : IsDominant (f.toNormalization ≫ g) := by simpa [g] using ‹IsDominant f›
      exact IsDominant.of_comp f.toNormalization g
    exact g.genericPoint_eq_of_isDominant
  let p_gen := hV.primeIdealOf ⟨genericPoint f.normalization, hgenV⟩
  let q := hV.primeIdealOf ⟨z, hzV⟩
  have hle : p_gen ≤ q := by
    rw [PrimeSpectrum.le_iff_specializes]
    have hsp : (⟨genericPoint f.normalization, hgenV⟩ : V) ⤳ ⟨z, hzV⟩ :=
      V.ι.isOpenEmbedding.isInducing.specializes_iff.mp (genericPoint_specializes z)
    exact hsp.map hV.isoSpec.hom.continuous
  have hcomap (w : f.normalization) (hw : w ∈ V) :
      (hV.primeIdealOf ⟨w, hw⟩).comap (g.appLE U V le_rfl).hom = hU.primeIdealOf ⟨g w, hw⟩ :=
    IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hw
  have hcomap_eq :
      q.asIdeal.comap (g.app U).hom = p_gen.asIdeal.comap (g.app U).hom := by
    have h1 := congrArg PrimeSpectrum.asIdeal (hcomap z hzV)
    have h2 := congrArg PrimeSpectrum.asIdeal (hcomap (genericPoint f.normalization) hgenV)
    rw [PrimeSpectrum.comap_asIdeal] at h1 h2
    change q.asIdeal.comap (g.appLE U V le_rfl).hom = _ at h1
    change p_gen.asIdeal.comap (g.appLE U V le_rfl).hom = _ at h2
    change q.asIdeal.comap (g.app U).hom = p_gen.asIdeal.comap (g.app U).hom
    rw [Scheme.Hom.app_eq_appLE, h1, h2]
    congr 2
    exact Subtype.ext (hz.trans hgen_eq.symm)
  have heq_p : p_gen = q := by
    refine PrimeSpectrum.ext (eq_of_le_of_not_lt hle fun hlt ↦ ?_)
    algebraize [(g.app U).hom]
    have : Algebra.IsIntegral Γ(Y, U) Γ(f.normalization, V) :=
      algebraMap_isIntegral_iff.mp
        (by rw [RingHom.algebraMap_toAlgebra]; exact IsIntegralHom.isIntegral_app g U hU)
    have hlt' := Ideal.IsIntegral.under_lt_under (R := Γ(Y, U)) (A := Γ(f.normalization, V)) hlt
    exact hlt'.ne hcomap_eq.symm
  have hinj : Function.Injective hV.isoSpec.hom :=
    (ConcreteCategory.bijective_of_isIso hV.isoSpec.hom.base).1
  exact congrArg Subtype.val (hinj heq_p).symm

/-- **Generic finiteness of an étale dominant morphism.**
Given an étale separated finite-presentation morphism `f : X ⟶ Y` between integral schemes
(with `Nonempty X`), there exists a nonempty open `W₁ : Y.Opens` such that `f ∣_ W₁` is
`IsFinite`, `Etale`, and `Surjective`. -/
theorem exists_finite_etale_open_of_etale_dominant {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Etale f] [QuasiCompact f] [LocallyOfFinitePresentation f] [IsSeparated f]
    [IsIntegral X] [IsIntegral Y] [Nonempty X] :
    ∃ W₁ : Y.Opens, Nonempty W₁ ∧ IsFinite (f ∣_ W₁) ∧ Etale (f ∣_ W₁) ∧ Surjective (f ∣_ W₁) := by
  have : IsDominant f := Scheme.Hom.isDominant_of_isOpenMap f f.isOpenMap
  let e := f.toNormalization
  let g := f.fromNormalization
  let C : Set f.normalization := (e.opensRange : Set f.normalization)ᶜ
  have hC : IsClosed C := e.opensRange.isOpen.isClosed_compl
  let W₁ : Y.Opens := ⟨(g '' C)ᶜ, (g.isClosedMap C hC).isOpen_compl⟩
  have hW₁_ne : Nonempty W₁ := by
    refine ⟨⟨genericPoint Y, ?_⟩⟩
    rintro ⟨z, hzC, hzg⟩
    have hz_gen : z = genericPoint f.normalization :=
      eq_genericPoint_of_fromNormalization_eq f hzg
    have : IsDominant e := inferInstance
    have hmem : genericPoint f.normalization ∈ e.opensRange := by
      rw [← e.genericPoint_eq_of_isDominant]; exact ⟨genericPoint X, rfl⟩
    exact hzC (hz_gen ▸ hmem)
  have he_surj : Surjective (e ∣_ g ⁻¹ᵁ W₁) := ⟨fun z ↦ by
    have hzC : z.1 ∉ C := fun hzC ↦ z.2 ⟨z.1, hzC, rfl⟩
    obtain ⟨x, hx⟩ : z.1 ∈ e.opensRange := by simpa [C] using hzC
    refine ⟨⟨x, ?_⟩, Subtype.ext ?_⟩
    · change g (e x) ∈ W₁; rw [hx]; exact z.2
    · exact (morphismRestrict_base_coe e (g ⁻¹ᵁ W₁) ⟨x, by change g (e x) ∈ W₁; rw [hx]; exact z.2⟩).trans hx⟩
  have he_iso : IsIso (e ∣_ g ⁻¹ᵁ W₁) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, he_surj⟩
  have hpre_eq' : f ⁻¹ᵁ W₁ = e ⁻¹ᵁ g ⁻¹ᵁ W₁ :=
    (congrArg (· ⁻¹ᵁ W₁) f.toNormalization_fromNormalization.symm).trans
      (Scheme.Hom.comp_preimage e g W₁)
  let iso_e : (f ⁻¹ᵁ W₁).toScheme ⟶ (g ⁻¹ᵁ W₁).toScheme :=
    (X.isoOfEq hpre_eq').hom ≫ (e ∣_ g ⁻¹ᵁ W₁)
  have : IsIso iso_e := inferInstance
  have hcomp : f ∣_ W₁ = iso_e ≫ (g ∣_ W₁) := by
    rw [← cancel_mono W₁.ι, morphismRestrict_ι, Category.assoc, morphismRestrict_ι]
    dsimp [iso_e]
    rw [Category.assoc, morphismRestrict_ι_assoc, Scheme.isoOfEq_hom_ι_assoc,
      f.toNormalization_fromNormalization]
  have hg_eq : g ∣_ W₁ = inv iso_e ≫ (f ∣_ W₁) := by rw [hcomp, IsIso.inv_hom_id_assoc]
  have hft : LocallyOfFiniteType (g ∣_ W₁) := by rw [hg_eq]; infer_instance
  have hfin_g : IsFinite (g ∣_ W₁) :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr ⟨inferInstance, hft⟩
  have hfin_f : IsFinite (f ∣_ W₁) := by rw [hcomp]; infer_instance
  have hdom_g : IsDominant (g ∣_ W₁) := by
    have : IsDominant (f ∣_ W₁) := IsZariskiLocalAtTarget.restrict ‹_› W₁
    rw [hg_eq]; infer_instance
  have hsurj_g : Surjective (g ∣_ W₁) := ⟨fun y ↦ by
    have hrange : Set.range (g ∣_ W₁) = Set.univ := by
      rw [← (g ∣_ W₁).isClosedMap.isClosed_range.closure_eq, hdom_g.denseRange.closure_range]
    exact hrange.ge (Set.mem_univ y)⟩
  have hsurj_f : Surjective (f ∣_ W₁) := by rw [hcomp]; infer_instance
  exact ⟨W₁, hW₁_ne, hfin_f, inferInstance, hsurj_f⟩

private lemma mulLeftIso_inv_comp_point {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A : C} [GrpObj A] (f g : 𝟙_ C ⟶ A) : g ≫ (mulLeftIso f).inv = f⁻¹ * g := by
  change g ≫ ((toUnit A ≫ f)⁻¹ * 𝟙 A) = f⁻¹ * g
  rw [MonObj.comp_mul, Category.comp_id, ← GrpObj.comp_inv, ← Category.assoc,
    toUnit_unique (g ≫ toUnit A) (𝟙 _), Category.id_comp]

private lemma isPullback_id_tensor_openι {S : Scheme.{u}} (H X : Over S) (U : X.left.Opens) :
    IsPullback (𝟙 H ⊗ₘ openι U).left (snd H (Over.mk (U.ι ≫ X.hom))).left (snd H X).left U.ι := by
  refine IsPullback.of_isLimit' ⟨by rw [← Over.comp_left, tensorHom_snd]; rfl⟩ <|
    PullbackCone.IsLimit.mk _
    (fun c ↦ pullback.lift (c.fst ≫ (fst H X).left) c.snd (by
      rw [Category.assoc, Over.w (fst H X), ← Over.w (snd H X), ← Category.assoc, c.condition]; rfl))
    (fun c ↦ pullback.hom_ext
      (by rw [Category.assoc, ← Over.fst_left, ← Over.comp_left, tensorHom_fst]; simp)
      (by rw [Category.assoc, ← Over.snd_left, ← Over.comp_left, tensorHom_snd]
          simpa [openι] using c.condition.symm))
    (fun c ↦ by simp)
    (fun c m hm₁ hm₂ ↦ pullback.hom_ext
      (by rw [pullback.lift_fst, ← hm₁, Category.assoc, ← Over.fst_left, ← Over.comp_left,
        tensorHom_fst, Over.comp_left, Over.id_left, Category.comp_id])
      (by simpa using hm₂))

private lemma isFinite_and_surjective_of_conj {X Y : Scheme.{u}} (f : X ⟶ Y) (e : X ⟶ X) (b : Y ⟶ Y)
    [IsIso e] [IsIso b] (hact : e ≫ f = f ≫ b) (W₁ : Y.Opens)
    (hfin : IsFinite (f ∣_ W₁)) (hsurj : Surjective (f ∣_ W₁)) :
    IsFinite (f ∣_ (b ⁻¹ᵁ W₁)) ∧ Surjective (f ∣_ (b ⁻¹ᵁ W₁)) := by
  let U₁ := f ⁻¹ᵁ W₁
  let U_h := f ⁻¹ᵁ (b ⁻¹ᵁ W₁)
  have hU_eq : U_h = e ⁻¹ᵁ U₁ := by
    change f ⁻¹ᵁ (b ⁻¹ᵁ W₁) = e ⁻¹ᵁ (f ⁻¹ᵁ W₁)
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hact]
  let φ_src : U_h.toScheme ⟶ U₁.toScheme := (X.isoOfEq hU_eq).hom ≫ (e ∣_ U₁)
  let φ_tgt : (b ⁻¹ᵁ W₁).toScheme ⟶ W₁.toScheme := b ∣_ W₁
  have : IsIso φ_src := inferInstance
  have : IsIso φ_tgt := inferInstance
  have hsq : (f ∣_ (b ⁻¹ᵁ W₁)) ≫ φ_tgt = φ_src ≫ (f ∣_ W₁) := by
    rw [← cancel_mono W₁.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      morphismRestrict_ι_assoc, morphismRestrict_ι]
    dsimp [φ_src]
    rw [Category.assoc, morphismRestrict_ι_assoc, Scheme.isoOfEq_hom_ι_assoc, hact]
  have hfin_comp : IsFinite ((f ∣_ (b ⁻¹ᵁ W₁)) ≫ φ_tgt) := by rw [hsq]; infer_instance
  have hsurj_f : Surjective (f ∣_ (b ⁻¹ᵁ W₁)) := by
    rw [← Category.comp_id (f ∣_ _), ← IsIso.hom_inv_id φ_tgt, ← Category.assoc, hsq]
    infer_instance
  exact ⟨IsFinite.of_comp _ φ_tgt, hsurj_f⟩

private lemma surjective_morphismRestrict_iSup {X Y : Scheme.{u}} (f : X ⟶ Y)
    {J : Type*} (W_h : J → Y.Opens) (hsurj : ∀ j, Surjective (f ∣_ W_h j)) :
    Surjective (f ∣_ ⨆ j, W_h j) := ⟨fun y ↦ by
  obtain ⟨j, hyj⟩ := Opens.mem_iSup.mp y.2
  have := hsurj j
  obtain ⟨x, hx⟩ := (f ∣_ W_h j).surjective ⟨y.1, hyj⟩
  have hxW : x.1 ∈ f ⁻¹ᵁ ⨆ j, W_h j := Opens.mem_iSup.mpr ⟨j, x.2⟩
  refine ⟨⟨x.1, hxW⟩, Subtype.ext ?_⟩
  have h1 := (morphismRestrict_base_coe f (⨆ j, W_h j) ⟨x.1, hxW⟩).trans
    (morphismRestrict_base_coe f (W_h j) x).symm
  exact h1.trans (congrArg Subtype.val hx)⟩

private lemma isFinite_morphismRestrict_iSup {X Y : Scheme.{u}} (f : X ⟶ Y)
    {J : Type*} (W_h : J → Y.Opens) (hfin : ∀ j, IsFinite (f ∣_ W_h j)) :
    IsFinite (f ∣_ ⨆ j, W_h j) := by
  let W := ⨆ j, W_h j
  let V_h (j : J) : W.toScheme.Opens := W.ι ⁻¹ᵁ W_h j
  have hV_top : iSup V_h = ⊤ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ Opens.mem_iSup.mpr (by
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp x.2; exact ⟨j, hj⟩)⟩
  have hV_eq (j : J) : W.ι ''ᵁ V_h j = W_h j := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (le_iSup W_h j)]
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite) V_h hV_top fun j ↦ ?_
  have e : Arrow.mk ((f ∣_ W) ∣_ V_h j) ≅ Arrow.mk (f ∣_ W_h j) :=
    morphismRestrictRestrict f W (V_h j) ≪≫ morphismRestrictEq f (hV_eq j)
  have : IsIso e.hom.left := Arrow.isIso_left e.hom
  have : IsIso e.hom.right := Arrow.isIso_right e.hom
  have : IsFinite (f ∣_ W_h j) := hfin j
  have hw : ((f ∣_ W) ∣_ V_h j) ≫ e.hom.right = e.hom.left ≫ (f ∣_ W_h j) := e.hom.w.symm
  have : IsFinite (((f ∣_ W) ∣_ V_h j) ≫ e.hom.right) := by rw [hw]; infer_instance
  exact IsFinite.of_comp _ e.hom.right

/-- **`H`-invariant open with finite étale slice.**
Given a closed smooth connected subgroup `i : H ↪ G` of a smooth connected separated finite-type
commutative algebraic group over an algebraically closed field `K`, there exist a nonempty
`H`-invariant open `W ⊆ G` with `H`-action `smulW : H ⊗ W ⟶ W`, a smooth integral affine `S'`
with a nonempty open `U_S ⊆ S'` and `j'' : U_S ⟶ W`, such that the multiplication map
`(𝟙 H ⊗ₘ j'') ≫ smulW : H ⊗ U_S ⟶ W` is finite, étale, and surjective. -/
theorem exists_finite_etale_invariant_slice {K : Type} [Field K] [IsAlgClosed K]
    (G H : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [GrpObj H] [IsCommMonObj H] [Smooth H.hom] [GeometricallyConnected H.hom]
    [LocallyOfFiniteType H.hom] [QuasiCompact H.hom] [IsSeparated H.hom]
    (i : H ⟶ G) [IsMonHom i] [IsClosedImmersion i.left] :
    ∃ (W : G.left.Opens) (_ : Nonempty W)
      (smulW : H ⊗ Over.mk (W.ι ≫ G.hom) ⟶ Over.mk (W.ι ≫ G.hom))
      (S' : Over (Spec (.of K))) (U_S : S'.left.Opens) (_ : Nonempty U_S)
      (_ : IsAffine S'.left) (_ : Smooth S'.hom) (_ : IsIntegral S'.left)
      (j'' : Over.mk (U_S.ι ≫ S'.hom) ⟶ Over.mk (W.ι ≫ G.hom)),
      smulW ≫ openι W = (i ⊗ₘ openι W) ≫ μ[G] ∧
      let μ'' : H ⊗ Over.mk (U_S.ι ≫ S'.hom) ⟶ Over.mk (W.ι ≫ G.hom) := (𝟙 H ⊗ₘ j'') ≫ smulW
      IsFinite μ''.left ∧ Etale μ''.left ∧ Surjective μ''.left := by
  let ptK : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨S', j', _, _, _, _, hμ'_et⟩ := exists_etale_transverse_slice G H i
  let μ' : H ⊗ S' ⟶ G := (i ⊗ₘ j') ≫ μ[G]
  have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
  have : IsAffineHom S'.hom := isAffineHom_of_isAffine S'.hom
  have : IsSeparated S'.hom := IsSeparated.of_isAffineHom S'.hom
  have : QuasiCompact S'.hom := inferInstance
  have : QuasiCompact (H ⊗ S').hom := by
    rw [Over.tensorObj_hom]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : IsSeparated (H ⊗ S').hom := by
    rw [Over.tensorObj_hom]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : QuasiCompact μ'.left := by
    have : QuasiCompact (μ'.left ≫ G.hom) := by rw [Over.w μ']; infer_instance
    exact QuasiCompact.of_comp μ'.left G.hom
  have : IsSeparated μ'.left := by
    have : IsSeparated (μ'.left ≫ G.hom) := by rw [Over.w μ']; infer_instance
    exact IsSeparated.of_comp _ G.hom
  obtain ⟨W₁, hW₁_ne, hW₁_fin, _, hW₁_surj⟩ := exists_finite_etale_open_of_etale_dominant μ'.left
  let W_h (h : 𝟙_ (Over (Spec (.of K))) ⟶ H) : G.left.Opens := (mulLeftIso (h ≫ i)).inv.left ⁻¹ᵁ W₁
  let W : G.left.Opens := ⨆ h, W_h h
  have hW₁_le_W : W₁ ≤ W := by
    have hη : W₁ = W_h η[H] := by
      dsimp [W_h]; rw [IsMonHom.one_hom, mulLeftIso_inv_one, Over.id_left, Scheme.Hom.id_preimage]
    rw [hη]; exact le_iSup W_h η[H]
  have hW_ne : Nonempty W := ⟨⟨hW₁_ne.some.1, hW₁_le_W hW₁_ne.some.2⟩⟩
  have hmemW_iff (g : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
      g.left ptK ∈ W ↔ ∃ h : 𝟙_ (Over (Spec (.of K))) ⟶ H, ((h ≫ i)⁻¹ * g).left ptK ∈ W₁ := by
    rw [Opens.mem_iSup]
    refine exists_congr fun h ↦ ?_
    change (mulLeftIso (h ≫ i)).inv.left (g.left ptK) ∈ W₁ ↔ _
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, mulLeftIso_inv_comp_point]
  let W_over : Over (Spec (.of K)) := Over.mk (W.ι ≫ G.hom)
  have : LocallyOfFiniteType W_over.hom := by
    dsimp [W_over]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : LocallyOfFiniteType (H ⊗ W_over).hom := by
    rw [Over.tensorObj_hom]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hsmul_mem : ∀ z : (H ⊗ W_over).left, ((i ⊗ₘ openι W) ≫ μ[G]).left z ∈ W := by
    change ∀ z, z ∈ ((i ⊗ₘ openι W) ≫ μ[G]).left ⁻¹ᵁ W
    suffices htop : ((i ⊗ₘ openι W) ≫ μ[G]).left ⁻¹ᵁ W = ⊤ by intro z; rw [htop]; trivial
    have : JacobsonSpace (H ⊗ W_over).left := LocallyOfFiniteType.jacobsonSpace (H ⊗ W_over).hom
    refine opens_eq_of_closedPoints_iff fun z hz ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    let p : 𝟙_ (Over (Spec (.of K))) ⟶ H ⊗ W_over :=
      Over.homMk (pointOfClosedPoint (H ⊗ W_over).hom z hz) (pointOfClosedPoint_comp _ _ _)
    have hp : p.left ptK = z := pointOfClosedPoint_apply _ _ _ ptK
    let h₀ := p ≫ fst H W_over
    let g := p ≫ snd H W_over ≫ openι W
    have hgW : g.left ptK ∈ W := by
      change ((p ≫ snd H W_over).left ≫ W.ι) ptK ∈ W
      rw [Scheme.Hom.comp_apply]; exact ((p ≫ snd H W_over).left ptK).2
    obtain ⟨h₁, hh₁⟩ := (hmemW_iff g).mp hgW
    have hp_act : p ≫ (i ⊗ₘ openι W) ≫ μ[G] = (h₀ ≫ i) * g := by
      rw [Hom.mul_def, ← Category.assoc]; congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp [h₀, g]
    change ((i ⊗ₘ openι W) ≫ μ[G]).left z ∈ W
    rw [← hp, ← Scheme.Hom.comp_apply, ← Over.comp_left, hp_act, hmemW_iff]
    refine ⟨h₀ * h₁, ?_⟩
    rwa [MonObj.mul_comp, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  let smulW : H ⊗ W_over ⟶ W_over := liftToOpen W ((i ⊗ₘ openι W) ≫ μ[G]) hsmul_mem
  have hsmulW_ι : smulW ≫ openι W = (i ⊗ₘ openι W) ≫ μ[G] := liftToOpen_comp_ι' ..
  have : LocallyOfFiniteType (H ⊗ S').hom := by
    rw [Over.tensorObj_hom]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hpre_eq : μ'.left ⁻¹ᵁ W = (snd H S').left ⁻¹ᵁ (j'.left ⁻¹ᵁ W) := by
    have : JacobsonSpace (H ⊗ S').left := LocallyOfFiniteType.jacobsonSpace (H ⊗ S').hom
    refine opens_eq_of_closedPoints_iff fun z hz ↦ ?_
    let p : 𝟙_ (Over (Spec (.of K))) ⟶ H ⊗ S' :=
      Over.homMk (pointOfClosedPoint (H ⊗ S').hom z hz) (pointOfClosedPoint_comp _ _ _)
    have hp : p.left ptK = z := pointOfClosedPoint_apply _ _ _ ptK
    let h₀ := p ≫ fst H S'
    let g := p ≫ snd H S' ≫ j'
    have hp_act : p ≫ μ' = (h₀ ≫ i) * g := by
      dsimp [μ']; rw [Hom.mul_def, ← Category.assoc]; congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp [h₀, g]
    change μ'.left z ∈ W ↔ j'.left ((snd H S').left z) ∈ W
    rw [← hp, ← Scheme.Hom.comp_apply, ← Over.comp_left, hp_act,
      ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, ← Over.comp_left,
      ← Category.assoc, hmemW_iff, hmemW_iff]
    constructor
    · rintro ⟨h₁, hh₁⟩
      refine ⟨h₀⁻¹ * h₁, ?_⟩
      rwa [MonObj.mul_comp, GrpObj.inv_comp, mul_inv_rev, inv_inv, mul_assoc]
    · rintro ⟨h₁, hh₁⟩
      refine ⟨h₀ * h₁, ?_⟩
      rwa [MonObj.mul_comp, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have hWh_props : ∀ h, IsFinite (μ'.left ∣_ W_h h) ∧ Surjective (μ'.left ∣_ W_h h) := fun h ↦ by
    let e_iso := mulLeftIso h ⊗ᵢ Iso.refl S'
    let b_iso := mulLeftIso (h ≫ i)
    have : IsIso e_iso.inv.left := ((Over.forget _).mapIso e_iso).isIso_inv
    have : IsIso b_iso.inv.left := ((Over.forget _).mapIso b_iso).isIso_inv
    have hact_over : e_iso.inv ≫ μ' = μ' ≫ b_iso.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc]
      dsimp [e_iso, μ']
      rw [mulLeftIso_action_eq i j' h, Category.assoc, b_iso.hom_inv_id, Category.comp_id]
    exact isFinite_and_surjective_of_conj μ'.left e_iso.inv.left b_iso.inv.left
      (congrArg Over.Hom.left hact_over) W₁ hW₁_fin hW₁_surj
  have hW_fin : IsFinite (μ'.left ∣_ W) :=
    isFinite_morphismRestrict_iSup μ'.left W_h fun h ↦ (hWh_props h).1
  have hW_surj : Surjective (μ'.left ∣_ W) :=
    surjective_morphismRestrict_iSup μ'.left W_h fun h ↦ (hWh_props h).2
  let U_S : S'.left.Opens := j'.left ⁻¹ᵁ W
  let S'' : Over (Spec (.of K)) := Over.mk (U_S.ι ≫ S'.hom)
  let j'' : S'' ⟶ W_over := liftToOpen W (openι U_S ≫ j') fun x ↦ x.2
  have hj''_ι : j'' ≫ openι W = openι U_S ≫ j' := liftToOpen_comp_ι' ..
  let μ'' : H ⊗ S'' ⟶ W_over := (𝟙 H ⊗ₘ j'') ≫ smulW
  have hU_S_ne : Nonempty U_S := by
    obtain ⟨⟨z, hz⟩, _⟩ := (μ'.left ∣_ W).surjective ⟨hW_ne.some.1, hW_ne.some.2⟩
    have hz' : z ∈ μ'.left ⁻¹ᵁ W := hz
    rw [hpre_eq] at hz'
    exact ⟨⟨(snd H S').left z, hz'⟩⟩
  have hpb := isPullback_id_tensor_openι H S' U_S
  have : IsOpenImmersion (𝟙 H ⊗ₘ openι U_S).left :=
    MorphismProperty.of_isPullback hpb.flip inferInstance
  have hrange : (𝟙 H ⊗ₘ openι U_S).left.opensRange = μ'.left ⁻¹ᵁ W := by
    rw [hpre_eq]
    apply TopologicalSpace.Opens.ext
    change Set.range (𝟙 H ⊗ₘ openι U_S).left = ((snd H S').left ⁻¹' (U_S : Set S'.left))
    rw [Scheme.Pullback.range_fst_of_isPullback hpb, Scheme.Opens.range_ι]
  let e_dom := IsOpenImmersion.isoOfRangeEq (𝟙 H ⊗ₘ openι U_S).left (μ'.left ⁻¹ᵁ W).ι
    (by simpa [Scheme.Opens.opensRange_ι] using congrArg SetLike.coe hrange)
  have hμ''_eq : μ''.left = e_dom.hom ≫ (μ'.left ∣_ W) := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι,
      IsOpenImmersion.isoOfRangeEq_hom_fac_assoc]
    change (μ'' ≫ openι W).left = ((𝟙 H ⊗ₘ openι U_S) ≫ μ').left
    congr 1
    dsimp [μ'', μ']
    rw [Category.assoc, hsmulW_ι, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp,
      hj''_ι, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
  refine ⟨W, hW_ne, smulW, S', U_S, hU_S_ne, inferInstance, inferInstance, inferInstance, j'',
    hsmulW_ι, ?_, ?_, ?_⟩
  · change IsFinite μ''.left; rw [hμ''_eq]; infer_instance
  · change Etale μ''.left; rw [hμ''_eq]; infer_instance
  · change Surjective μ''.left; rw [hμ''_eq]; infer_instance

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
