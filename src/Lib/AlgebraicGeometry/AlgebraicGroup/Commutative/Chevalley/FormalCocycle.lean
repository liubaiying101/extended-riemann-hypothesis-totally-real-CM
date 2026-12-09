module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-! # Rational Homomorphism Extension and Power-Series `𝔾_m`-Cocycle Elimination -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj TauCeti TauCeti.AlgebraicGeometry

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

universe u

section TranslateGluing

/-- Canonical inclusion `Over.mk (W.ι ≫ Y.hom) ⟶ Y` for an open `W : Y.left.Opens`. -/
def openι {S : Scheme.{u}} {Y : Over S} (W : Y.left.Opens) : Over.mk (W.ι ≫ Y.hom) ⟶ Y := Over.homMk W.ι

instance {S : Scheme.{u}} {Y : Over S} (W : Y.left.Opens) : Mono (openι W) := by
  have : Mono (openι W).left := (inferInstance : Mono W.ι); exact Over.mono_of_mono_left (openι W)

/-- The open subscheme `(W × W) ∩ μ_H⁻¹(W)` of `H ⊗ H` on which `μ_H` maps into `W`. -/
def mulDomain {S : Scheme.{u}} (H : Over S) [GrpObj H] (W : H.left.Opens) : (H ⊗ H).left.Opens :=
  ((fst H H).left ⁻¹ᵁ W) ⊓ ((snd H H).left ⁻¹ᵁ W) ⊓ (μ[H].left ⁻¹ᵁ W)

/-- Lift `f : X ⟶ Y` whose image lands in `W ⊆ Y` to `Over.mk (W.ι ≫ Y.hom)`. -/
def liftToOpen {S : Scheme.{u}} {X Y : Over S} (W : Y.left.Opens)
    (f : X ⟶ Y) (hf : ∀ x, f.left x ∈ W) : X ⟶ Over.mk (W.ι ≫ Y.hom) :=
  Over.homMk (IsOpenImmersion.lift W.ι f.left (by simpa [Set.range_subset_iff] using hf))
    (by dsimp; rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w])

@[reassoc (attr := simp)] private lemma liftToOpen_comp_ι {S : Scheme.{u}} {X Y : Over S}
    (W : Y.left.Opens) (f : X ⟶ Y) (hf : ∀ x, f.left x ∈ W) : liftToOpen W f hf ≫ openι W = f := by
  ext1; simp [liftToOpen, openι, IsOpenImmersion.lift_fac]

/-- First projection from `mulDomain H W` to `W`. -/
def mulDomainFst {S : Scheme.{u}} (H : Over S) [GrpObj H] (W : H.left.Opens) :
    Over.mk ((mulDomain H W).ι ≫ (H ⊗ H).hom) ⟶ Over.mk (W.ι ≫ H.hom) := liftToOpen W (openι (mulDomain H W) ≫ fst H H) fun x ↦ x.2.1.1

/-- Second projection from `mulDomain H W` to `W`. -/
def mulDomainSnd {S : Scheme.{u}} (H : Over S) [GrpObj H] (W : H.left.Opens) :
    Over.mk ((mulDomain H W).ι ≫ (H ⊗ H).hom) ⟶ Over.mk (W.ι ≫ H.hom) := liftToOpen W (openι (mulDomain H W) ≫ snd H H) fun x ↦ x.2.1.2

/-- Multiplication from `mulDomain H W` to `W`. -/
def mulDomainMul {S : Scheme.{u}} (H : Over S) [GrpObj H] (W : H.left.Opens) :
    Over.mk ((mulDomain H W).ι ≫ (H ⊗ H).hom) ⟶ Over.mk (W.ι ≫ H.hom) := liftToOpen W (openι (mulDomain H W) ≫ μ[H]) fun x ↦ x.2.2

@[reassoc (attr := simp)] private lemma mulDomainFst_ι {S : Scheme.{u}} (H : Over S) [GrpObj H]
    (W : H.left.Opens) : mulDomainFst H W ≫ openι W = openι (mulDomain H W) ≫ fst H H := liftToOpen_comp_ι ..
@[reassoc (attr := simp)] private lemma mulDomainSnd_ι {S : Scheme.{u}} (H : Over S) [GrpObj H]
    (W : H.left.Opens) : mulDomainSnd H W ≫ openι W = openι (mulDomain H W) ≫ snd H H := liftToOpen_comp_ι ..
@[reassoc (attr := simp)] private lemma mulDomainMul_ι {S : Scheme.{u}} (H : Over S) [GrpObj H]
    (W : H.left.Opens) : mulDomainMul H W ≫ openι W = openι (mulDomain H W) ≫ μ[H] := liftToOpen_comp_ι ..

private lemma open_inter_nonempty {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    {U V : TopologicalSpace.Opens X} (hU : Nonempty U) (hV : Nonempty V) : Nonempty (U ⊓ V : _) :=
  let ⟨x, _, hxU, hxV⟩ := PreirreducibleSpace.isPreirreducible_univ (X := X) U V U.isOpen V.isOpen
    ⟨hU.some.1, trivial, hU.some.2⟩ ⟨hV.some.1, trivial, hV.some.2⟩; ⟨⟨x, hxU, hxV⟩⟩

private lemma nonempty_preimage_iso {S : Scheme.{u}} {X : Over S} (e : X ≅ X) (W : X.left.Opens)
    (hW : Nonempty W) : Nonempty (e.hom.left ⁻¹ᵁ W : X.left.Opens) :=
  ⟨⟨e.inv.left hW.some.1, by change e.hom.left (e.inv.left _) ∈ W; rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e.inv_hom_id]; exact hW.some.2⟩⟩

private lemma isDominant_of_comp_openImmersion {X Y : Scheme.{u}} [IrreducibleSpace Y]
    {V : Y.Opens} (hV : Nonempty V) (j : V.toScheme ⟶ X) (p : X ⟶ Y) [IsOpenImmersion p] (hjp : j ≫ p = V.ι) :
    IsDominant j := ⟨dense_iff_inter_open.mpr fun U hU hUne ↦ by
  obtain ⟨y, -, ⟨z, hzU, hzy⟩, hyV⟩ := PreirreducibleSpace.isPreirreducible_univ (X := Y) _ _
    (p.isOpenEmbedding.isOpenMap U hU) V.isOpen ⟨_, trivial, ⟨_, hUne.some_mem, rfl⟩⟩ ⟨hV.some.1, trivial, hV.some.2⟩
  obtain ⟨v, hv⟩ : y ∈ Set.range V.ι := by simpa using hyV
  have heq : j v = z := p.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hjp, hv, ← hzy])
  exact ⟨j v, by rw [heq]; exact hzU, ⟨v, rfl⟩⟩⟩

private lemma over_ext_of_isDominant {S : Scheme.{u}} {U X Y : Over S} [IsReduced X.left]
    [IsSeparated Y.hom] (j : U ⟶ X) [IsDominant j.left] {f g : X ⟶ Y} (h : j ≫ f = j ≫ g) : f = g := by
  ext1; exact ext_of_isDominant_of_isSeparated Y.hom (by simp [Over.w]) j.left (congrArg Over.Hom.left h)

private lemma exists_point_mem_open {K : Type u} [Field K] [IsAlgClosed K] (X : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] (U : X.left.Opens) (hU : Nonempty U) :
    ∃ a : 𝟙_ (Over (Spec (.of K))) ⟶ X, a.left (IsLocalRing.closedPoint K) ∈ U :=
  let ⟨p, hp, h⟩ := IsLocallyClosed.exists_rationalPoint_mem U.isOpen.isLocallyClosed X.hom ⟨hU.some.1, hU.some.2⟩
  ⟨Over.homMk p hp, h⟩

private def inclToOpen {S : Scheme.{u}} {X : Over S} {U V : X.left.Opens} (hVU : V ≤ U) :
    Over.mk (V.ι ≫ X.hom) ⟶ Over.mk (U.ι ≫ X.hom) := liftToOpen U (openι V) fun x ↦ hVU x.2
@[reassoc (attr := simp)] private lemma inclToOpen_comp_ι {S : Scheme.{u}} {X : Over S}
    {U V : X.left.Opens} (hVU : V ≤ U) : inclToOpen hVU ≫ openι U = openι V := liftToOpen_comp_ι ..

private lemma over_lift_mulDomain {S : Scheme.{u}} {H G : Over S} [GrpObj H] [GrpObj G]
    (W : H.left.Opens) (φ : Over.mk (W.ι ≫ H.hom) ⟶ G)
    (hφ : mulDomainMul H W ≫ φ = (mulDomainFst H W ≫ φ) * (mulDomainSnd H W ≫ φ))
    {T : Over S} (a b c : T ⟶ Over.mk (W.ι ≫ H.hom))
    (hab : (a ≫ openι W) * (b ≫ openι W) = c ≫ openι W) : c ≫ φ = (a ≫ φ) * (b ≫ φ) := by
  let p : T ⟶ H ⊗ H := lift (a ≫ openι W) (b ≫ openι W)
  let q := liftToOpen (mulDomain H W) p fun t ↦ ⟨⟨
    by change (p ≫ fst H H).left t ∈ W; rw [show p ≫ fst H H = a ≫ openι W by simp [p], Over.comp_left, Scheme.Hom.comp_apply]; exact (a.left t).2,
    by change (p ≫ snd H H).left t ∈ W; rw [show p ≫ snd H H = b ≫ openι W by simp [p], Over.comp_left, Scheme.Hom.comp_apply]; exact (b.left t).2⟩,
    by change ((a ≫ openι W) * (b ≫ openι W)).left t ∈ W; rw [hab]; exact (c.left t).2⟩
  have hq_ι : q ≫ openι (mulDomain H W) = p := liftToOpen_comp_ι ..
  have hq1 : q ≫ mulDomainFst H W = a := by rw [← cancel_mono (openι W), Category.assoc, mulDomainFst_ι, ← Category.assoc, hq_ι]; simp [p]
  have hq2 : q ≫ mulDomainSnd H W = b := by rw [← cancel_mono (openι W), Category.assoc, mulDomainSnd_ι, ← Category.assoc, hq_ι]; simp [p]
  have hq3 : q ≫ mulDomainMul H W = c := by rw [← cancel_mono (openι W), Category.assoc, mulDomainMul_ι, ← Category.assoc, hq_ι]; exact hab
  rw [← hq3, Category.assoc, hφ, MonObj.comp_mul, ← Category.assoc, hq1, ← Category.assoc, hq2]

private lemma exists_glued_extension {K : Type u} [Field K] [IsAlgClosed K]
    {H G : Over (Spec (CommRingCat.of K))} [GrpObj H] [Smooth H.hom] [GeometricallyConnected H.hom]
    [GrpObj G] [IsIntegral H.left] (W : H.left.Opens) (hW : Nonempty W) (φ : Over.mk (W.ι ≫ H.hom) ⟶ G)
    (hφ : mulDomainMul H W ≫ φ = (mulDomainFst H W ≫ φ) * (mulDomainSnd H W ≫ φ)) :
    ∃ φbar : H ⟶ G, openι W ≫ φbar = φ := by
  let transOpen (a : 𝟙_ (Over (Spec (.of K))) ⟶ H) : H.left.Opens := (leftTranslation a⁻¹).hom.left ⁻¹ᵁ W
  let 𝒰 : H.left.OpenCover :=
    { I₀ := 𝟙_ (Over (Spec (.of K))) ⟶ H, X a := (transOpen a).toScheme, f a := (transOpen a).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]; refine ⟨fun x ↦ ?_, fun _ ↦ inferInstance⟩; by_contra! hx
        obtain ⟨z, hz, hzm⟩ := IsLocallyClosed.exists_rationalPoint_mem
          (isClosed_iInter fun a ↦ (transOpen a).isOpen.isClosed_compl).isLocallyClosed H.hom ⟨x, by simpa using hx⟩
        obtain ⟨w', hwm⟩ := exists_point_mem_open H W hW; let z' : 𝟙_ (Over (Spec (.of K))) ⟶ H := Over.homMk z hz; let a := z' * w'⁻¹
        have hza : (leftTranslation a⁻¹).hom.left (z (IsLocalRing.closedPoint K)) ∈ W := by
          have := congrArg (fun m ↦ m.left (IsLocalRing.closedPoint K)) (by simp [a, mul_inv_rev] : z' ≫ (leftTranslation a⁻¹).hom = w')
          simpa [z'] using this ▸ hwm
        exact (Set.mem_iInter.mp hzm a) hza }
  have hc_ex : ∀ a : 𝟙_ (Over (Spec (.of K))) ⟶ H, ∃ c : 𝟙_ (Over (Spec (.of K))) ⟶ H,
      c.left (IsLocalRing.closedPoint K) ∈ W ∧ (c * a).left (IsLocalRing.closedPoint K) ∈ W := fun a ↦ by
    obtain ⟨c, hc⟩ := exists_point_mem_open H (W ⊓ ((GrpObj.mulRight a).hom.left ⁻¹ᵁ W))
      (open_inter_nonempty hW (nonempty_preimage_iso (GrpObj.mulRight a) W hW))
    refine ⟨c, hc.1, ?_⟩; rw [show c * a = c ≫ (GrpObj.mulRight a).hom by
      rw [GrpObj.mulRight_hom, comp_lift_assoc, Category.comp_id, ← Category.assoc,
        toUnit_unique (c ≫ toUnit H) (𝟙 _), Category.id_comp]; rfl]; exact hc.2
  choose c hcW hcaW using hc_ex
  have : Subsingleton (𝟙_ (Over (Spec (.of K)))).left := by rw [Over.tensorUnit_left]; infer_instance
  let cW a := liftToOpen W (c a) fun p ↦ by rw [Subsingleton.elim p _]; exact hcW a
  let caW a := liftToOpen W (c a * a) fun p ↦ by rw [Subsingleton.elim p _]; exact hcaW a
  let t a := liftToOpen W (openι (transOpen a) ≫ (leftTranslation a⁻¹).hom) fun x ↦ x.2
  let ψ (a : 𝟙_ (Over (Spec (.of K))) ⟶ H) : Over.mk ((transOpen a).ι ≫ H.hom) ⟶ G :=
    (toUnit _ ≫ cW a ≫ φ)⁻¹ * (toUnit _ ≫ caW a ≫ φ) * (t a ≫ φ)
  have hψ_eq_on (a : 𝟙_ (Over (Spec (.of K))) ⟶ H) (V : H.left.Opens) (hV1 : V ≤ transOpen a)
      (hV2 : V ≤ W) (hV3 : V ≤ (leftTranslation (c a)).hom.left ⁻¹ᵁ W) : inclToOpen hV1 ≫ ψ a = inclToOpen hV2 ≫ φ := by
    let cxW := liftToOpen W (openι V ≫ (leftTranslation (c a)).hom) fun x ↦ hV3 x.2
    have ht_ι : t a ≫ openι W = openι (transOpen a) ≫ (leftTranslation a⁻¹).hom := liftToOpen_comp_ι ..
    have hcx_ι : cxW ≫ openι W = openι V ≫ (leftTranslation (c a)).hom := liftToOpen_comp_ι ..
    have h1 := over_lift_mulDomain W φ hφ (toUnit _ ≫ caW a) (inclToOpen hV1 ≫ t a) cxW (by
      dsimp only [caW]; rw [Category.assoc, liftToOpen_comp_ι, Category.assoc, ht_ι, hcx_ι, ← Category.assoc,
        inclToOpen_comp_ι, comp_leftTranslation_hom, comp_leftTranslation_hom, ← _root_.mul_assoc, ← MonObj.comp_mul,
        _root_.mul_assoc, mul_inv_cancel, _root_.mul_one])
    have h2 := over_lift_mulDomain W φ hφ (toUnit _ ≫ cW a) (inclToOpen hV2) cxW (by
      dsimp only [cW]; rw [Category.assoc, liftToOpen_comp_ι, inclToOpen_comp_ι, hcx_ι, comp_leftTranslation_hom])
    have hinv_c (f : Over.mk ((transOpen a).ι ≫ H.hom) ⟶ G) : inclToOpen hV1 ≫ f⁻¹ = (inclToOpen hV1 ≫ f)⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv, ← MonObj.comp_mul, inv_mul_cancel]; exact comp_one _
    simp only [ψ, MonObj.comp_mul, hinv_c, ← Category.assoc, toUnit_unique (inclToOpen hV1 ≫ toUnit _) (toUnit _)]
    simp only [Category.assoc] at h1 h2 ⊢; rw [_root_.mul_assoc, ← h1, h2]; exact inv_mul_cancel_left _ _
  have hglue : ∀ a₁ a₂ : 𝒰.I₀, pullback.fst (𝒰.f a₁) (𝒰.f a₂) ≫ (ψ a₁).left = pullback.snd (𝒰.f a₁) (𝒰.f a₂) ≫ (ψ a₂).left := fun a₁ a₂ ↦ by
    let V := transOpen a₁ ⊓ transOpen a₂ ⊓ W ⊓ ((leftTranslation (c a₁)).hom.left ⁻¹ᵁ W) ⊓ ((leftTranslation (c a₂)).hom.left ⁻¹ᵁ W)
    have hV_ne : Nonempty V := open_inter_nonempty (open_inter_nonempty (open_inter_nonempty (open_inter_nonempty
      (nonempty_preimage_iso (leftTranslation a₁⁻¹) W hW) (nonempty_preimage_iso (leftTranslation a₂⁻¹) W hW)) hW)
      (nonempty_preimage_iso (leftTranslation (c a₁)) W hW)) (nonempty_preimage_iso (leftTranslation (c a₂)) W hW)
    have hj₁ : (inclToOpen (fun _ h ↦ h.1.1.1.1 : V ≤ transOpen a₁)).left ≫ (transOpen a₁).ι = V.ι := congrArg Over.Hom.left (inclToOpen_comp_ι _)
    have hj₂ : (inclToOpen (fun _ h ↦ h.1.1.1.2 : V ≤ transOpen a₂)).left ≫ (transOpen a₂).ι = V.ι := congrArg Over.Hom.left (inclToOpen_comp_ι _)
    let j : V.toScheme ⟶ pullback (𝒰.f a₁) (𝒰.f a₂) := pullback.lift (inclToOpen _).left (inclToOpen _).left (by dsimp [𝒰]; rw [hj₁, hj₂])
    have : IsReduced (pullback (𝒰.f a₁) (𝒰.f a₂)) := isReduced_of_isOpenImmersion (pullback.fst (𝒰.f a₁) (𝒰.f a₂) ≫ 𝒰.f a₁)
    have : IsDominant j := isDominant_of_comp_openImmersion hV_ne j (pullback.fst (𝒰.f a₁) (𝒰.f a₂) ≫ 𝒰.f a₁) (by simp [j, 𝒰, hj₁])
    refine ext_of_isDominant_of_isSeparated G.hom (by rw [Category.assoc, Over.w (ψ a₁), Category.assoc, Over.w (ψ a₂)]; simp only [Over.mk_hom, 𝒰, pullback.condition_assoc]) j ?_
    simp only [j, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    exact (congrArg Over.Hom.left (hψ_eq_on a₁ V _ (fun _ h ↦ h.1.1.2) fun _ h ↦ h.1.2)).trans (congrArg Over.Hom.left (hψ_eq_on a₂ V _ (fun _ h ↦ h.1.1.2) fun _ h ↦ h.2)).symm
  obtain ⟨φbarL, hφbarW, hφbarι⟩ : ∃ g : H.left ⟶ G.left, g ≫ G.hom = H.hom ∧ ∀ a : 𝒰.I₀, 𝒰.f a ≫ g = (ψ a).left :=
    ⟨𝒰.glueMorphisms (fun a ↦ (ψ a).left) hglue, 𝒰.hom_ext _ _ fun a ↦ by rw [← Category.assoc, 𝒰.ι_glueMorphisms]; exact Over.w (ψ a), fun a ↦ 𝒰.ι_glueMorphisms _ _ a⟩
  refine ⟨Over.homMk φbarL hφbarW, ?_⟩
  let V := W ⊓ ((leftTranslation (c η[H])).hom.left ⁻¹ᵁ W); let jV := inclToOpen (fun _ h ↦ h.1 : V ≤ W)
  have hjV : jV.left ≫ W.ι = V.ι := congrArg Over.Hom.left (inclToOpen_comp_ι _)
  have : IsReduced (Over.mk (W.ι ≫ H.hom)).left := isReduced_of_isOpenImmersion W.ι
  have : IsDominant jV.left := isDominant_of_comp_openImmersion (open_inter_nonempty hW (nonempty_preimage_iso (leftTranslation (c η[H])) W hW)) jV.left W.ι hjV
  have hV_trans : V ≤ transOpen η[H] := fun x hx ↦ by
    have : (leftTranslation (η[H])⁻¹).hom = 𝟙 H := by rw [leftTranslation_hom, show (η[H] : 𝟙_ _ ⟶ H) = 1 from rfl, inv_one, comp_one, _root_.one_mul]
    change (leftTranslation (η[H])⁻¹).hom.left x ∈ W; rw [this]; exact hx.1
  refine over_ext_of_isDominant jV ?_; rw [← Category.assoc, ← hψ_eq_on η[H] V hV_trans (fun _ h ↦ h.1) (fun _ h ↦ h.2)]; apply Over.OverMorphism.ext
  have hj_trans : (inclToOpen hV_trans).left ≫ 𝒰.f η[H] = V.ι := congrArg Over.Hom.left (inclToOpen_comp_ι hV_trans)
  simp only [Over.comp_left]; change (jV.left ≫ W.ι) ≫ φbarL = (inclToOpen hV_trans).left ≫ (ψ η[H]).left
  rw [hjV, ← hφbarι η[H], ← Category.assoc, hj_trans]

/-- **Weil's rational homomorphism extension theorem.** A `K`-morphism `φ : W ⟶ G` on a nonempty open
`W ⊆ H` of a smooth geometrically connected group scheme `H` over algebraically closed `K` that is
multiplicative on `mulDomain H W` extends uniquely to a group homomorphism `φ̄ : H ⟶ G` (nontrivial if `φ` is nonconstant). -/
theorem exists_grpHom_extending_open {K : Type u} [Field K] [IsAlgClosed K]
    {H G : Over (Spec (CommRingCat.of K))} [GrpObj H] [Smooth H.hom] [GeometricallyConnected H.hom]
    [GrpObj G] (W : H.left.Opens) (hW : Nonempty W) (φ : Over.mk (W.ι ≫ H.hom) ⟶ G)
    (hφ : mulDomainMul H W ≫ φ = (mulDomainFst H W ≫ φ) * (mulDomainSnd H W ≫ φ)) :
    (∃! φbar : H ⟶ G, IsMonHom φbar ∧ openι W ≫ φbar = φ) ∧
      ((∃ x y : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (W.ι ≫ H.hom), x ≫ φ ≠ y ≫ φ) →
        ∀ φbar : H ⟶ G, openι W ≫ φbar = φ → φbar ≠ toUnit H ≫ η[G]) := by
  have : IsIntegral H.left := GeometricallyIntegral.isIntegral_of_subsingleton H.hom
  have : Smooth (H ⊗ H).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : GeometricallyConnected (H ⊗ H).hom := by rw [Over.tensorObj_hom]; exact GeometricallyConnected.comp _ _
  have : IsIntegral (H ⊗ H).left := GeometricallyIntegral.isIntegral_of_subsingleton (H ⊗ H).hom
  obtain ⟨φbar, hφbar_ext⟩ := exists_glued_extension W hW φ hφ
  have hmul : μ[H] ≫ φbar = (φbar ⊗ₘ φbar) ≫ μ[G] := by
    let Ω := mulDomain H W
    have hne_sec (p : H ⊗ H ⟶ H) (s : H ⟶ H ⊗ H) (hs : s ≫ p = 𝟙 H) : Nonempty ((p.left ⁻¹ᵁ W) : (H ⊗ H).left.Opens) :=
      ⟨⟨s.left hW.some.1, by change p.left (s.left _) ∈ W; rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hs]; exact hW.some.2⟩⟩
    have : Nonempty Ω.toScheme := open_inter_nonempty (open_inter_nonempty (hne_sec (fst H H) (lift (𝟙 H) (toUnit H ≫ η[H])) (by simp))
      (hne_sec (snd H H) (lift (toUnit H ≫ η[H]) (𝟙 H)) (by simp))) (hne_sec μ[H] (lift (𝟙 H) (toUnit H ≫ η[H])) (by simp))
    have : IsDominant (openι Ω).left := Scheme.Hom.isDominant_of_isOpenMap Ω.ι Ω.ι.isOpenEmbedding.isOpenMap
    refine over_ext_of_isDominant (openι Ω) ?_
    have hmul_eq : (φbar ⊗ₘ φbar) ≫ μ[G] = (fst H H ≫ φbar) * (snd H H ≫ φbar) := by
      change (φbar ⊗ₘ φbar) ≫ μ[G] = lift (fst H H ≫ φbar) (snd H H ≫ φbar) ≫ μ[G]; congr 1
    dsimp only [Ω]; rw [hmul_eq, MonObj.comp_mul, ← Category.assoc, ← mulDomainMul_ι H W, Category.assoc, hφbar_ext, hφ,
      ← hφbar_ext, ← Category.assoc (mulDomainFst H W), ← Category.assoc (mulDomainSnd H W), mulDomainFst_ι, mulDomainSnd_ι, Category.assoc, Category.assoc]
  have hone : η[H] ≫ φbar = η[G] := mul_left_cancel (a := η[H] ≫ φbar) <| by
    have hlift : lift η[H] η[H] ≫ (φbar ⊗ₘ φbar) = lift (η[H] ≫ φbar) (η[H] ≫ φbar) := by apply CartesianMonoidalCategory.hom_ext <;> simp
    calc (η[H] ≫ φbar) * (η[H] ≫ φbar) = (lift η[H] η[H] ≫ (φbar ⊗ₘ φbar)) ≫ μ[G] := by rw [hlift]; rfl
      _ = (lift η[H] η[H] ≫ μ[H]) ≫ φbar := by rw [Category.assoc, ← hmul, ← Category.assoc]
      _ = (η[H] ≫ φbar) * 1 := by change (1 * 1 : 𝟙_ _ ⟶ H) ≫ φbar = (η[H] ≫ φbar) * 1; rw [_root_.one_mul, _root_.mul_one]; rfl
  have : IsMonHom φbar := ⟨hone, hmul⟩
  have : Nonempty W.toScheme := hW; have : IsDominant (openι W).left := Scheme.Hom.isDominant_of_isOpenMap W.ι W.ι.isOpenEmbedding.isOpenMap
  refine ⟨⟨φbar, ⟨‹_›, hφbar_ext⟩, fun φ' ⟨_, hφ'⟩ ↦ over_ext_of_isDominant (openι W) (hφ'.trans hφbar_ext.symm)⟩,
    fun ⟨x, y, hxy⟩ φ' hφ' htriv ↦ hxy ?_⟩
  rw [← hφ', ← Category.assoc, ← Category.assoc, htriv]; simp only [← Category.assoc]; congr 1; exact toUnit_unique _ _

end TranslateGluing

section PowerSeriesCocycle

private lemma exists_unit_pow_ne_one {K : Type u} [Field K] [Infinite K] {k : ℕ} (hk : 1 ≤ k) :
    ∃ mu : Kˣ, (mu : K) ^ k ≠ 1 := by
  classical
  have hp : (Polynomial.X ^ k - 1 : Polynomial K) ≠ 0 := fun h ↦ by
    have hk0 : 0 < k := hk
    have hd : (Polynomial.X ^ k - 1 : Polynomial K).natDegree = k := by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hk0]
    simp [h] at hd; omega
  obtain ⟨x, hx⟩ := (Set.infinite_univ.sdiff ((Set.finite_singleton 0).union (Polynomial.X ^ k - 1 : Polynomial K).roots.toFinset.finite_toSet)).nonempty
  exact ⟨Units.mk0 x (fun h ↦ hx.2 (Or.inl h)), fun h ↦ hx.2 (Or.inr (by simpa [Polynomial.mem_roots hp, sub_eq_zero] using h))⟩

/-- Any `c : Kˣ → K` on infinite `K` with `c (λ * μ) = μ ^ k * c λ + c μ` (`1 ≤ k`) equals `v * (λ ^ k - 1)`. -/
theorem laurent_cocycle_eq_mul_pow_sub_one {K : Type u} [Field K] [Infinite K] {k : ℕ} (hk : 1 ≤ k)
    (c : Kˣ → K) (hc : ∀ lam mu : Kˣ, c (lam * mu) = (mu : K) ^ k * c lam + c mu) :
    ∃ v : K, ∀ lam : Kˣ, c lam = v * ((lam : K) ^ k - 1) := by
  obtain ⟨mu₀, hmu₀⟩ := exists_unit_pow_ne_one (K := K) hk; refine ⟨c mu₀ / ((mu₀ : K) ^ k - 1), fun lam ↦ ?_⟩
  have hcomm := congrArg c (mul_comm lam mu₀); rw [hc lam mu₀, hc mu₀ lam] at hcomm
  have hne : (mu₀ : K) ^ k - 1 ≠ 0 := sub_ne_zero.mpr hmu₀; field_simp [hne]; linear_combination hcomm

/-- Underlying map of `scaleLaurentSeries`. -/
def scaleLaurentSeriesFun {K : Type u} [Field K] (r : Kˣ) (f : LaurentSeries K) : LaurentSeries K :=
  ⟨fun n : ℤ ↦ (r : K) ^ n * f.coeff n, f.isPWO_support'.mono fun _ hn ↦ right_ne_zero_of_mul (Function.mem_support.mp hn)⟩

/-- Rescaling `t ↦ r * t` on `LaurentSeries K` sending `∑ a_n t^n` to `∑ (r ^ n * a_n) t^n`. -/
def scaleLaurentSeries {K : Type u} [Field K] (r : Kˣ) : LaurentSeries K →ₐ[K] LaurentSeries K where
  toFun := scaleLaurentSeriesFun r
  map_one' := by ext n; by_cases hn : n = 0 <;> simp [scaleLaurentSeriesFun, HahnSeries.coeff_one, hn]
  map_mul' f g := by
    ext n; simp only [scaleLaurentSeriesFun, HahnSeries.coeff_mul, Finset.mul_sum]
    have hset : Finset.antidiagonal (scaleLaurentSeriesFun r f).isPWO_support (scaleLaurentSeriesFun r g).isPWO_support n =
        Finset.antidiagonal f.isPWO_support g.isPWO_support n := by
      ext x; simp [Finset.mem_antidiagonal, HahnSeries.mem_support, scaleLaurentSeriesFun, zpow_ne_zero _ r.ne_zero]
    change ∑ i ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support n, _ =
      ∑ i ∈ Finset.antidiagonal (scaleLaurentSeriesFun r f).isPWO_support (scaleLaurentSeriesFun r g).isPWO_support n, _
    rw [hset]; refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [← (Finset.mem_antidiagonal.mp hx).2.2, zpow_add₀ r.ne_zero]; ring
  map_zero' := by ext n; simp [scaleLaurentSeriesFun]
  map_add' f g := by ext n; simp [scaleLaurentSeriesFun, mul_add]
  commutes' c := by
    ext n; change (r : K) ^ n * (algebraMap K (LaurentSeries K) c).coeff n = _
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]; by_cases hn : n = 0 <;> simp [hn]

@[simp] theorem scaleLaurentSeries_coeff {K : Type u} [Field K] (r : Kˣ) (f : LaurentSeries K) (n : ℤ) :
    (scaleLaurentSeries r f).coeff n = (r : K) ^ n * f.coeff n := rfl

/-- Any formal Laurent series over an infinite field `K` invariant under `t ↦ λ * t` (`λ : Kˣ`) is constant. -/
theorem laurentSeries_invariant_eq_const {K : Type u} [Field K] [Infinite K]
    (f : LaurentSeries K) (hf : ∀ lam : Kˣ, scaleLaurentSeries lam f = f) :
    f = algebraMap K (LaurentSeries K) (f.coeff 0) := by
  ext n; rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hn : n = 0; · subst hn; simp
  · obtain ⟨lam, hlam⟩ := exists_unit_pow_ne_one (K := K) (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn))
    have hzpow : (lam : K) ^ n ≠ 1 := by
      rcases Int.natAbs_eq n with h | h
      · rw [h, zpow_natCast]; exact hlam
      · rw [h, zpow_neg, zpow_natCast, inv_ne_one]; exact hlam
    have hcoeff := congrArg (fun s : LaurentSeries K ↦ s.coeff n) (hf lam); rw [scaleLaurentSeries_coeff] at hcoeff
    have hfn := (mul_eq_zero.mp (by linear_combination hcoeff : ((lam : K) ^ n - 1) * f.coeff n = 0)).resolve_left (sub_ne_zero.mpr hzpow)
    simp [hn, hfn]

/-- Abstract data of a `g`-dimensional formal group law on `t · K⟦X⟧^g`. -/
structure FormalPowerSeriesGroup (g : ℕ) (K : Type u) [CommRing K] where
  /-- Formal group addition on `g`-tuples of power series. -/
  add : (Fin g → PowerSeries K) → (Fin g → PowerSeries K) → (Fin g → PowerSeries K)
  add_constantCoeff_zero : ∀ x y, (∀ i, (x i).constantCoeff = 0) → (∀ i, (y i).constantCoeff = 0) → ∀ i, (add x y i).constantCoeff = 0
  add_zero : ∀ x, (∀ i, (x i).constantCoeff = 0) → add x 0 = x
  zero_add : ∀ y, (∀ i, (y i).constantCoeff = 0) → add 0 y = y
  add_assoc : ∀ x y z, (∀ i, (x i).constantCoeff = 0) → (∀ i, (y i).constantCoeff = 0) → (∀ i, (z i).constantCoeff = 0) → add (add x y) z = add x (add y z)
  exists_neg : ∀ x, (∀ i, (x i).constantCoeff = 0) → ∃ y, (∀ i, (y i).constantCoeff = 0) ∧ add x y = 0 ∧ add y x = 0
  rescale_add : ∀ (r : K) x y, (∀ i, (x i).constantCoeff = 0) → (∀ i, (y i).constantCoeff = 0) →
    (fun i ↦ PowerSeries.rescale r (add x y i)) = add (fun i ↦ PowerSeries.rescale r (x i)) (fun i ↦ PowerSeries.rescale r (y i))
  coeff_add_congr : ∀ m x x' y y', (∀ i, (x i).constantCoeff = 0) → (∀ i, (x' i).constantCoeff = 0) → (∀ i, (y i).constantCoeff = 0) →
    (∀ i, (y' i).constantCoeff = 0) → (∀ i, ∀ n < m, PowerSeries.coeff n (x i) = PowerSeries.coeff n (x' i)) →
    (∀ i, ∀ n < m, PowerSeries.coeff n (y i) = PowerSeries.coeff n (y' i)) → ∀ i, ∀ n < m, PowerSeries.coeff n (add x y i) = PowerSeries.coeff n (add x' y' i)
  coeff_add_of_vanish_lt : ∀ k x y, 1 ≤ k → (∀ i, ∀ n < k, PowerSeries.coeff n (x i) = 0) → (∀ i, ∀ n < k, PowerSeries.coeff n (y i) = 0) →
    ∀ i, ∀ n ≤ k, PowerSeries.coeff n (add x y i) = PowerSeries.coeff n (x i) + PowerSeries.coeff n (y i)

/-- **Formal power-series `𝔾_m`-cocycle elimination.** Over any infinite field `K`, every `Kˣ`-cocycle
`H : Kˣ → (Fin g → PowerSeries K)` with vanishing constant terms is a coboundary `add (H λ) w = rescale λ w`. -/
theorem exists_powerSeries_eq_of_mul_cocycle {g : ℕ} {K : Type u} [Field K] [Infinite K]
    (F : FormalPowerSeriesGroup g K) (H : Kˣ → (Fin g → PowerSeries K)) (hH0 : ∀ lam i, (H lam i).constantCoeff = 0)
    (hH : ∀ lam mu : Kˣ, H (lam * mu) = F.add (fun i ↦ PowerSeries.rescale (mu : K) (H lam i)) (H mu)) :
    ∃ w : Fin g → PowerSeries K, (∀ i, (w i).constantCoeff = 0) ∧
      ∀ lam : Kˣ, F.add (H lam) w = fun i ↦ PowerSeries.rescale (lam : K) (w i) := by
  let scale (r : K) (x : Fin g → PowerSeries K) : Fin g → PowerSeries K := fun i ↦ PowerSeries.rescale r (x i)
  have hsc0 : ∀ r x, (∀ i, (x i).constantCoeff = 0) → ∀ i, (scale r x i).constantCoeff = 0 := fun r x hx i ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [scale, PowerSeries.coeff_rescale, hx i]
  let Step (k : ℕ) := { p : (Fin g → PowerSeries K) × (Kˣ → Fin g → PowerSeries K) //
    (∀ i, (p.1 i).constantCoeff = 0) ∧ (∀ lam i, (p.2 lam i).constantCoeff = 0) ∧
    (∀ lam i, ∀ n ≤ k, PowerSeries.coeff n (p.2 lam i) = 0) ∧ (∀ lam, F.add (H lam) p.1 = F.add (scale lam p.1) (p.2 lam)) ∧
    (∀ lam mu, p.2 (lam * mu) = F.add (scale mu (p.2 lam)) (p.2 mu)) }
  have hbase : Step 0 := ⟨⟨0, H⟩, fun _ ↦ rfl, hH0, fun lam i n hn ↦ by
      obtain rfl := Nat.le_zero.mp hn; rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hH0 lam i,
    fun lam ↦ by rw [F.add_zero _ (hH0 lam), show scale (lam : K) 0 = 0 from funext fun _ ↦ map_zero _, F.zero_add _ (hH0 lam)], hH⟩
  have hstep : ∀ k, (s : Step k) → { q : Step (k + 1) // ∀ i, ∀ n ≤ k, PowerSeries.coeff n (q.1.1 i) = PowerSeries.coeff n (s.1.1 i) } := by
    intro k ⟨⟨u, Hk⟩, hu0, hHk0, hHk_lt, hHk_rel, hHk_coc⟩; dsimp only at hu0 hHk0 hHk_lt hHk_rel hHk_coc
    let m := k + 1; have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
    have hHk_m : ∀ lam j, ∀ d < m, PowerSeries.coeff d (Hk lam j) = 0 := fun lam j d hd ↦ hHk_lt lam j d (Nat.lt_succ_iff.mp hd)
    choose v hv using fun i ↦ laurent_cocycle_eq_mul_pow_sub_one hm (fun lam ↦ PowerSeries.coeff m (Hk lam i)) fun lam mu ↦ by
      rw [hHk_coc lam mu, F.coeff_add_of_vanish_lt m _ _ hm (fun j n hn ↦ by simp [scale, PowerSeries.coeff_rescale, hHk_m lam j n hn])
        (hHk_m mu) i m le_rfl]; simp [scale, PowerSeries.coeff_rescale]
    let δ : Fin g → PowerSeries K := fun i ↦ PowerSeries.C (v i) * PowerSeries.X ^ m
    have hδ_lt : ∀ i, ∀ n < m, PowerSeries.coeff n (δ i) = 0 := fun i n hn ↦ by simp [δ, Nat.ne_of_lt hn]
    have hδ0 : ∀ i, (δ i).constantCoeff = 0 := fun i ↦ by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hδ_lt i 0 hm
    choose inv_s hinv0 hinv_r _ using fun lam : Kˣ ↦ F.exists_neg (scale lam δ) (hsc0 lam δ hδ0)
    have hinv_lt : ∀ lam i, ∀ n < m, PowerSeries.coeff n (inv_s lam i) = 0 := fun lam i n hn ↦ by
      have h := F.coeff_add_congr m (scale lam δ) 0 (inv_s lam) (inv_s lam) (hsc0 lam δ hδ0) (fun _ ↦ rfl) (hinv0 lam) (hinv0 lam)
        (fun j d hd ↦ by simp [scale, PowerSeries.coeff_rescale, hδ_lt j d hd]) (fun _ _ _ ↦ rfl) i n hn
      rw [hinv_r lam, F.zero_add _ (hinv0 lam)] at h; simpa using h.symm
    have hinv_m : ∀ lam i, PowerSeries.coeff m (inv_s lam i) = -((lam : K) ^ m * v i) := fun lam i ↦ by
      have h := congrArg (fun f : Fin g → PowerSeries K ↦ PowerSeries.coeff m (f i)) (hinv_r lam)
      rw [F.coeff_add_of_vanish_lt m _ _ hm (fun j d hd ↦ by simp [scale, PowerSeries.coeff_rescale, hδ_lt j d hd]) (hinv_lt lam) i m le_rfl,
        Pi.zero_apply, map_zero, show PowerSeries.coeff m (scale (lam : K) δ i) = (lam : K) ^ m * v i by
          dsimp [scale, δ]; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul_X_pow]; simp] at h
      exact eq_neg_of_add_eq_zero_right h
    let u' := F.add u δ; let H' : Kˣ → Fin g → PowerSeries K := fun lam ↦ F.add (inv_s lam) (F.add (Hk lam) δ)
    have hu'0 : ∀ i, (u' i).constantCoeff = 0 := F.add_constantCoeff_zero u δ hu0 hδ0
    have hH'0 : ∀ lam i, (H' lam i).constantCoeff = 0 := fun lam ↦ F.add_constantCoeff_zero _ _ (hinv0 lam) (F.add_constantCoeff_zero _ _ (hHk0 lam) hδ0)
    have hH'_rel : ∀ lam, F.add (H lam) u' = F.add (scale lam u') (H' lam) := fun lam ↦ by
      calc F.add (H lam) (F.add u δ) = F.add (F.add (scale lam u) (Hk lam)) δ := by rw [← F.add_assoc _ _ _ (hH0 lam) hu0 hδ0, hHk_rel lam]
        _ = F.add (scale lam u) (F.add (F.add (scale lam δ) (inv_s lam)) (F.add (Hk lam) δ)) := by
              rw [F.add_assoc _ _ _ (hsc0 lam u hu0) (hHk0 lam) hδ0, hinv_r lam, F.zero_add _ (F.add_constantCoeff_zero _ _ (hHk0 lam) hδ0)]
        _ = F.add (scale lam u') (H' lam) := by
              rw [F.add_assoc _ _ _ (hsc0 lam δ hδ0) (hinv0 lam) (F.add_constantCoeff_zero _ _ (hHk0 lam) hδ0),
                ← F.add_assoc _ _ _ (hsc0 lam u hu0) (hsc0 lam δ hδ0) (hH'0 lam), ← F.rescale_add (lam : K) u δ hu0 hδ0]
    have hH'_le : ∀ lam i, ∀ n ≤ m, PowerSeries.coeff n (H' lam i) = 0 := fun lam i n hn ↦ by
      have hHkδ : ∀ j, ∀ d < m, PowerSeries.coeff d (F.add (Hk lam) δ j) = 0 := fun j d hd ↦ by
        rw [F.coeff_add_of_vanish_lt m _ _ hm (hHk_m lam) hδ_lt j d (le_of_lt hd), hHk_m lam j d hd, hδ_lt j d hd, add_zero]
      rw [F.coeff_add_of_vanish_lt m _ _ hm (hinv_lt lam) hHkδ i n hn]
      rcases lt_or_eq_of_le hn with hlt | rfl
      · rw [hinv_lt lam i n hlt, hHkδ i n hlt, add_zero]
      · rw [F.coeff_add_of_vanish_lt m _ _ hm (hHk_m lam) hδ_lt i m le_rfl, hinv_m, hv i]; simp [δ]; ring
    have hH'_coc : ∀ lam mu, H' (lam * mu) = F.add (scale mu (H' lam)) (H' mu) := fun lam mu ↦ by
      obtain ⟨inv_su', hinv_su'0, -, hinv_su'l⟩ := F.exists_neg (scale ((lam * mu : Kˣ) : K) u') (hsc0 _ u' hu'0)
      have hsc1 : scale (mu : K) (F.add (scale (lam : K) u') (H' lam)) = F.add (scale (mu : K) (scale (lam : K) u')) (scale (mu : K) (H' lam)) :=
        F.rescale_add (mu : K) (scale lam u') (H' lam) (hsc0 lam u' hu'0) (hH'0 lam)
      have hsc2 : scale (mu : K) (scale (lam : K) u') = scale ((lam * mu : Kˣ) : K) u' := by ext i n; simp [scale, PowerSeries.rescale_rescale, Units.val_mul]
      have h_eq : F.add (scale ((lam * mu : Kˣ) : K) u') (H' (lam * mu)) = F.add (scale ((lam * mu : Kˣ) : K) u') (F.add (scale mu (H' lam)) (H' mu)) := calc
        F.add (scale ((lam * mu : Kˣ) : K) u') (H' (lam * mu)) = F.add (F.add (scale mu (H lam)) (H mu)) u' := by rw [← hH'_rel (lam * mu), hH lam mu]
        _ = F.add (scale mu (H lam)) (F.add (scale mu u') (H' mu)) := by rw [F.add_assoc _ _ _ (hsc0 mu (H lam) (hH0 lam)) (hH0 mu) hu'0, hH'_rel mu]
        _ = F.add (scale mu (F.add (H lam) u')) (H' mu) := by rw [← F.add_assoc _ _ _ (hsc0 mu (H lam) (hH0 lam)) (hsc0 mu u' hu'0) (hH'0 mu), ← F.rescale_add (mu : K) (H lam) u' (hH0 lam) hu'0]
        _ = F.add (scale ((lam * mu : Kˣ) : K) u') (F.add (scale mu (H' lam)) (H' mu)) := by rw [hH'_rel lam, hsc1, hsc2, F.add_assoc _ _ _ (hsc0 _ u' hu'0) (hsc0 _ (H' lam) (hH'0 lam)) (hH'0 mu)]
      have h := congrArg (F.add inv_su') h_eq
      rwa [← F.add_assoc _ _ _ hinv_su'0 (hsc0 _ u' hu'0) (hH'0 _), ← F.add_assoc _ _ _ hinv_su'0 (hsc0 _ u' hu'0)
        (F.add_constantCoeff_zero _ _ (hsc0 mu (H' lam) (hH'0 lam)) (hH'0 mu)), hinv_su'l, F.zero_add _ (hH'0 _),
        F.zero_add _ (F.add_constantCoeff_zero _ _ (hsc0 mu (H' lam) (hH'0 lam)) (hH'0 mu))] at h
    refine ⟨⟨⟨u', H'⟩, hu'0, hH'0, hH'_le, hH'_rel, hH'_coc⟩, fun i n hn ↦ ?_⟩
    simpa [u', F.add_zero u hu0] using F.coeff_add_congr m u u δ 0 hu0 hu0 hδ0 (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun j d hd ↦ by simp [hδ_lt j d hd]) i n (Nat.lt_succ_of_le hn)
  let seq : (k : ℕ) → Step k := Nat.rec hbase (fun k s ↦ (hstep k s).1)
  have hseq_stab : ∀ n k, n ≤ k → ∀ i, PowerSeries.coeff n ((seq k).1.1 i) = PowerSeries.coeff n ((seq n).1.1 i) := fun n k hnk i ↦ by
    induction k, hnk using Nat.le_induction with | base => rfl | succ k hk ih => exact ((hstep k (seq k)).2 i n hk).trans ih
  let w : Fin g → PowerSeries K := fun i ↦ PowerSeries.mk fun n ↦ PowerSeries.coeff n ((seq n).1.1 i)
  have hw0 : ∀ i, (w i).constantCoeff = 0 := fun i ↦ by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simpa [w] using (seq 0).2.1 i
  refine ⟨w, hw0, fun lam ↦ funext fun i ↦ PowerSeries.ext fun n ↦ ?_⟩
  have hw_congr : ∀ j, ∀ d < n + 1, PowerSeries.coeff d (w j) = PowerSeries.coeff d ((seq n).1.1 j) :=
    fun j d hd ↦ by simp only [w, PowerSeries.coeff_mk]; exact (hseq_stab d n (Nat.lt_succ_iff.mp hd) j).symm
  have hlhs := F.coeff_add_congr (n + 1) (H lam) (H lam) w (seq n).1.1 (hH0 lam) (hH0 lam) hw0 (seq n).2.1 (fun _ _ _ ↦ rfl) hw_congr i n (Nat.lt_succ_self n)
  have hrhs := F.coeff_add_congr (n + 1) (scale lam (seq n).1.1) (scale lam w) ((seq n).1.2 lam) 0 (hsc0 lam _ (seq n).2.1)
    (hsc0 lam w hw0) ((seq n).2.2.1 lam) (fun _ ↦ rfl) (fun j d hd ↦ by simp [scale, PowerSeries.coeff_rescale, hw_congr j d hd])
    (fun j d hd ↦ by simp [(seq n).2.2.2.1 lam j d (Nat.lt_succ_iff.mp hd)]) i n (Nat.lt_succ_self n)
  rw [hlhs, (seq n).2.2.2.2.1 lam, hrhs, F.add_zero _ (hsc0 lam w hw0)]

alias formal_group_cocycle_trivial := exists_powerSeries_eq_of_mul_cocycle

end PowerSeriesCocycle

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
