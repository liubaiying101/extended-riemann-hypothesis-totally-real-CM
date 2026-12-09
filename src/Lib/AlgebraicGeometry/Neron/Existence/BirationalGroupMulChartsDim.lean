module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsPb
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Fibers.Dimension
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

namespace StrictBirationalGroupLaw

variable {S : Scheme.{u}} {X : Over S}

section MulChartDim
open TauCeti TauCeti.AlgebraicGeometry

lemma pbOpens_prod_nonempty {K : Type u} [Field K] (X_K : Over (Spec (.of K)))
    (V₁ V₂ : X_K.left.Opens) (hV₁ : Nonempty V₁) (hV₂ : Nonempty V₂) :
    (prodOpens X_K V₁ V₂).carrier.Nonempty := by
  have : Surjective (V₂.ι ≫ X_K.hom) := ⟨fun _ ↦ ⟨hV₂.some, Subsingleton.elim _ _⟩⟩
  obtain ⟨p, _⟩ := (inferInstance : Surjective (pullback.fst (V₁.ι ≫ X_K.hom) (V₂.ι ≫ X_K.hom))).surj hV₁.some
  let g : pullback (V₁.ι ≫ X_K.hom) (V₂.ι ≫ X_K.hom) ⟶ (X_K ⊗ X_K).left :=
    pullback.lift (pullback.fst (V₁.ι ≫ X_K.hom) (V₂.ι ≫ X_K.hom) ≫ V₁.ι)
      (pullback.snd (V₁.ι ≫ X_K.hom) (V₂.ι ≫ X_K.hom) ≫ V₂.ι)
      (by rw [Category.assoc, Category.assoc, pullback.condition])
  refine ⟨g p, ?_, ?_⟩
  · change prodFst X_K (g p) ∈ V₁
    rw [← Scheme.Hom.comp_apply, show g ≫ prodFst X_K = pullback.fst (V₁.ι ≫ X_K.hom) (V₂.ι ≫ X_K.hom) ≫ V₁.ι from
      pullback.lift_fst _ _ _, Scheme.Hom.comp_apply]
    exact (pullback.fst (V₁.ι ≫ X_K.hom) (V₂.ι ≫ X_K.hom) p).2
  · change prodSnd X_K (g p) ∈ V₂
    rw [← Scheme.Hom.comp_apply, show g ≫ prodSnd X_K = pullback.snd (V₁.ι ≫ X_K.hom) (V₂.ι ≫ X_K.hom) ≫ V₂.ι from
      pullback.lift_snd _ _ _, Scheme.Hom.comp_apply]
    exact (pullback.snd (V₁.ι ≫ X_K.hom) (V₂.ι ≫ X_K.hom) p).2

def prodOpensLift {K : Type u} [Field K] (X_K : Over (Spec (.of K)))
    (V₁ V₂ : X_K.left.Opens) {C : Scheme.{u}} (f₁ : C ⟶ V₁.toScheme) (f₂ : C ⟶ V₂.toScheme)
    (hc : f₁ ≫ V₁.ι ≫ X_K.hom = f₂ ≫ V₂.ι ≫ X_K.hom) : C ⟶ (X_K ⊗ X_K).left :=
  pullback.lift (f₁ ≫ V₁.ι) (f₂ ≫ V₂.ι) (by simpa only [Category.assoc] using hc)

lemma prodOpensLift_range {K : Type u} [Field K] (X_K : Over (Spec (.of K)))
    (V₁ V₂ : X_K.left.Opens) {C : Scheme.{u}} (f₁ : C ⟶ V₁.toScheme) (f₂ : C ⟶ V₂.toScheme)
    (hc : f₁ ≫ V₁.ι ≫ X_K.hom = f₂ ≫ V₂.ι ≫ X_K.hom) :
    Set.range (prodOpensLift X_K V₁ V₂ f₁ f₂ hc) ⊆ Set.range (prodOpens X_K V₁ V₂).ι := by
  rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]
  refine ⟨?_, ?_⟩
  · change prodFst X_K (prodOpensLift X_K V₁ V₂ f₁ f₂ hc z) ∈ V₁
    rw [← Scheme.Hom.comp_apply, show prodOpensLift X_K V₁ V₂ f₁ f₂ hc ≫ prodFst X_K = f₁ ≫ V₁.ι from
      pullback.lift_fst _ _ _, Scheme.Hom.comp_apply]; exact (f₁ z).2
  · change prodSnd X_K (prodOpensLift X_K V₁ V₂ f₁ f₂ hc z) ∈ V₂
    rw [← Scheme.Hom.comp_apply, show prodOpensLift X_K V₁ V₂ f₁ f₂ hc ≫ prodSnd X_K = f₂ ≫ V₂.ι from
      pullback.lift_snd _ _ _, Scheme.Hom.comp_apply]; exact (f₂ z).2

lemma prodOpens_pureRelativeDimension {K : Type u} [Field K] (X_K : Over (Spec (.of K)))
    [Smooth X_K.hom] (V₁ V₂ : X_K.left.Opens) (d₁ d₂ : ℕ)
    [hd₁ : PureRelativeDimension d₁ (V₁.ι ≫ X_K.hom)]
    [hd₂ : PureRelativeDimension d₂ (V₂.ι ≫ X_K.hom)] :
    PureRelativeDimension (d₂ + d₁) ((prodOpens X_K V₁ V₂).ι ≫ (X_K ⊗ X_K).hom) := by
  let P := prodOpens X_K V₁ V₂
  let p₁ : P.toScheme ⟶ V₁.toScheme := IsOpenImmersion.lift V₁.ι (P.ι ≫ prodFst X_K)
    (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2.1)
  let p₂ : P.toScheme ⟶ V₂.toScheme := IsOpenImmersion.lift V₂.ι (P.ι ≫ prodSnd X_K)
    (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2.2)
  have hp₁ : p₁ ≫ V₁.ι = P.ι ≫ prodFst X_K := IsOpenImmersion.lift_fac _ _ _
  have hp₂ : p₂ ≫ V₂.ι = P.ι ≫ prodSnd X_K := IsOpenImmersion.lift_fac _ _ _
  have hpb : IsPullback p₁ p₂ (V₁.ι ≫ X_K.hom) (V₂.ι ≫ X_K.hom) :=
    ⟨⟨by rw [← Category.assoc, hp₁, ← Category.assoc, hp₂, Category.assoc, Category.assoc, Over.w, Over.w]⟩,
     ⟨PullbackCone.IsLimit.mk _
      (fun c ↦ IsOpenImmersion.lift P.ι (prodOpensLift X_K V₁ V₂ c.fst c.snd c.condition)
        (prodOpensLift_range X_K V₁ V₂ c.fst c.snd c.condition))
      (fun c ↦ by rw [← cancel_mono V₁.ι, Category.assoc, hp₁, ← Category.assoc, IsOpenImmersion.lift_fac]; exact pullback.lift_fst _ _ _)
      (fun c ↦ by rw [← cancel_mono V₂.ι, Category.assoc, hp₂, ← Category.assoc, IsOpenImmersion.lift_fac]; exact pullback.lift_snd _ _ _)
      (fun c m hm₁ hm₂ ↦ by
        rw [← cancel_mono P.ι, IsOpenImmersion.lift_fac]
        apply pullback.hom_ext
        · rw [Category.assoc, show pullback.fst X_K.hom X_K.hom = prodFst X_K from rfl, ← hp₁, ← Category.assoc, hm₁]
          exact (pullback.lift_fst _ _ _).symm
        · rw [Category.assoc, show pullback.snd X_K.hom X_K.hom = prodSnd X_K from rfl, ← hp₂, ← Category.assoc, hm₂]
          exact (pullback.lift_snd _ _ _).symm)⟩⟩
  have : LocallyOfFiniteType (V₂.ι ≫ X_K.hom) := inferInstance
  have : LocallyOfFiniteType (V₁.ι ≫ X_K.hom) := inferInstance
  have : PureRelativeDimension d₂ p₁ := PureRelativeDimension.of_isPullback hpb.flip
  have : Smooth (V₁.ι ≫ X_K.hom) := inferInstance
  let : V₁.toScheme.Over (Spec (.of K)) := ⟨V₁.ι ≫ X_K.hom⟩
  let : P.toScheme.Over (Spec (.of K)) := ⟨p₁ ≫ V₁.ι ≫ X_K.hom⟩
  have : p₁.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : (V₁.ι ≫ X_K.hom).IsOver (Spec (.of K)) := Scheme.isOver_spec V₁.toScheme K
  have : LocallyOfFiniteType p₁ := MorphismProperty.of_isPullback hpb.flip inferInstance
  have : LocallyOfFiniteType (p₁ ≫ V₁.ι ≫ X_K.hom) :=
    MorphismProperty.comp_mem _ p₁ (V₁.ι ≫ X_K.hom) inferInstance inferInstance
  have : LocallyOfFiniteType (P.toScheme ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (p₁ ≫ V₁.ι ≫ X_K.hom))
  have : LocallyOfFiniteType (V₁.toScheme ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (V₁.ι ≫ X_K.hom))
  have : Flat (V₂.ι ≫ X_K.hom) := inferInstance
  have : Flat p₁ := MorphismProperty.of_isPullback hpb.flip inferInstance
  have hcomp := TauCeti.AlgebraicGeometry.PureRelativeDimension.comp_of_generalizingMap K p₁ (V₁.ι ≫ X_K.hom)
    (AlgebraicGeometry.Flat.generalizingMap p₁) d₂ d₁
  rwa [← Category.assoc, hp₁, Category.assoc, Over.w] at hcomp

lemma pb_ls_snd_eq_rs_fst (L : StrictBirationalGroupLaw X)
    {K : Type u} [Field K] (s : Spec (.of K) ⟶ S) :
    let X_K := pbScheme X s; let πXX := pbπXX X s
    let W := πXX ⁻¹ᵁ (L.leftShear.source ⊓ L.rightShear.source)
    let toL : W.toScheme ⟶ (πXX ⁻¹ᵁ L.leftShear.source).toScheme :=
      IsOpenImmersion.lift (πXX ⁻¹ᵁ L.leftShear.source).ι W.ι
        (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2.1)
    let toR : W.toScheme ⟶ (πXX ⁻¹ᵁ L.rightShear.source).toScheme :=
      IsOpenImmersion.lift (πXX ⁻¹ᵁ L.rightShear.source).ι W.ι
        (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2.2)
    toL ≫ (pbOpensIso X s L.leftShear.iso L.leftShear.over).hom ≫
        (πXX ⁻¹ᵁ L.leftShear.target).ι ≫ prodSnd X_K =
      toR ≫ (pbOpensIso X s L.rightShear.iso L.rightShear.over).hom ≫
        (πXX ⁻¹ᵁ L.rightShear.target).ι ≫ prodFst X_K := by
  intro X_K πXX W toL toR
  have htoL : toL ≫ (πXX ⁻¹ᵁ L.leftShear.source).ι = W.ι := IsOpenImmersion.lift_fac _ _ _
  have htoR : toR ≫ (πXX ⁻¹ᵁ L.rightShear.source).ι = W.ι := IsOpenImmersion.lift_fac _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      show pullback.fst X.hom s = pbπX X s from rfl, ← pbπXX_snd, ← pbπXX_fst,
      reassoc_of% (pbOpensIso_hom_πXX X s L.leftShear.iso L.leftShear.over),
      reassoc_of% (pbOpensIso_hom_πXX X s L.rightShear.iso L.rightShear.over)]
    rw [L.leftShear_snd, L.rightShear_fst]
    simp only [← Category.assoc _ _ L.mulHom]; congr 1
    rw [← cancel_mono L.mulDom.ι]
    simp only [Category.assoc, Scheme.homOfLE_ι]
    rw [IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac, ← Category.assoc toL, htoL,
      ← Category.assoc toR, htoR]
  · simp only [Category.assoc]
    rw [show pullback.snd X.hom s = X_K.hom from rfl,
      Over.w (snd X_K X_K), pbOpensIso_hom_over, ← Category.assoc toL, htoL,
      Over.w (fst X_K X_K), pbOpensIso_hom_over, ← Category.assoc toR, htoR]

lemma topologicalKrullDimAt_mem_prodOpens {K : Type u} [Field K] (X_K : Over (Spec (.of K)))
    [Smooth X_K.hom] (V₁ V₂ : X_K.left.Opens) (d₁ d₂ : ℕ)
    [hd₁ : PureRelativeDimension d₁ (V₁.ι ≫ X_K.hom)]
    [hd₂ : PureRelativeDimension d₂ (V₂.ι ≫ X_K.hom)]
    {w : (X_K ⊗ X_K).left} (hw : w ∈ prodOpens X_K V₁ V₂) :
    TauCeti.topologicalKrullDimAt (X_K ⊗ X_K).left w = ((d₂ + d₁ : ℕ) : WithBot ℕ∞) := by
  let P := prodOpens X_K V₁ V₂
  have : PureRelativeDimension (d₂ + d₁) (P.ι ≫ (X_K ⊗ X_K).hom) :=
    prodOpens_pureRelativeDimension X_K V₁ V₂ d₁ d₂
  let : P.toScheme.Over (Spec (.of K)) := ⟨P.ι ≫ (X_K ⊗ X_K).hom⟩
  have : LocallyOfFiniteType (pullback.fst X_K.hom X_K.hom) := inferInstance
  have : LocallyOfFiniteType (X_K ⊗ X_K).hom := by
    rw [← Over.w (fst X_K X_K)]
    exact MorphismProperty.comp_mem _ (pullback.fst X_K.hom X_K.hom) X_K.hom inferInstance inferInstance
  have : LocallyOfFiniteType (P.toScheme ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (P.ι ≫ (X_K ⊗ X_K).hom))
  have hPure : IsPureDimensional (d₂ + d₁) P.toScheme :=
    (TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field (P.ι ≫ (X_K ⊗ X_K).hom)).mp
      inferInstance |>.2
  have hPw : P.ι ⟨w, hw⟩ = w := rfl
  rw [← hPw, ← P.ι.isOpenEmbedding.topologicalKrullDimAt_eq ⟨w, hw⟩]
  exact TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPureDimensional K hPure ⟨w, hw⟩

lemma pbScheme_isPureDimensional [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    {K : Type u} [Field K] (s : Spec (.of K) ⟶ S) (s₀ : S) (φ_s : S.residueField s₀ ⟶ CommRingCat.of K)
    (hs : Spec.map φ_s ≫ S.fromSpecResidueField s₀ = s)
    (x₀ : (pbScheme X s).left) :
    ∃ d : ℕ, PureRelativeDimension d (pbScheme X s).hom ∧ IsPureDimensional d (pbScheme X s).left := by
  let X_K := pbScheme X s; let πXX := pbπXX X s
  have : Smooth X_K.hom := inferInstanceAs (Smooth (pullback.snd X.hom s))
  have : LocallyOfFiniteType X_K.hom := inferInstance
  obtain ⟨V, d, hx₀, hd⟩ := X_K.hom.exists_smoothOfRelativeDimension_ι_comp_of_smooth x₀
  have : PureRelativeDimension d (V.ι ≫ X_K.hom) :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hd |>.2
  let ls := pbOpensIso X s L.leftShear.iso L.leftShear.over
  let rs := pbOpensIso X s L.rightShear.iso L.rightShear.over
  have hls_fst := pbOpensIso_hom_fst X s L.leftShear.iso L.leftShear.over L.leftShear_fst
  have hrs_snd : rs.hom ≫ (πXX ⁻¹ᵁ L.rightShear.target).ι ≫ prodSnd X_K =
      (πXX ⁻¹ᵁ L.rightShear.source).ι ≫ prodSnd X_K := by
    apply pullback.hom_ext
    · change _ ≫ _ ≫ prodSnd X_K ≫ pbπX X s = _ ≫ prodSnd X_K ≫ pbπX X s
      dsimp only [πXX]
      rw [← pbπXX_snd, reassoc_of% (pbOpensIso_hom_πXX X s L.rightShear.iso L.rightShear.over),
        L.rightShear_snd, IsOpenImmersion.lift_fac_assoc]; simp only [Category.assoc]
    · change _ ≫ _ ≫ prodSnd X_K ≫ X_K.hom = _ ≫ prodSnd X_K ≫ X_K.hom
      rw [Over.w (snd X_K X_K), pbOpensIso_hom_over]
  have hW_dense : Dense (πXX ⁻¹ᵁ (L.leftShear.source ⊓ L.rightShear.source) : (X_K ⊗ X_K).left.Opens).carrier :=
    dense_pbXX_preimage s s₀ φ_s hs (L.leftShear.sDense_source.inf L.rightShear.sDense_source)
  have hdim_eq : ∀ (Vz : X_K.left.Opens) (dz : ℕ), Nonempty Vz →
      SmoothOfRelativeDimension dz (Vz.ι ≫ X_K.hom) → dz = d := by
    intro Vz dz hVz hdz
    have : PureRelativeDimension dz (Vz.ι ≫ X_K.hom) :=
      (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hdz |>.2
    obtain ⟨w, hwP, hwW⟩ := hW_dense.inter_open_nonempty (prodOpens X_K V Vz).carrier
      (prodOpens X_K V Vz).isOpen (pbOpens_prod_nonempty X_K V Vz ⟨⟨x₀, hx₀⟩⟩ hVz)
    let W := πXX ⁻¹ᵁ (L.leftShear.source ⊓ L.rightShear.source)
    let toL : W.toScheme ⟶ (πXX ⁻¹ᵁ L.leftShear.source).toScheme :=
      IsOpenImmersion.lift (πXX ⁻¹ᵁ L.leftShear.source).ι W.ι
        (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2.1)
    let toR : W.toScheme ⟶ (πXX ⁻¹ᵁ L.rightShear.source).toScheme :=
      IsOpenImmersion.lift (πXX ⁻¹ᵁ L.rightShear.source).ι W.ι
        (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2.2)
    have htoL : toL ≫ (πXX ⁻¹ᵁ L.leftShear.source).ι = W.ι := IsOpenImmersion.lift_fac _ _ _
    have htoR : toR ≫ (πXX ⁻¹ᵁ L.rightShear.source).ι = W.ι := IsOpenImmersion.lift_fac _ _ _
    let w_ls := ls.hom (toL ⟨w, hwW⟩)
    let w_rs := rs.hom (toR ⟨w, hwW⟩)
    let u₁ : X_K.left := prodSnd X_K ((πXX ⁻¹ᵁ L.leftShear.target).ι w_ls)
    have hu₁_eq : prodFst X_K ((πXX ⁻¹ᵁ L.rightShear.target).ι w_rs) = u₁ := by
      have h := congrArg (fun f ↦ f ⟨w, hwW⟩) (pb_ls_snd_eq_rs_fst L s)
      exact h.symm
    obtain ⟨V₁, d₁, hu₁, hd₁⟩ := X_K.hom.exists_smoothOfRelativeDimension_ι_comp_of_smooth u₁
    have : PureRelativeDimension d₁ (V₁.ι ≫ X_K.hom) :=
      (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hd₁ |>.2
    have : IsIso ls.hom := Iso.isIso_hom ls
    have : IsIso rs.hom := Iso.isIso_hom rs
    have hw_dim := topologicalKrullDimAt_mem_prodOpens X_K V Vz d dz hwP
    have hls_pt : (πXX ⁻¹ᵁ L.leftShear.target).ι w_ls ∈ prodOpens X_K V V₁ := by
      refine ⟨?_, hu₁⟩
      change (toL ≫ ls.hom ≫ (πXX ⁻¹ᵁ L.leftShear.target).ι ≫ prodFst X_K) ⟨w, hwW⟩ ∈ V
      rw [hls_fst, ← Category.assoc toL, htoL]
      exact hwP.1
    have hrs_pt : (πXX ⁻¹ᵁ L.rightShear.target).ι w_rs ∈ prodOpens X_K V₁ Vz := by
      refine ⟨by change prodFst X_K ((πXX ⁻¹ᵁ L.rightShear.target).ι w_rs) ∈ V₁; rw [hu₁_eq]; exact hu₁, ?_⟩
      change (toR ≫ rs.hom ≫ (πXX ⁻¹ᵁ L.rightShear.target).ι ≫ prodSnd X_K) ⟨w, hwW⟩ ∈ Vz
      rw [hrs_snd, ← Category.assoc toR, htoR]
      exact hwP.2
    have hdim_ls : TauCeti.topologicalKrullDimAt (X_K ⊗ X_K).left w = ((d₁ + d : ℕ) : WithBot ℕ∞) := by
      have hwL_pt : (pbπXX X s ⁻¹ᵁ L.leftShear.source).ι (toL ⟨w, hwW⟩) = w :=
        congrArg (fun f ↦ f ⟨w, hwW⟩) htoL
      have hwL_tgt : (pbπXX X s ⁻¹ᵁ L.leftShear.target).ι (ls.hom (toL ⟨w, hwW⟩)) =
          (πXX ⁻¹ᵁ L.leftShear.target).ι w_ls := rfl
      calc TauCeti.topologicalKrullDimAt (X_K ⊗ X_K).left w
          = TauCeti.topologicalKrullDimAt (X_K ⊗ X_K).left
              ((pbπXX X s ⁻¹ᵁ L.leftShear.source).ι (toL ⟨w, hwW⟩)) := by rw [hwL_pt]
        _ = TauCeti.topologicalKrullDimAt (πXX ⁻¹ᵁ L.leftShear.source).toScheme (toL ⟨w, hwW⟩) :=
            ((pbπXX X s ⁻¹ᵁ L.leftShear.source).ι.isOpenEmbedding.topologicalKrullDimAt_eq (toL ⟨w, hwW⟩)).symm
        _ = TauCeti.topologicalKrullDimAt (πXX ⁻¹ᵁ L.leftShear.target).toScheme (ls.hom (toL ⟨w, hwW⟩)) :=
            ls.hom.isOpenEmbedding.topologicalKrullDimAt_eq (toL ⟨w, hwW⟩)
        _ = TauCeti.topologicalKrullDimAt (X_K ⊗ X_K).left ((πXX ⁻¹ᵁ L.leftShear.target).ι w_ls) := by
            rw [← hwL_tgt]; exact (pbπXX X s ⁻¹ᵁ L.leftShear.target).ι.isOpenEmbedding.topologicalKrullDimAt_eq _
        _ = ((d₁ + d : ℕ) : WithBot ℕ∞) := topologicalKrullDimAt_mem_prodOpens X_K V V₁ d d₁ hls_pt
    have hdim_rs : TauCeti.topologicalKrullDimAt (X_K ⊗ X_K).left w = ((dz + d₁ : ℕ) : WithBot ℕ∞) := by
      have hwR_pt : (pbπXX X s ⁻¹ᵁ L.rightShear.source).ι (toR ⟨w, hwW⟩) = w :=
        congrArg (fun f ↦ f ⟨w, hwW⟩) htoR
      have hwR_tgt : (pbπXX X s ⁻¹ᵁ L.rightShear.target).ι (rs.hom (toR ⟨w, hwW⟩)) =
          (πXX ⁻¹ᵁ L.rightShear.target).ι w_rs := rfl
      calc TauCeti.topologicalKrullDimAt (X_K ⊗ X_K).left w
          = TauCeti.topologicalKrullDimAt (X_K ⊗ X_K).left
              ((pbπXX X s ⁻¹ᵁ L.rightShear.source).ι (toR ⟨w, hwW⟩)) := by rw [hwR_pt]
        _ = TauCeti.topologicalKrullDimAt (πXX ⁻¹ᵁ L.rightShear.source).toScheme (toR ⟨w, hwW⟩) :=
            ((pbπXX X s ⁻¹ᵁ L.rightShear.source).ι.isOpenEmbedding.topologicalKrullDimAt_eq (toR ⟨w, hwW⟩)).symm
        _ = TauCeti.topologicalKrullDimAt (πXX ⁻¹ᵁ L.rightShear.target).toScheme (rs.hom (toR ⟨w, hwW⟩)) :=
            rs.hom.isOpenEmbedding.topologicalKrullDimAt_eq (toR ⟨w, hwW⟩)
        _ = TauCeti.topologicalKrullDimAt (X_K ⊗ X_K).left ((πXX ⁻¹ᵁ L.rightShear.target).ι w_rs) := by
            rw [← hwR_tgt]; exact (pbπXX X s ⁻¹ᵁ L.rightShear.target).ι.isOpenEmbedding.topologicalKrullDimAt_eq _
        _ = ((dz + d₁ : ℕ) : WithBot ℕ∞) := topologicalKrullDimAt_mem_prodOpens X_K V₁ Vz d₁ dz hrs_pt
    have he1 : dz + d = d₁ + d := by exact_mod_cast hw_dim.symm.trans hdim_ls
    have he2 : dz + d = dz + d₁ := by exact_mod_cast hw_dim.symm.trans hdim_rs
    omega
  have hSm : SmoothOfRelativeDimension d X_K.hom := by
    refine IsZariskiLocalAtSource.of_forall_exists_ι_comp fun x ↦ ?_
    obtain ⟨Vx, dx, hxV, hdx⟩ := X_K.hom.exists_smoothOfRelativeDimension_ι_comp_of_smooth x
    obtain rfl := hdim_eq Vx dx ⟨⟨x, hxV⟩⟩ hdx
    exact ⟨Vx, hxV, hdx⟩
  have hPr : PureRelativeDimension d X_K.hom :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hSm |>.2
  let : X_K.left.Over (Spec (.of K)) := ⟨X_K.hom⟩
  exact ⟨d, hPr, (TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field X_K.hom).mp hPr |>.2⟩

lemma isOpen_irreducibleComponent_of_smooth_field {K : Type u} [Field K]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K)) [Smooth f]
    {Z : Set Y} (hZ : Z ∈ irreducibleComponents Y) : IsOpen Z := by
  have : LocallyOfFiniteType f := inferInstance
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hStalk : ∀ y : Y, Unique (minimalPrimes (Y.presheaf.stalk y)) := fun y ↦ by
    have : IsRegularLocalRing (Y.presheaf.stalk y) :=
      TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth f y
    have : IsDomain (Y.presheaf.stalk y) := TauCeti.IsRegularLocalRing.isDomain
    infer_instance
  exact TauCeti.AlgebraicGeometry.isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk hStalk hZ

lemma height_eq_of_genericPoint_isPureDimensional (K : Type u) [Field K]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    {d : ℕ} (hPure : IsPureDimensional d Y) {Z : Set Y} (hZ : Z ∈ irreducibleComponents Y) :
    Order.height hZ.1.genericPoint = d := by
  have hcl : closure {hZ.1.genericPoint} = Z :=
    hZ.1.isGenericPoint_genericPoint_closure.trans (isClosed_of_mem_irreducibleComponents Z hZ).closure_eq
  have hdim : topologicalKrullDim Z = d := TauCeti.isPureDimensional_iff.mp hPure Z hZ
  have hh := (TauCeti.height_eq_topologicalKrullDim_closure_singleton hZ.1.genericPoint).trans
    (by rw [hcl, hdim])
  exact_mod_cast hh

lemma height_le_of_isPureDimensional {K : Type u} [Field K]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    {d : ℕ} (hPure : IsPureDimensional d Y) (y : Y) :
    Order.height y ≤ d := by
  have hZ : irreducibleComponent y ∈ irreducibleComponents Y := irreducibleComponent_mem_irreducibleComponents y
  have hcl : closure {hZ.1.genericPoint} = irreducibleComponent y :=
    hZ.1.isGenericPoint_genericPoint_closure.trans (isClosed_of_mem_irreducibleComponents _ hZ).closure_eq
  have hle : y ≤ hZ.1.genericPoint :=
    specializes_iff_mem_closure.2 (by rw [hcl]; exact mem_irreducibleComponent)
  exact (Order.height_mono hle).trans (height_eq_of_genericPoint_isPureDimensional K hPure hZ).le

lemma eq_genericPoint_of_height_ge {K : Type u} [Field K]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    {d : ℕ} (hPure : IsPureDimensional d Y) {y : Y} (hy : (d : ℕ∞) ≤ Order.height y) :
    y = (irreducibleComponent_mem_irreducibleComponents y).1.genericPoint := by
  have hZ := irreducibleComponent_mem_irreducibleComponents y
  have hcl : closure {hZ.1.genericPoint} = irreducibleComponent y :=
    hZ.1.isGenericPoint_genericPoint_closure.trans (isClosed_of_mem_irreducibleComponents _ hZ).closure_eq
  have hspec : hZ.1.genericPoint ⤳ y :=
    specializes_iff_mem_closure.2 (by rw [hcl]; exact mem_irreducibleComponent)
  by_contra hne
  have hlt : y < hZ.1.genericPoint := ⟨hspec, fun h ↦ hne (h.antisymm hspec).eq⟩
  have hfin : Order.height y < ⊤ := by
    rw [TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField K y]
    exact ENat.natCast_lt_top _
  have hlt_h := Order.height_strictMono hlt hfin
  rw [height_eq_of_genericPoint_isPureDimensional K hPure hZ] at hlt_h
  exact not_lt_of_ge hy hlt_h

abbrev leftInvChartSrc [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (x₁ : Spec K ⟶ (pbScheme X s).left) (hx₁ : x₁ ≫ (pbScheme X s).hom = 𝟙 _) :
    (pbScheme X s).left.Opens :=
  rightGraph (X := pbScheme X s) ⟨x₁, hx₁⟩ ⁻¹ᵁ (pbπXX X s ⁻¹ᵁ L.leftShear.target)

def leftInvChartRes [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (x₁ : Spec K ⟶ (pbScheme X s).left) (hx₁ : x₁ ≫ (pbScheme X s).hom = 𝟙 _) :
    (leftInvChartSrc L s x₁ hx₁).toScheme ⟶ (pbπXX X s ⁻¹ᵁ L.leftShear.target).toScheme :=
  IsOpenImmersion.lift (pbπXX X s ⁻¹ᵁ L.leftShear.target).ι
    ((leftInvChartSrc L s x₁ hx₁).ι ≫ rightGraph (X := pbScheme X s) ⟨x₁, hx₁⟩)
    (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2)

def leftInvChartMap [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    (x₁ : Spec K ⟶ (pbScheme X s).left) (hx₁ : x₁ ≫ (pbScheme X s).hom = 𝟙 _) :
    (leftInvChartSrc L s x₁ hx₁).toScheme ⟶ (pbScheme X s).left :=
  leftInvChartRes L s x₁ hx₁ ≫ (pbOpensIso X s L.leftShear.iso L.leftShear.over).inv ≫
    (pbπXX X s ⁻¹ᵁ L.leftShear.source).ι ≫ prodSnd (pbScheme X s)


end MulChartDim

end StrictBirationalGroupLaw

end Lib.AlgebraicGeometry.Neron.Existence
