module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.BaseChangeChartInjective
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

/-!
# Affine Pullback Chart Homomorphisms & DVR-Localization Injectivity (`M2b`)

For any base-change pullback square `Y₁ ⟶ Y` over `Spec O₁ ⟶ Spec O₀` (`ι : O₀ →+* O₁`) and an
affine open `W ⊆ Y`:
1. `isAffineOpen_preimage_of_isPullback_spec`: `W₁ := p₁ ⁻¹ᵁ W` is affine (`IsAffineOpen W₁`).
2. `affinePullbackTensorEquiv`: `Γ(Y₁, W₁) ≃+* Γ(Y, W) ⊗[O₀] O₁`, yielding both
   `affinePullbackChartHom : Γ(Y₁, W₁) →+* Q` (with `_comp_fst`, `_comp_base`) and
   `affinePullback_mem_span_range` (`Γ(Y₁, W₁)` is spanned over `O₁` by `p₁.app W`).
3. `affinePullbackChartHom_injective_of_loc`: if `ι` factors as `O₀ → Localization.AtPrime 𝔭 → O₁`
   with the second map injective, `Γ(Y₁, W₁)` is a domain, and `φ_W` lifts from an injective
   `φ_loc : Γ(Y, W) →+* FormalRingQ0Lat ... (Localization.AtPrime 𝔭)`, then
   `affinePullbackChartHom` is injective.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField TensorProduct Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section AffinePullback

variable {O₀ O₁ : Type} [CommRing O₀] [CommRing O₁] (ι : O₀ →+* O₁)
  {Y Y₁ : Scheme.{0}} {toO₀ : Y ⟶ Spec (.of O₀)} {p₁ : Y₁ ⟶ Y} {toO₁ : Y₁ ⟶ Spec (.of O₁)}

/-- Preimage of an affine open under base change along `Spec O₁ ⟶ Spec O₀` is affine. -/
theorem isAffineOpen_preimage_of_isPullback_spec
    (hpb : IsPullback p₁ toO₁ toO₀ (Spec.map (CommRingCat.ofHom ι)))
    {W : Y.Opens} (hW : IsAffineOpen W) :
    IsAffineOpen (p₁ ⁻¹ᵁ W) := by
  have : IsAffineHom (Spec.map (CommRingCat.ofHom ι)) := inferInstance
  have : IsAffineHom p₁ := MorphismProperty.of_isPullback hpb.flip inferInstance
  exact hW.preimage p₁

/-- Base-ring homomorphism `O →+* Γ(X, U)` induced by `toO : X ⟶ Spec O`. -/
def openBaseRingHom {O : Type} [CommRing O] {X : Scheme.{0}} (toO : X ⟶ Spec (.of O))
    (U : X.Opens) : O →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of O)).inv ≫ toO.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom

theorem specMap_openBaseRingHom {O : Type} [CommRing O] {X : Scheme.{0}}
    (toO : X ⟶ Spec (.of O)) {U : X.Opens} (hU : IsAffineOpen U) :
    Spec.map (CommRingCat.ofHom (openBaseRingHom toO U)) = hU.fromSpec ≫ toO := by
  change Spec.map ((Scheme.ΓSpecIso (.of O)).inv ≫ toO.appTop ≫
    X.presheaf.map (homOfLE le_top).op) = _
  calc Spec.map ((Scheme.ΓSpecIso (.of O)).inv ≫ toO.appTop ≫ X.presheaf.map (homOfLE le_top).op)
      = Spec.map (X.presheaf.map (homOfLE le_top).op) ≫ Spec.map toO.appTop ≫
          Spec.map (Scheme.ΓSpecIso (.of O)).inv := by rw [Spec.map_comp, Spec.map_comp, Category.assoc]
    _ = (hU.fromSpec ≫ X.toSpecΓ) ≫ Spec.map toO.appTop ≫
          Spec.map (Scheme.ΓSpecIso (.of O)).inv := by rw [hU.fromSpec_toSpecΓ]
    _ = hU.fromSpec ≫ (X.toSpecΓ ≫ Spec.map toO.appTop) ≫
          Spec.map (Scheme.ΓSpecIso (.of O)).inv := by rw [Category.assoc, Category.assoc]
    _ = hU.fromSpec ≫ (toO ≫ (Spec (.of O)).toSpecΓ) ≫
          Spec.map (Scheme.ΓSpecIso (.of O)).inv := by rw [Scheme.toSpecΓ_naturality]
    _ = hU.fromSpec ≫ toO ≫ ((Spec (.of O)).toSpecΓ ≫
          Spec.map (Scheme.ΓSpecIso (.of O)).inv) := by rw [Category.assoc]
    _ = hU.fromSpec ≫ toO := by rw [toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem isPullback_spec_affineOpen
    (hpb : IsPullback p₁ toO₁ toO₀ (Spec.map (CommRingCat.ofHom ι)))
    {W : Y.Opens} (hW : IsAffineOpen W) :
    IsPullback (Spec.map (p₁.app W))
      (Spec.map (CommRingCat.ofHom (openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W))))
      (Spec.map (CommRingCat.ofHom (openBaseRingHom toO₀ W)))
      (Spec.map (CommRingCat.ofHom ι)) := by
  have hW₁ := isAffineOpen_preimage_of_isPullback_spec ι hpb hW
  have hfst : Spec.map (p₁.app W) ≫ hW.fromSpec = hW₁.fromSpec ≫ p₁ := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec p₁ hW hW₁ le_rfl
    simpa [Scheme.Hom.appLE_eq_app] using h
  have hsnd : Spec.map (CommRingCat.ofHom (openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W))) =
      hW₁.fromSpec ≫ toO₁ := specMap_openBaseRingHom toO₁ hW₁
  have hbase : Spec.map (CommRingCat.ofHom (openBaseRingHom toO₀ W)) =
      hW.fromSpec ≫ toO₀ := specMap_openBaseRingHom toO₀ hW
  have hcomm : Spec.map (p₁.app W) ≫ Spec.map (CommRingCat.ofHom (openBaseRingHom toO₀ W)) =
      Spec.map (CommRingCat.ofHom (openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W))) ≫
        Spec.map (CommRingCat.ofHom ι) := by
    rw [hbase, hsnd, ← Category.assoc, hfst, Category.assoc, hpb.w, Category.assoc]
  have _ : IsOpenImmersion hW.fromSpec := by rw [← hW.isoSpec_inv_ι]; infer_instance
  have _ : IsOpenImmersion hW₁.fromSpec := by rw [← hW₁.isoSpec_inv_ι]; infer_instance
  let liftCone (s : PullbackCone (Spec.map (CommRingCat.ofHom (openBaseRingHom toO₀ W)))
      (Spec.map (CommRingCat.ofHom ι))) : s.pt ⟶ Spec Γ(Y₁, p₁ ⁻¹ᵁ W) :=
    let hcond : (s.fst ≫ hW.fromSpec) ≫ toO₀ = s.snd ≫ Spec.map (CommRingCat.ofHom ι) := by
      rw [Category.assoc, ← hbase]; exact s.condition
    IsOpenImmersion.lift hW₁.fromSpec (hpb.lift (s.fst ≫ hW.fromSpec) s.snd hcond) <| by
      rintro _ ⟨x, rfl⟩
      rw [hW₁.range_fromSpec]
      change p₁ (hpb.lift (s.fst ≫ hW.fromSpec) s.snd hcond x) ∈ W
      rw [← Scheme.Hom.comp_apply, hpb.lift_fst, Scheme.Hom.comp_apply]
      exact hW.range_fromSpec.subset ⟨s.fst x, rfl⟩
  have hlift (s : PullbackCone (Spec.map (CommRingCat.ofHom (openBaseRingHom toO₀ W)))
      (Spec.map (CommRingCat.ofHom ι))) :
      liftCone s ≫ hW₁.fromSpec =
        hpb.lift (s.fst ≫ hW.fromSpec) s.snd (by rw [Category.assoc, ← hbase]; exact s.condition) :=
    IsOpenImmersion.lift_fac _ _ _
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk _ liftCone (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm1 hm2 ↦ ?_)⟩⟩
  · rw [← cancel_mono hW.fromSpec, Category.assoc, hfst, ← Category.assoc, hlift s, hpb.lift_fst]
  · rw [hsnd, ← Category.assoc, hlift s, hpb.lift_snd]
  · rw [← cancel_mono hW₁.fromSpec, hlift s]
    apply hpb.hom_ext
    · rw [Category.assoc, ← hfst, ← Category.assoc, hm1, hpb.lift_fst]
    · rw [Category.assoc, ← hsnd, hm2, hpb.lift_snd]

/-- Canonical `RingEquiv` identifying `Γ(Y₁, p₁ ⁻¹ᵁ W)` with `Γ(Y, W) ⊗[O₀] O₁`. -/
def affinePullbackTensorEquiv
    (hpb : IsPullback p₁ toO₁ toO₀ (Spec.map (CommRingCat.ofHom ι)))
    {W : Y.Opens} (hW : IsAffineOpen W) :
    let _ : Algebra O₀ Γ(Y, W) := (openBaseRingHom toO₀ W).toAlgebra
    let _ : Algebra O₀ O₁ := ι.toAlgebra
    Γ(Y₁, p₁ ⁻¹ᵁ W) ≃+* Γ(Y, W) ⊗[O₀] O₁ := by
  let _ : Algebra O₀ Γ(Y, W) := (openBaseRingHom toO₀ W).toAlgebra
  let _ : Algebra O₀ O₁ := ι.toAlgebra
  have h1 := isPullback_spec_affineOpen ι hpb hW
  let e_spec : Spec Γ(Y₁, p₁ ⁻¹ᵁ W) ≅ Spec (.of (Γ(Y, W) ⊗[O₀] O₁)) :=
    h1.isoPullback ≪≫
      pullbackSpecIso (CommRingCat.of O₀) Γ(Y, W) (CommRingCat.of O₁)
  exact ((Scheme.Spec.preimageIso e_spec).unop.symm).commRingCatIsoToRingEquiv

theorem affinePullbackTensorEquiv_fst
    (hpb : IsPullback p₁ toO₁ toO₀ (Spec.map (CommRingCat.ofHom ι)))
    {W : Y.Opens} (hW : IsAffineOpen W) (a : Γ(Y, W)) :
    let _ : Algebra O₀ Γ(Y, W) := (openBaseRingHom toO₀ W).toAlgebra
    let _ : Algebra O₀ O₁ := ι.toAlgebra
    affinePullbackTensorEquiv ι hpb hW (p₁.app W a) = a ⊗ₜ[O₀] 1 := by
  let _ : Algebra O₀ Γ(Y, W) := (openBaseRingHom toO₀ W).toAlgebra
  let _ : Algebra O₀ O₁ := ι.toAlgebra
  have h1 := isPullback_spec_affineOpen ι hpb hW
  let e_spec : Spec Γ(Y₁, p₁ ⁻¹ᵁ W) ≅ Spec (.of (Γ(Y, W) ⊗[O₀] O₁)) :=
    h1.isoPullback ≪≫ pullbackSpecIso (CommRingCat.of O₀) Γ(Y, W) (CommRingCat.of O₁)
  have hfst_spec : e_spec.hom ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
      Spec.map (p₁.app W) := by
    dsimp only [e_spec]
    rw [Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_fst, IsPullback.isoPullback_hom_fst]
  have hring : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : Γ(Y, W) →+* Γ(Y, W) ⊗[O₀] O₁) ≫
      (Scheme.Spec.preimageIso e_spec).unop.hom = p₁.app W := by
    apply Quiver.Hom.op_inj
    apply Scheme.Spec.map_injective
    rw [Scheme.Spec_map, Scheme.Spec_map, Quiver.Hom.unop_op, Quiver.Hom.unop_op, Spec.map_comp,
      show Spec.map (Scheme.Spec.preimageIso e_spec).unop.hom = e_spec.hom from
        Scheme.Spec.map_preimage e_spec.hom]
    exact hfst_spec
  have hring' := congrArg (fun f : Γ(Y, W) ⟶ Γ(Y₁, p₁ ⁻¹ᵁ W) ↦
    affinePullbackTensorEquiv ι hpb hW (f a)) hring
  change affinePullbackTensorEquiv ι hpb hW ((affinePullbackTensorEquiv ι hpb hW).symm
    (Algebra.TensorProduct.includeLeftRingHom a)) = affinePullbackTensorEquiv ι hpb hW (p₁.app W a) at hring'
  rw [(affinePullbackTensorEquiv ι hpb hW).apply_symm_apply] at hring'
  exact hring'.symm

theorem affinePullbackTensorEquiv_base
    (hpb : IsPullback p₁ toO₁ toO₀ (Spec.map (CommRingCat.ofHom ι)))
    {W : Y.Opens} (hW : IsAffineOpen W) (r : O₁) :
    let _ : Algebra O₀ Γ(Y, W) := (openBaseRingHom toO₀ W).toAlgebra
    let _ : Algebra O₀ O₁ := ι.toAlgebra
    affinePullbackTensorEquiv ι hpb hW (openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W) r) = 1 ⊗ₜ[O₀] r := by
  let _ : Algebra O₀ Γ(Y, W) := (openBaseRingHom toO₀ W).toAlgebra
  let _ : Algebra O₀ O₁ := ι.toAlgebra
  have h1 := isPullback_spec_affineOpen ι hpb hW
  let e_spec : Spec Γ(Y₁, p₁ ⁻¹ᵁ W) ≅ Spec (.of (Γ(Y, W) ⊗[O₀] O₁)) :=
    h1.isoPullback ≪≫ pullbackSpecIso (CommRingCat.of O₀) Γ(Y, W) (CommRingCat.of O₁)
  have hsnd_spec : e_spec.hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := O₀) (A := Γ(Y, W)) (B := O₁) : O₁ →+* Γ(Y, W) ⊗[O₀] O₁)) =
      Spec.map (CommRingCat.ofHom (openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W))) := by
    dsimp only [e_spec]
    rw [Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_snd, IsPullback.isoPullback_hom_snd]
  have hring : CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := O₀) (A := Γ(Y, W)) (B := O₁) : O₁ →+* Γ(Y, W) ⊗[O₀] O₁) ≫
      (Scheme.Spec.preimageIso e_spec).unop.hom = CommRingCat.ofHom (openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W)) := by
    apply Quiver.Hom.op_inj
    apply Scheme.Spec.map_injective
    rw [Scheme.Spec_map, Scheme.Spec_map, Quiver.Hom.unop_op, Quiver.Hom.unop_op, Spec.map_comp,
      show Spec.map (Scheme.Spec.preimageIso e_spec).unop.hom = e_spec.hom from
        Scheme.Spec.map_preimage e_spec.hom]
    exact hsnd_spec
  have hring' := congrArg (fun f : CommRingCat.of O₁ ⟶ Γ(Y₁, p₁ ⁻¹ᵁ W) ↦
    affinePullbackTensorEquiv ι hpb hW (f r)) hring
  change affinePullbackTensorEquiv ι hpb hW ((affinePullbackTensorEquiv ι hpb hW).symm
    (1 ⊗ₜ[O₀] r)) = affinePullbackTensorEquiv ι hpb hW (openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W) r) at hring'
  rw [(affinePullbackTensorEquiv ι hpb hW).apply_symm_apply] at hring'
  exact hring'.symm

/-- `Γ(Y₁, p₁ ⁻¹ᵁ W)` is spanned as an `O₁`-module by `Set.range (p₁.app W).hom`. -/
theorem affinePullback_mem_span_range
    (hpb : IsPullback p₁ toO₁ toO₀ (Spec.map (CommRingCat.ofHom ι)))
    {W : Y.Opens} (hW : IsAffineOpen W) :
    let _ : Algebra O₁ Γ(Y₁, p₁ ⁻¹ᵁ W) := (openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W)).toAlgebra
    ∀ b : Γ(Y₁, p₁ ⁻¹ᵁ W), b ∈ Submodule.span O₁ (Set.range (p₁.app W).hom) := by
  intro _ b
  let _ : Algebra O₀ Γ(Y, W) := (openBaseRingHom toO₀ W).toAlgebra
  let _ : Algebra O₀ O₁ := ι.toAlgebra
  let e := affinePullbackTensorEquiv ι hpb hW
  have hb : b = e.symm (e b) := (e.symm_apply_apply b).symm
  rw [hb]
  generalize e b = t
  induction t using TensorProduct.inductionOn with
  | tmul a r =>
    have htmul : e.symm (a ⊗ₜ[O₀] r) = r • p₁.app W a := by
      apply e.injective; rw [e.apply_symm_apply]
      change a ⊗ₜ[O₀] r = e (openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W) r * p₁.app W a)
      rw [map_mul, affinePullbackTensorEquiv_base, affinePullbackTensorEquiv_fst,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [htmul]; exact Submodule.smul_mem _ r (Submodule.subset_span ⟨a, rfl⟩)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- Universal base-change chart hom `Γ(Y₁, p₁ ⁻¹ᵁ W) →+* Q` from compatible `φ_W : Γ(Y, W) →+* Q`
and `cQ : O₁ →+* Q`. -/
def affinePullbackChartHom
    (hpb : IsPullback p₁ toO₁ toO₀ (Spec.map (CommRingCat.ofHom ι)))
    {W : Y.Opens} (hW : IsAffineOpen W)
    {Q : Type*} [CommRing Q] (φ_W : Γ(Y, W) →+* Q) (cQ : O₁ →+* Q)
    (hcompat : ∀ r : O₀, φ_W (openBaseRingHom toO₀ W r) = cQ (ι r)) :
    Γ(Y₁, p₁ ⁻¹ᵁ W) →+* Q :=
  let _ : Algebra O₀ Γ(Y, W) := (openBaseRingHom toO₀ W).toAlgebra
  let _ : Algebra O₀ O₁ := ι.toAlgebra
  let _ : Algebra O₀ Q := (cQ.comp ι).toAlgebra
  let φ_alg : Γ(Y, W) →ₐ[O₀] Q := { φ_W with commutes' := hcompat }
  let cQ_alg : O₁ →ₐ[O₀] Q := { cQ with commutes' := fun _ ↦ rfl }
  (Algebra.TensorProduct.lift φ_alg cQ_alg fun _ _ ↦ Commute.all _ _).toRingHom.comp
    (affinePullbackTensorEquiv ι hpb hW).toRingHom

theorem affinePullbackChartHom_comp_fst
    (hpb : IsPullback p₁ toO₁ toO₀ (Spec.map (CommRingCat.ofHom ι)))
    {W : Y.Opens} (hW : IsAffineOpen W)
    {Q : Type*} [CommRing Q] (φ_W : Γ(Y, W) →+* Q) (cQ : O₁ →+* Q)
    (hcompat : ∀ r : O₀, φ_W (openBaseRingHom toO₀ W r) = cQ (ι r)) (a : Γ(Y, W)) :
    affinePullbackChartHom ι hpb hW φ_W cQ hcompat (p₁.app W a) = φ_W a := by
  let _ : Algebra O₀ Γ(Y, W) := (openBaseRingHom toO₀ W).toAlgebra
  let _ : Algebra O₀ O₁ := ι.toAlgebra
  let _ : Algebra O₀ Q := (cQ.comp ι).toAlgebra
  dsimp only [affinePullbackChartHom]
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    affinePullbackTensorEquiv_fst, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl

theorem affinePullbackChartHom_comp_base
    (hpb : IsPullback p₁ toO₁ toO₀ (Spec.map (CommRingCat.ofHom ι)))
    {W : Y.Opens} (hW : IsAffineOpen W)
    {Q : Type*} [CommRing Q] (φ_W : Γ(Y, W) →+* Q) (cQ : O₁ →+* Q)
    (hcompat : ∀ r : O₀, φ_W (openBaseRingHom toO₀ W r) = cQ (ι r)) (r : O₁) :
    affinePullbackChartHom ι hpb hW φ_W cQ hcompat (openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W) r) = cQ r := by
  let _ : Algebra O₀ Γ(Y, W) := (openBaseRingHom toO₀ W).toAlgebra
  let _ : Algebra O₀ O₁ := ι.toAlgebra
  let _ : Algebra O₀ Q := (cQ.comp ι).toAlgebra
  dsimp only [affinePullbackChartHom]
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    affinePullbackTensorEquiv_base, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl

/-- **DVR-localization injectivity of `affinePullbackChartHom`:** if `ι : O₀ →+* O₁` factors as
`O₀ → Localization.AtPrime 𝔭 → O₁` with the second map injective, `Γ(Y₁, W₁)` is a domain, and
`φ_W` factors through an injective `φ_loc : Γ(Y, W) →+* FormalRingQ0Lat ... (Localization.AtPrime 𝔭)`,
then `affinePullbackChartHom` is injective. -/
theorem affinePullbackChartHom_injective_of_loc
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    [IsDomain O₀] [IsDomain O₁] (𝔭 : Ideal O₀) [𝔭.IsPrime]
    (ι_loc : Localization.AtPrime 𝔭 →+* O₁) (hι_loc : Function.Injective ι_loc)
    (hι_fac : ι = ι_loc.comp (algebraMap O₀ (Localization.AtPrime 𝔭)))
    (hpb : IsPullback p₁ toO₁ toO₀ (Spec.map (CommRingCat.ofHom ι)))
    {W : Y.Opens} (hW : IsAffineOpen W) [IsDomain Γ(Y₁, p₁ ⁻¹ᵁ W)]
    (φ_loc : Γ(Y, W) →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL (Localization.AtPrime 𝔭))
    (hφ_loc_inj : Function.Injective φ_loc)
    (hφ_loc_base : ∀ r : O₀, φ_loc (openBaseRingHom toO₀ W r) =
      FormalRingQ0Lat.constHom _ (algebraMap O₀ (Localization.AtPrime 𝔭) r))
    (hcompat : ∀ r : O₀, (formalRingQ0LatMap ι_loc).comp φ_loc (openBaseRingHom toO₀ W r) =
      FormalRingQ0Lat.constHom O₁ (ι r)) :
    Function.Injective (affinePullbackChartHom ι hpb hW
      ((formalRingQ0LatMap ι_loc).comp φ_loc) (FormalRingQ0Lat.constHom O₁) hcompat) := by
  let Rloc := Localization.AtPrime 𝔭
  have _ : IsDomain Rloc := IsLocalization.isDomain_localization 𝔭.primeCompl_le_nonZeroDivisors
  have _ : IsDomain (FormalRingQ0Lat L M_hi hL_hi U hU hUL Rloc) := isDomain_formalRingQ0Lat
  have _ : IsDomain Γ(Y, W) := hφ_loc_inj.isDomain
  let S_A : Submonoid Γ(Y, W) := 𝔭.primeCompl.map (openBaseRingHom toO₀ W)
  let A_loc := Localization S_A
  have hu_loc (y : S_A) : IsUnit (φ_loc y.1) := by
    rcases y.2 with ⟨s, hs, hy⟩
    rw [← hy, hφ_loc_base s]
    exact (IsLocalization.map_units Rloc ⟨s, hs⟩).map (FormalRingQ0Lat.constHom Rloc)
  let φ₀ : A_loc →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL Rloc :=
    IsLocalization.lift (M := S_A) (g := φ_loc) hu_loc
  have hφ₀_inj : Function.Injective φ₀ := by
    rw [injective_iff_map_eq_zero]; intro z hz
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective S_A z
    dsimp only at hz ⊢
    have ha0 : φ_loc a = 0 := by
      have hs := IsLocalization.mk'_spec (S := A_loc) a s
      have h1 := congrArg φ₀ hs
      rw [map_mul, hz, zero_mul, IsLocalization.lift_eq] at h1
      exact h1.symm
    have ha : a = 0 := hφ_loc_inj (ha0.trans (map_zero φ_loc).symm)
    rw [ha, IsLocalization.mk'_zero]
  have hu_A (s : 𝔭.primeCompl) : IsUnit ((algebraMap Γ(Y, W) A_loc) (openBaseRingHom toO₀ W s.1)) :=
    IsLocalization.map_units (M := S_A) A_loc ⟨openBaseRingHom toO₀ W s.1, ⟨s.1, s.2, rfl⟩⟩
  let fRloc : Rloc →+* A_loc :=
    IsLocalization.lift (M := 𝔭.primeCompl) (g := (algebraMap Γ(Y, W) A_loc).comp (openBaseRingHom toO₀ W)) hu_A
  have hbase_comm (r : O₀) : p₁.app W (openBaseRingHom toO₀ W r) = openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W) (ι r) := by
    let _ : Algebra O₀ Γ(Y, W) := (openBaseRingHom toO₀ W).toAlgebra
    let _ : Algebra O₀ O₁ := ι.toAlgebra
    apply (affinePullbackTensorEquiv ι hpb hW).injective
    rw [affinePullbackTensorEquiv_fst, affinePullbackTensorEquiv_base]
    have hL : openBaseRingHom toO₀ W r = r • (1 : Γ(Y, W)) := by
      rw [Algebra.smul_def, mul_one]; rfl
    have hR : ι r = r • (1 : O₁) := by rw [Algebra.smul_def, mul_one]; rfl
    rw [hL, hR, TensorProduct.smul_tmul]
  have hu_B (y : S_A) : IsUnit (p₁.app W y.1) := by
    rcases y.2 with ⟨s, hs, hy⟩
    rw [← hy, hbase_comm s, hι_fac, RingHom.comp_apply]
    exact ((IsLocalization.map_units Rloc ⟨s, hs⟩).map ι_loc).map (openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W))
  let fA : A_loc →+* Γ(Y₁, p₁ ⁻¹ᵁ W) := IsLocalization.lift (M := S_A) (g := (p₁.app W).hom) hu_B
  refine baseChangeChartHom_injective ι_loc hι_loc fRloc fA (openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W))
    (fun r ↦ ?_) (fun b ↦ ?_) φ₀ hφ₀_inj (fun r ↦ ?_)
    (affinePullbackChartHom ι hpb hW ((formalRingQ0LatMap ι_loc).comp φ_loc)
      (FormalRingQ0Lat.constHom O₁) hcompat)
    (fun a ↦ ?_) (affinePullbackChartHom_comp_base ι hpb hW _ _ hcompat)
  · obtain ⟨⟨o, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl r
    have hu : IsUnit (openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W) (ι_loc (algebraMap O₀ Rloc s.1))) :=
      ((IsLocalization.map_units Rloc s).map ι_loc).map _
    refine hu.mul_right_cancel ?_
    have hsp := IsLocalization.mk'_spec (S := Rloc) o s
    have h1 : fA (fRloc (IsLocalization.mk' Rloc o s)) *
        openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W) (ι_loc (algebraMap O₀ Rloc s.1)) =
        fA (fRloc (algebraMap O₀ Rloc o)) := by
      have hs1 : fA (fRloc (algebraMap O₀ Rloc s.1)) =
          openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W) (ι_loc (algebraMap O₀ Rloc s.1)) := by
        dsimp only [fRloc, fA]
        rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq, hbase_comm, hι_fac]; rfl
      rw [← hs1, ← map_mul, ← map_mul, hsp]
    rw [h1, ← map_mul, ← map_mul, hsp]
    dsimp only [fRloc, fA]
    rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq, hbase_comm, hι_fac]; rfl
  · let _ : Algebra O₁ Γ(Y₁, p₁ ⁻¹ᵁ W) := (openBaseRingHom toO₁ (p₁ ⁻¹ᵁ W)).toAlgebra
    refine Submodule.span_mono ?_ (affinePullback_mem_span_range ι hpb hW b)
    rintro _ ⟨a, rfl⟩
    exact ⟨algebraMap Γ(Y, W) A_loc a, IsLocalization.lift_eq hu_B a⟩
  · obtain ⟨⟨o, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl r
    have hu : IsUnit (FormalRingQ0Lat.constHom (F := F) (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
        (U := U) (hU := hU) (hUL := hUL) Rloc (algebraMap O₀ Rloc s.1)) :=
      (IsLocalization.map_units Rloc s).map _
    refine hu.mul_right_cancel ?_
    have hsp := IsLocalization.mk'_spec (S := Rloc) o s
    have hs1 : φ₀ (fRloc (algebraMap O₀ Rloc s.1)) =
        FormalRingQ0Lat.constHom Rloc (algebraMap O₀ Rloc s.1) := by
      dsimp only [fRloc, φ₀]
      rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq, hφ_loc_base]
    rw [← hs1, ← map_mul, ← map_mul, hsp, hs1, ← map_mul, hsp]
    dsimp only [fRloc, φ₀]
    rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq, hφ_loc_base]
  · obtain ⟨⟨w, s⟩, rfl⟩ := IsLocalization.mk'_surjective S_A a
    dsimp only
    have hu : IsUnit (formalRingQ0LatMap ι_loc (φ_loc s.1)) := (hu_loc s).map _
    refine hu.mul_right_cancel ?_
    have hsp := IsLocalization.mk'_spec (S := A_loc) w s
    have hs1 : affinePullbackChartHom ι hpb hW ((formalRingQ0LatMap ι_loc).comp φ_loc)
        (FormalRingQ0Lat.constHom O₁) hcompat (fA (algebraMap Γ(Y, W) A_loc s.1)) =
        formalRingQ0LatMap ι_loc (φ_loc s.1) := by
      dsimp only [fA]; rw [IsLocalization.lift_eq, affinePullbackChartHom_comp_fst]; rfl
    have hs2 : formalRingQ0LatMap ι_loc (φ₀ (algebraMap Γ(Y, W) A_loc s.1)) =
        formalRingQ0LatMap ι_loc (φ_loc s.1) := by
      dsimp only [φ₀]; rw [IsLocalization.lift_eq]
    calc affinePullbackChartHom ι hpb hW ((formalRingQ0LatMap ι_loc).comp φ_loc)
          (FormalRingQ0Lat.constHom O₁) hcompat (fA (IsLocalization.mk' A_loc w s)) *
          formalRingQ0LatMap ι_loc (φ_loc s.1)
        = affinePullbackChartHom ι hpb hW ((formalRingQ0LatMap ι_loc).comp φ_loc)
            (FormalRingQ0Lat.constHom O₁) hcompat (fA (IsLocalization.mk' A_loc w s)) *
            affinePullbackChartHom ι hpb hW ((formalRingQ0LatMap ι_loc).comp φ_loc)
              (FormalRingQ0Lat.constHom O₁) hcompat (fA (algebraMap Γ(Y, W) A_loc s.1)) := by
              rw [hs1]
      _ = affinePullbackChartHom ι hpb hW ((formalRingQ0LatMap ι_loc).comp φ_loc)
            (FormalRingQ0Lat.constHom O₁) hcompat (fA (algebraMap Γ(Y, W) A_loc w)) := by
            rw [← map_mul, ← map_mul, hsp]
      _ = formalRingQ0LatMap ι_loc (φ_loc w) := by
            dsimp only [fA]; rw [IsLocalization.lift_eq, affinePullbackChartHom_comp_fst]; rfl
      _ = formalRingQ0LatMap ι_loc (φ₀ (algebraMap Γ(Y, W) A_loc w)) := by
            dsimp only [φ₀]; rw [IsLocalization.lift_eq]
      _ = formalRingQ0LatMap ι_loc (φ₀ (IsLocalization.mk' A_loc w s)) *
            formalRingQ0LatMap ι_loc (φ_loc s.1) := by
            rw [← hs2, ← map_mul, ← map_mul, hsp]

end AffinePullback

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
