module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechCup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Affine Product Sections and Product Cover over a Field

For compact separated schemes `X, Y` over `Spec (.of K)` (`K` a field):
1. Proves `isAffineOpen_preimage_inf` and constructs the `K`-algebra equivalence
   `Γ(X, U') ⊗[K] Γ(Y, V') ≃ₐ[K] Γ(X ×_K Y, p₁⁻¹ U' ⊓ p₂⁻¹ V')` for affine opens `U', V'`.
2. Defines `prodCover` and `prodInterOpen` on `X ×_K Y` and proves `compactSpace_prodScheme`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct
open TauCeti TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u

namespace Lib.HilbertModularForms.Geometry.Crystalline

section ProdScheme

variable (K : Type u) [Field K] (X Y : Scheme.{u}) [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]

/-- The fibre product `X ×_K Y` over `Spec (.of K)`. -/
abbrev prodScheme : Scheme.{u} := pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))

instance instOverProdScheme : (prodScheme K X Y).Over (Spec (.of K)) :=
  ⟨pullback.fst _ _ ≫ X ↘ Spec (.of K)⟩

/-- First projection `X ×_K Y ⟶ X`. -/
abbrev prodFst : prodScheme K X Y ⟶ X := pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))

/-- Second projection `X ×_K Y ⟶ Y`. -/
abbrev prodSnd : prodScheme K X Y ⟶ Y := pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))

instance instIsOverProdFst : (prodFst K X Y).IsOver (Spec (.of K)) := ⟨rfl⟩

instance instIsOverProdSnd : (prodSnd K X Y).IsOver (Spec (.of K)) :=
  ⟨pullback.condition.symm⟩

instance instIsSeparatedProdScheme [IsSeparated (X ↘ Spec (.of K))]
    [IsSeparated (Y ↘ Spec (.of K))] : IsSeparated ((prodScheme K X Y) ↘ Spec (.of K)) := by
  have : IsSeparated (pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) := inferInstance
  exact IsSeparated.stableUnderComposition.comp_mem _ _ this inferInstance

end ProdScheme

section AffineProdSections

variable (K : Type u) [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]

private lemma fromSpec_appTop_eq {Z : Scheme.{u}} {U' : Z.Opens} (hU' : IsAffineOpen U') :
    hU'.fromSpec.appTop = Z.presheaf.map U'.leTop.op ≫ (Scheme.ΓSpecIso Γ(Z, U')).inv := by
  rw [IsAffineOpen.fromSpec, Scheme.Hom.comp_appTop, hU'.isoSpec_inv_appTop,
    Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  erw [← Functor.map_comp_assoc]
  rfl

private lemma fromSpec_comp_over {Z : Scheme.{u}} [Z.Over (Spec (.of K))]
    {U' : Z.Opens} (hU' : IsAffineOpen U') :
    letI : Algebra K Γ(Z, U') := ((Z.baseRingToStructurePresheaf K).app (op U')).hom.toAlgebra
    hU'.fromSpec ≫ Z ↘ Spec (.of K) = Spec.map (CommRingCat.ofHom (algebraMap K Γ(Z, U'))) := by
  let : Algebra K Γ(Z, U') := ((Z.baseRingToStructurePresheaf K).app (op U')).hom.toAlgebra
  rw [← cancel_mono (Spec (.of K)).toSpecΓ, Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality]
  congr 2
  rw [Scheme.Hom.comp_appTop, fromSpec_appTop_eq hU', ← Category.assoc,
    show (Z ↘ Spec (.of K)).appTop ≫ Z.presheaf.map U'.leTop.op =
      (Z ↘ Spec (.of K)).appLE ⊤ U' le_top from rfl,
    show (Z ↘ Spec (.of K)).appLE ⊤ U' le_top =
      (Scheme.ΓSpecIso (.of K)).hom ≫ (Z.baseRingToStructurePresheaf K).app (op U') by
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, Iso.hom_inv_id_assoc],
    Category.assoc, RingHom.algebraMap_toAlgebra,
    ← Category.id_comp ((Spec.map (CommRingCat.ofHom _)).appTop),
    ← (Scheme.ΓSpecIso (.of K)).hom_inv_id, Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality]
  rfl

private def prodOpenImm {U' : X.Opens} {V' : Y.Opens} (hU' : IsAffineOpen U')
    (hV' : IsAffineOpen V') :
    letI : Algebra K Γ(X, U') := ((X.baseRingToStructurePresheaf K).app (op U')).hom.toAlgebra
    letI : Algebra K Γ(Y, V') := ((Y.baseRingToStructurePresheaf K).app (op V')).hom.toAlgebra
    Spec (.of (Γ(X, U') ⊗[K] Γ(Y, V'))) ⟶ prodScheme K X Y :=
  letI : Algebra K Γ(X, U') := ((X.baseRingToStructurePresheaf K).app (op U')).hom.toAlgebra
  letI : Algebra K Γ(Y, V') := ((Y.baseRingToStructurePresheaf K).app (op V')).hom.toAlgebra
  (pullbackSpecIso K Γ(X, U') Γ(Y, V')).inv ≫
    pullback.map _ _ _ _ hU'.fromSpec hV'.fromSpec (𝟙 _)
      (by rw [Category.comp_id]; exact (fromSpec_comp_over K hU').symm)
      (by rw [Category.comp_id]; exact (fromSpec_comp_over K hV').symm)

private lemma isOpenImmersion_prodOpenImm {U' : X.Opens} {V' : Y.Opens} (hU' : IsAffineOpen U')
    (hV' : IsAffineOpen V') : IsOpenImmersion (prodOpenImm K hU' hV') := by
  dsimp only [prodOpenImm]; infer_instance

private lemma opensRange_prodOpenImm {U' : X.Opens} {V' : Y.Opens} (hU' : IsAffineOpen U')
    (hV' : IsAffineOpen V') :
    have := isOpenImmersion_prodOpenImm K hU' hV'
    (prodOpenImm K hU' hV').opensRange = prodFst K X Y ⁻¹ᵁ U' ⊓ prodSnd K X Y ⁻¹ᵁ V' := by
  have := isOpenImmersion_prodOpenImm K hU' hV'
  let : Algebra K Γ(X, U') := ((X.baseRingToStructurePresheaf K).app (op U')).hom.toAlgebra
  let : Algebra K Γ(Y, V') := ((Y.baseRingToStructurePresheaf K).app (op V')).hom.toAlgebra
  let W₀ := prodFst K X Y ⁻¹ᵁ U' ⊓ prodSnd K X Y ⁻¹ᵁ V'
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · change (prodOpenImm K hU' hV' ≫ prodFst K X Y).base x ∈ (U' : Set X)
      rw [← hU'.range_fromSpec]
      dsimp only [prodOpenImm]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, Scheme.Hom.comp_base]
      exact Set.mem_range_self _
    · change (prodOpenImm K hU' hV' ≫ prodSnd K X Y).base x ∈ (V' : Set Y)
      rw [← hV'.range_fromSpec]
      dsimp only [prodOpenImm]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, Scheme.Hom.comp_base]
      exact Set.mem_range_self _
  · let l₁ := IsOpenImmersion.lift hU'.fromSpec (W₀.ι ≫ prodFst K X Y)
      (by rw [hU'.range_fromSpec]; rintro _ ⟨x, rfl⟩; exact (inf_le_left : W₀ ≤ _) x.2)
    let l₂ := IsOpenImmersion.lift hV'.fromSpec (W₀.ι ≫ prodSnd K X Y)
      (by rw [hV'.range_fromSpec]; rintro _ ⟨x, rfl⟩; exact (inf_le_right : W₀ ≤ _) x.2)
    have hcond : l₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U'))) =
        l₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y, V'))) := by
      rw [← fromSpec_comp_over K hU', ← fromSpec_comp_over K hV', ← Category.assoc,
        IsOpenImmersion.lift_fac, ← Category.assoc, IsOpenImmersion.lift_fac,
        Category.assoc, Category.assoc, pullback.condition]
    let k := pullback.lift l₁ l₂ hcond ≫ (pullbackSpecIso K Γ(X, U') Γ(Y, V')).hom
    have hk : k ≫ prodOpenImm K hU' hV' = W₀.ι := by
      dsimp only [k, prodOpenImm, pullback.map]
      rw [Category.assoc, Iso.hom_inv_id_assoc]
      apply pullback.hom_ext
      · dsimp only [l₁]
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          IsOpenImmersion.lift_fac]
      · dsimp only [l₂]
        simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          IsOpenImmersion.lift_fac]
    intro x hx
    change x ∈ (W₀ : Set _) at hx
    rw [← W₀.range_ι] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [← hk]
    exact Set.mem_range_self _

theorem isAffineOpen_preimage_inf {U' : X.Opens} {V' : Y.Opens} (hU' : IsAffineOpen U')
    (hV' : IsAffineOpen V') : IsAffineOpen (prodFst K X Y ⁻¹ᵁ U' ⊓ prodSnd K X Y ⁻¹ᵁ V') := by
  have := isOpenImmersion_prodOpenImm K hU' hV'
  rw [← opensRange_prodOpenImm K hU' hV']
  exact isAffineOpen_opensRange _

private def prodOpenIso {U' : X.Opens} {V' : Y.Opens} (hU' : IsAffineOpen U')
    (hV' : IsAffineOpen V') :
    letI : Algebra K Γ(X, U') := ((X.baseRingToStructurePresheaf K).app (op U')).hom.toAlgebra
    letI : Algebra K Γ(Y, V') := ((Y.baseRingToStructurePresheaf K).app (op V')).hom.toAlgebra
    Spec (.of (Γ(X, U') ⊗[K] Γ(Y, V'))) ≅
      (prodFst K X Y ⁻¹ᵁ U' ⊓ prodSnd K X Y ⁻¹ᵁ V').toScheme :=
  letI := isOpenImmersion_prodOpenImm K hU' hV'
  IsOpenImmersion.isoOfRangeEq (prodOpenImm K hU' hV')
    (prodFst K X Y ⁻¹ᵁ U' ⊓ prodSnd K X Y ⁻¹ᵁ V').ι
    ((congrArg SetLike.coe (opensRange_prodOpenImm K hU' hV')).trans (Scheme.Opens.range_ι _).symm)

/-- Canonical `K`-algebra equivalence
`Γ(X, U') ⊗[K] Γ(Y, V') ≃ₐ[K] Γ(X ×_K Y, p₁⁻¹ U' ⊓ p₂⁻¹ V')` for affine opens `U', V'`. -/
def affineProdSectionsEquiv {U' : X.Opens} {V' : Y.Opens} (hU' : IsAffineOpen U')
    (hV' : IsAffineOpen V') :
    letI : Algebra K Γ(X, U') := ((X.baseRingToStructurePresheaf K).app (op U')).hom.toAlgebra
    letI : Algebra K Γ(Y, V') := ((Y.baseRingToStructurePresheaf K).app (op V')).hom.toAlgebra
    letI : Algebra K Γ(prodScheme K X Y, prodFst K X Y ⁻¹ᵁ U' ⊓ prodSnd K X Y ⁻¹ᵁ V') :=
      (((prodScheme K X Y).baseRingToStructurePresheaf K).app _).hom.toAlgebra
    (Γ(X, U') ⊗[K] Γ(Y, V')) ≃ₐ[K]
      Γ(prodScheme K X Y, prodFst K X Y ⁻¹ᵁ U' ⊓ prodSnd K X Y ⁻¹ᵁ V') :=
  letI : Algebra K Γ(X, U') := ((X.baseRingToStructurePresheaf K).app (op U')).hom.toAlgebra
  letI : Algebra K Γ(Y, V') := ((Y.baseRingToStructurePresheaf K).app (op V')).hom.toAlgebra
  let W₀ := prodFst K X Y ⁻¹ᵁ U' ⊓ prodSnd K X Y ⁻¹ᵁ V'
  letI : Algebra K Γ(prodScheme K X Y, W₀) :=
    (((prodScheme K X Y).baseRingToStructurePresheaf K).app (op W₀)).hom.toAlgebra
  let e := prodOpenIso K hU' hV'
  let fwd : CommRingCat.of (Γ(X, U') ⊗[K] Γ(Y, V')) ⟶ Γ(prodScheme K X Y, W₀) :=
    (Scheme.ΓSpecIso _).inv ≫ e.inv.appTop ≫ (Scheme.Opens.topIso W₀).hom
  let bwd : Γ(prodScheme K X Y, W₀) ⟶ CommRingCat.of (Γ(X, U') ⊗[K] Γ(Y, V')) :=
    (Scheme.Opens.topIso W₀).inv ≫ e.hom.appTop ≫ (Scheme.ΓSpecIso _).hom
  { toFun := fwd.hom
    invFun := bwd.hom
    left_inv := fun r ↦ by
      change (fwd ≫ bwd).hom r = r
      rw [show fwd ≫ bwd = 𝟙 _ by
        dsimp only [fwd, bwd]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Scheme.Hom.comp_appTop_assoc, e.hom_inv_id, Scheme.Hom.id_appTop,
          Category.id_comp, Iso.inv_hom_id]]; rfl
    right_inv := fun s ↦ by
      change (bwd ≫ fwd).hom s = s
      rw [show bwd ≫ fwd = 𝟙 _ by
        dsimp only [fwd, bwd]
        rw [Category.assoc, Category.assoc, ← Category.assoc (Scheme.ΓSpecIso _).hom,
          Iso.hom_inv_id, Category.id_comp, ← Category.assoc e.hom.appTop,
          ← Scheme.Hom.comp_appTop, e.inv_hom_id, Scheme.Hom.id_appTop,
          Category.id_comp, Iso.inv_hom_id]]; rfl
    map_mul' := map_mul _
    map_add' := map_add _
    commutes' := fun c ↦ by
      change (CommRingCat.ofHom (algebraMap K (Γ(X, U') ⊗[K] Γ(Y, V'))) ≫ fwd).hom c =
        (((prodScheme K X Y).baseRingToStructurePresheaf K).app (op W₀)).hom c
      have := isOpenImmersion_prodOpenImm K hU' hV'
      have he : e.hom ≫ W₀.ι = prodOpenImm K hU' hV' :=
        IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      have hcomm : e.hom ≫ W₀.ι ≫ (prodScheme K X Y ↘ Spec (.of K)) =
          Spec.map (CommRingCat.ofHom (algebraMap K (Γ(X, U') ⊗[K] Γ(Y, V')))) := by
        rw [← Category.assoc, he]
        dsimp only [prodOpenImm, pullback.map]
        rw [Category.assoc]
        change _ ≫ (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ X ↘ Spec (.of K) = _
        rw [pullback.lift_fst, Category.assoc, fromSpec_comp_over,
          pullbackSpecIso_inv_fst_assoc, ← Spec.map_comp]
        congr 2
      have h1 : CommRingCat.ofHom (algebraMap K (Γ(X, U') ⊗[K] Γ(Y, V'))) ≫ fwd =
          ((prodScheme K X Y).baseRingToStructurePresheaf K).app (op W₀) := by
        dsimp only [fwd]
        rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← hcomm, Scheme.Hom.comp_appTop,
          Scheme.Hom.comp_appTop, Category.assoc, Category.assoc,
          ← Scheme.Hom.comp_appTop_assoc e.inv e.hom, e.inv_hom_id, Scheme.Hom.id_appTop,
          Category.id_comp, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
        erw [← Functor.map_comp]
        rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]; rfl
      rw [h1] }

private lemma fromSpec_appLE_self_eq {Z : Scheme.{u}} {U' : Z.Opens} (hU' : IsAffineOpen U')
    (hle : ⊤ ≤ hU'.fromSpec ⁻¹ᵁ U') :
    hU'.fromSpec.appLE U' ⊤ hle = (Scheme.ΓSpecIso Γ(Z, U')).inv := by
  rw [Scheme.Hom.appLE, hU'.fromSpec_app_of_le U' le_rfl, Category.assoc, Category.assoc,
    ← CategoryTheory.Functor.map_comp, ← op_comp,
    show homOfLE hle ≫ homOfLE le_top = 𝟙 _ from rfl, op_id,
    CategoryTheory.Functor.map_id, Category.comp_id,
    show (homOfLE le_rfl : U' ⟶ U') = 𝟙 _ from rfl, op_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

private lemma affineProdSectionsEquiv_incl {U' : X.Opens} {V' : Y.Opens} (hU' : IsAffineOpen U')
    (hV' : IsAffineOpen V') {Z : Scheme.{u}} {U₀ : Z.Opens} (hU₀ : IsAffineOpen U₀)
    (m : prodScheme K X Y ⟶ Z) (hle : prodFst K X Y ⁻¹ᵁ U' ⊓ prodSnd K X Y ⁻¹ᵁ V' ≤ m ⁻¹ᵁ U₀) :
    letI : Algebra K Γ(X, U') := ((X.baseRingToStructurePresheaf K).app (op U')).hom.toAlgebra
    letI : Algebra K Γ(Y, V') := ((Y.baseRingToStructurePresheaf K).app (op V')).hom.toAlgebra
    ∀ (i : CommRingCat.of Γ(Z, U₀) ⟶ CommRingCat.of (Γ(X, U') ⊗[K] Γ(Y, V'))),
      (prodOpenImm K hU' hV') ≫ m = Spec.map i ≫ hU₀.fromSpec →
      i ≫ (Scheme.ΓSpecIso _).inv ≫ (prodOpenIso K hU' hV').inv.appTop ≫
          (Scheme.Opens.topIso (prodFst K X Y ⁻¹ᵁ U' ⊓ prodSnd K X Y ⁻¹ᵁ V')).hom =
        m.appLE U₀ _ hle := by
  intro i hfac
  let : Algebra K Γ(X, U') := ((X.baseRingToStructurePresheaf K).app (op U')).hom.toAlgebra
  let : Algebra K Γ(Y, V') := ((Y.baseRingToStructurePresheaf K).app (op V')).hom.toAlgebra
  let W₀ := prodFst K X Y ⁻¹ᵁ U' ⊓ prodSnd K X Y ⁻¹ᵁ V'
  let e := prodOpenIso K hU' hV'
  have := isOpenImmersion_prodOpenImm K hU' hV'
  have he : e.hom ≫ W₀.ι = prodOpenImm K hU' hV' := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hfac' : e.hom ≫ W₀.ι ≫ m = Spec.map i ≫ hU₀.fromSpec := by rw [← Category.assoc, he, hfac]
  have hpre : ⊤ ≤ (e.hom ≫ W₀.ι ≫ m) ⁻¹ᵁ U₀ := by
    rw [hfac', Scheme.Hom.comp_preimage, hU₀.fromSpec_preimage_self]; exact le_top
  have htop : (e.hom ≫ W₀.ι ≫ m).appLE U₀ ⊤ hpre =
      (Spec.map i ≫ hU₀.fromSpec).appLE U₀ ⊤ (by rw [← hfac']; exact hpre) := by
    generalize e.hom ≫ W₀.ι ≫ m = f at hpre hfac'; subst hfac'; rfl
  have hle1 : (Spec.map i ≫ hU₀.fromSpec).appLE U₀ ⊤ (by rw [← hfac']; exact hpre) =
      hU₀.fromSpec.appLE U₀ ⊤ (by rw [hU₀.fromSpec_preimage_self]) ≫ (Spec.map i).appTop := by
    rw [← Scheme.Hom.appLE_comp_appLE (Spec.map i) hU₀.fromSpec U₀ ⊤ ⊤ _ (by simp)]; rfl
  have hle2 : (e.hom ≫ W₀.ι ≫ m).appLE U₀ ⊤ hpre =
      m.appLE U₀ W₀ hle ≫ (Scheme.Opens.topIso W₀).inv ≫ e.hom.appTop := by
    have hWtop : ⊤ ≤ (W₀.ι ≫ m) ⁻¹ᵁ U₀ := fun x _ ↦ hle x.2
    rw [← Scheme.Hom.appLE_comp_appLE e.hom (W₀.ι ≫ m) U₀ ⊤ ⊤ hWtop (by simp),
      ← Scheme.Hom.appLE_comp_appLE W₀.ι m U₀ W₀ ⊤ hle (by rw [W₀.ι_preimage_self]),
      Category.assoc]
    congr 1; congr 1
    rw [Scheme.Hom.appLE, Scheme.Opens.ι_app, Scheme.Opens.topIso_inv]
    erw [← Functor.map_comp]; rfl
  rw [hle1, hle2, fromSpec_appLE_self_eq] at htop; rw [Scheme.ΓSpecIso_inv_naturality_assoc]
  have htop' := congrArg (fun φ ↦ φ ≫ e.inv.appTop ≫ (Scheme.Opens.topIso W₀).hom) htop
  simp only [Category.assoc, ← Scheme.Hom.comp_appTop_assoc e.inv e.hom, e.inv_hom_id,
    Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id, Category.comp_id] at htop'
  exact htop'.symm

theorem affineProdSectionsEquiv_tmul {U' : X.Opens} {V' : Y.Opens} (hU' : IsAffineOpen U')
    (hV' : IsAffineOpen V') (a : Γ(X, U')) (b : Γ(Y, V')) :
    letI : Algebra K Γ(X, U') := ((X.baseRingToStructurePresheaf K).app (op U')).hom.toAlgebra
    letI : Algebra K Γ(Y, V') := ((Y.baseRingToStructurePresheaf K).app (op V')).hom.toAlgebra
    letI : Algebra K Γ(prodScheme K X Y, prodFst K X Y ⁻¹ᵁ U' ⊓ prodSnd K X Y ⁻¹ᵁ V') :=
      (((prodScheme K X Y).baseRingToStructurePresheaf K).app _).hom.toAlgebra
    affineProdSectionsEquiv K hU' hV' (a ⊗ₜ[K] b) =
      ((prodFst K X Y).appLE U' (prodFst K X Y ⁻¹ᵁ U' ⊓ prodSnd K X Y ⁻¹ᵁ V') inf_le_left).hom a *
        ((prodSnd K X Y).appLE V' (prodFst K X Y ⁻¹ᵁ U' ⊓ prodSnd K X Y ⁻¹ᵁ V')
          inf_le_right).hom b := by
  let : Algebra K Γ(X, U') := ((X.baseRingToStructurePresheaf K).app (op U')).hom.toAlgebra
  let : Algebra K Γ(Y, V') := ((Y.baseRingToStructurePresheaf K).app (op V')).hom.toAlgebra
  let : Algebra K Γ(prodScheme K X Y, prodFst K X Y ⁻¹ᵁ U' ⊓ prodSnd K X Y ⁻¹ᵁ V') :=
    (((prodScheme K X Y).baseRingToStructurePresheaf K).app _).hom.toAlgebra
  have hL := affineProdSectionsEquiv_incl K hU' hV' hU' (prodFst K X Y) inf_le_left
    (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) (by
      dsimp only [prodOpenImm, pullback.map]; rw [Category.assoc, pullback.lift_fst, pullbackSpecIso_inv_fst_assoc])
  have hR := affineProdSectionsEquiv_incl K hU' hV' hV' (prodSnd K X Y) inf_le_right
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K)).toRingHom) (by
      dsimp only [prodOpenImm, pullback.map]; rw [Category.assoc, pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]; rfl)
  have ha : affineProdSectionsEquiv K hU' hV' (a ⊗ₜ[K] 1) = ((prodFst K X Y).appLE U' _ inf_le_left).hom a :=
    ConcreteCategory.congr_hom hL a
  have hb : affineProdSectionsEquiv K hU' hV' (1 ⊗ₜ[K] b) = ((prodSnd K X Y).appLE V' _ inf_le_right).hom b :=
    ConcreteCategory.congr_hom hR b
  have h1 : a ⊗ₜ[K] b = (a ⊗ₜ[K] 1) * (1 ⊗ₜ[K] b) := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [h1, map_mul, ha, hb]

end AffineProdSections

section ProdCover

variable (K : Type u) [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]

/-- Product open cover `(a, b) ↦ p₁⁻¹ U_a ⊓ p₂⁻¹ V_b` on `X ×_K Y`. -/
@[expose] def prodCover {ι κ : Type u} (U : ι → X.Opens) (V : κ → Y.Opens) :
    ι × κ → (prodScheme K X Y).Opens :=
  fun ab ↦ prodFst K X Y ⁻¹ᵁ U ab.1 ⊓ prodSnd K X Y ⁻¹ᵁ V ab.2

/-- Intersection of finite intersections of preimages of `U` and `V`. -/
@[expose] def prodInterOpen {ι κ : Type u} (U : ι → X.Opens) (V : κ → Y.Opens)
    {p q : ℕ} (a : Fin (p + 1) → ι) (b : Fin (q + 1) → κ) : (prodScheme K X Y).Opens :=
  prodFst K X Y ⁻¹ᵁ (∏ᶜ fun i ↦ U (a i)) ⊓ prodSnd K X Y ⁻¹ᵁ (∏ᶜ fun j ↦ V (b j))

lemma isAffineOpen_pi_of_finset {Z : Scheme.{u}} {ι : Type u} {U : ι → Z.Opens}
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) {p : ℕ} (a : Fin (p + 1) → ι) :
    IsAffineOpen (∏ᶜ fun i ↦ U (a i)) :=
  CompleteLattice.finite_product_of_forall_finset_inf (p := IsAffineOpen) U
    (fun s hs ↦ hU s hs) a

private lemma mem_finset_inf_opens {Z : Scheme.{u}} {α : Type*} {s : Finset α}
    (f : α → Z.Opens) (x : Z) : x ∈ s.inf f ↔ ∀ a ∈ s, x ∈ f a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih => simp [ih]

lemma isAffineOpen_prodCover_inf {ι κ : Type u} {U : ι → X.Opens} {V : κ → Y.Opens}
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V)) :
    ∀ s : Finset (ι × κ), s.Nonempty → IsAffineOpen (s.inf (prodCover K U V)) := by
  classical
  intro s hs
  have heq : s.inf (prodCover K U V) =
      prodFst K X Y ⁻¹ᵁ ((s.image Prod.fst).inf U) ⊓
        prodSnd K X Y ⁻¹ᵁ ((s.image Prod.snd).inf V) := by
    ext x
    simp only [SetLike.mem_coe, prodCover, mem_finset_inf_opens, TopologicalSpace.Opens.mem_inf]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ⟨a, b⟩ hab ↦ ?_⟩
    · change prodFst K X Y x ∈ (s.image Prod.fst).inf U
      rw [mem_finset_inf_opens]
      intro a ha
      obtain ⟨⟨a', b'⟩, hab, rfl⟩ := Finset.mem_image.mp ha
      exact (h (a', b') hab).1
    · change prodSnd K X Y x ∈ (s.image Prod.snd).inf V
      rw [mem_finset_inf_opens]
      intro b hb
      obtain ⟨⟨a', b'⟩, hab, rfl⟩ := Finset.mem_image.mp hb
      exact (h (a', b') hab).2
    · exact ⟨(mem_finset_inf_opens U _).mp h1 a (Finset.mem_image_of_mem _ hab),
        (mem_finset_inf_opens V _).mp h2 b (Finset.mem_image_of_mem _ hab)⟩
  rw [heq]
  exact isAffineOpen_preimage_inf K (hU _ (hs.image _)) (hV _ (hs.image _))

lemma iSup_prodCover_eq_top {ι κ : Type u} {U : ι → X.Opens} {V : κ → Y.Opens}
    (hUcov : ⨆ i, U i = ⊤) (hVcov : ⨆ j, V j = ⊤) : ⨆ ab, prodCover K U V ab = ⊤ := by
  refine le_antisymm le_top fun x _ ↦ ?_
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (hUcov.symm ▸ trivial : prodFst K X Y x ∈ ⨆ i, U i)
  obtain ⟨b, hb⟩ := Opens.mem_iSup.mp (hVcov.symm ▸ trivial : prodSnd K X Y x ∈ ⨆ j, V j)
  exact Opens.mem_iSup.mpr ⟨(a, b), ⟨ha, hb⟩⟩

theorem compactSpace_prodScheme (X Y : Scheme.{u}) [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    [CompactSpace X] [CompactSpace Y] [IsSeparated (X ↘ Spec (.of K))]
    [IsSeparated (Y ↘ Spec (.of K))] : CompactSpace (prodScheme K X Y) := by
  refine CompactSpace.mk ?_
  rw [show (Set.univ : Set (prodScheme K X Y)) = ⋃ ab, (prodCover K (canonCover X) (canonCover Y) ab : Set _) from by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, SetLike.mem_coe, true_iff]
    exact Opens.mem_iSup.mp ((iSup_prodCover_eq_top K (canonCover_iSup X) (canonCover_iSup Y)).symm ▸ trivial)]
  exact isCompact_iUnion fun ab ↦ (by
    simpa only [Finset.inf_singleton] using
      isAffineOpen_prodCover_inf K (canonCover_affine K X) (canonCover_affine K Y)
        {ab} ⟨ab, Finset.mem_singleton_self ab⟩ : IsAffineOpen _).isCompact

end ProdCover

end Lib.HilbertModularForms.Geometry.Crystalline

end
