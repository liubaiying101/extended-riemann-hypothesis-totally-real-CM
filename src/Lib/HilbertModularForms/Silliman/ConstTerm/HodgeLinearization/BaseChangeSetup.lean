module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.InvariantSubspace
public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Tactic.Lemma

/-!
# `Aut(L/K)`-Action on Base-Changed Schemes and Affine Comparison

For a field `K` and field extension `L / K` (in particular `L = ℂ`), and any `Spec (.of K)`-scheme
`fX : X ⟶ Spec (.of K)`:
1. `specAlgMap K L : Spec (.of L) ⟶ Spec (.of K)`, `autSpec σ : Spec (.of L) ≅ Spec (.of L)`,
   `autAction fX σ : X_L ≅ X_L`, and `baseChangeMap g hg : X_L ⟶ Y_L`.
2. `affineBaseChangeIso fU : U_L ≅ Spec (.of (Γ(U, ⊤) ⊗[K] L))` for any affine `K`-scheme `U`,
   intertwining `autAction fU σ` with `Spec.map (ofHom (autTensorAlgEquiv Γ(U, ⊤) σ).toRingHom)`.
3. `pullback_fst_surjective`: the projection `pullback.fst fX (specAlgMap K L) : X_L ⟶ X` is
   surjective on points.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Algebra.TensorProduct (includeLeftRingHom includeRight)
open scoped TensorProduct

universe u

section Setup

variable (K L : Type u) [CommRing K] [CommRing L] [Algebra K L]

/-- The canonical morphism `Spec L ⟶ Spec K` induced by `algebraMap K L`. -/
abbrev specAlgMap : Spec (.of L) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

variable {K L}

/-- The automorphism of `Spec L` over `Spec K` induced by `σ : L ≃ₐ[K] L`. -/
def autSpec (σ : L ≃ₐ[K] L) : Spec (.of L) ≅ Spec (.of L) where
  hom := Spec.map (CommRingCat.ofHom σ.toRingHom)
  inv := Spec.map (CommRingCat.ofHom σ.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1; ext x; exact σ.apply_symm_apply x
  inv_hom_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1; ext x; exact σ.symm_apply_apply x

@[reassoc (attr := simp)]
lemma autSpec_hom_specAlgMap (σ : L ≃ₐ[K] L) :
    (autSpec (K := K) σ).hom ≫ specAlgMap K L = specAlgMap K L := by
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K L)) = _
  rw [← Spec.map_comp]
  congr 1; ext c; exact σ.commutes c

@[reassoc (attr := simp)]
lemma autSpec_inv_specAlgMap (σ : L ≃ₐ[K] L) :
    (autSpec (K := K) σ).inv ≫ specAlgMap K L = specAlgMap K L := by
  change Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K L)) = _
  rw [← Spec.map_comp]
  congr 1; ext c; exact σ.symm.commutes c

/-- The canonical `Aut(L/K)`-action on `X ×_{Spec K} Spec L` induced by `σ : L ≃ₐ[K] L`. -/
def autAction {X : Scheme.{u}} (fX : X ⟶ Spec (.of K)) (σ : L ≃ₐ[K] L) :
    pullback fX (specAlgMap K L) ≅ pullback fX (specAlgMap K L) where
  hom := pullback.map fX (specAlgMap K L) fX (specAlgMap K L) (𝟙 X) (autSpec σ).hom (𝟙 _)
    (by simp) (by simp)
  inv := pullback.map fX (specAlgMap K L) fX (specAlgMap K L) (𝟙 X) (autSpec σ).inv (𝟙 _)
    (by simp) (by simp)
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

@[reassoc (attr := simp)]
lemma autAction_hom_fst {X : Scheme.{u}} (fX : X ⟶ Spec (.of K)) (σ : L ≃ₐ[K] L) :
    (autAction fX σ).hom ≫ pullback.fst fX (specAlgMap K L) = pullback.fst fX (specAlgMap K L) := by
  simp [autAction]

@[reassoc (attr := simp)]
lemma autAction_hom_snd {X : Scheme.{u}} (fX : X ⟶ Spec (.of K)) (σ : L ≃ₐ[K] L) :
    (autAction fX σ).hom ≫ pullback.snd fX (specAlgMap K L) =
      pullback.snd fX (specAlgMap K L) ≫ (autSpec σ).hom := by
  simp [autAction]

@[reassoc (attr := simp)]
lemma autAction_inv_fst {X : Scheme.{u}} (fX : X ⟶ Spec (.of K)) (σ : L ≃ₐ[K] L) :
    (autAction fX σ).inv ≫ pullback.fst fX (specAlgMap K L) = pullback.fst fX (specAlgMap K L) := by
  simp [autAction]

@[reassoc (attr := simp)]
lemma autAction_inv_snd {X : Scheme.{u}} (fX : X ⟶ Spec (.of K)) (σ : L ≃ₐ[K] L) :
    (autAction fX σ).inv ≫ pullback.snd fX (specAlgMap K L) =
      pullback.snd fX (specAlgMap K L) ≫ (autSpec σ).inv := by
  simp [autAction]

/-- Base change of a `K`-scheme morphism `g : X ⟶ Y` along `Spec L ⟶ Spec K`. -/
def baseChangeMap {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of K)} {fY : Y ⟶ Spec (.of K)}
    (g : X ⟶ Y) (hg : g ≫ fY = fX) :
    pullback fX (specAlgMap K L) ⟶ pullback fY (specAlgMap K L) :=
  pullback.map fX (specAlgMap K L) fY (specAlgMap K L) g (𝟙 _) (𝟙 _)
    (by simp [hg]) (by simp)

@[reassoc (attr := simp)]
lemma baseChangeMap_fst {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of K)} {fY : Y ⟶ Spec (.of K)}
    (g : X ⟶ Y) (hg : g ≫ fY = fX) :
    baseChangeMap (L := L) g hg ≫ pullback.fst fY (specAlgMap K L) =
      pullback.fst fX (specAlgMap K L) ≫ g := by
  simp [baseChangeMap]

@[reassoc (attr := simp)]
lemma baseChangeMap_snd {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of K)} {fY : Y ⟶ Spec (.of K)}
    (g : X ⟶ Y) (hg : g ≫ fY = fX) :
    baseChangeMap (L := L) g hg ≫ pullback.snd fY (specAlgMap K L) =
      pullback.snd fX (specAlgMap K L) := by
  simp [baseChangeMap]

@[reassoc]
lemma autAction_baseChangeMap {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of K)} {fY : Y ⟶ Spec (.of K)}
    (g : X ⟶ Y) (hg : g ≫ fY = fX) (σ : L ≃ₐ[K] L) :
    (autAction fX σ).hom ≫ baseChangeMap (L := L) g hg =
      baseChangeMap (L := L) g hg ≫ (autAction fY σ).hom := by
  apply pullback.hom_ext <;> simp

lemma baseChangeMap_id {X : Scheme.{u}} (fX : X ⟶ Spec (.of K)) :
    baseChangeMap (L := L) (𝟙 X) (Category.id_comp fX) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

lemma baseChangeMap_comp {X Y Z : Scheme.{u}} {fX : X ⟶ Spec (.of K)}
    {fY : Y ⟶ Spec (.of K)} {fZ : Z ⟶ Spec (.of K)}
    (g : X ⟶ Y) (hg : g ≫ fY = fX) (h : Y ⟶ Z) (hh : h ≫ fZ = fY) :
    baseChangeMap (L := L) g hg ≫ baseChangeMap (L := L) h hh =
      baseChangeMap (L := L) (g ≫ h) (by rw [Category.assoc, hh, hg]) := by
  apply pullback.hom_ext <;> simp

/-- For an open immersion `ι : U ⟶ X`, the range of `baseChangeMap ι` is `fst ⁻¹' (range ι)`. -/
lemma baseChangeMap_range_of_isOpenImmersion {U X : Scheme.{u}} {fX : X ⟶ Spec (.of K)}
    (ι : U ⟶ X) [IsOpenImmersion ι] :
    Set.range (baseChangeMap (L := L) ι rfl) =
      (pullback.fst fX (specAlgMap K L)) ⁻¹' (Set.range ι) := by
  ext w
  constructor
  · rintro ⟨u', rfl⟩
    change pullback.fst fX (specAlgMap K L) (baseChangeMap (L := L) ι rfl u') ∈ Set.range ι
    rw [← Scheme.Hom.comp_apply, baseChangeMap_fst, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  · intro hw
    let W : (pullback fX (specAlgMap K L)).Opens :=
      pullback.fst fX (specAlgMap K L) ⁻¹ᵁ ι.opensRange
    have hwW : w ∈ W := hw
    have hrange : Set.range (W.ι ≫ pullback.fst fX (specAlgMap K L)) ⊆ Set.range ι := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Hom.comp_apply]
      exact y.2
    let hU : W.toScheme ⟶ U :=
      IsOpenImmersion.lift ι (W.ι ≫ pullback.fst fX (specAlgMap K L)) hrange
    have hhU : hU ≫ ι = W.ι ≫ pullback.fst fX (specAlgMap K L) := IsOpenImmersion.lift_fac ..
    let l : W.toScheme ⟶ pullback (ι ≫ fX) (specAlgMap K L) :=
      pullback.lift hU (W.ι ≫ pullback.snd fX (specAlgMap K L)) (by
        rw [← Category.assoc, hhU, Category.assoc, pullback.condition, Category.assoc])
    have hl : l ≫ baseChangeMap (L := L) ι rfl = W.ι := by
      apply pullback.hom_ext
      · simp [l, hhU]
      · simp [l]
    let w₀ : W.toScheme := ⟨w, hwW⟩
    refine ⟨l w₀, ?_⟩
    rw [← Scheme.Hom.comp_apply, hl]
    rfl

end Setup

section AffineComparison

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- The `K`-algebra structure on `Γ(U, ⊤)` induced by `fU : U ⟶ Spec (.of K)` for affine `U`. -/
@[instance_reducible]
def affineRingAlgebra {U : Scheme.{u}} [IsAffine U] (fU : U ⟶ Spec (.of K)) :
    Algebra K Γ(U, ⊤) :=
  (Spec.preimage (U.isoSpec.inv ≫ fU)).hom.toAlgebra

lemma affineRingAlgebra_specMap {U : Scheme.{u}} [IsAffine U] (fU : U ⟶ Spec (.of K)) :
    letI := affineRingAlgebra fU
    U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(U, ⊤))) = fU := by
  let : Algebra K Γ(U, ⊤) := affineRingAlgebra fU
  have h1 : CommRingCat.ofHom (algebraMap K Γ(U, ⊤)) = Spec.preimage (U.isoSpec.inv ≫ fU) := by
    ext c; rfl
  rw [h1, Spec.map_preimage, Iso.hom_inv_id_assoc]

/-- Canonical isomorphism `U ×_{Spec K} Spec L ≅ Spec (Γ(U, ⊤) ⊗[K] L)` for any affine
`K`-scheme `fU : U ⟶ Spec (.of K)`. -/
def affineBaseChangeIso {U : Scheme.{u}} [IsAffine U] (fU : U ⟶ Spec (.of K)) :
    letI := affineRingAlgebra fU
    pullback fU (specAlgMap K L) ≅ Spec (.of (Γ(U, ⊤) ⊗[K] L)) := by
  letI := affineRingAlgebra fU
  have hfU : U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(U, ⊤))) = fU :=
    affineRingAlgebra_specMap fU
  refine (pullback.congrHom hfU.symm rfl ≪≫ ?_ ≪≫ pullbackSpecIso K Γ(U, ⊤) L)
  exact
    { hom := pullback.map _ _ _ _ U.isoSpec.hom (𝟙 _) (𝟙 _) (by simp) (by simp)
      inv := pullback.map _ _ _ _ U.isoSpec.inv (𝟙 _) (𝟙 _) (by simp) (by simp)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }

@[reassoc (attr := simp)]
lemma affineBaseChangeIso_hom_fst {U : Scheme.{u}} [IsAffine U] (fU : U ⟶ Spec (.of K)) :
    letI := affineRingAlgebra fU
    (affineBaseChangeIso (L := L) fU).hom ≫ Spec.map (CommRingCat.ofHom includeLeftRingHom) =
      pullback.fst fU (specAlgMap K L) ≫ U.isoSpec.hom := by
  let : Algebra K Γ(U, ⊤) := affineRingAlgebra fU
  simp [affineBaseChangeIso]

@[reassoc (attr := simp)]
lemma affineBaseChangeIso_hom_snd {U : Scheme.{u}} [IsAffine U] (fU : U ⟶ Spec (.of K)) :
    letI := affineRingAlgebra fU
    (affineBaseChangeIso (L := L) fU).hom ≫
      Spec.map (CommRingCat.ofHom (includeRight.toRingHom : L →+* Γ(U, ⊤) ⊗[K] L)) =
      pullback.snd fU (specAlgMap K L) := by
  let : Algebra K Γ(U, ⊤) := affineRingAlgebra fU
  simp [affineBaseChangeIso]

@[reassoc]
lemma autAction_affineBaseChangeIso {U : Scheme.{u}} [IsAffine U] (fU : U ⟶ Spec (.of K))
    (σ : L ≃ₐ[K] L) :
    letI := affineRingAlgebra fU
    (autAction fU σ).hom ≫ (affineBaseChangeIso (L := L) fU).hom =
      (affineBaseChangeIso (L := L) fU).hom ≫
        Spec.map (CommRingCat.ofHom (autTensorAlgEquiv (K := K) Γ(U, ⊤) σ).toRingHom) := by
  let : Algebra K Γ(U, ⊤) := affineRingAlgebra fU
  rw [← Iso.eq_comp_inv]
  have hfst : (affineBaseChangeIso (L := L) fU).inv ≫ pullback.fst fU (specAlgMap K L) =
      Spec.map (CommRingCat.ofHom includeLeftRingHom) ≫ U.isoSpec.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, affineBaseChangeIso_hom_fst (L := L) fU,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hsnd : (affineBaseChangeIso (L := L) fU).inv ≫ pullback.snd fU (specAlgMap K L) =
      Spec.map (CommRingCat.ofHom (includeRight.toRingHom : L →+* Γ(U, ⊤) ⊗[K] L)) := by
    rw [Iso.inv_comp_eq, affineBaseChangeIso_hom_snd (L := L) fU]
  apply pullback.hom_ext
  · rw [autAction_hom_fst, Category.assoc, Category.assoc, hfst, ← Category.assoc (Spec.map _),
      ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (includeLeftRingHom : Γ(U, ⊤) →+* Γ(U, ⊤) ⊗[K] L) ≫
        CommRingCat.ofHom (autTensorAlgEquiv (K := K) Γ(U, ⊤) σ).toRingHom =
        CommRingCat.ofHom includeLeftRingHom := by
      ext r; simp
    rw [hcomp, affineBaseChangeIso_hom_fst_assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [autAction_hom_snd, Category.assoc, Category.assoc, hsnd, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (includeRight.toRingHom : L →+* Γ(U, ⊤) ⊗[K] L) ≫
        CommRingCat.ofHom (autTensorAlgEquiv (K := K) Γ(U, ⊤) σ).toRingHom =
        CommRingCat.ofHom σ.toRingHom ≫ CommRingCat.ofHom includeRight.toRingHom := by
      ext l; simp
    rw [hcomp, Spec.map_comp]
    exact (affineBaseChangeIso_hom_snd_assoc (L := L) fU (autSpec σ).hom).symm

/-- `Spec (R ⊗[K] L) → Spec R` is surjective on points for any `K`-algebra `R` and field `L / K`. -/
lemma comap_includeLeftRingHom_surjective (R : Type u) [CommRing R] [Algebra K R] :
    Function.Surjective (PrimeSpectrum.comap (includeLeftRingHom : R →+* R ⊗[K] L)) := by
  intro p
  have := p.isPrime
  have : IsDomain (R ⧸ p.asIdeal) := Ideal.Quotient.isDomain p.asIdeal
  have hinj : Function.Injective (includeLeftRingHom :
      FractionRing (R ⧸ p.asIdeal) →+* FractionRing (R ⧸ p.asIdeal) ⊗[K] L) :=
    includeLeftRingHom_injective (K := K) (L := L) (FractionRing (R ⧸ p.asIdeal))
  have : Nontrivial (FractionRing (R ⧸ p.asIdeal) ⊗[K] L) :=
    ⟨⟨(1 : FractionRing (R ⧸ p.asIdeal)) ⊗ₜ[K] (1 : L),
      (0 : FractionRing (R ⧸ p.asIdeal)) ⊗ₜ[K] (1 : L), fun h ↦ one_ne_zero (hinj h)⟩⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (FractionRing (R ⧸ p.asIdeal) ⊗[K] L)
  let qK : R →ₐ[K] FractionRing (R ⧸ p.asIdeal) :=
    (IsScalarTower.toAlgHom K (R ⧸ p.asIdeal) (FractionRing (R ⧸ p.asIdeal))).comp
      (Ideal.Quotient.mkₐ K p.asIdeal)
  let φ : R ⊗[K] L →ₐ[K] FractionRing (R ⧸ p.asIdeal) ⊗[K] L :=
    Algebra.TensorProduct.map qK (AlgHom.id K L)
  refine ⟨⟨m.comap φ.toRingHom, hm.isPrime.comap _⟩, ?_⟩
  ext x
  change x ∈ (m.comap φ.toRingHom).comap includeLeftRingHom ↔ x ∈ p.asIdeal
  rw [Ideal.comap_comap]
  have hcomp : φ.toRingHom.comp includeLeftRingHom =
      (includeLeftRingHom :
        FractionRing (R ⧸ p.asIdeal) →+* FractionRing (R ⧸ p.asIdeal) ⊗[K] L).comp qK.toRingHom := by
    ext r; simp [φ]
  rw [hcomp, ← Ideal.comap_comap]
  have hbot : m.comap (includeLeftRingHom :
      FractionRing (R ⧸ p.asIdeal) →+* FractionRing (R ⧸ p.asIdeal) ⊗[K] L) = ⊥ :=
    (Ideal.eq_bot_or_top _).resolve_right (hm.isPrime.comap _).ne_top
  rw [hbot, Ideal.mem_comap, Ideal.mem_bot]
  change algebraMap (R ⧸ p.asIdeal) (FractionRing (R ⧸ p.asIdeal)) (Ideal.Quotient.mk p.asIdeal x) = 0 ↔
    x ∈ p.asIdeal
  rw [map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ p.asIdeal) (FractionRing (R ⧸ p.asIdeal))),
    Ideal.Quotient.eq_zero_iff_mem]

/-- For any `K`-scheme `X`, the base-change projection `X ×_{Spec K} Spec L ⟶ X` is surjective. -/
theorem pullback_fst_surjective {X : Scheme.{u}} (fX : X ⟶ Spec (.of K)) :
    Function.Surjective (pullback.fst fX (specAlgMap K L)) := by
  intro x
  let i := X.affineCover.idx x
  let U := X.affineCover.X i
  let ι : U ⟶ X := X.affineCover.f i
  obtain ⟨u, hu⟩ := X.affineCover.covers x
  let : Algebra K Γ(U, ⊤) := affineRingAlgebra (ι ≫ fX)
  obtain ⟨q, hq⟩ := comap_includeLeftRingHom_surjective (K := K) (L := L) Γ(U, ⊤) (U.isoSpec.hom u)
  let q' : ↥(Spec (.of (Γ(U, ⊤) ⊗[K] L))) := q
  let wU : ↥(pullback (ι ≫ fX) (specAlgMap K L)) := (affineBaseChangeIso (L := L) (ι ≫ fX)).inv q'
  refine ⟨baseChangeMap (L := L) ι rfl wU, ?_⟩
  change (baseChangeMap (L := L) ι rfl ≫ pullback.fst fX (specAlgMap K L)) wU = x
  rw [baseChangeMap_fst, Scheme.Hom.comp_apply]
  suffices pullback.fst (ι ≫ fX) (specAlgMap K L) wU = u by rw [this, hu]
  apply U.isoSpec.hom.homeomorph.injective
  change (pullback.fst (ι ≫ fX) (specAlgMap K L) ≫ U.isoSpec.hom) wU = U.isoSpec.hom u
  rw [← affineBaseChangeIso_hom_fst (L := L) (ι ≫ fX), Scheme.Hom.comp_apply,
    show (affineBaseChangeIso (L := L) (ι ≫ fX)).hom wU = q' by
      dsimp only [wU]; rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl]
  exact hq

end AffineComparison

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
