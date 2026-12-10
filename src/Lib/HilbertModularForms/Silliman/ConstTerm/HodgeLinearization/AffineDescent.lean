module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.BaseChangeSetup
import Mathlib.Tactic.Lemma

/-!
# Faithfulness of Base Change and Affine `Aut(L/K)`-Morphism Descent

1. `affineAlgHomOfSchemeHom` & `baseChangeMap_affine_eq`: affine correspondence for base-changed
   morphisms between `K`-schemes.
2. `schemeHom_ext_of_baseChange`: base change along `Spec L ⟶ Spec K` is faithful on `K`-morphisms
   between arbitrary `K`-schemes `X, Y`.
3. `exists_descend_affine_of_autInvariant`: affine `Aut(L/K)`-morphism descent.
4. `descend_section_compat`: compatibility of `K`-sections is detected after base change to `L`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Algebra.TensorProduct (includeLeftRingHom includeRight)
open scoped TensorProduct

universe u

section Faithfulness

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- Base change of an open immersion along `Spec L ⟶ Spec K` is an open immersion. -/
instance isOpenImmersion_baseChangeMap {U X : Scheme.{u}}
    {fU : U ⟶ Spec (.of K)} {fX : X ⟶ Spec (.of K)}
    (ι : U ⟶ X) (hι : ι ≫ fX = fU) [IsOpenImmersion ι] :
    IsOpenImmersion (baseChangeMap (K := K) (L := L) ι hι) := by
  unfold baseChangeMap; infer_instance

/-- On affine `K`-schemes `U, V`, the `K`-algebra hom on global sections induced by `g : U ⟶ V`. -/
private def affineAlgHomOfSchemeHom {U V : Scheme.{u}} [IsAffine U] [IsAffine V]
    {fU : U ⟶ Spec (.of K)} {fV : V ⟶ Spec (.of K)} (g : U ⟶ V) (hg : g ≫ fV = fU) :
    letI := affineRingAlgebra fU
    letI := affineRingAlgebra fV
    Γ(V, ⊤) →ₐ[K] Γ(U, ⊤) := by
  letI := affineRingAlgebra fU
  letI := affineRingAlgebra fV
  refine { (Spec.preimage (U.isoSpec.inv ≫ g ≫ V.isoSpec.hom)).hom with commutes' := fun c ↦ ?_ }
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap K Γ(V, ⊤)) ≫
      Spec.preimage (U.isoSpec.inv ≫ g ≫ V.isoSpec.hom)) =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(U, ⊤))) := by
    rw [Spec.map_comp, Spec.map_preimage, Category.assoc, Category.assoc,
      affineRingAlgebra_specMap fV, hg, ← affineRingAlgebra_specMap fU, Iso.inv_hom_id_assoc]
  exact congrArg (fun h : CommRingCat.of K ⟶ Γ(U, ⊤) ↦ h.hom c) (Spec.map_injective hspec)

/-- Affine comparison between `baseChangeMap g hg` and `Algebra.TensorProduct.map ψ id`. -/
private lemma baseChangeMap_affine_eq {U V : Scheme.{u}} [IsAffine U] [IsAffine V]
    {fU : U ⟶ Spec (.of K)} {fV : V ⟶ Spec (.of K)} (g : U ⟶ V) (hg : g ≫ fV = fU) :
    letI := affineRingAlgebra fU
    letI := affineRingAlgebra fV
    (affineBaseChangeIso (L := L) fU).inv ≫ baseChangeMap (L := L) g hg ≫
        (affineBaseChangeIso (L := L) fV).hom =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map (affineAlgHomOfSchemeHom g hg) (AlgHom.id K L)).toRingHom) := by
  let : Algebra K Γ(U, ⊤) := affineRingAlgebra fU
  let : Algebra K Γ(V, ⊤) := affineRingAlgebra fV
  rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv]
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangeMap_fst, Category.assoc,
      show (affineBaseChangeIso (L := L) fV).inv ≫ pullback.fst fV (specAlgMap K L) =
        Spec.map (CommRingCat.ofHom includeLeftRingHom) ≫ V.isoSpec.inv by
        rw [Iso.inv_comp_eq, ← Category.assoc, affineBaseChangeIso_hom_fst (L := L) fV,
          Category.assoc, Iso.hom_inv_id, Category.comp_id],
      ← Category.assoc (Spec.map _), ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (includeLeftRingHom : Γ(V, ⊤) →+* Γ(V, ⊤) ⊗[K] L) ≫
        CommRingCat.ofHom (Algebra.TensorProduct.map (affineAlgHomOfSchemeHom g hg)
          (AlgHom.id K L)).toRingHom =
        Spec.preimage (U.isoSpec.inv ≫ g ≫ V.isoSpec.hom) ≫
          CommRingCat.ofHom (includeLeftRingHom : Γ(U, ⊤) →+* Γ(U, ⊤) ⊗[K] L) := by
      ext s; rfl
    rw [hcomp, Spec.map_comp, Category.assoc, affineBaseChangeIso_hom_fst_assoc (L := L) fU,
      Spec.map_preimage]
    simp [Category.assoc]
  · rw [Category.assoc, baseChangeMap_snd,
      show (affineBaseChangeIso (L := L) fV).inv ≫ pullback.snd fV (specAlgMap K L) =
        Spec.map (CommRingCat.ofHom (includeRight.toRingHom : L →+* Γ(V, ⊤) ⊗[K] L)) by
        rw [Iso.inv_comp_eq, affineBaseChangeIso_hom_snd (L := L) fV],
      Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (includeRight.toRingHom : L →+* Γ(V, ⊤) ⊗[K] L) ≫
        CommRingCat.ofHom (Algebra.TensorProduct.map (affineAlgHomOfSchemeHom g hg)
          (AlgHom.id K L)).toRingHom =
        CommRingCat.ofHom (includeRight.toRingHom : L →+* Γ(U, ⊤) ⊗[K] L) := by
      ext l; simp
    rw [hcomp, affineBaseChangeIso_hom_snd (L := L) fU]

private lemma schemeHom_ext_of_baseChange_affine {U V : Scheme.{u}} [IsAffine U] [IsAffine V]
    {fU : U ⟶ Spec (.of K)} {fV : V ⟶ Spec (.of K)} {g₁ g₂ : U ⟶ V}
    (hg₁ : g₁ ≫ fV = fU) (hg₂ : g₂ ≫ fV = fU)
    (heq : baseChangeMap (L := L) g₁ hg₁ = baseChangeMap (L := L) g₂ hg₂) : g₁ = g₂ := by
  let : Algebra K Γ(U, ⊤) := affineRingAlgebra fU
  let : Algebra K Γ(V, ⊤) := affineRingAlgebra fV
  have h1 := baseChangeMap_affine_eq (L := L) g₁ hg₁
  have h2 := baseChangeMap_affine_eq (L := L) g₂ hg₂
  rw [heq] at h1
  have hring := Spec.map_injective (h1.symm.trans h2)
  have hpre : Spec.preimage (U.isoSpec.inv ≫ g₁ ≫ V.isoSpec.hom) =
      Spec.preimage (U.isoSpec.inv ≫ g₂ ≫ V.isoSpec.hom) := by
    ext s
    apply includeLeftRingHom_injective (K := K) (L := L) Γ(U, ⊤)
    have hs := congrArg (fun h : CommRingCat.of (Γ(V, ⊤) ⊗[K] L) ⟶ .of (Γ(U, ⊤) ⊗[K] L) ↦
      h.hom (s ⊗ₜ[K] (1 : L))) hring
    simpa [Algebra.TensorProduct.includeLeftRingHom_apply, affineAlgHomOfSchemeHom] using hs
  have hspec := congrArg Spec.map hpre
  rw [Spec.map_preimage, Spec.map_preimage] at hspec
  exact (cancel_epi U.isoSpec.inv).mp ((cancel_mono V.isoSpec.hom).mp
    (by simpa [Category.assoc] using hspec))

/-- **Faithfulness of base change:** two `K`-scheme morphisms agreeing after base change to `L`
are equal. -/
theorem schemeHom_ext_of_baseChange {X Y : Scheme.{u}}
    {fX : X ⟶ Spec (.of K)} {fY : Y ⟶ Spec (.of K)} {g₁ g₂ : X ⟶ Y}
    (hg₁ : g₁ ≫ fY = fX) (hg₂ : g₂ ≫ fY = fX)
    (heq : baseChangeMap (L := L) g₁ hg₁ = baseChangeMap (L := L) g₂ hg₂) : g₁ = g₂ := by
  have hpt (x : X) : g₁ x = g₂ x := by
    obtain ⟨w, rfl⟩ := pullback_fst_surjective (L := L) fX x
    calc g₁ (pullback.fst fX (specAlgMap K L) w)
        = (pullback.fst fX (specAlgMap K L) ≫ g₁) w := rfl
      _ = (baseChangeMap (L := L) g₁ hg₁ ≫ pullback.fst fY (specAlgMap K L)) w := by
            rw [baseChangeMap_fst]
      _ = (baseChangeMap (L := L) g₂ hg₂ ≫ pullback.fst fY (specAlgMap K L)) w := by rw [heq]
      _ = (pullback.fst fX (specAlgMap K L) ≫ g₂) w := by rw [baseChangeMap_fst]
      _ = g₂ (pullback.fst fX (specAlgMap K L) w) := rfl
  let W (j : Y.affineCover.I₀) : X.Opens := g₁ ⁻¹ᵁ (Y.affineCover.f j).opensRange
  let 𝒰 : X.OpenCover :=
    { I₀ := Σ j : Y.affineCover.I₀, (W j).toScheme.affineCover.I₀
      X p := (W p.1).toScheme.affineCover.X p.2
      f p := (W p.1).toScheme.affineCover.f p.2 ≫ (W p.1).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x ↦ ?_, fun _ ↦ inferInstance⟩
        let j := Y.affineCover.idx (g₁ x)
        have hxW : x ∈ W j := Y.affineCover.covers (g₁ x)
        let x' : (W j).toScheme := ⟨x, hxW⟩
        let k := (W j).toScheme.affineCover.idx x'
        obtain ⟨u, hu⟩ := (W j).toScheme.affineCover.covers x'
        exact ⟨⟨j, k⟩, u, by rw [Scheme.Hom.comp_apply, hu]; rfl⟩ }
  apply 𝒰.hom_ext
  rintro ⟨j, k⟩
  have hrange₁ : Set.range (𝒰.f ⟨j, k⟩ ≫ g₁) ⊆ Set.range (Y.affineCover.f j) := by
    rintro _ ⟨u, rfl⟩
    change g₁ (((W j).toScheme.affineCover.f k ≫ (W j).ι) u) ∈ Set.range (Y.affineCover.f j)
    rw [Scheme.Hom.comp_apply]
    exact ((W j).toScheme.affineCover.f k u).2
  have hrange₂ : Set.range (𝒰.f ⟨j, k⟩ ≫ g₂) ⊆ Set.range (Y.affineCover.f j) := by
    rintro _ ⟨u, rfl⟩
    rw [Scheme.Hom.comp_apply, ← hpt]
    exact hrange₁ ⟨u, rfl⟩
  let h₁ : 𝒰.X ⟨j, k⟩ ⟶ Y.affineCover.X j := IsOpenImmersion.lift (Y.affineCover.f j) _ hrange₁
  let h₂ : 𝒰.X ⟨j, k⟩ ⟶ Y.affineCover.X j := IsOpenImmersion.lift (Y.affineCover.f j) _ hrange₂
  have hh₁ : h₁ ≫ Y.affineCover.f j = 𝒰.f ⟨j, k⟩ ≫ g₁ := IsOpenImmersion.lift_fac ..
  have hh₂ : h₂ ≫ Y.affineCover.f j = 𝒰.f ⟨j, k⟩ ≫ g₂ := IsOpenImmersion.lift_fac ..
  have hf₁ : h₁ ≫ (Y.affineCover.f j ≫ fY) = 𝒰.f ⟨j, k⟩ ≫ fX := by
    rw [← Category.assoc, hh₁, Category.assoc, hg₁]
  have hf₂ : h₂ ≫ (Y.affineCover.f j ≫ fY) = 𝒰.f ⟨j, k⟩ ≫ fX := by
    rw [← Category.assoc, hh₂, Category.assoc, hg₂]
  have hbc : baseChangeMap (L := L) h₁ hf₁ = baseChangeMap (L := L) h₂ hf₂ := by
    rw [← cancel_mono (baseChangeMap (L := L) (fX := Y.affineCover.f j ≫ fY) (fY := fY)
      (Y.affineCover.f j) rfl), baseChangeMap_comp, baseChangeMap_comp]
    have h1 : baseChangeMap (L := L) (h₁ ≫ Y.affineCover.f j) (by rw [Category.assoc, hf₁]) =
        baseChangeMap (L := L) (𝒰.f ⟨j, k⟩) rfl ≫ baseChangeMap (L := L) g₁ hg₁ := by
      rw [baseChangeMap_comp]; congr 1
    have h2 : baseChangeMap (L := L) (h₂ ≫ Y.affineCover.f j) (by rw [Category.assoc, hf₂]) =
        baseChangeMap (L := L) (𝒰.f ⟨j, k⟩) rfl ≫ baseChangeMap (L := L) g₂ hg₂ := by
      rw [baseChangeMap_comp]; congr 1
    rw [h1, h2, heq]
  have heqh : h₁ = h₂ := schemeHom_ext_of_baseChange_affine hf₁ hf₂ hbc
  rw [← hh₁, ← hh₂, heqh]

/-- **Section preservation:** if `zX, zY` are `K`-sections of `X, Y` whose base changes are
intertwined by `baseChangeMap fK hfK`, then `zX ≫ fK = zY`. -/
theorem descend_section_compat {X Y : Scheme.{u}}
    {fX : X ⟶ Spec (.of K)} {fY : Y ⟶ Spec (.of K)}
    (zX : Spec (.of K) ⟶ X) (hzX : zX ≫ fX = 𝟙 _)
    (zY : Spec (.of K) ⟶ Y) (hzY : zY ≫ fY = 𝟙 _)
    (fK : X ⟶ Y) (hfK : fK ≫ fY = fX)
    (hbc : baseChangeMap (L := L) zX hzX ≫ baseChangeMap (L := L) fK hfK =
      baseChangeMap (L := L) zY hzY) :
    zX ≫ fK = zY :=
  schemeHom_ext_of_baseChange (L := L) (by rw [Category.assoc, hfK, hzX]) hzY
    (by rwa [← baseChangeMap_comp (L := L) zX hzX fK hfK])

end Faithfulness

section AffineDescent

variable {K L : Type u} [Field K] [CharZero K] [Field L] [IsAlgClosed L] [Algebra K L]

/-- Affine morphism descent for affine `K`-schemes `U, V`. -/
theorem exists_descend_affine_of_autInvariant {U V : Scheme.{u}} [IsAffine U] [IsAffine V]
    (fU : U ⟶ Spec (.of K)) (fV : V ⟶ Spec (.of K))
    (gL : pullback fU (specAlgMap K L) ⟶ pullback fV (specAlgMap K L))
    (hgL_snd : gL ≫ pullback.snd fV (specAlgMap K L) = pullback.snd fU (specAlgMap K L))
    (hgL_aut : ∀ σ : L ≃ₐ[K] L, (autAction fU σ).hom ≫ gL = gL ≫ (autAction fV σ).hom) :
    ∃ (gK : U ⟶ V) (hgK : gK ≫ fV = fU), baseChangeMap (L := L) gK hgK = gL := by
  let : Algebra K Γ(U, ⊤) := affineRingAlgebra fU
  let : Algebra K Γ(V, ⊤) := affineRingAlgebra fV
  let eU := affineBaseChangeIso (L := L) fU
  let eV := affineBaseChangeIso (L := L) fV
  let g' : Spec (.of (Γ(U, ⊤) ⊗[K] L)) ⟶ Spec (.of (Γ(V, ⊤) ⊗[K] L)) := eU.inv ≫ gL ≫ eV.hom
  let φ : Γ(V, ⊤) ⊗[K] L →+* Γ(U, ⊤) ⊗[K] L := (Spec.preimage g').hom
  have hφ_map : Spec.map (CommRingCat.ofHom φ) = g' := Spec.map_preimage g'
  have hL : ∀ l : L, φ ((1 : Γ(V, ⊤)) ⊗ₜ[K] l) = (1 : Γ(U, ⊤)) ⊗ₜ[K] l := by
    have hspec : Spec.map (CommRingCat.ofHom (includeRight.toRingHom : L →+* Γ(V, ⊤) ⊗[K] L) ≫
        CommRingCat.ofHom φ) =
        Spec.map (CommRingCat.ofHom (includeRight.toRingHom : L →+* Γ(U, ⊤) ⊗[K] L)) := by
      rw [Spec.map_comp, hφ_map]
      dsimp only [g', eU, eV]
      rw [Category.assoc, Category.assoc, affineBaseChangeIso_hom_snd (L := L) fV, hgL_snd,
        ← affineBaseChangeIso_hom_snd (L := L) fU, Iso.inv_hom_id_assoc]
    intro l
    exact congrArg (fun h : CommRingCat.of L ⟶ .of (Γ(U, ⊤) ⊗[K] L) ↦ h.hom l)
      (Spec.map_injective hspec)
  have hAut : ∀ σ : L ≃ₐ[K] L, ∀ x : Γ(V, ⊤) ⊗[K] L,
      φ (autTensorAlgEquiv (K := K) Γ(V, ⊤) σ x) = autTensorAlgEquiv (K := K) Γ(U, ⊤) σ (φ x) := by
    intro σ
    have hspec : Spec.map (CommRingCat.ofHom (autTensorAlgEquiv (K := K) Γ(V, ⊤) σ).toRingHom ≫
        CommRingCat.ofHom φ) =
        Spec.map (CommRingCat.ofHom φ ≫
          CommRingCat.ofHom (autTensorAlgEquiv (K := K) Γ(U, ⊤) σ).toRingHom) := by
      rw [Spec.map_comp, Spec.map_comp, hφ_map]
      dsimp only [g', eU, eV]
      have hU : Spec.map (CommRingCat.ofHom (autTensorAlgEquiv (K := K) Γ(U, ⊤) σ).toRingHom) ≫
          (affineBaseChangeIso (L := L) fU).inv =
          (affineBaseChangeIso (L := L) fU).inv ≫ (autAction fU σ).hom := by
        rw [Iso.comp_inv_eq, Category.assoc, autAction_affineBaseChangeIso (L := L) fU σ,
          Iso.inv_hom_id_assoc]
      rw [Category.assoc, Category.assoc, ← autAction_affineBaseChangeIso (L := L) fV σ,
        ← reassoc_of% hgL_aut σ, ← reassoc_of% hU]
    intro x
    exact congrArg (fun h : CommRingCat.of (Γ(V, ⊤) ⊗[K] L) ⟶ .of (Γ(U, ⊤) ⊗[K] L) ↦ h.hom x)
      (Spec.map_injective hspec)
  obtain ⟨ψ, hψ, -⟩ := invariant_ringHom_descend (K := K) (L := L) φ hL hAut
  let gK : U ⟶ V := U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ V.isoSpec.inv
  have hgK : gK ≫ fV = fU := by
    rw [show gK ≫ fV = U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
      V.isoSpec.inv ≫ fV by simp [gK, Category.assoc], ← affineRingAlgebra_specMap fV,
      Iso.inv_hom_id_assoc, ← Spec.map_comp]
    have hcomm : CommRingCat.ofHom (algebraMap K Γ(V, ⊤)) ≫ CommRingCat.ofHom ψ.toRingHom =
        CommRingCat.ofHom (algebraMap K Γ(U, ⊤)) := by
      ext c; exact ψ.commutes c
    rw [hcomm, affineRingAlgebra_specMap fU]
  refine ⟨gK, hgK, ?_⟩
  have hψ_eq : affineAlgHomOfSchemeHom gK hgK = ψ := by
    ext s
    have hpre : Spec.preimage (U.isoSpec.inv ≫ gK ≫ V.isoSpec.hom) =
        CommRingCat.ofHom ψ.toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_preimage]
      simp [gK, Category.assoc]
    simpa [affineAlgHomOfSchemeHom] using congrArg (fun h : Γ(V, ⊤) ⟶ Γ(U, ⊤) ↦ h.hom s) hpre
  have hbc := baseChangeMap_affine_eq (L := L) gK hgK
  rw [hψ_eq, hψ, hφ_map] at hbc
  exact (cancel_epi eU.inv).mp ((cancel_mono eV.hom).mp (by simpa [g', eU, eV, Category.assoc] using hbc))

end AffineDescent

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
