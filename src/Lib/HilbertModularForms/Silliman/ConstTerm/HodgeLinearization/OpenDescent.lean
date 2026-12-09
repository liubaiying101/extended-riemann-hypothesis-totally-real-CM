module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.BaseChangeSetup
import Mathlib.Tactic.Lemma

/-!
# Descent of `Aut(L/K)`-Invariant Open Subschemes

Proves `existsUnique_descend_open_of_autInvariant`: for any characteristic-zero field `K`,
algebraically closed extension `L / K` (in particular `L = ℂ`), and `K`-scheme
`fX : X ⟶ Spec (.of K)`, every `Aut(L/K)`-invariant open `W : (X ×_{Spec K} Spec L).Opens`
equals `pullback.fst _ _ ⁻¹ᵁ V` for a unique open `V : X.Opens`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Algebra.TensorProduct (includeLeftRingHom)
open scoped TensorProduct

universe u

variable {K L : Type u} [Field K] [CharZero K] [Field L] [IsAlgClosed L] [Algebra K L]

/-- Affine open descent on `Spec (R ⊗[K] L) → Spec R`. -/
private lemma exists_descend_open_primeSpectrum (R : Type u) [CommRing R] [Algebra K R]
    (U : Opens (PrimeSpectrum (R ⊗[K] L)))
    (hU : ∀ σ : L ≃ₐ[K] L,
      PrimeSpectrum.comap (autTensorAlgEquiv (K := K) R σ).toRingHom ⁻¹' (U : Set _) = (U : Set _)) :
    ∃ V : Opens (PrimeSpectrum R),
      PrimeSpectrum.comap (includeLeftRingHom : R →+* R ⊗[K] L) ⁻¹' (V : Set _) = (U : Set _) := by
  let Z : Set (PrimeSpectrum (R ⊗[K] L)) := (U : Set _)ᶜ
  have hZ_closed : IsClosed Z := U.isOpen.isClosed_compl
  let I : Ideal (R ⊗[K] L) := PrimeSpectrum.vanishingIdeal Z
  have hI_inv : ∀ σ : L ≃ₐ[K] L, ∀ x ∈ I, autTensorAlgEquiv (K := K) R σ x ∈ I := by
    intro σ x hx
    rw [PrimeSpectrum.mem_vanishingIdeal] at hx ⊢
    intro p hpZ
    have hqZ : PrimeSpectrum.comap (autTensorAlgEquiv (K := K) R σ).toRingHom p ∈ Z := by
      change PrimeSpectrum.comap _ p ∉ U.carrier
      rw [← Set.mem_preimage]
      have := hU σ
      change PrimeSpectrum.comap _ ⁻¹' U.carrier = U.carrier at this
      rw [this]
      exact hpZ
    exact hx _ hqZ
  have hI_eq := invariant_ideal_eq_map (K := K) (L := L) I hI_inv
  let IK : Ideal R := I.comap includeLeftRingHom
  refine ⟨⟨(PrimeSpectrum.zeroLocus (IK : Set R))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩, ?_⟩
  change PrimeSpectrum.comap includeLeftRingHom ⁻¹' (PrimeSpectrum.zeroLocus (IK : Set R))ᶜ =
    U.carrier
  rw [Set.preimage_compl, PrimeSpectrum.preimage_comap_zeroLocus,
    ← PrimeSpectrum.zeroLocus_span, ← Ideal.map, ← hI_eq,
    PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hZ_closed.closure_eq, compl_compl]; rfl

/-- Affine open descent for any affine `K`-scheme `fU : U ⟶ Spec (.of K)`. -/
private lemma exists_descend_open_affine {U : Scheme.{u}} [IsAffine U] (fU : U ⟶ Spec (.of K))
    (W : (pullback fU (specAlgMap K L)).Opens)
    (hW : ∀ σ : L ≃ₐ[K] L, (autAction fU σ).hom ⁻¹ᵁ W = W) :
    ∃ V : U.Opens, pullback.fst fU (specAlgMap K L) ⁻¹ᵁ V = W := by
  let : Algebra K Γ(U, ⊤) := affineRingAlgebra fU
  let e := affineBaseChangeIso (L := L) fU
  let W' : Opens (PrimeSpectrum (Γ(U, ⊤) ⊗[K] L)) := e.inv ⁻¹ᵁ W
  have hW' : ∀ σ : L ≃ₐ[K] L,
      PrimeSpectrum.comap (autTensorAlgEquiv (K := K) Γ(U, ⊤) σ).toRingHom ⁻¹' (W' : Set _) =
        (W' : Set _) := by
    intro σ
    ext q
    let q' : ↥(Spec (.of (Γ(U, ⊤) ⊗[K] L))) := q
    have hcomm : Spec.map (CommRingCat.ofHom (autTensorAlgEquiv (K := K) Γ(U, ⊤) σ).toRingHom) ≫
        e.inv = e.inv ≫ (autAction fU σ).hom := by
      dsimp only [e]
      rw [Iso.comp_inv_eq, Category.assoc, autAction_affineBaseChangeIso (L := L) fU σ,
        Iso.inv_hom_id_assoc]
    change e.inv (Spec.map (CommRingCat.ofHom (autTensorAlgEquiv (K := K) Γ(U, ⊤) σ).toRingHom) q')
      ∈ W ↔ e.inv q' ∈ W
    rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
    exact Set.ext_iff.mp (congrArg SetLike.coe (hW σ)) (e.inv q')
  obtain ⟨V', hV'⟩ := exists_descend_open_primeSpectrum (K := K) (L := L) Γ(U, ⊤) W' hW'
  refine ⟨U.isoSpec.hom ⁻¹ᵁ V', ?_⟩
  ext w
  change U.isoSpec.hom (pullback.fst fU (specAlgMap K L) w) ∈ V' ↔ w ∈ W
  rw [← Scheme.Hom.comp_apply, ← affineBaseChangeIso_hom_fst (L := L) fU, Scheme.Hom.comp_apply]
  have hmem := Set.ext_iff.mp hV' (e.hom w)
  change PrimeSpectrum.comap includeLeftRingHom (e.hom w) ∈ V' ↔ e.inv (e.hom w) ∈ W at hmem
  rw [show e.inv (e.hom w) = w by rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl] at hmem
  exact hmem

/-- **Open descent:** for any `K`-scheme `fX : X ⟶ Spec (.of K)`, every `Aut(L/K)`-invariant open
`W : (pullback fX (specAlgMap K L)).Opens` descends uniquely to an open `V : X.Opens`. -/
theorem existsUnique_descend_open_of_autInvariant {X : Scheme.{u}} (fX : X ⟶ Spec (.of K))
    (W : (pullback fX (specAlgMap K L)).Opens)
    (hW : ∀ σ : L ≃ₐ[K] L, (autAction fX σ).hom ⁻¹ᵁ W = W) :
    ∃! V : X.Opens, pullback.fst fX (specAlgMap K L) ⁻¹ᵁ V = W := by
  let π := pullback.fst fX (specAlgMap K L)
  have hπ_surj : Function.Surjective π := pullback_fst_surjective fX
  have hloc (i : X.affineCover.I₀) :
      ∃ Vᵢ : (X.affineCover.X i).Opens,
        pullback.fst (X.affineCover.f i ≫ fX) (specAlgMap K L) ⁻¹ᵁ Vᵢ =
          baseChangeMap (L := L) (X.affineCover.f i) rfl ⁻¹ᵁ W := by
    apply exists_descend_open_affine (L := L) (X.affineCover.f i ≫ fX)
    intro σ
    ext u'
    change baseChangeMap (L := L) (X.affineCover.f i) rfl
      ((autAction (X.affineCover.f i ≫ fX) σ).hom u') ∈ W ↔
      baseChangeMap (L := L) (X.affineCover.f i) rfl u' ∈ W
    rw [← Scheme.Hom.comp_apply, autAction_baseChangeMap, Scheme.Hom.comp_apply]
    exact Set.ext_iff.mp (congrArg SetLike.coe (hW σ)) _
  choose Vloc hVloc using hloc
  let S : Set X := π '' (W : Set _)
  have hpre_i (i : X.affineCover.I₀) : (X.affineCover.f i) ⁻¹' S = (Vloc i : Set _) := by
    ext u
    constructor
    · rintro ⟨w, hwW, hwu⟩
      have hw_range : w ∈ Set.range (baseChangeMap (L := L) (X.affineCover.f i) rfl) := by
        rw [baseChangeMap_range_of_isOpenImmersion]
        exact ⟨u, hwu.symm⟩
      obtain ⟨u', rfl⟩ := hw_range
      have hu'_eq : pullback.fst (X.affineCover.f i ≫ fX) (specAlgMap K L) u' = u := by
        apply (X.affineCover.f i).isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, ← baseChangeMap_fst (L := L) (X.affineCover.f i) rfl,
          Scheme.Hom.comp_apply]
        exact hwu
      have hu'W : u' ∈ baseChangeMap (L := L) (X.affineCover.f i) rfl ⁻¹ᵁ W := hwW
      rw [← hVloc i] at hu'W
      show u ∈ Vloc i
      rw [← hu'_eq]
      exact hu'W
    · intro hu
      obtain ⟨u', hu'⟩ := pullback_fst_surjective (L := L) (X.affineCover.f i ≫ fX) u
      refine ⟨baseChangeMap (L := L) (X.affineCover.f i) rfl u', ?_, ?_⟩
      · change u' ∈ baseChangeMap (L := L) (X.affineCover.f i) rfl ⁻¹ᵁ W
        rw [← hVloc i]
        change pullback.fst (X.affineCover.f i ≫ fX) (specAlgMap K L) u' ∈ Vloc i
        rw [hu']
        exact hu
      · change (baseChangeMap (L := L) (X.affineCover.f i) rfl ≫ π) u' = X.affineCover.f i u
        rw [baseChangeMap_fst, Scheme.Hom.comp_apply, hu']
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    let i := X.affineCover.idx x
    obtain ⟨u, hu⟩ := X.affineCover.covers x
    refine ⟨X.affineCover.f i '' (Vloc i : Set _), ?_,
      (X.affineCover.f i).isOpenEmbedding.isOpenMap _ (Vloc i).isOpen, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      rw [← hpre_i i] at hv
      exact hv
    · refine ⟨u, ?_, hu⟩
      change u ∈ (Vloc i : Set _)
      rw [← hpre_i i, Set.mem_preimage, hu]
      exact hx
  have hS_pre : π ⁻¹ᵁ ⟨S, hS_open⟩ = W := by
    ext w
    change π w ∈ S ↔ w ∈ W
    let i := X.affineCover.idx (π w)
    obtain ⟨u, hu⟩ := X.affineCover.covers (π w)
    have hw_range : w ∈ Set.range (baseChangeMap (L := L) (X.affineCover.f i) rfl) := by
      rw [baseChangeMap_range_of_isOpenImmersion]
      exact ⟨u, hu⟩
    obtain ⟨u', hu'⟩ := hw_range
    have hu'_eq : π (baseChangeMap (L := L) (X.affineCover.f i) rfl u') =
        X.affineCover.f i (pullback.fst (X.affineCover.f i ≫ fX) (specAlgMap K L) u') := by
      rw [← Scheme.Hom.comp_apply, baseChangeMap_fst, Scheme.Hom.comp_apply]
    rw [← hu', hu'_eq]
    have h1 := Set.ext_iff.mp (hpre_i i) (pullback.fst (X.affineCover.f i ≫ fX) (specAlgMap K L) u')
    have h2 := Set.ext_iff.mp (congrArg SetLike.coe (hVloc i)) u'
    exact h1.trans h2
  refine ⟨⟨S, hS_open⟩, hS_pre, fun V' hV' ↦ ?_⟩
  ext x
  obtain ⟨w, rfl⟩ := hπ_surj x
  exact (Set.ext_iff.mp (congrArg SetLike.coe hV') w).trans
    (Set.ext_iff.mp (congrArg SetLike.coe hS_pre) w).symm

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
