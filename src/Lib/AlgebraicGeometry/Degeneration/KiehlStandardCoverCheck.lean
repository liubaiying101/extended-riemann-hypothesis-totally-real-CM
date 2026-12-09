module

public import Lib.AlgebraicGeometry.Degeneration.KiehlStandardCoverBase
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Laurent Overlap Checks and Gluing Helpers for Standard-Cover Descent

Provides `laurentComapSubdomainEquiv`, `laurentCut_overlap_check`, `laurentGluedTriv`, and
`laurentGluedTriv_tmul`, separating the Laurent-subdomain isomorphism and overlap cocycle checks
from `KiehlStandardCover`.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open TensorProduct TauCeti

universe u

def laurentGluedTriv {B Bt Lf Lt UtL M M₁ : Type*}
    [CommRing B] [CommRing Bt] [CommRing Lf] [CommRing Lt] [CommRing UtL]
    [Algebra B Bt] [Algebra Bt Lt] [iABLt : Algebra B Lt] [iTBBtLt : IsScalarTower B Bt Lt]
    [Algebra B Lf] [iALfLt : Algebra Lf Lt] [iTBLfLt : IsScalarTower B Lf Lt]
    [Algebra Lf UtL] [iAUtLt : Algebra UtL Lt] [iTLfUtLt : IsScalarTower Lf UtL Lt]
    [AddCommGroup M] [Module B M] [AddCommGroup M₁] [Module Lf M₁]
    (eLe : (Lf ⊗[B] M) ≃ₗ[Lf] M₁) (α₁t : (UtL ⊗[Lf] M₁) ≃ₗ[UtL] UtL) :
    (Lt ⊗[Bt] (Bt ⊗[B] M)) ≃ₗ[Lt] Lt :=
  (AlgebraTensorModule.cancelBaseChange B Bt Lt Lt M).trans
    ((AlgebraTensorModule.cancelBaseChange B Lf Lt Lt M).symm.trans
      ((eLe.baseChange Lf Lt _ _).trans (baseChangeTriv α₁t)))

lemma laurentGluedTriv_tmul {B Bt Lf Lt UtL M M₁ : Type*}
    [CommRing B] [CommRing Bt] [CommRing Lf] [CommRing Lt] [CommRing UtL]
    [Algebra B Bt] [Algebra Bt Lt] [iABLt : Algebra B Lt] [iTBBtLt : IsScalarTower B Bt Lt]
    [Algebra B Lf] [iALfLt : Algebra Lf Lt] [iTBLfLt : IsScalarTower B Lf Lt]
    [Algebra Lf UtL] [iAUtLt : Algebra UtL Lt] [iTLfUtLt : IsScalarTower Lf UtL Lt]
    [AddCommGroup M] [Module B M] [AddCommGroup M₁] [Module Lf M₁]
    (eLe : (Lf ⊗[B] M) ≃ₗ[Lf] M₁) (α₁t : (UtL ⊗[Lf] M₁) ≃ₗ[UtL] UtL) (m : M) :
    laurentGluedTriv eLe α₁t (1 ⊗ₜ[Bt] (1 ⊗ₜ[B] m)) =
      algebraMap UtL Lt (α₁t (1 ⊗ₜ[Lf] eLe (1 ⊗ₜ[B] m))) := by
  simp [laurentGluedTriv, baseChangeTriv, Algebra.algebraMap_eq_smul_one]

section CheckHelpers

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

local instance instAlgebraSectionsCheck (R : Type u) [CommRing R] [Algebra K R] (V : AffinoidSubdomain K R) :
    Algebra R V.sections := V.toSections.toRingHom.toAlgebra

lemma laurentComapSubdomainEquiv
    {B : Type u} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hB : IsAffinoidAlgebra K B) (V : AffinoidSubdomain K B) {r s : ℕ} (f_arr : Fin r → B) (g_arr : Fin s → B)
    {W : AffinoidSubdomain K (LaurentFraction f_arr g_arr)}
    (hW : let : Fact (IsAffinoidAlgebra K B) := ⟨hB⟩
      let : Fact (IsAffinoidAlgebra K (LaurentFraction f_arr g_arr)) := ⟨LaurentFraction.isAffinoidAlgebra hB f_arr g_arr⟩
      V.comap (IsScalarTower.toAlgHom K B (LaurentFraction f_arr g_arr)) = W) :
    let := V.isAffinoidAlgebra.residueNormedCommRing; let := V.isAffinoidAlgebra.residueNormedAlgebra
    let := V.isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing; let := V.isAffinoidAlgebra.completeSpace_residueNormedCommRing
    let : Fact (IsAffinoidAlgebra K B) := ⟨hB⟩
    let : Fact (IsAffinoidAlgebra K (LaurentFraction f_arr g_arr)) := ⟨LaurentFraction.isAffinoidAlgebra hB f_arr g_arr⟩
    ∃ e : LaurentFraction (V.toSections ∘ f_arr) (V.toSections ∘ g_arr) ≃ₐ[K] W.sections,
      (∀ b : B, e (algebraMap V.sections _ (V.toSections b)) =
        W.toSections (IsScalarTower.toAlgHom K B (LaurentFraction f_arr g_arr) b)) ∧
      IsAffinoidSubdomainMap
        ((IsScalarTower.toAlgHom K V.sections (LaurentFraction (V.toSections ∘ f_arr) (V.toSections ∘ g_arr))).comp V.toSections)
        ((V : Set (MaximalSpectrum B)) ∩ laurentDomain K f_arr g_arr) := by
  let := V.isAffinoidAlgebra.residueNormedCommRing; let := V.isAffinoidAlgebra.residueNormedAlgebra
  have := V.isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing; have := V.isAffinoidAlgebra.completeSpace_residueNormedCommRing
  let : Fact (IsAffinoidAlgebra K B) := ⟨hB⟩
  let : Fact (IsAffinoidAlgebra K (LaurentFraction f_arr g_arr)) := ⟨LaurentFraction.isAffinoidAlgebra hB f_arr g_arr⟩
  obtain ⟨e₀, he₀, hsub⟩ := laurentSubdomainEquiv_aux hB V f_arr g_arr
  let e_iso : (V.comap (IsScalarTower.toAlgHom K B (LaurentFraction f_arr g_arr))).sections ≃ₐ[K] W.sections :=
    AlgEquiv.ofAlgHom (AffinoidSubdomain.restrict (le_of_eq hW.symm)) (AffinoidSubdomain.restrict (le_of_eq hW))
      (W.isAffinoidSubdomainMap.algHom_ext W.isAffinoidAlgebra (by ext x; simp))
      ((V.comap _).isAffinoidSubdomainMap.algHom_ext (V.comap _).isAffinoidAlgebra (by ext x; simp))
  exact ⟨e₀.trans e_iso, fun b ↦ by simp [he₀ b, e_iso], hsub⟩

variable {A : Type u} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [hA : Fact (IsAffinoidAlgebra K A)]
  {T : Finset A} (U : T → AffinoidSubdomain K A)
  (g : ∀ t₁ t₂ : T, ((U t₁ ⊓ U t₂).sections)ˣ)

omit [IsUltrametricDist A] [CompleteSpace A] in
lemma laurentCut_overlap_check
    {B : Type u} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    [hB : Fact (IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B) (t₁ t₂ : T) {r s : ℕ} (f_arr : Fin r → B) (g_arr : Fin s → B)
    {M_S : Type*} [AddCommGroup M_S] [Module (LaurentFraction f_arr g_arr) M_S]
    (α_S : ∀ t : T, let S := LaurentFraction f_arr g_arr
      let : Fact (IsAffinoidAlgebra K S) := ⟨LaurentFraction.isAffinoidAlgebra hB.out f_arr g_arr⟩
      (((U t).comap ((IsScalarTower.toAlgHom K B S).comp φ)).sections ⊗[S] M_S) ≃ₗ[((U t).comap ((IsScalarTower.toAlgHom K B S).comp φ)).sections]
        ((U t).comap ((IsScalarTower.toAlgHom K B S).comp φ)).sections)
    (hα_S : ∀ (t₁ t₂ : T) (m : M_S), let S := LaurentFraction f_arr g_arr
      let : Fact (IsAffinoidAlgebra K S) := ⟨LaurentFraction.isAffinoidAlgebra hB.out f_arr g_arr⟩
      let ιS := IsScalarTower.toAlgHom K B S
      AffinoidSubdomain.restrict (inf_le_left : (U t₁).comap (ιS.comp φ) ⊓ (U t₂).comap (ιS.comp φ) ≤ (U t₁).comap (ιS.comp φ)) (α_S t₁ (1 ⊗ₜ[S] m)) =
        (cocyclePullback U g (ιS.comp φ) t₁ t₂ : ((U t₁).comap (ιS.comp φ) ⊓ (U t₂).comap (ιS.comp φ)).sections) *
          AffinoidSubdomain.restrict (inf_le_right : (U t₁).comap (ιS.comp φ) ⊓ (U t₂).comap (ιS.comp φ) ≤ (U t₂).comap (ιS.comp φ)) (α_S t₂ (1 ⊗ₜ[S] m)))
    (m_S : M_S) (s₁ : ((U t₁).comap φ).sections) (s₂ : ((U t₂).comap φ).sections)
    (hs₁ : let : Fact (IsAffinoidAlgebra K (LaurentFraction f_arr g_arr)) := ⟨LaurentFraction.isAffinoidAlgebra hB.out f_arr g_arr⟩
      let := ((U t₁).comap φ).isAffinoidAlgebra.residueNormedCommRing; let := ((U t₁).comap φ).isAffinoidAlgebra.residueNormedAlgebra
      have := ((U t₁).comap φ).isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing; have := ((U t₁).comap φ).isAffinoidAlgebra.completeSpace_residueNormedCommRing
      (laurentComapSubdomainEquiv hB.out ((U t₁).comap φ) f_arr g_arr (AffinoidSubdomain.comap_comp _ φ (IsScalarTower.toAlgHom K B _)).symm).choose
        (algebraMap (((U t₁).comap φ).sections) _ s₁) = α_S t₁ (1 ⊗ₜ[_] m_S))
    (hs₂ : let : Fact (IsAffinoidAlgebra K (LaurentFraction f_arr g_arr)) := ⟨LaurentFraction.isAffinoidAlgebra hB.out f_arr g_arr⟩
      let := ((U t₂).comap φ).isAffinoidAlgebra.residueNormedCommRing; let := ((U t₂).comap φ).isAffinoidAlgebra.residueNormedAlgebra
      have := ((U t₂).comap φ).isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing; have := ((U t₂).comap φ).isAffinoidAlgebra.completeSpace_residueNormedCommRing
      (laurentComapSubdomainEquiv hB.out ((U t₂).comap φ) f_arr g_arr (AffinoidSubdomain.comap_comp _ φ (IsScalarTower.toAlgHom K B _)).symm).choose
        (algebraMap (((U t₂).comap φ).sections) _ s₂) = α_S t₂ (1 ⊗ₜ[_] m_S)) :
    let V₁₂ := (U t₁).comap φ ⊓ (U t₂).comap φ; let B₁₂ := V₁₂.sections
    let := V₁₂.isAffinoidAlgebra.residueNormedCommRing; let := V₁₂.isAffinoidAlgebra.residueNormedAlgebra
    have := V₁₂.isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing; have := V₁₂.isAffinoidAlgebra.completeSpace_residueNormedCommRing
    algebraMap B₁₂ (LaurentFraction (V₁₂.toSections ∘ f_arr) (V₁₂.toSections ∘ g_arr)) (AffinoidSubdomain.restrict inf_le_left s₁) =
      algebraMap B₁₂ _ (cocyclePullback U g φ t₁ t₂ : B₁₂) * algebraMap B₁₂ _ (AffinoidSubdomain.restrict inf_le_right s₂) := by
  let V₁₂ := (U t₁).comap φ ⊓ (U t₂).comap φ
  let := V₁₂.isAffinoidAlgebra.residueNormedCommRing; let := V₁₂.isAffinoidAlgebra.residueNormedAlgebra
  have := V₁₂.isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing; have := V₁₂.isAffinoidAlgebra.completeSpace_residueNormedCommRing
  let ιS := IsScalarTower.toAlgHom K B (LaurentFraction f_arr g_arr)
  let : Fact (IsAffinoidAlgebra K (LaurentFraction f_arr g_arr)) := ⟨LaurentFraction.isAffinoidAlgebra hB.out f_arr g_arr⟩
  let W_S := (U t₁).comap (ιS.comp φ) ⊓ (U t₂).comap (ιS.comp φ)
  have hWS_eq : V₁₂.comap ιS = W_S := by simp only [V₁₂, W_S, AffinoidSubdomain.comap_inf, AffinoidSubdomain.comap_comp]
  let e₁₂ := (laurentComapSubdomainEquiv hB.out V₁₂ f_arr g_arr hWS_eq).choose
  have he₁₂ := (laurentComapSubdomainEquiv hB.out V₁₂ f_arr g_arr hWS_eq).choose_spec.1
  let e₁ := (laurentComapSubdomainEquiv hB.out ((U t₁).comap φ) f_arr g_arr (AffinoidSubdomain.comap_comp _ φ ιS).symm).choose
  have he₁ := (laurentComapSubdomainEquiv hB.out ((U t₁).comap φ) f_arr g_arr (AffinoidSubdomain.comap_comp _ φ ιS).symm).choose_spec.1
  let e₂ := (laurentComapSubdomainEquiv hB.out ((U t₂).comap φ) f_arr g_arr (AffinoidSubdomain.comap_comp _ φ ιS).symm).choose
  have he₂ := (laurentComapSubdomainEquiv hB.out ((U t₂).comap φ) f_arr g_arr (AffinoidSubdomain.comap_comp _ φ ιS).symm).choose_spec.1
  have hr1 : e₁₂.toAlgHom.comp ((IsScalarTower.toAlgHom K V₁₂.sections _).comp (AffinoidSubdomain.restrict inf_le_left)) =
      (AffinoidSubdomain.restrict (inf_le_left : W_S ≤ (U t₁).comap (ιS.comp φ))).comp (e₁.toAlgHom.comp (IsScalarTower.toAlgHom K ((U t₁).comap φ).sections _)) := by
    let := ((U t₁).comap φ).isAffinoidAlgebra.residueNormedCommRing; let := ((U t₁).comap φ).isAffinoidAlgebra.residueNormedAlgebra
    have := ((U t₁).comap φ).isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing; have := ((U t₁).comap φ).isAffinoidAlgebra.completeSpace_residueNormedCommRing
    exact ((U t₁).comap φ).isAffinoidSubdomainMap.algHom_ext W_S.isAffinoidAlgebra (by
      ext b; change e₁₂ (algebraMap V₁₂.sections _ (AffinoidSubdomain.restrict inf_le_left (((U t₁).comap φ).toSections b))) =
        AffinoidSubdomain.restrict inf_le_left (e₁ (algebraMap (((U t₁).comap φ).sections) _ (((U t₁).comap φ).toSections b)))
      rw [AffinoidSubdomain.restrict_toSections, he₁₂ b, he₁ b, AffinoidSubdomain.restrict_toSections])
  have hr2 : e₁₂.toAlgHom.comp ((IsScalarTower.toAlgHom K V₁₂.sections _).comp (AffinoidSubdomain.restrict inf_le_right)) =
      (AffinoidSubdomain.restrict (inf_le_right : W_S ≤ (U t₂).comap (ιS.comp φ))).comp (e₂.toAlgHom.comp (IsScalarTower.toAlgHom K ((U t₂).comap φ).sections _)) := by
    let := ((U t₂).comap φ).isAffinoidAlgebra.residueNormedCommRing; let := ((U t₂).comap φ).isAffinoidAlgebra.residueNormedAlgebra
    have := ((U t₂).comap φ).isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing; have := ((U t₂).comap φ).isAffinoidAlgebra.completeSpace_residueNormedCommRing
    exact ((U t₂).comap φ).isAffinoidSubdomainMap.algHom_ext W_S.isAffinoidAlgebra (by
      ext b; change e₁₂ (algebraMap V₁₂.sections _ (AffinoidSubdomain.restrict inf_le_right (((U t₂).comap φ).toSections b))) =
        AffinoidSubdomain.restrict inf_le_right (e₂ (algebraMap (((U t₂).comap φ).sections) _ (((U t₂).comap φ).toSections b)))
      rw [AffinoidSubdomain.restrict_toSections, he₁₂ b, he₂ b, AffinoidSubdomain.restrict_toSections])
  have hc : e₁₂ (algebraMap V₁₂.sections _ (cocyclePullback U g φ t₁ t₂ : V₁₂.sections)) = (cocyclePullback U g (ιS.comp φ) t₁ t₂ : W_S.sections) := by
    have hB₁₂ : e₁₂.toAlgHom.comp (IsScalarTower.toAlgHom K V₁₂.sections _) = (AffinoidSubdomain.restrict (le_of_eq hWS_eq.symm)).comp (V₁₂.comapSections ιS) :=
      V₁₂.isAffinoidSubdomainMap.algHom_ext W_S.isAffinoidAlgebra (by
        ext b; change e₁₂ (algebraMap V₁₂.sections _ (V₁₂.toSections b)) = AffinoidSubdomain.restrict _ (V₁₂.comapSections ιS (V₁₂.toSections b))
        rw [he₁₂ b, AffinoidSubdomain.comapSections_toSections, AffinoidSubdomain.restrict_toSections])
    have hA_eq : (e₁₂.toAlgHom.comp (IsScalarTower.toAlgHom K V₁₂.sections _)).comp
        ((AffinoidSubdomain.restrict (le_of_eq (AffinoidSubdomain.comap_inf (U t₁) (U t₂) φ).symm)).comp ((U t₁ ⊓ U t₂).comapSections φ)) =
        (AffinoidSubdomain.restrict (le_of_eq (AffinoidSubdomain.comap_inf (U t₁) (U t₂) (ιS.comp φ)).symm)).comp ((U t₁ ⊓ U t₂).comapSections (ιS.comp φ)) := by
      rw [hB₁₂]; exact (U t₁ ⊓ U t₂).isAffinoidSubdomainMap.algHom_ext W_S.isAffinoidAlgebra (by
        ext a
        change AffinoidSubdomain.restrict (le_of_eq hWS_eq.symm) (V₁₂.comapSections ιS (AffinoidSubdomain.restrict _ ((U t₁ ⊓ U t₂).comapSections φ ((U t₁ ⊓ U t₂).toSections a)))) =
          AffinoidSubdomain.restrict _ ((U t₁ ⊓ U t₂).comapSections (ιS.comp φ) ((U t₁ ⊓ U t₂).toSections a))
        rw [AffinoidSubdomain.comapSections_toSections, AffinoidSubdomain.restrict_toSections,
          AffinoidSubdomain.comapSections_toSections, AffinoidSubdomain.restrict_toSections,
          AffinoidSubdomain.comapSections_toSections, AffinoidSubdomain.restrict_toSections]; rfl)
    exact AlgHom.congr_fun hA_eq (g t₁ t₂ : (U t₁ ⊓ U t₂).sections)
  apply e₁₂.injective; rw [map_mul, hc]
  have h1 := AlgHom.congr_fun hr1 s₁; have h2 := AlgHom.congr_fun hr2 s₂
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IsScalarTower.coe_toAlgHom'] at h1 h2
  rw [h1, h2, hs₁, hs₂, hα_S t₁ t₂ m_S]

end CheckHelpers

end Lib.AlgebraicGeometry.Degeneration
