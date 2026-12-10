module

public import Lib.AlgebraicGeometry.Degeneration.KiehlStandardCoverBase
import Mathlib.Tactic.TypeStar

/-!
# Subsingleton, Leaf, and Overlap-Gluing Cases for Standard-Cover Descent

Provides `hasCocycleModule_subsingleton`, `hasCocycleModule_leaf`, and the `O(f)`-overlap
trivialization gluing (`overlapTrivOfFactor`, `overlapTrivOfFactor_overlap`, `compat_of_overlapTriv`)
used in `KiehlStandardCover`.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open TensorProduct TauCeti

universe u

section OverlapHelpers

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [hA : Fact (IsAffinoidAlgebra K A)]
  {T : Finset A} (U : T → AffinoidSubdomain K A)
  (hU : ∀ t x, x ∈ U t ↔ pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t)
  (g : ∀ t₁ t₂ : T, ((U t₁ ⊓ U t₂).sections)ˣ)

local instance (R : Type u) [CommRing R] [Algebra K R] (V : AffinoidSubdomain K R) :
    Algebra R V.sections := V.toSections.toRingHom.toAlgebra

omit [IsUltrametricDist A] [CompleteSpace A] in
theorem hasCocycleModule_subsingleton
    (B : Type u) [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) (_hsub : Subsingleton B) :
    HasCocycleModule U g B hB φ := by
  let : Fact (IsAffinoidAlgebra K B) := ⟨hB⟩
  have hsub_sec (V : AffinoidSubdomain K B) : Subsingleton V.sections := by
    have h01 : (1 : V.sections) = 0 := by rw [← map_one V.toSections, Subsingleton.elim (1 : B) 0, map_zero]
    exact ⟨fun x y ↦ by rw [← one_mul x, ← one_mul y, h01, zero_mul, zero_mul]⟩
  refine ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, inferInstance, fun p ↦ ?_,
    fun t ↦ let _ := hsub_sec ((U t).comap φ);
      ⟨⟨⟨fun _ ↦ 0, fun _ _ ↦ Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩, fun _ ↦ 0,
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩,
    fun t₁ t₂ _ ↦ let _ := hsub_sec ((U t₁).comap φ ⊓ (U t₂).comap φ); Subsingleton.elim _ _⟩
  exact False.elim (p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by rw [Subsingleton.elim (1 : B) 0]; exact p.asIdeal.zero_mem)))

omit [IsUltrametricDist A] [CompleteSpace A] in
include hU in
theorem hasCocycleModule_leaf
    (hg : ∀ t₁ t₂ t₃ : T,
      Units.map (AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₂)).toMonoidHom (g t₁ t₂) *
        Units.map (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_right) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₂ ⊓ U t₃)).toMonoidHom (g t₂ t₃) =
      Units.map (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₃)).toMonoidHom (g t₁ t₃))
    (B : Type u) [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) (t₀ : T)
    (hu : IsUnit (φ t₀.1)) (hpb : ∀ t' ∈ T, Huber.IsPowerBounded (φ t' * Ring.inverse (φ t₀.1))) :
    HasCocycleModule U g B hB φ := by
  let : Fact (IsAffinoidAlgebra K B) := ⟨hB⟩
  have htop : (U t₀).comap φ = ⊤ := AffinoidSubdomain.ext fun x ↦ by
    simp only [AffinoidSubdomain.mem_comap, hU t₀, IsAffinoidAlgebra.pointNorm_maximalSpectrumComap, AffinoidSubdomain.mem_top, iff_true]
    exact ⟨hB.isUnit_iff_forall_pointNorm_ne_zero.mp hu x, fun t' ht' ↦ (hB.isPowerBounded_mul_inverse_iff hu).mp (hpb t' ht') x⟩
  have hle (t : T) : (U t).comap φ ≤ (U t ⊓ U t₀).comap φ :=
    (le_inf le_rfl (le_top.trans (le_of_eq htop.symm))).trans (le_of_eq (AffinoidSubdomain.comap_inf (U t) (U t₀) φ).symm)
  let u (t : T) : (((U t).comap φ).sections)ˣ :=
    Units.map ((AffinoidSubdomain.restrict (hle t)).comp ((U t ⊓ U t₀).comapSections φ)).toMonoidHom (g t t₀)
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, fun p ↦ ?_,
    fun t ↦ (AlgebraTensorModule.rid B _ _).trans (unitMulEquiv (((U t).comap φ).sections) (u t)), fun t₁ t₂ b ↦ ?_⟩
  · have := p.nontrivial; rw [Module.rankAtStalk_self, Pi.one_apply]
  · simp only [LinearEquiv.trans_apply, AlgebraTensorModule.rid_tmul, unitMulEquiv_apply, map_mul]
    have hu_eq : AffinoidSubdomain.restrict (inf_le_left : (U t₁).comap φ ⊓ (U t₂).comap φ ≤ (U t₁).comap φ) (u t₁ : ((U t₁).comap φ).sections) =
        (cocyclePullback U g φ t₁ t₂ : ((U t₁).comap φ ⊓ (U t₂).comap φ).sections) *
          AffinoidSubdomain.restrict (inf_le_right : (U t₁).comap φ ⊓ (U t₂).comap φ ≤ (U t₂).comap φ) (u t₂ : ((U t₂).comap φ).sections) := by
      let W := (U t₁).comap φ ⊓ (U t₂).comap φ
      have hW0 : W ≤ (U t₁ ⊓ U t₂ ⊓ U t₀).comap φ :=
        (le_inf le_rfl ((inf_le_left : W ≤ (U t₁).comap φ).trans (le_top.trans (le_of_eq htop.symm)))).trans
          (le_of_eq (by simp only [AffinoidSubdomain.comap_inf]))
      let ρ : (U t₁ ⊓ U t₂ ⊓ U t₀).sections →ₐ[K] W.sections := (AffinoidSubdomain.restrict hW0).comp ((U t₁ ⊓ U t₂ ⊓ U t₀).comapSections φ)
      have h12 : ((AffinoidSubdomain.restrict (le_of_eq (AffinoidSubdomain.comap_inf (U t₁) (U t₂) φ).symm)).comp
          ((U t₁ ⊓ U t₂).comapSections φ)) = ρ.comp (AffinoidSubdomain.restrict inf_le_left) :=
        (U t₁ ⊓ U t₂).isAffinoidSubdomainMap.algHom_ext W.isAffinoidAlgebra (by ext a; simp [ρ]; rfl)
      have h20 : (AffinoidSubdomain.restrict (inf_le_right : W ≤ (U t₂).comap φ)).comp
          ((AffinoidSubdomain.restrict (hle t₂)).comp ((U t₂ ⊓ U t₀).comapSections φ)) =
          ρ.comp (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_right) inf_le_right)) :=
        (U t₂ ⊓ U t₀).isAffinoidSubdomainMap.algHom_ext W.isAffinoidAlgebra (by ext a; simp [ρ]; rfl)
      have h10 : (AffinoidSubdomain.restrict (inf_le_left : W ≤ (U t₁).comap φ)).comp
          ((AffinoidSubdomain.restrict (hle t₁)).comp ((U t₁ ⊓ U t₀).comapSections φ)) =
          ρ.comp (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right)) :=
        (U t₁ ⊓ U t₀).isAffinoidSubdomainMap.algHom_ext W.isAffinoidAlgebra (by ext a; simp [ρ]; rfl)
      have hcoc := congrArg (fun x : ((U t₁ ⊓ U t₂ ⊓ U t₀).sections)ˣ ↦ ρ x.val) (hg t₁ t₂ t₀)
      simp only [Units.val_mul, Units.coe_map, map_mul] at hcoc
      change ρ (AffinoidSubdomain.restrict _ (g t₁ t₂).val) * ρ (AffinoidSubdomain.restrict _ (g t₂ t₀).val) =
        ρ (AffinoidSubdomain.restrict _ (g t₁ t₀).val) at hcoc
      rw [← AlgHom.comp_apply, ← h12, ← AlgHom.comp_apply, ← h20, ← AlgHom.comp_apply, ← h10] at hcoc
      exact hcoc.symm
    have hsm : AffinoidSubdomain.restrict (inf_le_left : (U t₁).comap φ ⊓ (U t₂).comap φ ≤ (U t₁).comap φ)
        (b • (1 : ((U t₁).comap φ).sections)) =
        AffinoidSubdomain.restrict inf_le_right (b • (1 : ((U t₂).comap φ).sections)) := by
      change AffinoidSubdomain.restrict _ (((U t₁).comap φ).toSections b * 1) =
        AffinoidSubdomain.restrict _ (((U t₂).comap φ).toSections b * 1)
      simp
    rw [hu_eq, hsm, mul_assoc]

omit [IsUltrametricDist A] [CompleteSpace A] in
def overlapTrivOfFactor {B S O : Type u}
    [CommRing B] [Algebra K B] [Fact (IsAffinoidAlgebra K B)] [CommRing S] [Algebra K S] [Fact (IsAffinoidAlgebra K S)]
    [CommRing O] [Algebra K O] [Fact (IsAffinoidAlgebra K O)] [Algebra S O]
    (φ : A →ₐ[K] B) (ιS : B →ₐ[K] S) (ιO : B →ₐ[K] O) (toO : S →ₐ[K] O)
    (hcomp : toO.comp ιS = ιO) (hAlg : ∀ s : S, algebraMap S O s = toO s) {M : Type*} [AddCommGroup M] [Module S M]
    (α : ∀ t : T, (((U t).comap (ιS.comp φ)).sections ⊗[S] M) ≃ₗ[((U t).comap (ιS.comp φ)).sections] ((U t).comap (ιS.comp φ)).sections)
    (t : T) :
    letI : Algebra O ((U t).comap (ιO.comp φ)).sections := ((U t).comap (ιO.comp φ)).toSections.toRingHom.toAlgebra
    (((U t).comap (ιO.comp φ)).sections ⊗[O] (O ⊗[S] M)) ≃ₗ[((U t).comap (ιO.comp φ)).sections] ((U t).comap (ιO.comp φ)).sections :=
  let hcompφ : (U t).comap (ιO.comp φ) = ((U t).comap (ιS.comp φ)).comap toO := by
    rw [← AffinoidSubdomain.comap_comp, ← AlgHom.comp_assoc, hcomp]
  let resSO : ((U t).comap (ιS.comp φ)).sections →ₐ[K] ((U t).comap (ιO.comp φ)).sections :=
    (AffinoidSubdomain.restrict (le_of_eq hcompφ)).comp (((U t).comap (ιS.comp φ)).comapSections toO)
  letI : Algebra ((U t).comap (ιS.comp φ)).sections ((U t).comap (ιO.comp φ)).sections := resSO.toRingHom.toAlgebra
  letI : Algebra S ((U t).comap (ιO.comp φ)).sections := (((U t).comap (ιO.comp φ)).toSections.comp toO).toRingHom.toAlgebra
  letI : IsScalarTower S ((U t).comap (ιS.comp φ)).sections ((U t).comap (ιO.comp φ)).sections :=
    IsScalarTower.of_algebraMap_eq fun s ↦ by
      change ((U t).comap (ιO.comp φ)).toSections (toO s) = resSO (((U t).comap (ιS.comp φ)).toSections s); simp [resSO]
  letI : IsScalarTower S O ((U t).comap (ιO.comp φ)).sections :=
    IsScalarTower.of_algebraMap_eq fun s ↦ by change _ = ((U t).comap (ιO.comp φ)).toSections (algebraMap S O s); rw [hAlg]; rfl
  pullbackTriv (α t)

omit [IsUltrametricDist A] [CompleteSpace A] in
theorem overlapTrivOfFactor_tmul {B S O : Type u}
    [CommRing B] [Algebra K B] [Fact (IsAffinoidAlgebra K B)] [CommRing S] [Algebra K S] [Fact (IsAffinoidAlgebra K S)]
    [CommRing O] [Algebra K O] [Fact (IsAffinoidAlgebra K O)] [Algebra S O]
    (φ : A →ₐ[K] B) (ιS : B →ₐ[K] S) (ιO : B →ₐ[K] O) (toO : S →ₐ[K] O)
    (hcomp : toO.comp ιS = ιO) (hAlg : ∀ s : S, algebraMap S O s = toO s) {M : Type*} [AddCommGroup M] [Module S M]
    (α : ∀ t : T, (((U t).comap (ιS.comp φ)).sections ⊗[S] M) ≃ₗ[((U t).comap (ιS.comp φ)).sections] ((U t).comap (ιS.comp φ)).sections)
    (t : T) (m : M) :
    let hcompφ : (U t).comap (ιO.comp φ) = ((U t).comap (ιS.comp φ)).comap toO := by
      rw [← AffinoidSubdomain.comap_comp, ← AlgHom.comp_assoc, hcomp]
    overlapTrivOfFactor U φ ιS ιO toO hcomp hAlg α t (1 ⊗ₜ[O] (1 ⊗ₜ[S] m)) =
      (AffinoidSubdomain.restrict (le_of_eq hcompφ)).comp (((U t).comap (ιS.comp φ)).comapSections toO)
        (α t (1 ⊗ₜ[S] m)) := by
  let hcompφ : (U t).comap (ιO.comp φ) = ((U t).comap (ιS.comp φ)).comap toO := by
    rw [← AffinoidSubdomain.comap_comp, ← AlgHom.comp_assoc, hcomp]
  let resSO : ((U t).comap (ιS.comp φ)).sections →ₐ[K] ((U t).comap (ιO.comp φ)).sections :=
    (AffinoidSubdomain.restrict (le_of_eq hcompφ)).comp (((U t).comap (ιS.comp φ)).comapSections toO)
  let : Algebra ((U t).comap (ιS.comp φ)).sections ((U t).comap (ιO.comp φ)).sections := resSO.toRingHom.toAlgebra
  let : Algebra S ((U t).comap (ιO.comp φ)).sections := (((U t).comap (ιO.comp φ)).toSections.comp toO).toRingHom.toAlgebra
  let : IsScalarTower S ((U t).comap (ιS.comp φ)).sections ((U t).comap (ιO.comp φ)).sections :=
    IsScalarTower.of_algebraMap_eq fun s ↦ by
      change ((U t).comap (ιO.comp φ)).toSections (toO s) = resSO (((U t).comap (ιS.comp φ)).toSections s); simp [resSO]
  let : IsScalarTower S O ((U t).comap (ιO.comp φ)).sections :=
    IsScalarTower.of_algebraMap_eq fun s ↦ by change _ = ((U t).comap (ιO.comp φ)).toSections (algebraMap S O s); rw [hAlg]; rfl
  exact pullbackTriv_tmul (α t) m

omit [IsUltrametricDist A] [CompleteSpace A] in
theorem overlapTrivOfFactor_overlap {B S O : Type u}
    [CommRing B] [Algebra K B] [Fact (IsAffinoidAlgebra K B)] [CommRing S] [Algebra K S] [Fact (IsAffinoidAlgebra K S)]
    [CommRing O] [Algebra K O] [Fact (IsAffinoidAlgebra K O)] [Algebra S O]
    (φ : A →ₐ[K] B) (ιS : B →ₐ[K] S) (ιO : B →ₐ[K] O) (toO : S →ₐ[K] O)
    (hcomp : toO.comp ιS = ιO) (hAlg : ∀ s : S, algebraMap S O s = toO s) {M : Type*} [AddCommGroup M] [Module S M]
    (α : ∀ t : T, (((U t).comap (ιS.comp φ)).sections ⊗[S] M) ≃ₗ[((U t).comap (ιS.comp φ)).sections] ((U t).comap (ιS.comp φ)).sections)
    (hα : ∀ (t₁ t₂ : T) (m : M),
      AffinoidSubdomain.restrict (inf_le_left : (U t₁).comap (ιS.comp φ) ⊓ (U t₂).comap (ιS.comp φ) ≤ (U t₁).comap (ιS.comp φ))
        (α t₁ (1 ⊗ₜ[S] m)) =
      (cocyclePullback U g (ιS.comp φ) t₁ t₂ : ((U t₁).comap (ιS.comp φ) ⊓ (U t₂).comap (ιS.comp φ)).sections) *
        AffinoidSubdomain.restrict (inf_le_right : (U t₁).comap (ιS.comp φ) ⊓ (U t₂).comap (ιS.comp φ) ≤ (U t₂).comap (ιS.comp φ))
          (α t₂ (1 ⊗ₜ[S] m)))
    (t₁ t₂ : T) (z : ((U t₁).comap (ιO.comp φ) ⊓ (U t₂).comap (ιO.comp φ)).sections ⊗[O] (O ⊗[S] M)) :
    let O₁₂ := ((U t₁).comap (ιO.comp φ) ⊓ (U t₂).comap (ιO.comp φ)).sections
    let : Algebra (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := (AffinoidSubdomain.restrict inf_le_left).toRingHom.toAlgebra
    let : Algebra (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := (AffinoidSubdomain.restrict inf_le_right).toRingHom.toAlgebra
    let : IsScalarTower O (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm
    let : IsScalarTower O (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm
    baseChangeTriv (overlapTrivOfFactor U φ ιS ιO toO hcomp hAlg α t₁) z =
      (cocyclePullback U g (ιO.comp φ) t₁ t₂ : O₁₂) * baseChangeTriv (overlapTrivOfFactor U φ ιS ιO toO hcomp hAlg α t₂) z := by
  let O₁₂ := ((U t₁).comap (ιO.comp φ) ⊓ (U t₂).comap (ιO.comp φ)).sections
  let r₁ : ((U t₁).comap (ιO.comp φ)).sections →ₐ[K] O₁₂ := AffinoidSubdomain.restrict inf_le_left
  let r₂ : ((U t₂).comap (ιO.comp φ)).sections →ₐ[K] O₁₂ := AffinoidSubdomain.restrict inf_le_right
  let : Algebra (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := r₁.toRingHom.toAlgebra
  let : Algebra (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := r₂.toRingHom.toAlgebra
  let : IsScalarTower O (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm
  let : IsScalarTower O (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm
  have hcompφ : toO.comp (ιS.comp φ) = ιO.comp φ := by rw [← AlgHom.comp_assoc, hcomp]
  let W_O := (U t₁).comap (ιO.comp φ) ⊓ (U t₂).comap (ιO.comp φ); let W_S := (U t₁).comap (ιS.comp φ) ⊓ (U t₂).comap (ιS.comp φ)
  have hWS_eq : W_S.comap toO = W_O := by simp only [W_S, W_O, AffinoidSubdomain.comap_inf, ← AffinoidSubdomain.comap_comp, hcompφ]
  let resSO12 : W_S.sections →ₐ[K] O₁₂ := (AffinoidSubdomain.restrict (le_of_eq hWS_eq.symm)).comp (W_S.comapSections toO)
  have hc_S : resSO12 (cocyclePullback U g (ιS.comp φ) t₁ t₂ : W_S.sections) = (cocyclePullback U g (ιO.comp φ) t₁ t₂ : O₁₂) := by
    have heq : resSO12.comp ((AffinoidSubdomain.restrict (le_of_eq (AffinoidSubdomain.comap_inf (U t₁) (U t₂) (ιS.comp φ)).symm)).comp
        ((U t₁ ⊓ U t₂).comapSections (ιS.comp φ))) =
        (AffinoidSubdomain.restrict (le_of_eq (AffinoidSubdomain.comap_inf (U t₁) (U t₂) (ιO.comp φ)).symm)).comp
        ((U t₁ ⊓ U t₂).comapSections (ιO.comp φ)) :=
      (U t₁ ⊓ U t₂).isAffinoidSubdomainMap.algHom_ext W_O.isAffinoidAlgebra (by
        ext a; simp only [AlgHom.comp_apply, resSO12, AffinoidSubdomain.comapSections_toSections,
          AffinoidSubdomain.restrict_toSections]
        dsimp only [W_S, O₁₂, W_O]
        rw [AffinoidSubdomain.comapSections_toSections, AffinoidSubdomain.restrict_toSections]
        exact congrArg W_O.toSections (AlgHom.congr_fun hcomp (φ a)))
    exact AlgHom.congr_fun heq (g t₁ t₂ : (U t₁ ⊓ U t₂).sections)
  let resSO (t : T) : ((U t).comap (ιS.comp φ)).sections →ₐ[K] ((U t).comap (ιO.comp φ)).sections :=
    (AffinoidSubdomain.restrict (le_of_eq (by rw [← AffinoidSubdomain.comap_comp, hcompφ]))).comp
      (((U t).comap (ιS.comp φ)).comapSections toO)
  have hr1 : r₁.comp (resSO t₁) = resSO12.comp (AffinoidSubdomain.restrict inf_le_left) :=
    ((U t₁).comap (ιS.comp φ)).isAffinoidSubdomainMap.algHom_ext W_O.isAffinoidAlgebra (by
      ext s; simp only [AlgHom.comp_apply, r₁, resSO, resSO12, AffinoidSubdomain.comapSections_toSections,
        AffinoidSubdomain.restrict_toSections]; dsimp only [O₁₂, W_O]; rw [AffinoidSubdomain.restrict_toSections])
  have hr2 : r₂.comp (resSO t₂) = resSO12.comp (AffinoidSubdomain.restrict inf_le_right) :=
    ((U t₂).comap (ιS.comp φ)).isAffinoidSubdomainMap.algHom_ext W_O.isAffinoidAlgebra (by
      ext s; simp only [AlgHom.comp_apply, r₂, resSO, resSO12, AffinoidSubdomain.comapSections_toSections,
        AffinoidSubdomain.restrict_toSections]; dsimp only [O₁₂, W_O]; rw [AffinoidSubdomain.restrict_toSections])
  dsimp only
  induction z using TensorProduct.inductionOn with
  | tmul o x =>
    rw [show o ⊗ₜ[O] x = o • ((1 : O₁₂) ⊗ₜ[O] x) by simp [TensorProduct.smul_tmul'], map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_left_comm]
    congr 1
    induction x using TensorProduct.inductionOn with
    | tmul o' m =>
      rw [show o' ⊗ₜ[S] m = o' • ((1 : O) ⊗ₜ[S] m) by simp [TensorProduct.smul_tmul'],
        TensorProduct.tmul_smul, ← algebraMap_smul O₁₂ o', map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
      congr 1
      have h1 : baseChangeTriv (overlapTrivOfFactor U φ ιS ιO toO hcomp hAlg α t₁) ((1 : O₁₂) ⊗ₜ[O] (1 ⊗ₜ[S] m)) =
          r₁ (resSO t₁ (α t₁ (1 ⊗ₜ[S] m))) := by
        have hb := baseChangeTriv_rTensor (R := O) (S := ((U t₁).comap (ιO.comp φ)).sections) (S' := O₁₂)
          (overlapTrivOfFactor U φ ιS ιO toO hcomp hAlg α t₁) (1 ⊗ₜ[O] (1 ⊗ₜ[S] m))
        rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at hb
        rw [hb, overlapTrivOfFactor_tmul]
        rfl
      have h2 : baseChangeTriv (overlapTrivOfFactor U φ ιS ιO toO hcomp hAlg α t₂) ((1 : O₁₂) ⊗ₜ[O] (1 ⊗ₜ[S] m)) =
          r₂ (resSO t₂ (α t₂ (1 ⊗ₜ[S] m))) := by
        have hb := baseChangeTriv_rTensor (R := O) (S := ((U t₂).comap (ιO.comp φ)).sections) (S' := O₁₂)
          (overlapTrivOfFactor U φ ιS ιO toO hcomp hAlg α t₂) (1 ⊗ₜ[O] (1 ⊗ₜ[S] m))
        rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at hb
        rw [hb, overlapTrivOfFactor_tmul]
        rfl
      rw [h1, h2, ← AlgHom.comp_apply, hr1, ← AlgHom.comp_apply, hr2, AlgHom.comp_apply, AlgHom.comp_apply, hα t₁ t₂ m]
      change resSO12 (_ * _) = _
      rw [map_mul, hc_S]; rfl
    | add _ _ hx hy => rw [TensorProduct.tmul_add, map_add, map_add, mul_add, hx, hy]
  | add _ _ hx hy => rw [map_add, map_add, mul_add, hx, hy]

omit [IsUltrametricDist A] [CompleteSpace A] in
theorem compat_of_overlapTriv {B O N₁ N₂ : Type u}
    [CommRing B] [Algebra K B] [Fact (IsAffinoidAlgebra K B)] [CommRing O] [Algebra K O] [Fact (IsAffinoidAlgebra K O)]
    (φ : A →ₐ[K] B) (ιO : B →ₐ[K] O) [AddCommGroup N₁] [Module O N₁] [AddCommGroup N₂] [Module O N₂]
    (a₁ : ∀ t : T, (((U t).comap (ιO.comp φ)).sections ⊗[O] N₁) ≃ₗ[((U t).comap (ιO.comp φ)).sections] ((U t).comap (ιO.comp φ)).sections)
    (a₂ : ∀ t : T, (((U t).comap (ιO.comp φ)).sections ⊗[O] N₂) ≃ₗ[((U t).comap (ιO.comp φ)).sections] ((U t).comap (ιO.comp φ)).sections)
    (ha₁ : ∀ t₁ t₂ z, let O₁₂ := ((U t₁).comap (ιO.comp φ) ⊓ (U t₂).comap (ιO.comp φ)).sections
      let : Algebra (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := (AffinoidSubdomain.restrict inf_le_left).toRingHom.toAlgebra
      let : Algebra (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := (AffinoidSubdomain.restrict inf_le_right).toRingHom.toAlgebra
      let : IsScalarTower O (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm
      let : IsScalarTower O (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm
      baseChangeTriv (a₁ t₁) z = (cocyclePullback U g (ιO.comp φ) t₁ t₂ : O₁₂) * baseChangeTriv (a₁ t₂) z)
    (ha₂ : ∀ t₁ t₂ z, let O₁₂ := ((U t₁).comap (ιO.comp φ) ⊓ (U t₂).comap (ιO.comp φ)).sections
      let : Algebra (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := (AffinoidSubdomain.restrict inf_le_left).toRingHom.toAlgebra
      let : Algebra (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := (AffinoidSubdomain.restrict inf_le_right).toRingHom.toAlgebra
      let : IsScalarTower O (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm
      let : IsScalarTower O (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm
      baseChangeTriv (a₂ t₁) z = (cocyclePullback U g (ιO.comp φ) t₁ t₂ : O₁₂) * baseChangeTriv (a₂ t₂) z)
    (t₁ t₂ : T) (x : N₁) :
    (affinoidSubdomainRestrictAlg (inf_le_left : (U t₁).comap (ιO.comp φ) ⊓ (U t₂).comap (ιO.comp φ) ≤ (U t₁).comap (ιO.comp φ))).toLinearMap.rTensor N₂
        (((a₁ t₁).trans (a₂ t₁).symm) (1 ⊗ₜ[O] x)) =
      (affinoidSubdomainRestrictAlg (inf_le_right : (U t₁).comap (ιO.comp φ) ⊓ (U t₂).comap (ιO.comp φ) ≤ (U t₂).comap (ιO.comp φ))).toLinearMap.rTensor N₂
        (((a₁ t₂).trans (a₂ t₂).symm) (1 ⊗ₜ[O] x)) := by
  let O₁₂ := ((U t₁).comap (ιO.comp φ) ⊓ (U t₂).comap (ιO.comp φ)).sections
  let : Algebra (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := (AffinoidSubdomain.restrict inf_le_left).toRingHom.toAlgebra
  let : Algebra (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := (AffinoidSubdomain.restrict inf_le_right).toRingHom.toAlgebra
  let : IsScalarTower O (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm
  let : IsScalarTower O (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm
  apply (baseChangeTriv (a₂ t₁)).injective
  have hL : baseChangeTriv (a₂ t₁) ((IsScalarTower.toAlgHom O _ O₁₂).toLinearMap.rTensor N₂ (((a₁ t₁).trans (a₂ t₁).symm) (1 ⊗ₜ[O] x))) =
      algebraMap _ O₁₂ (a₁ t₁ (1 ⊗ₜ[O] x)) := by
    simpa using baseChangeTriv_rTensor (R := O) (S := ((U t₁).comap (ιO.comp φ)).sections) (S' := O₁₂) (a₂ t₁) (((a₁ t₁).trans (a₂ t₁).symm) (1 ⊗ₜ[O] x))
  have hR : baseChangeTriv (a₂ t₂) ((IsScalarTower.toAlgHom O _ O₁₂).toLinearMap.rTensor N₂ (((a₁ t₂).trans (a₂ t₂).symm) (1 ⊗ₜ[O] x))) =
      algebraMap _ O₁₂ (a₁ t₂ (1 ⊗ₜ[O] x)) := by
    simpa using baseChangeTriv_rTensor (R := O) (S := ((U t₂).comap (ιO.comp φ)).sections) (S' := O₁₂) (a₂ t₂) (((a₁ t₂).trans (a₂ t₂).symm) (1 ⊗ₜ[O] x))
  have h1L : baseChangeTriv (a₁ t₁) (1 ⊗ₜ[O] x) = algebraMap _ O₁₂ (a₁ t₁ (1 ⊗ₜ[O] x)) := by
    simpa using baseChangeTriv_rTensor (R := O) (S := ((U t₁).comap (ιO.comp φ)).sections) (S' := O₁₂) (a₁ t₁) (1 ⊗ₜ[O] x)
  have h1R : baseChangeTriv (a₁ t₂) (1 ⊗ₜ[O] x) = algebraMap _ O₁₂ (a₁ t₂ (1 ⊗ₜ[O] x)) := by
    simpa using baseChangeTriv_rTensor (R := O) (S := ((U t₂).comap (ιO.comp φ)).sections) (S' := O₁₂) (a₁ t₂) (1 ⊗ₜ[O] x)
  change baseChangeTriv (a₂ t₁) ((IsScalarTower.toAlgHom O _ O₁₂).toLinearMap.rTensor N₂ _) =
    baseChangeTriv (a₂ t₁) ((IsScalarTower.toAlgHom O _ O₁₂).toLinearMap.rTensor N₂ _)
  rw [hL, ha₂ t₁ t₂, hR, ← h1L, ← h1R]; exact ha₁ t₁ t₂ (1 ⊗ₜ[O] x)

end OverlapHelpers

end Lib.AlgebraicGeometry.Degeneration
