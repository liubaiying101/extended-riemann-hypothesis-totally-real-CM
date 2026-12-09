module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Topology.Sheaves.Presheaf
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Site
public import TauCeti.RingTheory.Affinoid.SupSeminorm
import Lib.AlgebraicGeometry.Degeneration.KiehlLaurentGlue
import Lib.AlgebraicGeometry.Degeneration.KiehlStandardCoverCheck
import Lib.AlgebraicGeometry.Degeneration.KiehlStandardCoverOverlap
import Lib.AlgebraicGeometry.Degeneration.LaurentTreeGlue
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Rigid.Affinoid.LaurentCover.Module

/-!
# Kiehl Descent of Rank-One Line Bundles on Standard Rational Covers

Proves `exists_rankOne_projective_of_standardCover_cocycle`: any multiplicative 1-cocycle on a
standard rational cover of an affinoid `K`-algebra `A` glues to a finite projective `A`-module `M`
of constant stalk rank `1` equipped with local trivializations matching the cocycle.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open TensorProduct TauCeti TauCeti.LaurentCover

local notation "L(" f ")" => LaurentFraction (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → _)
local notation "G(" f ")" => LaurentFraction (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 ↦ f)
local notation "O(" f ")" => LaurentFraction (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f)

universe u

section Descent

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [hA : Fact (IsAffinoidAlgebra K A)]
  {T : Finset A} (hT : T.Nonempty) (hspan : Ideal.span (T : Set A) = ⊤)
  (U : T → AffinoidSubdomain K A)
  (hU : ∀ t x, x ∈ U t ↔ pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t)
  (g : ∀ t₁ t₂ : T, ((U t₁ ⊓ U t₂).sections)ˣ)

local instance instAlgebraSectionsCover (R : Type u) [CommRing R] [Algebra K R] (V : AffinoidSubdomain K R) :
    Algebra R V.sections := V.toSections.toRingHom.toAlgebra

omit [IsUltrametricDist A] [CompleteSpace A] in
private lemma laurentCut_triv_t
    {B : Type u} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    [hB : Fact (IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B) (f : B)
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module (L(f)) M₁] [Module.Finite (L(f)) M₁] [Module.Projective (L(f)) M₁]
    [AddCommGroup M₂] [Module (G(f)) M₂] [Module.Finite (G(f)) M₂] [Module.Projective (G(f)) M₂]
    (α₁ : ∀ t : T, let : Fact (IsAffinoidAlgebra K (L(f))) := ⟨LaurentFraction.isAffinoidAlgebra hB.out _ _⟩
      (((U t).comap ((IsScalarTower.toAlgHom K B (L(f))).comp φ)).sections ⊗[L(f)] M₁) ≃ₗ[((U t).comap ((IsScalarTower.toAlgHom K B (L(f))).comp φ)).sections]
        ((U t).comap ((IsScalarTower.toAlgHom K B (L(f))).comp φ)).sections)
    (α₂ : ∀ t : T, let : Fact (IsAffinoidAlgebra K (G(f))) := ⟨LaurentFraction.isAffinoidAlgebra hB.out _ _⟩
      (((U t).comap ((IsScalarTower.toAlgHom K B (G(f))).comp φ)).sections ⊗[G(f)] M₂) ≃ₗ[((U t).comap ((IsScalarTower.toAlgHom K B (G(f))).comp φ)).sections]
        ((U t).comap ((IsScalarTower.toAlgHom K B (G(f))).comp φ)).sections)
    (φ₁₂ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂))
    (t : T)
    (hφ₁₂ : let : Fact (IsAffinoidAlgebra K (L(f))) := ⟨LaurentFraction.isAffinoidAlgebra hB.out _ _⟩
      let : Fact (IsAffinoidAlgebra K (G(f))) := ⟨LaurentFraction.isAffinoidAlgebra hB.out _ _⟩
      let : Fact (IsAffinoidAlgebra K (O(f))) := ⟨LaurentFraction.isAffinoidAlgebra hB.out _ _⟩
      let ιL : B →ₐ[K] L(f) := IsScalarTower.toAlgHom K B _; let ιG : B →ₐ[K] G(f) := IsScalarTower.toAlgHom K B _; let ιO : B →ₐ[K] O(f) := IsScalarTower.toAlgHom K B _
      let α₁O := overlapTrivOfFactor U φ ιL ιO ((leToOverlap f).restrictScalars K) (AlgHom.ext (leToOverlap f).commutes) (fun _ ↦ rfl) α₁
      let α₂O := overlapTrivOfFactor U φ ιG ιO ((geToOverlap f).restrictScalars K) (AlgHom.ext (geToOverlap f).commutes) (fun _ ↦ rfl) α₂
      ∀ x : O(f) ⊗[L(f)] M₁, (1 : ((U t).comap (ιO.comp φ)).sections) ⊗ₜ[O(f)] (φ₁₂ x) = ((α₁O t).trans (α₂O t).symm) (1 ⊗ₜ[O(f)] x)) :
    let : Fact (IsAffinoidAlgebra K (L(f))) := ⟨LaurentFraction.isAffinoidAlgebra hB.out _ _⟩
    let : Fact (IsAffinoidAlgebra K (G(f))) := ⟨LaurentFraction.isAffinoidAlgebra hB.out _ _⟩
    let ιL : B →ₐ[K] L(f) := IsScalarTower.toAlgHom K B _; let ιG : B →ₐ[K] G(f) := IsScalarTower.toAlgHom K B _
    let : Module B M₁ := Module.compHom M₁ (algebraMap B (L(f))); let : IsScalarTower B (L(f)) M₁ := ⟨fun b s m ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    let : Module B M₂ := Module.compHom M₂ (algebraMap B (G(f))); let : IsScalarTower B (G(f)) M₂ := ⟨fun b s m ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    let M := LaurentGluedModule f M₁ M₂ φ₁₂
    ∃ αt : (((U t).comap φ).sections ⊗[B] M) ≃ₗ[((U t).comap φ).sections] ((U t).comap φ).sections,
      let Bt := ((U t).comap φ).sections; let hBt := ((U t).comap φ).isAffinoidAlgebra
      let := hBt.residueNormedCommRing; let := hBt.residueNormedAlgebra
      have := hBt.isUltrametricDist_residueNormedCommRing; have := hBt.completeSpace_residueNormedCommRing
      ∀ m : M,
        (laurentComapSubdomainEquiv hB.out ((U t).comap φ) (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → B) (AffinoidSubdomain.comap_comp _ φ ιL).symm).choose
          (algebraMap Bt _ (αt (1 ⊗ₜ[B] m))) = α₁ t (1 ⊗ₜ[L(f)] m.1.1) ∧
        (laurentComapSubdomainEquiv hB.out ((U t).comap φ) (Fin.elim0 : Fin 0 → B) (fun _ : Fin 1 ↦ f) (AffinoidSubdomain.comap_comp _ φ ιG).symm).choose
          (algebraMap Bt _ (αt (1 ⊗ₜ[B] m))) = α₂ t (1 ⊗ₜ[G(f)] m.1.2) := by
  have := (hB.out.isRestricted_subring (τ := Fin 1)).isClosed_ideal (laurentFractionIdeal (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → B))
  have := (hB.out.isRestricted_subring (τ := Fin 1)).isClosed_ideal (laurentFractionIdeal (Fin.elim0 : Fin 0 → B) (fun _ : Fin 1 ↦ f))
  have := (hB.out.isRestricted_subring (τ := Fin (1 + 1))).isClosed_ideal (laurentFractionIdeal (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f))
  let ιL : B →ₐ[K] L(f) := IsScalarTower.toAlgHom K B _; let ιG : B →ₐ[K] G(f) := IsScalarTower.toAlgHom K B _; let ιO : B →ₐ[K] O(f) := IsScalarTower.toAlgHom K B _
  let : Fact (IsAffinoidAlgebra K (L(f))) := ⟨LaurentFraction.isAffinoidAlgebra hB.out _ _⟩
  let : Fact (IsAffinoidAlgebra K (G(f))) := ⟨LaurentFraction.isAffinoidAlgebra hB.out _ _⟩
  let : Fact (IsAffinoidAlgebra K (O(f))) := ⟨LaurentFraction.isAffinoidAlgebra hB.out _ _⟩
  let : Module B M₁ := Module.compHom M₁ (algebraMap B (L(f))); let : IsScalarTower B (L(f)) M₁ := ⟨fun b s m ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let : Module B M₂ := Module.compHom M₂ (algebraMap B (G(f))); let : IsScalarTower B (G(f)) M₂ := ⟨fun b s m ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let M := LaurentGluedModule f M₁ M₂ φ₁₂
  let eLe := laurentGluedModule_baseChangeLe hB.out f φ₁₂; let eGe := laurentGluedModule_baseChangeGe hB.out f φ₁₂
  have hLO_comp : ((leToOverlap f).restrictScalars K).comp ιL = ιO := AlgHom.ext (leToOverlap f).commutes
  have hGO_comp : ((geToOverlap f).restrictScalars K).comp ιG = ιO := AlgHom.ext (geToOverlap f).commutes
  let α₁O := overlapTrivOfFactor U φ ιL ιO ((leToOverlap f).restrictScalars K) hLO_comp (fun _ ↦ rfl) α₁
  let α₂O := overlapTrivOfFactor U φ ιG ιO ((geToOverlap f).restrictScalars K) hGO_comp (fun _ ↦ rfl) α₂
  let Bt := ((U t).comap φ).sections; let hBt := ((U t).comap φ).isAffinoidAlgebra
  let := hBt.residueNormedCommRing; let := hBt.residueNormedAlgebra
  have := hBt.isUltrametricDist_residueNormedCommRing; have := hBt.completeSpace_residueNormedCommRing
  let ft := ((U t).comap φ).toSections f
  have := (hBt.isRestricted_subring (τ := Fin 1)).isClosed_ideal (laurentFractionIdeal (fun _ : Fin 1 ↦ ft) (Fin.elim0 : Fin 0 → Bt))
  have := (hBt.isRestricted_subring (τ := Fin 1)).isClosed_ideal (laurentFractionIdeal (Fin.elim0 : Fin 0 → Bt) (fun _ : Fin 1 ↦ ft))
  have := (hBt.isRestricted_subring (τ := Fin (1 + 1))).isClosed_ideal (laurentFractionIdeal (fun _ : Fin 1 ↦ ft) (fun _ : Fin 1 ↦ ft))
  let sL := laurentComapSubdomainEquiv hB.out ((U t).comap φ) (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → B) (AffinoidSubdomain.comap_comp _ φ ιL).symm
  let eL := sL.choose; have heL := sL.choose_spec.1; have hsubL := sL.choose_spec.2
  let sG := laurentComapSubdomainEquiv hB.out ((U t).comap φ) (Fin.elim0 : Fin 0 → B) (fun _ : Fin 1 ↦ f) (AffinoidSubdomain.comap_comp _ φ ιG).symm
  let eG := sG.choose; have heG := sG.choose_spec.1; have hsubG := sG.choose_spec.2
  obtain ⟨eO, heO, _⟩ := laurentComapSubdomainEquiv hB.out ((U t).comap φ) (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f) (AffinoidSubdomain.comap_comp _ φ ιO).symm
  let eL0 : L(ft) ≃ₐ[K] LaurentFraction (((U t).comap φ).toSections ∘ (fun _ : Fin 1 ↦ f)) (((U t).comap φ).toSections ∘ Fin.elim0) :=
    Ideal.quotientEquivAlgOfEq K (by congr 1; funext x; exact Fin.elim0 x)
  let eG0 : G(ft) ≃ₐ[K] LaurentFraction (((U t).comap φ).toSections ∘ Fin.elim0) (((U t).comap φ).toSections ∘ (fun _ : Fin 1 ↦ f)) :=
    Ideal.quotientEquivAlgOfEq K (by congr 1; funext x; exact Fin.elim0 x)
  let eL' := eL0.trans eL; let eG' := eG0.trans eG
  have heL' (b : B) : eL' (algebraMap Bt (L(ft)) (((U t).comap φ).toSections b)) = ((U t).comap (ιL.comp φ)).toSections (ιL b) :=
    (AlgEquiv.trans_apply _ _ _).trans (heL b)
  have heG' (b : B) : eG' (algebraMap Bt (G(ft)) (((U t).comap φ).toSections b)) = ((U t).comap (ιG.comp φ)).toSections (ιG b) :=
    (AlgEquiv.trans_apply _ _ _).trans (heG b)
  let resLO : ((U t).comap (ιL.comp φ)).sections →ₐ[K] ((U t).comap (ιO.comp φ)).sections :=
    (AffinoidSubdomain.restrict (le_of_eq (by rw [← hLO_comp, AlgHom.comp_assoc, AffinoidSubdomain.comap_comp]))).comp
      (((U t).comap (ιL.comp φ)).comapSections ((leToOverlap f).restrictScalars K))
  let resGO : ((U t).comap (ιG.comp φ)).sections →ₐ[K] ((U t).comap (ιO.comp φ)).sections :=
    (AffinoidSubdomain.restrict (le_of_eq (by rw [← hGO_comp, AlgHom.comp_assoc, AffinoidSubdomain.comap_comp]))).comp
      (((U t).comap (ιG.comp φ)).comapSections ((geToOverlap f).restrictScalars K))
  have heO_L : eO.toAlgHom.comp ((leToOverlap ft).restrictScalars K) = resLO.comp eL'.toAlgHom := by
    have heq : (eO.toAlgHom.comp ((leToOverlap ft).restrictScalars K)).comp eL0.symm.toAlgHom = resLO.comp eL.toAlgHom :=
      hsubL.algHom_ext ((U t).comap (ιO.comp φ)).isAffinoidAlgebra (by
        ext b; dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IsScalarTower.coe_toAlgHom', AlgHom.coe_restrictScalars]
        change eO ((leToOverlap ft) (eL0.symm (algebraMap ((U t).comap φ).sections _ (((U t).comap φ).toSections b)))) = _
        rw [show eL0.symm (algebraMap ((U t).comap φ).sections _ (((U t).comap φ).toSections b)) = algebraMap Bt (L(ft)) (((U t).comap φ).toSections b) from rfl,
          (leToOverlap ft).commutes _]
        change eO (algebraMap ((U t).comap φ).sections _ (((U t).comap φ).toSections b)) = _
        rw [heO b, heL b]; dsimp only [resLO]; rw [AlgHom.comp_apply, AffinoidSubdomain.comapSections_toSections, AffinoidSubdomain.restrict_toSections]
        exact congrArg ((U t).comap (ιO.comp φ)).toSections ((leToOverlap f).commutes b).symm)
    rw [← AlgHom.comp_id (eO.toAlgHom.comp ((leToOverlap ft).restrictScalars K)),
      show AlgHom.id K (L(ft)) = eL0.symm.toAlgHom.comp eL0.toAlgHom from AlgHom.ext fun x ↦ (eL0.symm_apply_apply x).symm, ← AlgHom.comp_assoc, heq, AlgHom.comp_assoc]; rfl
  have heO_G : eO.toAlgHom.comp ((geToOverlap ft).restrictScalars K) = resGO.comp eG'.toAlgHom := by
    have heq : (eO.toAlgHom.comp ((geToOverlap ft).restrictScalars K)).comp eG0.symm.toAlgHom = resGO.comp eG.toAlgHom :=
      hsubG.algHom_ext ((U t).comap (ιO.comp φ)).isAffinoidAlgebra (by
        ext b; dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IsScalarTower.coe_toAlgHom', AlgHom.coe_restrictScalars]
        change eO ((geToOverlap ft) (eG0.symm (algebraMap ((U t).comap φ).sections _ (((U t).comap φ).toSections b)))) = _
        rw [show eG0.symm (algebraMap ((U t).comap φ).sections _ (((U t).comap φ).toSections b)) = algebraMap Bt (G(ft)) (((U t).comap φ).toSections b) from rfl,
          (geToOverlap ft).commutes _]
        change eO (algebraMap ((U t).comap φ).sections _ (((U t).comap φ).toSections b)) = _
        rw [heO b, heG b]; dsimp only [resGO]; rw [AlgHom.comp_apply, AffinoidSubdomain.comapSections_toSections, AffinoidSubdomain.restrict_toSections]
        exact congrArg ((U t).comap (ιO.comp φ)).toSections ((geToOverlap f).commutes b).symm)
    rw [← AlgHom.comp_id (eO.toAlgHom.comp ((geToOverlap ft).restrictScalars K)),
      show AlgHom.id K (G(ft)) = eG0.symm.toAlgHom.comp eG0.toAlgHom from AlgHom.ext fun x ↦ (eG0.symm_apply_apply x).symm, ← AlgHom.comp_assoc, heq, AlgHom.comp_assoc]; rfl
  have hαL_ex : ∃ αL : (L(ft) ⊗[Bt] (Bt ⊗[B] M)) ≃ₗ[L(ft)] L(ft),
      ∀ m : M, αL (1 ⊗ₜ[Bt] (1 ⊗ₜ[B] m)) = eL'.symm (α₁ t (1 ⊗ₜ[L(f)] m.1.1)) := by
    let iABLt : Algebra B (L(ft)) := ((IsScalarTower.toAlgHom K Bt (L(ft))).comp ((U t).comap φ).toSections).toRingHom.toAlgebra
    let iTBBtLt : IsScalarTower B Bt (L(ft)) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let iALfLt : Algebra (L(f)) (L(ft)) := (eL'.symm.toAlgHom.comp ((U t).comap (ιL.comp φ)).toSections).toRingHom.toAlgebra
    let iTBLfLt : IsScalarTower B (L(f)) (L(ft)) := IsScalarTower.of_algebraMap_eq fun b ↦ eL'.eq_symm_apply.mpr (heL' b)
    let iAUtLt : Algebra (((U t).comap (ιL.comp φ)).sections) (L(ft)) := eL'.symm.toAlgHom.toRingHom.toAlgebra
    let iTLfUtLt : IsScalarTower (L(f)) (((U t).comap (ιL.comp φ)).sections) (L(ft)) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    refine ⟨laurentGluedTriv (iABLt := iABLt) (iTBBtLt := iTBBtLt) (iALfLt := iALfLt) (iTBLfLt := iTBLfLt)
      (iAUtLt := iAUtLt) (iTLfUtLt := iTLfUtLt) eLe (α₁ t), fun m ↦ ?_⟩
    have heLe1 : eLe ((1 : L(f)) ⊗ₜ[B] m) = m.1.1 := (laurentGluedModuleBaseChangeLeHom_tmul f φ₁₂ 1 m).trans (one_smul _ _)
    have ht := laurentGluedTriv_tmul (B := B) (Bt := Bt) (Lf := L(f)) (Lt := L(ft))
      (UtL := ((U t).comap (ιL.comp φ)).sections) (iABLt := iABLt) (iTBBtLt := iTBBtLt) (iALfLt := iALfLt)
      (iTBLfLt := iTBLfLt) (iAUtLt := iAUtLt) (iTLfUtLt := iTLfUtLt) eLe (α₁ t) m
    rw [heLe1] at ht; exact ht
  have hαG_ex : ∃ αG : (G(ft) ⊗[Bt] (Bt ⊗[B] M)) ≃ₗ[G(ft)] G(ft),
      ∀ m : M, αG (1 ⊗ₜ[Bt] (1 ⊗ₜ[B] m)) = eG'.symm (α₂ t (1 ⊗ₜ[G(f)] m.1.2)) := by
    let iABLt : Algebra B (G(ft)) := ((IsScalarTower.toAlgHom K Bt (G(ft))).comp ((U t).comap φ).toSections).toRingHom.toAlgebra
    let iTBBtLt : IsScalarTower B Bt (G(ft)) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let iALfLt : Algebra (G(f)) (G(ft)) := (eG'.symm.toAlgHom.comp ((U t).comap (ιG.comp φ)).toSections).toRingHom.toAlgebra
    let iTBLfLt : IsScalarTower B (G(f)) (G(ft)) := IsScalarTower.of_algebraMap_eq fun b ↦ eG'.eq_symm_apply.mpr (heG' b)
    let iAUtLt : Algebra (((U t).comap (ιG.comp φ)).sections) (G(ft)) := eG'.symm.toAlgHom.toRingHom.toAlgebra
    let iTLfUtLt : IsScalarTower (G(f)) (((U t).comap (ιG.comp φ)).sections) (G(ft)) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    refine ⟨laurentGluedTriv (iABLt := iABLt) (iTBBtLt := iTBBtLt) (iALfLt := iALfLt) (iTBLfLt := iTBLfLt)
      (iAUtLt := iAUtLt) (iTLfUtLt := iTLfUtLt) eGe (α₂ t), fun m ↦ ?_⟩
    have heGe1 : eGe ((1 : G(f)) ⊗ₜ[B] m) = m.1.2 := (laurentGluedModuleBaseChangeGeHom_tmul f φ₁₂ 1 m).trans (one_smul _ _)
    have ht := laurentGluedTriv_tmul (B := B) (Bt := Bt) (Lf := G(f)) (Lt := G(ft))
      (UtL := ((U t).comap (ιG.comp φ)).sections) (iABLt := iABLt) (iTBBtLt := iTBBtLt) (iALfLt := iALfLt)
      (iTBLfLt := iTBLfLt) (iAUtLt := iAUtLt) (iTLfUtLt := iTLfUtLt) eGe (α₂ t) m
    rw [heGe1] at ht; exact ht
  obtain ⟨αL, hαL_tmul⟩ := hαL_ex
  obtain ⟨αG, hαG_tmul⟩ := hαG_ex
  have hcompat (z : Bt ⊗[B] M) : leToOverlap ft (αL (1 ⊗ₜ[Bt] z)) = geToOverlap ft (αG (1 ⊗ₜ[Bt] z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul s m =>
      rw [show s ⊗ₜ[B] m = s • ((1 : Bt) ⊗ₜ[B] m) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        TensorProduct.tmul_smul, ← algebraMap_smul (L(ft)) s, map_smul, smul_eq_mul,
        TensorProduct.tmul_smul, ← algebraMap_smul (G(ft)) s, map_smul, smul_eq_mul,
        map_mul, map_mul, (leToOverlap ft).commutes, (geToOverlap ft).commutes]
      congr 1; rw [hαL_tmul, hαG_tmul]; apply eO.injective
      have hL_ap := AlgHom.congr_fun heO_L (eL'.symm (α₁ t (1 ⊗ₜ[L(f)] m.1.1)))
      have hG_ap := AlgHom.congr_fun heO_G (eG'.symm (α₂ t (1 ⊗ₜ[G(f)] m.1.2)))
      change eO (leToOverlap ft (eL'.symm _)) = eO (geToOverlap ft (eG'.symm _))
      rw [show eO (leToOverlap ft _) = _ from hL_ap, show eO (geToOverlap ft _) = _ from hG_ap]
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
      have hgl := congrArg (α₂O t) (hφ₁₂ (1 ⊗ₜ[L(f)] m.1.1))
      rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at hgl
      have h1 : resLO (α₁ t (1 ⊗ₜ[L(f)] m.1.1)) = α₁O t (1 ⊗ₜ[O(f)] (1 ⊗ₜ[L(f)] m.1.1)) :=
        (overlapTrivOfFactor_tmul U φ ιL ιO ((leToOverlap f).restrictScalars K) hLO_comp (fun _ ↦ rfl) α₁ t m.1.1).symm
      have h2 : resGO (α₂ t (1 ⊗ₜ[G(f)] m.1.2)) = α₂O t (1 ⊗ₜ[O(f)] (1 ⊗ₜ[G(f)] m.1.2)) :=
        (overlapTrivOfFactor_tmul U φ ιG ιO ((geToOverlap f).restrictScalars K) hGO_comp (fun _ ↦ rfl) α₂ t m.1.2).symm
      rw [h1, h2, ← hgl]; congr 1; exact congrArg (1 ⊗ₜ[O(f)] ·) m.2
    | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  choose F hF hF_uniq using fun z : Bt ⊗[B] M ↦ existsUnique_gluing hBt ft _ _ (hcompat z)
  let Flin : (Bt ⊗[B] M) →ₗ[Bt] Bt :=
    { toFun := F
      map_add' := fun z₁ z₂ ↦ (hF_uniq (z₁ + z₂) (F z₁ + F z₂)
        ⟨by rw [TensorProduct.tmul_add, map_add, map_add, (hF z₁).1, (hF z₂).1],
         by rw [TensorProduct.tmul_add, map_add, map_add, (hF z₁).2, (hF z₂).2]⟩).symm
      map_smul' := fun s z ↦ (hF_uniq (s • z) (s * F z)
        ⟨by rw [map_mul, (hF z).1, TensorProduct.tmul_smul, ← algebraMap_smul (L(ft)) s, map_smul, smul_eq_mul],
         by rw [map_mul, (hF z).2, TensorProduct.tmul_smul, ← algebraMap_smul (G(ft)) s, map_smul, smul_eq_mul]⟩).symm }
  have hinv_compat : (leToOverlap ft).toLinearMap.rTensor (Bt ⊗[B] M) (αL.symm 1) = (geToOverlap ft).toLinearMap.rTensor (Bt ⊗[B] M) (αG.symm 1) := by
    let αL_O := baseChangeTriv (S' := O(ft)) αL; let αG_O := baseChangeTriv (S' := O(ft)) αG
    have hLG : αL_O = αG_O := LinearEquiv.ext fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul o z =>
        rw [show o ⊗ₜ[Bt] z = o • ((1 : O(ft)) ⊗ₜ[Bt] z) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul]
        have hL1 := baseChangeTriv_rTensor (S' := O(ft)) αL (1 ⊗ₜ[Bt] z)
        simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at hL1
        have hG1 := baseChangeTriv_rTensor (S' := O(ft)) αG (1 ⊗ₜ[Bt] z)
        simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at hG1
        change o • αL_O (1 ⊗ₜ[Bt] z) = o • αG_O (1 ⊗ₜ[Bt] z)
        rw [hL1, hG1]; exact congrArg (o • ·) (hcompat z)
      | add _ _ hx hy => rw [map_add, map_add, hx, hy]
    have hle : leToOverlap ft = IsScalarTower.toAlgHom Bt (L(ft)) (O(ft)) := rfl
    have hge : geToOverlap ft = IsScalarTower.toAlgHom Bt (G(ft)) (O(ft)) := rfl
    apply αL_O.injective
    have h1 := baseChangeTriv_rTensor (S' := O(ft)) αL (αL.symm 1)
    rw [αL.apply_symm_apply, (algebraMap (L(ft)) (O(ft))).map_one] at h1
    have h2 := baseChangeTriv_rTensor (S' := O(ft)) αG (αG.symm 1)
    rw [αG.apply_symm_apply, (algebraMap (G(ft)) (O(ft))).map_one] at h2
    dsimp only [αL_O]; dsimp only [αL_O, αG_O] at hLG
    rw [hle, hge, h1, hLG, h2]
  obtain ⟨z₀, hz₀, _⟩ := existsUnique_module_gluing (Bt ⊗[B] M) hBt ft _ _ hinv_compat
  rw [moduleAugmentation_apply] at hz₀
  have hz₀L : (1 : L(ft)) ⊗ₜ[Bt] z₀ = αL.symm 1 := congrArg Prod.fst hz₀
  have hz₀G : (1 : G(ft)) ⊗ₜ[Bt] z₀ = αG.symm 1 := congrArg Prod.snd hz₀
  have hFz₀ : F z₀ = 1 := (hF_uniq z₀ 1 ⟨by rw [hz₀L, LinearEquiv.apply_symm_apply, map_one],
    by rw [hz₀G, LinearEquiv.apply_symm_apply, map_one]⟩).symm
  refine ⟨LinearEquiv.ofLinearMap Flin { toFun := (· • z₀), map_add' := fun _ _ ↦ add_smul _ _ _, map_smul' := fun _ _ ↦ mul_smul _ _ _ }
    (LinearMap.ext fun b ↦ by change Flin (b • z₀) = b; rw [map_smul, smul_eq_mul]; change b * F z₀ = b; rw [hFz₀, mul_one])
    (LinearMap.ext fun z ↦ ?_), fun m ↦ ⟨?_, ?_⟩⟩
  · have hzL : (1 : L(ft)) ⊗ₜ[Bt] (F z • z₀) = 1 ⊗ₜ[Bt] z := by rw [TensorProduct.tmul_smul, ← algebraMap_smul (L(ft)) (F z), hz₀L, ← map_smul, smul_eq_mul, mul_one, (hF z).1, LinearEquiv.symm_apply_apply]
    have hzG : (1 : G(ft)) ⊗ₜ[Bt] (F z • z₀) = 1 ⊗ₜ[Bt] z := by rw [TensorProduct.tmul_smul, ← algebraMap_smul (G(ft)) (F z), hz₀G, ← map_smul, smul_eq_mul, mul_one, (hF z).2, LinearEquiv.symm_apply_apply]
    exact moduleAugmentation_injective (Bt ⊗[B] M) hBt ft (by simp only [moduleAugmentation_apply]; exact Prod.ext hzL hzG)
  · have h1 := (hF (1 ⊗ₜ[B] m)).1; rw [hαL_tmul] at h1
    change algebraMap Bt (L(ft)) (F (1 ⊗ₜ[B] m)) = eL0.symm (eL.symm (α₁ t (1 ⊗ₜ[L(f)] m.1.1))) at h1
    have hmapL := AlgHom.congr_fun (((U t).comap φ).isAffinoidSubdomainMap.algHom_ext (LaurentFraction.isAffinoidAlgebra hBt
      (((U t).comap φ).toSections ∘ (fun _ : Fin 1 ↦ f)) (((U t).comap φ).toSections ∘ Fin.elim0))
      (show (IsScalarTower.toAlgHom K Bt _).comp ((U t).comap φ).toSections = (eL0.toAlgHom.comp (IsScalarTower.toAlgHom K Bt (L(ft)))).comp ((U t).comap φ).toSections from AlgHom.ext fun _ ↦ rfl)) (F (1 ⊗ₜ[B] m))
    change algebraMap Bt _ (F (1 ⊗ₜ[B] m)) = eL0 (algebraMap Bt (L(ft)) (F (1 ⊗ₜ[B] m))) at hmapL
    change eL (algebraMap Bt _ (F (1 ⊗ₜ[B] m))) = _; rw [hmapL, h1, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  · have h2 := (hF (1 ⊗ₜ[B] m)).2; rw [hαG_tmul] at h2
    change algebraMap Bt (G(ft)) (F (1 ⊗ₜ[B] m)) = eG0.symm (eG.symm (α₂ t (1 ⊗ₜ[G(f)] m.1.2))) at h2
    have hmapG := AlgHom.congr_fun (((U t).comap φ).isAffinoidSubdomainMap.algHom_ext (LaurentFraction.isAffinoidAlgebra hBt
      (((U t).comap φ).toSections ∘ Fin.elim0) (((U t).comap φ).toSections ∘ (fun _ : Fin 1 ↦ f)))
      (show (IsScalarTower.toAlgHom K Bt _).comp ((U t).comap φ).toSections = (eG0.toAlgHom.comp (IsScalarTower.toAlgHom K Bt (G(ft)))).comp ((U t).comap φ).toSections from AlgHom.ext fun _ ↦ rfl)) (F (1 ⊗ₜ[B] m))
    change algebraMap Bt _ (F (1 ⊗ₜ[B] m)) = eG0 (algebraMap Bt (G(ft)) (F (1 ⊗ₜ[B] m))) at hmapG
    change eG (algebraMap Bt _ (F (1 ⊗ₜ[B] m))) = _; rw [hmapG, h2, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

omit [IsUltrametricDist A] [CompleteSpace A] in
include hT hspan hU in
private lemma hasCocycleModule_laurentCut
    (_hg : ∀ t₁ t₂ t₃ : T,
      Units.map (AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₂)).toMonoidHom (g t₁ t₂) *
        Units.map (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_right) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₂ ⊓ U t₃)).toMonoidHom (g t₂ t₃) =
      Units.map (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₃)).toMonoidHom (g t₁ t₃)) :
    LaurentCutDescends K A (HasCocycleModule U g) := by
  intro B _ _ _ _ hB φ f hL hG
  have := (hB.isRestricted_subring (τ := Fin 1)).isClosed_ideal (laurentFractionIdeal (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → B))
  have := (hB.isRestricted_subring (τ := Fin 1)).isClosed_ideal (laurentFractionIdeal (Fin.elim0 : Fin 0 → B) (fun _ : Fin 1 ↦ f))
  have := (hB.isRestricted_subring (τ := Fin (1 + 1))).isClosed_ideal (laurentFractionIdeal (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f))
  let : Fact (IsAffinoidAlgebra K B) := ⟨hB⟩
  let ιL : B →ₐ[K] L(f) := IsScalarTower.toAlgHom K B _; let ιG : B →ₐ[K] G(f) := IsScalarTower.toAlgHom K B _; let ιO : B →ₐ[K] O(f) := IsScalarTower.toAlgHom K B _
  let : Fact (IsAffinoidAlgebra K (L(f))) := ⟨LaurentFraction.isAffinoidAlgebra hB _ _⟩; let : Fact (IsAffinoidAlgebra K (G(f))) := ⟨LaurentFraction.isAffinoidAlgebra hB _ _⟩; let : Fact (IsAffinoidAlgebra K (O(f))) := ⟨LaurentFraction.isAffinoidAlgebra hB _ _⟩
  obtain ⟨M₁, _, _, _, _, hM₁_rank, α₁, hα₁⟩ := hL; obtain ⟨M₂, _, _, _, _, hM₂_rank, α₂, hα₂⟩ := hG
  let : Module B M₁ := Module.compHom M₁ (algebraMap B (L(f))); let : IsScalarTower B (L(f)) M₁ := ⟨fun b s m ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let : Module B M₂ := Module.compHom M₂ (algebraMap B (G(f))); let : IsScalarTower B (G(f)) M₂ := ⟨fun b s m ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let N₁ := O(f) ⊗[L(f)] M₁; let N₂ := O(f) ⊗[G(f)] M₂
  have : Module.Projective (O(f)) N₁ := projective_baseChange; have : Module.Projective (O(f)) N₂ := projective_baseChange
  have hLO_comp : ((leToOverlap f).restrictScalars K).comp ιL = ιO := AlgHom.ext (leToOverlap f).commutes
  have hGO_comp : ((geToOverlap f).restrictScalars K).comp ιG = ιO := AlgHom.ext (geToOverlap f).commutes
  let α₁O := overlapTrivOfFactor U φ ιL ιO ((leToOverlap f).restrictScalars K) hLO_comp (fun _ ↦ rfl) α₁
  let α₂O := overlapTrivOfFactor U φ ιG ιO ((geToOverlap f).restrictScalars K) hGO_comp (fun _ ↦ rfl) α₂
  have h1O := overlapTrivOfFactor_overlap U g φ ιL ιO ((leToOverlap f).restrictScalars K) hLO_comp (fun _ ↦ rfl) α₁ hα₁
  have h2O := overlapTrivOfFactor_overlap U g φ ιG ιO ((geToOverlap f).restrictScalars K) hGO_comp (fun _ ↦ rfl) α₂ hα₂
  have hcompatO {P₁ P₂ : Type u} [AddCommGroup P₁] [Module (O(f)) P₁] [AddCommGroup P₂] [Module (O(f)) P₂]
      (a₁ : ∀ t : T, (((U t).comap (ιO.comp φ)).sections ⊗[O(f)] P₁) ≃ₗ[((U t).comap (ιO.comp φ)).sections] ((U t).comap (ιO.comp φ)).sections)
      (a₂ : ∀ t : T, (((U t).comap (ιO.comp φ)).sections ⊗[O(f)] P₂) ≃ₗ[((U t).comap (ιO.comp φ)).sections] ((U t).comap (ιO.comp φ)).sections)
      (ha₁ : ∀ t₁ t₂ z, let O₁₂ := ((U t₁).comap (ιO.comp φ) ⊓ (U t₂).comap (ιO.comp φ)).sections
        let : Algebra (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := (AffinoidSubdomain.restrict inf_le_left).toRingHom.toAlgebra; let : Algebra (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := (AffinoidSubdomain.restrict inf_le_right).toRingHom.toAlgebra
        let : IsScalarTower (O(f)) (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm; let : IsScalarTower (O(f)) (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm
        baseChangeTriv (a₁ t₁) z = (cocyclePullback U g (ιO.comp φ) t₁ t₂ : O₁₂) * baseChangeTriv (a₁ t₂) z)
      (ha₂ : ∀ t₁ t₂ z, let O₁₂ := ((U t₁).comap (ιO.comp φ) ⊓ (U t₂).comap (ιO.comp φ)).sections
        let : Algebra (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := (AffinoidSubdomain.restrict inf_le_left).toRingHom.toAlgebra; let : Algebra (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := (AffinoidSubdomain.restrict inf_le_right).toRingHom.toAlgebra
        let : IsScalarTower (O(f)) (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm; let : IsScalarTower (O(f)) (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm
        baseChangeTriv (a₂ t₁) z = (cocyclePullback U g (ιO.comp φ) t₁ t₂ : O₁₂) * baseChangeTriv (a₂ t₂) z)
      (t₁ t₂ : T) (x : P₁) :
      (affinoidSubdomainRestrictAlg (inf_le_left : (U t₁).comap (ιO.comp φ) ⊓ (U t₂).comap (ιO.comp φ) ≤ (U t₁).comap (ιO.comp φ))).toLinearMap.rTensor P₂ (((a₁ t₁).trans (a₂ t₁).symm) (1 ⊗ₜ[O(f)] x)) =
        (affinoidSubdomainRestrictAlg (inf_le_right : (U t₁).comap (ιO.comp φ) ⊓ (U t₂).comap (ιO.comp φ) ≤ (U t₂).comap (ιO.comp φ))).toLinearMap.rTensor P₂ (((a₁ t₂).trans (a₂ t₂).symm) (1 ⊗ₜ[O(f)] x)) := by
    let O₁₂ := ((U t₁).comap (ιO.comp φ) ⊓ (U t₂).comap (ιO.comp φ)).sections
    let : Algebra (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := (AffinoidSubdomain.restrict inf_le_left).toRingHom.toAlgebra; let : Algebra (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := (AffinoidSubdomain.restrict inf_le_right).toRingHom.toAlgebra
    let : IsScalarTower (O(f)) (((U t₁).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm; let : IsScalarTower (O(f)) (((U t₂).comap (ιO.comp φ)).sections) O₁₂ := IsScalarTower.of_algebraMap_eq fun o ↦ (AffinoidSubdomain.restrict_toSections _ o).symm
    apply (baseChangeTriv (a₂ t₁)).injective
    have hL := baseChangeTriv_rTensor (R := O(f)) (S := ((U t₁).comap (ιO.comp φ)).sections) (S' := O₁₂) (a₂ t₁) (((a₁ t₁).trans (a₂ t₁).symm) (1 ⊗ₜ[O(f)] x))
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at hL
    have hR := baseChangeTriv_rTensor (R := O(f)) (S := ((U t₂).comap (ιO.comp φ)).sections) (S' := O₁₂) (a₂ t₂) (((a₁ t₂).trans (a₂ t₂).symm) (1 ⊗ₜ[O(f)] x))
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at hR
    have h1L := baseChangeTriv_rTensor (R := O(f)) (S := ((U t₁).comap (ιO.comp φ)).sections) (S' := O₁₂) (a₁ t₁) (1 ⊗ₜ[O(f)] x)
    have h1R := baseChangeTriv_rTensor (R := O(f)) (S := ((U t₂).comap (ιO.comp φ)).sections) (S' := O₁₂) (a₁ t₂) (1 ⊗ₜ[O(f)] x)
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at h1L h1R
    change baseChangeTriv (a₂ t₁) ((affinoidSubdomainRestrictAlg inf_le_left).toLinearMap.rTensor P₂ _) = _ at hL
    change baseChangeTriv (a₂ t₂) ((affinoidSubdomainRestrictAlg inf_le_right).toLinearMap.rTensor P₂ _) = _ at hR
    simp only [LinearEquiv.trans_apply]
    rw [hL, ← h1L, ha₁ t₁ t₂, h1R, ← hR, ← ha₂ t₁ t₂]
  let β (t : T) : (((U t).comap (ιO.comp φ)).sections ⊗[O(f)] N₁) ≃ₗ[((U t).comap (ιO.comp φ)).sections]
      (((U t).comap (ιO.comp φ)).sections ⊗[O(f)] N₂) := (α₁O t).trans (α₂O t).symm
  have hβ_symm (t : T) (z : ((U t).comap (ιO.comp φ)).sections ⊗[O(f)] N₂) : (β t).symm z = ((α₂O t).trans (α₁O t).symm) z := rfl
  obtain ⟨φ₁₂, hφ₁₂⟩ := glueLinearEquiv_of_comap_standardCover hT hspan U hU (ιO.comp φ) β
    (fun t₁ t₂ x ↦ hcompatO (P₁ := N₁) (P₂ := N₂) α₁O α₂O h1O h2O t₁ t₂ x)
    (fun t₁ t₂ y ↦ by rw [hβ_symm, hβ_symm]; exact hcompatO (P₁ := N₂) (P₂ := N₁) α₂O α₁O h2O h1O t₁ t₂ y)
  let M := LaurentGluedModule f M₁ M₂ φ₁₂
  have := moduleFinite_laurentGluedModule hB f φ₁₂; have := projective_laurentGluedModule hB f φ₁₂
  have hM_rank : ∀ p : PrimeSpectrum B, Module.rankAtStalk M p = 1 :=
    rankAtStalk_laurentGluedModule_eq_one hB f φ₁₂ (fun p ↦ hM₁_rank p.toPrimeSpectrum) (fun p ↦ hM₂_rank p.toPrimeSpectrum)
  choose α hα using fun t : T ↦ laurentCut_triv_t U φ f α₁ α₂ φ₁₂ t (fun x ↦ hφ₁₂ t x)
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, hM_rank, α, fun t₁ t₂ m ↦ ?_⟩
  let V₁₂ := (U t₁).comap φ ⊓ (U t₂).comap φ; let B₁₂ := V₁₂.sections; let hB₁₂ := V₁₂.isAffinoidAlgebra
  let := hB₁₂.residueNormedCommRing; let := hB₁₂.residueNormedAlgebra
  have := hB₁₂.isUltrametricDist_residueNormedCommRing; have := hB₁₂.completeSpace_residueNormedCommRing
  let f₁₂ := V₁₂.toSections f
  apply TauCeti.LaurentCover.algebraMap_injective hB₁₂ f₁₂
  let eL0_12 : L(f₁₂) ≃ₐ[K] LaurentFraction (V₁₂.toSections ∘ (fun _ : Fin 1 ↦ f)) (V₁₂.toSections ∘ Fin.elim0) := Ideal.quotientEquivAlgOfEq K (by congr 1; funext x; exact Fin.elim0 x)
  let eG0_12 : G(f₁₂) ≃ₐ[K] LaurentFraction (V₁₂.toSections ∘ Fin.elim0) (V₁₂.toSections ∘ (fun _ : Fin 1 ↦ f)) := Ideal.quotientEquivAlgOfEq K (by congr 1; funext x; exact Fin.elim0 x)
  apply Prod.ext
  · apply eL0_12.injective; change eL0_12 (algebraMap B₁₂ (L(f₁₂)) _) = eL0_12 (algebraMap B₁₂ (L(f₁₂)) (_ * _)); rw [map_mul]
    exact laurentCut_overlap_check U g φ t₁ t₂ (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → B) α₁ hα₁ m.1.1 _ _ (hα t₁ m).1 (hα t₂ m).1
  · apply eG0_12.injective; change eG0_12 (algebraMap B₁₂ (G(f₁₂)) _) = eG0_12 (algebraMap B₁₂ (G(f₁₂)) (_ * _)); rw [map_mul]
    exact laurentCut_overlap_check U g φ t₁ t₂ (Fin.elim0 : Fin 0 → B) (fun _ : Fin 1 ↦ f) α₂ hα₂ m.1.2 _ _ (hα t₁ m).2 (hα t₂ m).2

theorem exists_rankOne_projective_of_standardCover_cocycle
    {T : Finset A} (hT : T.Nonempty) (hspan : Ideal.span (T : Set A) = ⊤)
    (U : T → AffinoidSubdomain K A)
    (hU : ∀ t x, x ∈ U t ↔ pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t)
    (g : ∀ t₁ t₂ : T, ((U t₁ ⊓ U t₂).sections)ˣ)
    (hg_cocycle : ∀ t₁ t₂ t₃ : T,
      Units.map (AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₂)).toMonoidHom (g t₁ t₂) *
        Units.map (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_right) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₂ ⊓ U t₃)).toMonoidHom (g t₂ t₃) =
      Units.map (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₃)).toMonoidHom (g t₁ t₃)) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module A M) (_ : Module.Finite A M) (_ : Module.Projective A M),
      (∀ p : PrimeSpectrum A, Module.rankAtStalk M p = 1) ∧
      ∃ α : ∀ t : T,
        letI : Algebra A (U t).sections := (U t).toSections.toRingHom.toAlgebra
        ((U t).sections ⊗[A] M) ≃ₗ[(U t).sections] (U t).sections,
        ∀ (t₁ t₂ : T) (m : M),
          AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁)
            (α t₁ (letI : Algebra A (U t₁).sections := (U t₁).toSections.toRingHom.toAlgebra; 1 ⊗ₜ[A] m)) =
          (g t₁ t₂ : (U t₁ ⊓ U t₂).sections) *
            AffinoidSubdomain.restrict (inf_le_right : U t₁ ⊓ U t₂ ≤ U t₂)
              (α t₂ (letI : Algebra A (U t₂).sections := (U t₂).toSections.toRingHom.toAlgebra; 1 ⊗ₜ[A] m)) := by
  obtain ⟨M, _, _, _, _, hM_rank, α₀, hα₀⟩ := laurent_standardCover_descent hA.out
    (hasCocycleModule_laurentCut hT hspan U hU g hg_cocycle)
    (hasCocycleModule_subsingleton U g) hspan (hasCocycleModule_leaf U hU g hg_cocycle)
  let e_t (t : T) : ((U t).comap (AlgHom.id K A)).sections ≃ₐ[K] (U t).sections :=
    AlgEquiv.ofAlgHom (AffinoidSubdomain.restrict (le_of_eq (U t).comap_id.symm))
      (AffinoidSubdomain.restrict (le_of_eq (U t).comap_id))
      ((U t).isAffinoidSubdomainMap.algHom_ext (U t).isAffinoidAlgebra (by ext a; simp))
      (((U t).comap (AlgHom.id K A)).isAffinoidSubdomainMap.algHom_ext ((U t).comap (AlgHom.id K A)).isAffinoidAlgebra (by ext a; simp))
  let α (t : T) : ((U t).sections ⊗[A] M) ≃ₗ[(U t).sections] (U t).sections :=
    let : Algebra ((U t).comap (AlgHom.id K A)).sections (U t).sections := (e_t t).toAlgHom.toRingHom.toAlgebra
    let : IsScalarTower A ((U t).comap (AlgHom.id K A)).sections (U t).sections :=
      IsScalarTower.of_algebraMap_eq fun a ↦ by change (U t).toSections a = e_t t (((U t).comap (AlgHom.id K A)).toSections a); simp [e_t]
    baseChangeTriv (α₀ t)
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, hM_rank, α, fun t₁ t₂ m ↦ ?_⟩
  let W₀ := (U t₁).comap (AlgHom.id K A) ⊓ (U t₂).comap (AlgHom.id K A); have hW₀ : W₀ = U t₁ ⊓ U t₂ := by simp [W₀]
  let e₁₂ : W₀.sections →ₐ[K] (U t₁ ⊓ U t₂).sections := AffinoidSubdomain.restrict (le_of_eq hW₀.symm)
  have he₁₂_1 : e₁₂.comp (AffinoidSubdomain.restrict inf_le_left) = (AffinoidSubdomain.restrict inf_le_left).comp (e_t t₁).toAlgHom :=
    ((U t₁).comap (AlgHom.id K A)).isAffinoidSubdomainMap.algHom_ext (U t₁ ⊓ U t₂).isAffinoidAlgebra (by ext a; simp [e₁₂, e_t])
  have he₁₂_2 : e₁₂.comp (AffinoidSubdomain.restrict inf_le_right) = (AffinoidSubdomain.restrict inf_le_right).comp (e_t t₂).toAlgHom :=
    ((U t₂).comap (AlgHom.id K A)).isAffinoidSubdomainMap.algHom_ext (U t₁ ⊓ U t₂).isAffinoidAlgebra (by ext a; simp [e₁₂, e_t])
  have he₁₂_g : e₁₂ (cocyclePullback U g (AlgHom.id K A) t₁ t₂ : W₀.sections) = (g t₁ t₂ : (U t₁ ⊓ U t₂).sections) := by
    have heq : e₁₂.comp ((AffinoidSubdomain.restrict (le_of_eq (AffinoidSubdomain.comap_inf (U t₁) (U t₂) (AlgHom.id K A)).symm)).comp
        ((U t₁ ⊓ U t₂).comapSections (AlgHom.id K A))) = AlgHom.id K (U t₁ ⊓ U t₂).sections :=
      (U t₁ ⊓ U t₂).isAffinoidSubdomainMap.algHom_ext (U t₁ ⊓ U t₂).isAffinoidAlgebra (by
        ext a; simp only [AlgHom.comp_apply, AlgHom.id_apply, AffinoidSubdomain.comapSections_toSections, AffinoidSubdomain.restrict_toSections]
        exact AffinoidSubdomain.restrict_toSections (le_of_eq hW₀.symm) a)
    exact AlgHom.congr_fun heq (g t₁ t₂ : (U t₁ ⊓ U t₂).sections)
  have hα_val (t : T) : α t (1 ⊗ₜ[A] m) = e_t t (α₀ t (1 ⊗ₜ[A] m)) := by
    let : Algebra ((U t).comap (AlgHom.id K A)).sections (U t).sections := (e_t t).toAlgHom.toRingHom.toAlgebra
    let : IsScalarTower A ((U t).comap (AlgHom.id K A)).sections (U t).sections :=
      IsScalarTower.of_algebraMap_eq fun a ↦ by change (U t).toSections a = e_t t (((U t).comap (AlgHom.id K A)).toSections a); simp [e_t]
    have hb := baseChangeTriv_rTensor (R := A) (S := ((U t).comap (AlgHom.id K A)).sections) (S' := (U t).sections) (α₀ t) (1 ⊗ₜ[A] m)
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at hb; exact hb
  rw [hα_val t₁, hα_val t₂, ← AlgEquiv.coe_toAlgHom (e_t t₁), ← AlgEquiv.coe_toAlgHom (e_t t₂),
    ← AlgHom.comp_apply, ← he₁₂_1, ← AlgHom.comp_apply, ← he₁₂_2, AlgHom.comp_apply, AlgHom.comp_apply, ← he₁₂_g, ← map_mul]
  exact congrArg e₁₂ (hα₀ t₁ t₂ m)

end Descent
end Lib.AlgebraicGeometry.Degeneration
