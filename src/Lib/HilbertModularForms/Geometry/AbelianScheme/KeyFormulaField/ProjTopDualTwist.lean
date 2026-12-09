module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.ProjHomModule
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.ProjTopDualBase
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.FiniteCover
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TopDual
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus

/-!
# Top-Degree Serre Duality for Twisting Sheaves on `ℙ^d_L` (`d ≥ 1`)

Proves `projTopDualMap_bijective_twistingSheaf`: on `ℙ^{n+1}_L` over an infinite field `L`,
`projTopDualMap L n (𝒪(m))` is an `L`-linear bijection for every `m : ℤ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

abbrev projSpace (L : Type) [Field L] (n : ℕ) : Scheme.{0} :=
  Proj (homogeneousSubmodule L (Fin (n + 2) → L))

attribute [local instance] baseHomModule

private lemma eq_zero_of_whiskerRight_dual {X : Scheme.{0}} {A B : X.Modules}
    (C : InvertibleSheaf X) (φ : A ⟶ B) (h0 : φ ▷ C.dual.obj = 0) : φ = 0 := by
  let E := InvertibleSheaf.tensorRightDualEquivalence C
  refine E.functor.map_injective ?_
  rw [E.functor.map_zero, InvertibleSheaf.tensorRightDualEquivalence_functor]
  exact h0

private lemma mono_of_whiskerRight_dual {X : Scheme.{0}} {A B : X.Modules}
    (C : InvertibleSheaf X) (φ : A ⟶ B) (hm : Mono (φ ▷ C.dual.obj)) : Mono φ := by
  let E := InvertibleSheaf.tensorRightDualEquivalence C
  refine E.functor.mono_of_mono_map ?_
  rw [InvertibleSheaf.tensorRightDualEquivalence_functor]
  exact hm

private lemma isIso_restrict_of_whiskerRight {X : Scheme.{0}} {A B : X.Modules}
    (C : InvertibleSheaf X) (φ : A ⟶ B) (W : X.Opens)
    (hiso : IsIso ((Scheme.Modules.restrictFunctor W.ι).map (φ ▷ C.obj))) :
    IsIso ((Scheme.Modules.restrictFunctor W.ι).map φ) := by
  let P := Scheme.Modules.pullback W.ι
  let eIso := Scheme.Modules.restrictFunctorIsoPullback W.ι
  have hisoP : IsIso (P.map (φ ▷ C.obj)) :=
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (Arrow.isoMk (eIso.app _) (eIso.app _) (eIso.hom.naturality _).symm)).mp hiso
  have hδ : IsIso (P.map φ ▷ P.obj C.obj) := by
    have hnat := Functor.OplaxMonoidal.δ_natural_left P φ C.obj
    have := Scheme.Modules.isIso_pullback_δ W.ι A C.obj
    have := Scheme.Modules.isIso_pullback_δ W.ι B C.obj
    have heq : inv (Functor.OplaxMonoidal.δ P A C.obj) ≫ P.map (φ ▷ C.obj) ≫
        Functor.OplaxMonoidal.δ P B C.obj = P.map φ ▷ P.obj C.obj := by
      rw [← hnat, IsIso.inv_hom_id_assoc]
    rw [← heq]; infer_instance
  let CW : InvertibleSheaf W.toScheme := (InvertibleSheaf.pullback W.ι).obj C
  let E := InvertibleSheaf.tensorRightDualEquivalence CW
  have hE : IsIso (E.inverse.map (P.map φ)) := by
    rw [InvertibleSheaf.tensorRightDualEquivalence_inverse]; exact hδ
  have : IsIso (P.map φ) := isIso_of_reflects_iso (P.map φ) E.inverse
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (Arrow.isoMk (eIso.app _) (eIso.app _) (eIso.hom.naturality φ).symm)).mpr this

private def twistNegIsoDualFin {L : Type} [Field L] (n : ℕ) (m : ℤ) :
    Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-m) ≅
      (InvertibleSheaf.dual (X := projSpace L n)
        ⟨Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) m, inferInstance⟩).obj := by
  let Om : InvertibleSheaf (projSpace L n) := ⟨Proj.twistingSheaf _ m, inferInstance⟩
  let OmDual : InvertibleSheaf (projSpace L n) := ⟨Proj.twistingSheaf _ (-m), inferInstance⟩
  have hp := Proj.lineBundleClass_twistingSheaf_eq_zpow (_root_.SymmetricAlgebra.ι L (Fin (n + 2) → L))
    (ι_mem_homogeneousSubmodule L _) (iSup_basicOpen_ι_eq_top L _ id (by simp))
  have hcls : LineBundleClass.mk OmDual = LineBundleClass.mk (InvertibleSheaf.dual Om) := by
    rw [← LineBundleClass.inv_mk]; exact (hp (-m)).trans (by rw [zpow_neg, ← hp m])
  exact (LineBundleClass.mk_eq_mk_iff.mp hcls).some

private lemma whiskerRight_dual_eq_conjugate {L : Type} [Field L] (n : ℕ) {m k : ℤ}
    (φ : Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) m ⟶
      Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) k) :
    φ ▷ (InvertibleSheaf.dual (X := projSpace L n)
        ⟨Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) m, inferInstance⟩).obj =
    (Proj.twistingSheaf _ m ◁ (twistNegIsoDualFin n m).inv) ≫
      (φ ▷ Proj.twistingSheaf _ (-m)) ≫
      (Proj.twistingSheaf _ k ◁ (twistNegIsoDualFin n m).hom) := by
  rw [whisker_exchange_assoc, ← whiskerLeft_comp, (twistNegIsoDualFin n m).inv_hom_id,
    whiskerLeft_id, Category.comp_id]

private lemma twistConjugate_cancel {L : Type} [Field L] (n : ℕ) {m k : ℤ}
    (φ : Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) m ⟶
      Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) k) :
    (twistLeftIso (L := L) n m).inv ≫
      ((twistLeftIso (L := L) n m).hom ≫ (φ ▷ Proj.twistingSheaf _ (-m)) ≫
        (twistRightIso (L := L) n k m).hom) ≫
      (twistRightIso (L := L) n k m).inv = φ ▷ Proj.twistingSheaf _ (-m) := by
  rw [← Category.assoc _ _ (twistRightIso (L := L) n k m).inv,
    Iso.inv_hom_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma eq_zero_of_twist_eq_zero {L : Type} [Field L] (n : ℕ) {m k : ℤ}
    (φ : Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) m ⟶
      Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) k)
    (hzero : (twistLeftIso (L := L) n m).hom ≫
      (φ ▷ Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-m)) ≫
        (twistRightIso (L := L) n k m).hom = 0) : φ = 0 := by
  have hg : φ ▷ Proj.twistingSheaf _ (-m) = 0 := by
    rw [← twistConjugate_cancel n φ, hzero, zero_comp, comp_zero]
  refine eq_zero_of_whiskerRight_dual ⟨Proj.twistingSheaf _ m, inferInstance⟩ φ ?_
  rw [whiskerRight_dual_eq_conjugate n φ, hg, zero_comp, comp_zero]

private lemma mono_of_twist_mono {L : Type} [Field L] (n : ℕ) {m k : ℤ}
    (φ : Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) m ⟶
      Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) k)
    (hmono : Mono ((twistLeftIso (L := L) n m).hom ≫
      (φ ▷ Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-m)) ≫
        (twistRightIso (L := L) n k m).hom)) : Mono φ := by
  have hg : Mono (φ ▷ Proj.twistingSheaf _ (-m)) := by
    have := hmono; rw [← twistConjugate_cancel n φ]; infer_instance
  refine mono_of_whiskerRight_dual ⟨Proj.twistingSheaf _ m, inferInstance⟩ φ ?_
  rw [whiskerRight_dual_eq_conjugate n φ]; infer_instance

private lemma isIso_restrict_of_twist_isIso {L : Type} [Field L] (n : ℕ) {m k : ℤ}
    (φ : Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) m ⟶
      Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) k)
    (W₁ : (projSpace L n).Opens)
    (hiso : IsIso ((Scheme.Modules.restrictFunctor W₁.ι).map
      ((twistLeftIso (L := L) n m).hom ≫ (φ ▷ Proj.twistingSheaf _ (-m)) ≫
        (twistRightIso (L := L) n k m).hom))) :
    IsIso ((Scheme.Modules.restrictFunctor W₁.ι).map φ) := by
  have h1 : IsIso ((Scheme.Modules.restrictFunctor W₁.ι).map (φ ▷ Proj.twistingSheaf _ (-m))) := by
    have hcomp := congrArg (Scheme.Modules.restrictFunctor W₁.ι).map (twistConjugate_cancel n φ)
    rw [Functor.map_comp, Functor.map_comp] at hcomp
    have := hiso; rw [← hcomp]; infer_instance
  exact isIso_restrict_of_whiskerRight ⟨Proj.twistingSheaf _ (-m), inferInstance⟩ φ W₁ h1

private lemma subsingleton_cokernel_of_nonvanishing_section {L : Type} [Field L] [Infinite L]
    (n : ℕ) {m : ℤ} {j : ℕ}
    (φ : Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) m ⟶
      Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-((n + 2 : ℕ) : ℤ)))
    (Q : homogeneousSubmodule L (Fin (n + 2) → L) j)
    (hQ0 : (Q : SymmetricAlgebra L (Fin (n + 2) → L)) ≠ 0)
    (hIsoW₁ : IsIso ((Scheme.Modules.restrictFunctor
      (Proj.basicOpen (homogeneousSubmodule L (Fin (n + 2) → L))
        (Q : SymmetricAlgebra L (Fin (n + 2) → L))).ι).map φ)) :
    Subsingleton (Cohomology (cokernel φ) (n + 1)) := by
  let 𝒜 := homogeneousSubmodule L (Fin (n + 2) → L)
  let P := Proj 𝒜
  let W₁ : P.Opens := Proj.basicOpen 𝒜 (Q : SymmetricAlgebra L _)
  obtain ⟨a, i₀, _, hcov⟩ := basicOpen_sup_hyperplanes_eq_top n j Q hQ0
  let ι : Type := {i : Fin (n + 2) // i ≠ i₀}
  have : Nonempty ι := ⟨⟨i₀.succAbove 0, Fin.succAbove_ne i₀ 0⟩⟩
  let U : ι → P.Opens := fun i ↦ Proj.basicOpen 𝒜 (a i₀ • projCoord i.1 - a i.1 • projCoord i₀)
  let W₂ : P.Opens := (Finset.univ : Finset ι).sup U
  have hW₁W₂ : W₁ ⊔ W₂ = ⊤ := by
    dsimp only [W₁, W₂, U]; rw [Finset.sup_univ_eq_iSup]; exact hcov
  have : P.IsSeparated := inferInstanceAs (Proj 𝒜).IsSeparated
  have : IsAffineHom (pullback.diagonal (terminal.from P)) := inferInstance
  have : (cokernel φ).IsQuasicoherent := inferInstance
  have hU_aff : ∀ i ∈ (Finset.univ : Finset ι), IsAffineOpen (U i) := fun i _ ↦
    Proj.isAffineOpen_basicOpen 𝒜 _ (sub_mem (Submodule.smul_mem _ _ (projCoord_mem _))
      (Submodule.smul_mem _ _ (projCoord_mem _))) one_pos
  have hW₂_van : Subsingleton (cohomologyOn (cokernel φ) (n + 1) W₂) :=
    subsingleton_cohomologyOn_sup_of_card_le (cokernel φ) Finset.univ_nonempty U
      (fun t ht ht' k ↦ subsingleton_cohomologyOn_succ_of_isAffineOpen (cokernel φ)
        (by rw [Finset.inf_eq_iInf]
            exact IsAffineOpen.biInf _ t.finite_toSet ht' fun j hj ↦ hU_aff j (ht hj)) k)
      (n + 1) (by simp [ι, Fintype.card_subtype_compl])
  have hW₁_van : Subsingleton (cohomologyOn (cokernel φ) (n + 1) W₁) :=
    subsingleton_cohomologyOn_of_isIso_restrict φ W₁ hIsoW₁ W₁ le_rfl (n + 1)
  have hInter_van : Subsingleton (cohomologyOn (cokernel φ) n (W₁ ⊓ W₂)) :=
    subsingleton_cohomologyOn_of_isIso_restrict φ W₁ hIsoW₁ (W₁ ⊓ W₂) inf_le_left n
  exact subsingleton_cohomology_succ (cokernel φ) hW₁W₂ n hInter_van hW₁_van hW₂_van

private lemma isIso_restrict_of_opens_eq {X : Scheme.{0}} {A B : X.Modules}
    (φ : A ⟶ B) {W₁ W₂ : X.Opens} (hW : W₁ = W₂)
    (h1 : IsIso ((Scheme.Modules.restrictFunctor W₁.ι).map φ)) :
    IsIso ((Scheme.Modules.restrictFunctor W₂.ι).map φ) := by
  subst hW; exact h1

private lemma inj_step_of_eq (L : Type) [Field L] [Infinite L] (n : ℕ) (m : ℤ) (j : ℕ)
    (φ : Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) m ⟶
      Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-((n + 2 : ℕ) : ℤ)))
    (hφ : projTopDualMap L n (Proj.twistingSheaf _ m) φ = 0)
    (ψ : 𝟙_ (projSpace L n).Modules ⟶
      Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (j : ℤ))
    (eJ : Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (j : ℤ) ≅
      Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-((n + 2 : ℕ) : ℤ) - m))
    (hψ_eq : (twistLeftIso (L := L) n m).hom ≫
      (φ ▷ Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-m)) ≫
      (twistRightIso (L := L) n (-((n + 2 : ℕ) : ℤ)) m).hom = ψ ≫ eJ.hom)
    (hnz : φ ≠ 0) : False := by
  let b := Pi.basisFun L (Fin (n + 2))
  let s : Γ(Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (j : ℤ), ⊤) :=
    ψ.app ⊤ (1 : Γ(projSpace L n, ⊤))
  have hψ_app : ∀ (U : (projSpace L n).Opens) (r : Γ(projSpace L n, U)),
      ψ.app U r = r • (Proj.twistingSheaf _ (j : ℤ)).presheaf.map U.leTop.op s := fun U r ↦ by
    let oneP : Γ(𝟙_ (projSpace L n).Modules, ⊤) := (1 : Γ(projSpace L n, ⊤))
    let oneU : Γ(𝟙_ (projSpace L n).Modules, U) :=
      (𝟙_ (projSpace L n).Modules : (projSpace L n).Modules).presheaf.map U.leTop.op oneP
    have h1 : (r : Γ(𝟙_ (projSpace L n).Modules, U)) = r • oneU :=
      (mul_one r).symm.trans (congrArg (r * ·)
        (map_one ((projSpace L n).presheaf.map U.leTop.op).hom).symm)
    conv_lhs => rw [h1, ψ.app_smul]
    exact congrArg (r • ·) (ψ.naturality_apply U.leTop oneP)
  have hs_nz : s ≠ 0 := fun hs0 ↦ hnz <| eq_zero_of_twist_eq_zero n φ <| by
    have hψ0 : ψ = 0 := Scheme.Modules.hom_ext _ _ fun U ↦ AddCommGrpCat.hom_ext <|
      AddMonoidHom.ext fun r ↦ by
        let r' : Γ(projSpace L n, U) := r
        have hr := hψ_app U r'
        rw [hs0, map_zero, smul_zero] at hr
        exact hr
    rw [hψ_eq, hψ0, zero_comp]
  obtain ⟨hmonoψ, hIsoW₁ψ⟩ := mono_of_nonvanishing_to_twisting n j s hs_nz ψ hψ_app
  have hmono : Mono φ := mono_of_twist_mono n φ (by
    have := hmonoψ; rw [hψ_eq]; infer_instance)
  obtain ⟨Q, hQs⟩ := (homogeneousSubmoduleLinearEquivTwistingSheafTop j b).surjective s
  rw [homogeneousSubmoduleLinearEquivTwistingSheafTop_apply] at hQs
  have hQ0 : (Q : SymmetricAlgebra L (Fin (n + 2) → L)) ≠ 0 := fun h ↦ hs_nz <| by
    rw [← hQs, show Q = 0 from Subtype.ext h, map_zero]
  have hW₁_eq : (twistingSheafInv (L := L) (d := n + 1) (j : ℤ)).obj.nonvanishingLocus s =
      Proj.basicOpen (homogeneousSubmodule L (Fin (n + 2) → L)) (Q : SymmetricAlgebra L _) := by
    dsimp only [twistingSheafInv]; rw [← hQs]
    exact Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (_root_.SymmetricAlgebra.ι L _) (ι_mem_homogeneousSubmodule L _)
      (iSup_basicOpen_ι_eq_top L _ id (by simp)) j Q
  have hIsoQψ := isIso_restrict_of_opens_eq ψ hW₁_eq hIsoW₁ψ
  have hIsoQ := isIso_restrict_of_twist_isIso n φ
    (Proj.basicOpen (homogeneousSubmodule L (Fin (n + 2) → L)) (Q : SymmetricAlgebra L _))
    (by rw [hψ_eq, Functor.map_comp]; have := hIsoQψ; infer_instance)
  have hCok := subsingleton_cokernel_of_nonvanishing_section n φ Q hQ0 hIsoQ
  have hsurj : Function.Surjective (cohomologyMap φ (n + 1)) := fun y ↦
    ((exact_cohomologyMap_cohomologyMap (TauCeti.cokernelSequence_shortExact φ) (n + 1)) y).mp
      (@Subsingleton.elim _ hCok _ 0)
  obtain ⟨x, hx⟩ := hsurj ((projTopTrace L n).symm (1 : L))
  have h10 : (projTopDualMap L n (Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) m) φ) x =
      (1 : L) := by
    dsimp only [projTopDualMap, dualMapOfTrace, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    rw [cohomologyMapBaseLinear_apply, cohomologyFunctor_map]
    change projTopTrace L n (cohomologyMap φ (n + 1) x) = 1
    rw [hx, LinearEquiv.apply_symm_apply]
  rw [hφ, LinearMap.zero_apply] at h10
  exact zero_ne_one h10

private lemma projTopDualMap_injective_twistingSheaf_le (L : Type) [Field L] [Infinite L]
    (n : ℕ) (m : ℤ) (j : ℕ) (hj : (j : ℤ) = -((n + 2 : ℕ) : ℤ) - m) :
    Function.Injective (projTopDualMap L n
      (Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) m)) := by
  refine (injective_iff_map_eq_zero _).mpr fun φ hφ ↦ ?_
  by_contra hnz
  let eJ := eqToIso (congrArg (Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L))) hj.symm)
  let ψ : 𝟙_ (projSpace L n).Modules ⟶
      Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (j : ℤ) :=
    (twistLeftIso (L := L) n m).hom ≫
      (φ ▷ Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-m)) ≫
      (twistRightIso (L := L) n (-((n + 2 : ℕ) : ℤ)) m).hom ≫ eJ.hom
  exact inj_step_of_eq L n m j φ hφ ψ eJ.symm (by simp [ψ, Category.assoc]) hnz

/-- `projTopDualMap` is bijective for every twisting sheaf `𝒪(m)` on `ℙ^{n+1}_L`. -/
theorem projTopDualMap_bijective_twistingSheaf (L : Type) [Field L] [Infinite L] (n : ℕ) (m : ℤ) :
    Function.Bijective (projTopDualMap L n
      (Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) m)) := by
  let 𝒜 := homogeneousSubmodule L (Fin (n + 2) → L)
  let b := Pi.basisFun L (Fin (n + 2))
  let ω := Proj.twistingSheaf 𝒜 (-((n + 2 : ℕ) : ℤ))
  rcases lt_or_ge (-((n + 2 : ℕ) : ℤ)) m with hm | hm
  · have : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) :=
      b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt
        (by simpa [Fintype.card_fin] using hm) (Nat.succ_pos n)
    have hsec0 : Subsingleton Γ(Proj.twistingSheaf 𝒜 (-((n + 2 : ℕ) : ℤ) - m), ⊤) :=
      ⟨fun s t ↦ (twistingSheaf_top_eq_zero_of_neg (show -((n + 2 : ℕ) : ℤ) - m < 0 by omega) b s).trans
        (twistingSheaf_top_eq_zero_of_neg (show -((n + 2 : ℕ) : ℤ) - m < 0 by omega) b t).symm⟩
    have : Subsingleton (Proj.twistingSheaf 𝒜 m ⟶ ω) :=
      (twistHomLinearEquiv (L := L) n m (-((n + 2 : ℕ) : ℤ))).injective.subsingleton
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -((n + 2 : ℕ) : ℤ) - m :=
      ⟨(-((n + 2 : ℕ) : ℤ) - m).toNat, Int.toNat_of_nonneg (by omega)⟩
    let eTwist : Proj.twistingSheaf 𝒜 (-((n + 2 : ℕ) : ℤ) - m) ≅ Proj.twistingSheaf 𝒜 (j : ℤ) :=
      eqToIso (congrArg (Proj.twistingSheaf 𝒜) hj.symm)
    let eTwistTop : Γ(Proj.twistingSheaf 𝒜 (-((n + 2 : ℕ) : ℤ) - m), ⊤) ≃ₗ[L]
        Γ(Proj.twistingSheaf 𝒜 (j : ℤ), ⊤) :=
      { toFun := eTwist.hom.app ⊤, invFun := eTwist.inv.app ⊤, map_add' := map_add _
        map_smul' r x := by rw [RingHom.id_apply, base_smul_globalSections, base_smul_globalSections, eTwist.hom.app_smul]
        left_inv x := by rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, eTwist.hom_inv_id, Hom.id_app, ConcreteCategory.id_apply]
        right_inv x := by rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, eTwist.inv_hom_id, Hom.id_app, ConcreteCategory.id_apply] }
    have hEqvHom : (Proj.twistingSheaf 𝒜 m ⟶ ω) ≃ₗ[L] 𝒜 j :=
      (twistHomLinearEquiv (L := L) n m (-((n + 2 : ℕ) : ℤ))).trans
        (eTwistTop.trans (homogeneousSubmoduleLinearEquivTwistingSheafTop j b).symm)
    obtain ⟨hCoh⟩ := b.nonempty_linearEquiv_cohomology_top_twistingSheaf_dual m
      (n := n) (j := j) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin, hj]; ring)
    have : Module.Finite L (𝒜 j) := inferInstance
    have : Module.Finite L (Proj.twistingSheaf 𝒜 m ⟶ ω) := Module.Finite.equiv hEqvHom.symm
    have hfin_dom : Module.finrank L (Proj.twistingSheaf 𝒜 m ⟶ ω) = Module.finrank L (𝒜 j) :=
      hEqvHom.finrank_eq
    have hfin_cod : Module.finrank L (Module.Dual L (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1))) =
        Module.finrank L (𝒜 j) := by
      have h1 : Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1) ≃ₗ[L] Module.Dual L (𝒜 j) := hCoh
      rw [Subspace.dual_finrank_eq, h1.finrank_eq, Subspace.dual_finrank_eq]
    have hinj := projTopDualMap_injective_twistingSheaf_le L n m j hj
    have : Module.Finite L (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) :=
      Module.Finite.equiv hCoh.symm
    exact ⟨hinj, ((projTopDualMap L n (Proj.twistingSheaf 𝒜 m)).injective_iff_surjective_of_finrank_eq_finrank
      (hfin_dom.trans hfin_cod.symm)).mp hinj⟩

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
