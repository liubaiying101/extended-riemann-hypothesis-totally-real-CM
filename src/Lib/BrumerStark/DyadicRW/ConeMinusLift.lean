module

public import Lib.BrumerStark.DyadicRW.ConeExactIncl
public import Lib.BrumerStark.DyadicRW.ConeMinusAux
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.DyadicRW.ConeExact
import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.GroupCohomology.SplittingModule

/-!
# Lifting `(1 + c)`-Torsion through `coneProj` over `ℤ_2[G]`
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Pointwise AdicCompletionExtension AdeleGaloisAction

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section MinusExactness

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- Lifting step of `coneIncl_minus_injective`: a `(1 + c)`-torsion element of
`ℤ_2[G] ⊗ X_{H,S}` lifts to a `(1 + c)`-torsion element of `ℤ_2[G] ⊗ DyadicCone`, provided some
place above `S` is fixed by `c`. -/
theorem coneMinus_exists_lift (S T : Finset (HeightOneSpectrum (𝓞 F))) (C : DyadicPlaceChoice F H)
    (hfix : ∃ p : PlacesAbove F H ∅ S, cmConjAut F H • p = p)
    (z : MonoidAlgebra ℤ_[2] (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)] degreeZeroPlacesModule F H ∅ S)
    (huz : (MonoidAlgebra.single (1 : GalG F H) (1 : ℤ_[2]) +
      MonoidAlgebra.single (cmConjAut F H) (1 : ℤ_[2])) • z = 0) :
    ∃ y' : MonoidAlgebra ℤ_[2] (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)] DyadicCone F H S T C,
      (coneProj F H S T C).baseChange (MonoidAlgebra ℤ_[2] (GalG F H)) y' = z ∧
      (MonoidAlgebra.single (1 : GalG F H) (1 : ℤ_[2]) +
        MonoidAlgebra.single (cmConjAut F H) (1 : ℤ_[2])) • y' = 0 := by
  classical
  have : Module.Flat ℤ ℤ_[2] := coneMinus_flat_int_padicInt2
  let G := GalG F H
  let c := cmConjAut F H
  let A := MonoidAlgebra ℤ G
  let A₂ := MonoidAlgebra ℤ_[2] G
  let u : A₂ := MonoidAlgebra.single (1 : G) (1 : ℤ_[2]) + MonoidAlgebra.single c (1 : ℤ_[2])
  let g := coneProj F H S T C
  let g₂ := g.baseChange A₂
  let eX := coneMinus_intTensorEquiv G (degreeZeroPlacesModule F H ∅ S)
  change u • z = 0 at huz
  show ∃ y' : A₂ ⊗[A] DyadicCone F H S T C, g₂ y' = z ∧ u • y' = 0
  let P := PlacesAbove F H ∅ S
  let inclX : degreeZeroPlacesModule F H ∅ S →ₗ[A] placeLatticeModule F H ∅ S :=
    repHomAsLinear (Rep.ofHom (TauCeti.augmentationSubrepresentation ℤ G P).subtype)
  have hinclX_inj : Function.Injective inclX := by
    intro x₁ x₂ h
    apply (TauCeti.augmentationSubrepresentation ℤ G P).toRepresentation.asModuleEquiv.injective
    apply Subtype.ext
    have h' := congrArg (Representation.ofMulAction ℤ G P).asModuleEquiv h
    dsimp only [inclX] at h'
    erw [repHomAsLinear_apply, repHomAsLinear_apply] at h'
    exact (congrFun (Subrepresentation.coe_subtype _) _).symm.trans
      (h'.trans (congrFun (Subrepresentation.coe_subtype _) _))
  let eY : placeLatticeModule F H ∅ S ≃ₗ[ℤ] (P →₀ ℤ) :=
    ((Representation.ofMulAction ℤ G P).asModuleEquiv :
        placeLatticeModule F H ∅ S ≃ₗ[ℤ] MonoidAlgebra ℤ P).trans
      (MonoidAlgebra.coeffLinearEquiv ℤ)
  let toP : (A₂ ⊗[A] degreeZeroPlacesModule F H ∅ S) →ₗ[ℤ] (P →₀ ℤ_[2]) :=
    (coneMinus_finsuppPadicEquiv P).toLinearMap ∘ₗ (eY.rTensor ℤ_[2]).toLinearMap ∘ₗ
      ((inclX.restrictScalars ℤ).rTensor ℤ_[2]) ∘ₗ eX.toLinearMap
  have htoP_inj : Function.Injective toP :=
    (coneMinus_finsuppPadicEquiv P).injective.comp <|
      (eY.rTensor ℤ_[2]).injective.comp <|
        (Module.Flat.rTensor_preserves_injective_linearMap
          (inclX.restrictScalars ℤ) hinclX_inj).comp eX.injective
  let z_fun : P →₀ ℤ_[2] := toP z
  have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right (cmConjAut_mul_self F H)
  have heY_c (y₀ : placeLatticeModule F H ∅ S) (p : P) :
      eY (MonoidAlgebra.single c (1 : ℤ) • y₀) p = eY y₀ (c • p) := by
    have hact : eY (MonoidAlgebra.single c (1 : ℤ) • y₀) =
        (Representation.ofMulAction ℤ G P c ((Representation.ofMulAction ℤ G P).asModuleEquiv y₀)).coeff := by
      change (MonoidAlgebra.coeffLinearEquiv ℤ)
        ((Representation.ofMulAction ℤ G P).asModuleEquiv (MonoidAlgebra.single c (1 : ℤ) • y₀)) = _
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul]; rfl
    rw [hact]
    have hcoeff : ∀ f : MonoidAlgebra ℤ P,
        (Representation.ofMulAction ℤ G P c f).coeff p = f.coeff (c • p) := by
      intro f; induction f using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | single q r =>
        have hs : MonoidAlgebra.single q r = r • MonoidAlgebra.single q (1 : ℤ) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hs, map_smul, Representation.ofMulAction_single]
        change (r • MonoidAlgebra.single (c • q) (1 : ℤ)).coeff p =
          (r • MonoidAlgebra.single q (1 : ℤ)).coeff (c • p)
        erw [Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
        split_ifs with h₁ h₂ h₂
        · rfl
        · exfalso; apply h₂; rw [← h₁, ← mul_smul, cmConjAut_mul_self F H, one_smul]
        · exfalso; apply h₁; rw [h₂, ← mul_smul, cmConjAut_mul_self F H, one_smul]
        · rfl
    exact hcoeff _
  have htoP_c (w : A₂ ⊗[A] degreeZeroPlacesModule F H ∅ S) (p : P) :
      toP (MonoidAlgebra.single c (1 : ℤ_[2]) • w) p = toP w (c • p) := by
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ h₁ h₂ => simp only [smul_add, map_add, Finsupp.add_apply, h₁, h₂]
    | tmul r d =>
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add r₁ r₂ h₁ h₂ =>
        simp only [TensorProduct.add_tmul, smul_add, map_add, Finsupp.add_apply, h₁, h₂]
      | single γ a =>
        have hsm : MonoidAlgebra.single c (1 : ℤ_[2]) • (MonoidAlgebra.single γ a ⊗ₜ[A] d) =
            MonoidAlgebra.single (c * γ) a ⊗ₜ[A] d := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, MonoidAlgebra.single_mul_single, one_mul]
        rw [hsm]
        simp only [toP, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        change coneMinus_finsuppPadicEquiv P ((eY.toLinearMap.rTensor ℤ_[2])
          (((inclX.restrictScalars ℤ).rTensor ℤ_[2]) (eX ((MonoidAlgebra.single (c * γ) a) ⊗ₜ[A] d)))) p =
          coneMinus_finsuppPadicEquiv P ((eY.toLinearMap.rTensor ℤ_[2])
            (((inclX.restrictScalars ℤ).rTensor ℤ_[2]) (eX ((MonoidAlgebra.single γ a) ⊗ₜ[A] d)))) (c • p)
        rw [coneMinus_intTensorEquiv_tmul, coneMinus_intTensorEquiv_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
        dsimp only [coneMinus_finsuppPadicEquiv, LinearEquiv.coe_mk]
        erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_apply, LinearMap.coe_restrictScalars,
          LinearEquiv.coe_toLinearMap]
        rw [show (c * γ : G) = c * γ from rfl, ← mul_one (1 : ℤ),
          ← MonoidAlgebra.single_mul_single c γ (1 : ℤ) (1 : ℤ), mul_one, mul_smul,
          map_smul inclX, heY_c]
  have hc_z (p : P) : z_fun p + z_fun (c • p) = 0 := by
    have h1 : toP (MonoidAlgebra.single (1 : G) (1 : ℤ_[2]) • z) = toP z := by
      rw [← MonoidAlgebra.one_def, one_smul]
    have h0 : toP (u • z) = 0 := by rw [huz, map_zero]
    have hadd : u • z = MonoidAlgebra.single (1 : G) (1 : ℤ_[2]) • z +
        MonoidAlgebra.single c (1 : ℤ_[2]) • z := by
      change (MonoidAlgebra.single (1 : G) (1 : ℤ_[2]) + MonoidAlgebra.single c (1 : ℤ_[2])) • z = _
      rw [add_smul]
    have hp := congrArg (fun f : P →₀ ℤ_[2] ↦ f p) h0
    rw [hadd, map_add, h1, Finsupp.add_apply, htoP_c, Finsupp.zero_apply] at hp
    exact hp
  let rOrb : P → P → Prop := fun p₁ p₂ ↦ p₁ = p₂ ∨ p₁ = c • p₂
  have hr_eqv : Equivalence rOrb :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro p₁ p₂ (rfl | rfl); · exact Or.inl rfl
        · exact Or.inr (by rw [← mul_smul, cmConjAut_mul_self F H, one_smul])
      trans := by
        rintro p₁ p₂ p₃ (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (by rw [← mul_smul, cmConjAut_mul_self F H, one_smul]) }
  let S_orb := Quotient.mk ⟨rOrb, hr_eqv⟩ '' (z_fun.support : Set P)
  let SQ : Finset (Quotient ⟨rOrb, hr_eqv⟩) := z_fun.support.image (Quotient.mk ⟨rOrb, hr_eqv⟩)
  obtain ⟨p₀, hp₀⟩ := hfix
  have hdiff_mem (w : P) :
      (MonoidAlgebra.single w (1 : ℤ) - MonoidAlgebra.single p₀ (1 : ℤ)) ∈
        TauCeti.augmentationSubrepresentation ℤ G P := by
    rw [TauCeti.mem_augmentationSubrepresentation_iff, map_sub]
    simp
  let diffX (w : P) : degreeZeroPlacesModule F H ∅ S :=
    (TauCeti.augmentationSubrepresentation ℤ G P).toRepresentation.asModuleEquiv.symm
      ⟨MonoidAlgebra.single w (1 : ℤ) - MonoidAlgebra.single p₀ (1 : ℤ), hdiff_mem w⟩
  have hg_surj : Function.Surjective g := coneProj_surjective F H S T C
  let yPre (q : Quotient ⟨rOrb, hr_eqv⟩) : DyadicCone F H S T C :=
    (hg_surj (diffX (Quotient.out q))).choose
  let y'Elem (q : Quotient ⟨rOrb, hr_eqv⟩) : DyadicCone F H S T C :=
    (MonoidAlgebra.single (1 : G) (1 : ℤ) - MonoidAlgebra.single c (1 : ℤ)) • yPre q
  let y' : A₂ ⊗[A] DyadicCone F H S T C :=
    ∑ q ∈ SQ, (MonoidAlgebra.single (1 : G) (z_fun (Quotient.out q))) ⊗ₜ[A] y'Elem q
  refine ⟨y', htoP_inj ?_, ?_⟩
  · refine Finsupp.ext fun p ↦ ?_
    have hterm (q : Quotient ⟨rOrb, hr_eqv⟩) :
        toP (g₂ ((MonoidAlgebra.single (1 : G) (z_fun (Quotient.out q))) ⊗ₜ[A] y'Elem q)) p =
          z_fun (Quotient.out q) *
            ((if Quotient.out q = p then (1 : ℤ_[2]) else 0) -
              if c • Quotient.out q = p then 1 else 0) := by
      have hg_eq : g (y'Elem q) =
          (MonoidAlgebra.single (1 : G) (1 : ℤ) - MonoidAlgebra.single c (1 : ℤ)) •
            diffX (Quotient.out q) := by
        dsimp only [y'Elem]
        rw [map_smul, (hg_surj (diffX (Quotient.out q))).choose_spec]
      have he_term : toP (g₂ ((MonoidAlgebra.single (1 : G) (z_fun (Quotient.out q))) ⊗ₜ[A] y'Elem q)) =
          (eY (inclX (g (y'Elem q)))).mapRange
            (fun n : ℤ ↦ (n : ℤ_[2]) * z_fun (Quotient.out q)) (by simp) := by
        change (coneMinus_finsuppPadicEquiv P) ((eY.rTensor ℤ_[2]) (((inclX.restrictScalars ℤ).rTensor ℤ_[2])
          (eX (g.baseChange A₂ (MonoidAlgebra.single (1 : G) (z_fun (Quotient.out q)) ⊗ₜ[A] y'Elem q))))) = _
        dsimp only [eX]
        rw [LinearMap.baseChange_tmul, coneMinus_intTensorEquiv_tmul, LinearMap.rTensor_tmul,
          LinearMap.coe_restrictScalars, LinearEquiv.rTensor_tmul]
        dsimp only [coneMinus_finsuppPadicEquiv, LinearEquiv.coe_mk]
        erw [TensorProduct.lift.tmul]
        rw [← MonoidAlgebra.one_def, one_smul]
        rfl
      rw [he_term, Finsupp.mapRange_apply, hg_eq, sub_smul]
      have h1 : (MonoidAlgebra.single (1 : G) (1 : ℤ)) • diffX (Quotient.out q) =
          diffX (Quotient.out q) := by
        rw [← MonoidAlgebra.one_def, one_smul]
      rw [h1, map_sub, map_sub, Finsupp.sub_apply]
      have hcoeff_diff (w p' : P) : eY (inclX (diffX w)) p' =
          (if w = p' then (1 : ℤ) else 0) - if p₀ = p' then 1 else 0 := by
        have hincl : (Representation.ofMulAction ℤ G P).asModuleEquiv (inclX (diffX w)) =
            MonoidAlgebra.single w (1 : ℤ) - MonoidAlgebra.single p₀ (1 : ℤ) := by
          change (TauCeti.augmentationSubrepresentation ℤ G P).subtype
            ((TauCeti.augmentationSubrepresentation ℤ G P).toRepresentation.asModuleEquiv (diffX w)) = _
          rw [LinearEquiv.apply_symm_apply]
          exact congrFun (Subrepresentation.coe_subtype _) _
        change ((MonoidAlgebra.coeffLinearEquiv ℤ) ((Representation.ofMulAction ℤ G P).asModuleEquiv
          (inclX (diffX w)))) p' = _
        rw [hincl, map_sub]
        simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hcoeff_cdiff : eY (inclX (MonoidAlgebra.single c (1 : ℤ) • diffX (Quotient.out q))) p =
          (if c • Quotient.out q = p then (1 : ℤ) else 0) - if p₀ = p then 1 else 0 := by
        have hc_iff (w p' : P) : w = c • p' ↔ c • w = p' := by
          constructor <;> rintro rfl <;>
            rw [← mul_smul, show c * c = 1 from cmConjAut_mul_self F H, one_smul]
        rw [map_smul inclX, heY_c, hcoeff_diff]
        simp only [hc_iff, show c • p₀ = p₀ from hp₀]
      rw [hcoeff_diff, hcoeff_cdiff]
      push_cast; ring
    dsimp only [y']
    rw [map_sum, map_sum]
    have hsum_p (s : Finset (Quotient ⟨rOrb, hr_eqv⟩))
        (F : Quotient ⟨rOrb, hr_eqv⟩ → (P →₀ ℤ_[2])) : (∑ q ∈ s, F q) p = ∑ q ∈ s, F q p := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    rw [hsum_p]
    simp_rw [hterm]
    let qp := Quotient.mk ⟨rOrb, hr_eqv⟩ p
    have hnonzero (q : Quotient ⟨rOrb, hr_eqv⟩) (hq : q ≠ qp) :
        z_fun (Quotient.out q) *
          ((if Quotient.out q = p then (1 : ℤ_[2]) else 0) -
            if c • Quotient.out q = p then 1 else 0) = 0 := by
      have hne1 : Quotient.out q ≠ p := fun h ↦ hq (by
        rw [← Quotient.out_eq q, h])
      have hne2 : c • Quotient.out q ≠ p := fun h ↦ hq (by
        have hr : rOrb p (Quotient.out q) := Or.inr h.symm
        exact ((Quotient.sound hr).trans (Quotient.out_eq q)).symm)
      simp [hne1, hne2]
    by_cases hp_supp : p ∈ z_fun.support
    · have hqp_mem : qp ∈ SQ := Finset.mem_image_of_mem _ hp_supp
      rw [Finset.sum_eq_single qp (fun q _ hq ↦ hnonzero q hq) (fun h ↦ absurd hqp_mem h)]
      have hor : rOrb p (Quotient.out qp) := Quotient.exact (Quotient.out_eq qp).symm
      rcases hor with hp_eq | hp_eq
      · rw [hp_eq]
        by_cases hc_eq : c • Quotient.out qp = Quotient.out qp
        · have hz := hc_z (Quotient.out qp)
          rw [hc_eq, ← two_mul] at hz
          have hz0 : z_fun (Quotient.out qp) = 0 :=
            (mul_eq_zero.mp hz).resolve_left (by norm_num)
          simp [hz0]
          change (0 : ℤ_[2]) = z_fun (Quotient.out qp)
          exact hz0.symm
        · simp [hc_eq]; rfl
      · have hc_ne : Quotient.out qp ≠ p := by
          intro h
          have hz := hc_z p
          have hcp_eq : c • p = p := (congrArg (c • ·) h).symm.trans hp_eq.symm
          rw [hcp_eq, ← two_mul] at hz
          exact absurd ((mul_eq_zero.mp hz).resolve_left (by norm_num))
            (Finsupp.mem_support_iff.mp hp_supp)
        have hz_neg : z_fun (Quotient.out qp) = -z_fun p := by
          have hz := hc_z (Quotient.out qp)
          rw [← hp_eq] at hz
          exact eq_neg_of_add_eq_zero_left hz
        have hcp : c • Quotient.out qp = p := hp_eq.symm
        simp [hc_ne, hcp, hz_neg]; rfl
    · have hnot : ∀ q ∈ SQ, z_fun (Quotient.out q) *
          ((if Quotient.out q = p then (1 : ℤ_[2]) else 0) -
            if c • Quotient.out q = p then 1 else 0) = 0 := by
        intro q hq
        by_cases hqqp : q = qp
        · have hor : rOrb p (Quotient.out qp) := Quotient.exact (Quotient.out_eq qp).symm
          subst hqqp
          have hzp : z_fun p = 0 := Finsupp.notMem_support_iff.mp hp_supp
          rcases hor with hp_eq | hp_eq
          · rw [← hp_eq, hzp, zero_mul]
          · have hzc : z_fun (Quotient.out qp) = 0 := by
              have hz := hc_z (Quotient.out qp)
              rw [← hp_eq, hzp, add_zero] at hz
              exact hz
            rw [hzc, zero_mul]
        · exact hnonzero q hqqp
      rw [Finset.sum_eq_zero hnot]
      exact (Finsupp.notMem_support_iff.mp hp_supp).symm
  · rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    have halg : u = algebraMap A A₂ (MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single c (1 : ℤ)) := by
      change MonoidAlgebra.single (1 : G) (1 : ℤ_[2]) + MonoidAlgebra.single c (1 : ℤ_[2]) =
        MonoidAlgebra.mapRingHom G (algebraMap ℤ ℤ_[2]) (MonoidAlgebra.single 1 1 + MonoidAlgebra.single c 1)
      simp [MonoidAlgebra.mapRingHom_single]
    rw [halg, ← Algebra.smul_def, TensorProduct.smul_tmul]
    have hu_y : (MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single c (1 : ℤ)) • y'Elem q = 0 := by
      dsimp only [y'Elem]
      rw [smul_smul]
      have h0 : (MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single c (1 : ℤ)) *
          (MonoidAlgebra.single (1 : G) (1 : ℤ) - MonoidAlgebra.single c (1 : ℤ)) = 0 := by
        simp only [add_mul, mul_sub, MonoidAlgebra.single_mul_single, one_mul, mul_one]
        rw [show c * c = 1 from cmConjAut_mul_self F H]
        abel
      rw [h0, zero_smul]
    rw [hu_y, TensorProduct.tmul_zero]

end MinusExactness

end Lib.BrumerStark.DyadicRW
