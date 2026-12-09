module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper2
public import Lib.BrumerStark.DyadicRibet.FormalMatrices
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Lib.General.Groups.RationalGL2.CohomologyBaseChange
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

lemma rPolyCoact_isAdMat_zero_one (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r))
    {A : Matrix (Fin 2) (Fin 2) (RationalGL2.rPolyRing R₀ r B₀)} (hA : IsAdMat R R₀ r B₀ A) :
    rPolyCoactAlgHom R R₀ r B₀ (A 0 1) =
      A 0 1 ⊗ₜ[R] (RationalGL2.twistChar R 1 : RationalGL2.OB R) := by
  rw [hA 0 1]
  have h10 : RationalGL2.borelEntry R 1 0 = 0 := RationalGL2.borelEntry_one_zero R
  have hS10 : (RationalGL2.gl2ToB R).hom
      (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 0)) = 0 := by
    rw [antipode_matEntry_eq]
    have ha10 : (Matrix.of fun r s ↦ RationalGL2.borelEntry R r s).adjugate 1 0 = 0 := by
      simp [Matrix.adjugate_fin_two, h10]
    rw [ha10, mul_zero]
  have hS11 : (RationalGL2.gl2ToB R).hom
      (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 1)) *
      RationalGL2.borelEntry R 1 1 = 1 := by
    have h := antipode_mul_matEntry R 1 1
    rw [Fin.sum_univ_two] at h
    have h1 : (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 0)) *
        RationalGL2.borelEntry R 0 1 = 0 := by rw [hS10, zero_mul]
    rw [h1, zero_add] at h
    simpa using h
  have h00_11 : RationalGL2.borelEntry R 0 0 *
      (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 1)) =
      (RationalGL2.twistChar R 1 : RationalGL2.OB R) := by
    have hw : (RationalGL2.borelDiagGroupLike R 0 : RationalGL2.OB R) =
        RationalGL2.borelEntry R 0 0 := rfl
    have hw1 : (RationalGL2.borelDiagGroupLike R 1 : RationalGL2.OB R) =
        RationalGL2.borelEntry R 1 1 := rfl
    have hinv : (RationalGL2.gl2ToB R).hom
        (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 1)) =
        (((RationalGL2.borelDiagGroupLike R 1)⁻¹ : GroupLike R (RationalGL2.OB R)) :
          RationalGL2.OB R) := by
      calc (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 1))
          = (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 1)) *
            (RationalGL2.borelEntry R 1 1 *
              (((RationalGL2.borelDiagGroupLike R 1)⁻¹ : GroupLike R (RationalGL2.OB R)) :
                RationalGL2.OB R)) := by
            rw [← hw1, ← GroupLike.val_mul, mul_inv_cancel, GroupLike.val_one, mul_one]
        _ = ((RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 1)) *
              RationalGL2.borelEntry R 1 1) *
              (((RationalGL2.borelDiagGroupLike R 1)⁻¹ : GroupLike R (RationalGL2.OB R)) :
                RationalGL2.OB R) := by rw [mul_assoc]
        _ = _ := by rw [hS11, one_mul]
    rw [hinv, ← hw, ← GroupLike.val_mul]
    congr 1
    simp [RationalGL2.twistChar, RationalGL2.weightChar]
  calc ∑ p : Fin 2, ∑ q : Fin 2, A p q ⊗ₜ[R] (RationalGL2.borelEntry R p 0 *
        (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 q)))
      = ∑ q : Fin 2, A 0 q ⊗ₜ[R] (RationalGL2.borelEntry R 0 0 *
          (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 q))) := by
        rw [Fin.sum_univ_two]
        simp only [Fin.isValue, h10, zero_mul, TensorProduct.tmul_zero, Finset.sum_const_zero,
          add_zero]
    _ = A 0 1 ⊗ₜ[R] (RationalGL2.twistChar R 1 : RationalGL2.OB R) := by
        rw [Fin.sum_univ_two]
        have h0 : RationalGL2.borelEntry R 0 0 *
            (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 0)) =
            0 := by rw [hS10, mul_zero]
        rw [h0, TensorProduct.tmul_zero, zero_add, h00_11]

lemma isAdMat_relMatForm (sh : MatrixShape) (u : Fin (sh.k + sh.s)) :
    IsAdMat ℤ (R0Ring sh) sh.r sh.B0 (relMatForm sh u) := by
  unfold relMatForm
  have hsum : ∀ (f : Fin sh.r → Matrix (Fin 2) (Fin 2) (RPoly sh)),
      (∀ l, IsAdMat ℤ (R0Ring sh) sh.r sh.B0 (f l)) →
      IsAdMat ℤ (R0Ring sh) sh.r sh.B0 (∑ l : Fin sh.r, f l) := by
    intro f hf
    induction (Finset.univ : Finset (Fin sh.r)) using Finset.induction with
    | empty => intro a b; simp
    | @insert l s hns hs =>
      intro a b
      rw [Finset.sum_insert hns]
      exact isAdMat_add ℤ (R0Ring sh) sh.r sh.B0 (hf l) hs a b
  have hterm : ∀ l : Fin sh.r, IsAdMat ℤ (R0Ring sh) sh.r sh.B0
      (fCoeff sh u l • fRho sh l) := fun l ↦
    isAdMat_smul_inv ℤ (R0Ring sh) sh.r sh.B0
      (rPolyCoactAlgHom_algebraMap ℤ (R0Ring sh) sh.r sh.B0 _)
      (isAdMat_fRho ℤ (R0Ring sh) sh.r sh.B0 l)
  cases sh.rowKind u with
  | none => exact hsum _ hterm
  | some p =>
    refine isAdMat_sub ℤ (R0Ring sh) sh.r sh.B0 ?_ (hsum _ hterm)
    refine isAdMat_mul ℤ (R0Ring sh) sh.r sh.B0 ?_ (isAdMat_fRho ℤ (R0Ring sh) sh.r sh.B0 p.2)
    exact isAdMat_add ℤ (R0Ring sh) sh.r sh.B0 (isAdMat_fRho ℤ (R0Ring sh) sh.r sh.B0 p.1)
      (isAdMat_smul_inv ℤ (R0Ring sh) sh.r sh.B0
        (rPolyCoactAlgHom_algebraMap ℤ (R0Ring sh) sh.r sh.B0 _)
        (isAdMat_one ℤ (R0Ring sh) sh.r sh.B0))

lemma isAdMat_fBRMat (sh : MatrixShape) (p : (v : Fin sh.s) × Fin (sh.m v)) :
    IsAdMat ℤ (R0Ring sh) sh.r sh.B0
      (-(fRho sh (sh.colL p) - fX sh p • 1).adjugate) := by
  refine isAdMat_neg ℤ (R0Ring sh) sh.r sh.B0
    (isAdMat_adjugate ℤ (R0Ring sh) sh.r sh.B0 ?_)
  exact isAdMat_sub ℤ (R0Ring sh) sh.r sh.B0 (isAdMat_fRho ℤ (R0Ring sh) sh.r sh.B0 (sh.colL p))
    (isAdMat_smul_inv ℤ (R0Ring sh) sh.r sh.B0
      (rPolyCoactAlgHom_algebraMap ℤ (R0Ring sh) sh.r sh.B0 _)
      (isAdMat_one ℤ (R0Ring sh) sh.r sh.B0))

def piBMod (R : Type) [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod R) : RationalGL2.BMod R :=
  letI := TauCeti.Comodule.pi (R := R) (C := RationalGL2.OB R) (fun α ↦ ↥(B α))
    (fun α ↦ (B α).instComodule)
  TauCeti.ComoduleCat.of R (RationalGL2.OB R) (∀ α : ι, B α)

def piBProj (R : Type) [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod R) (α : ι) : piBMod R B ⟶ B α := by
  dsimp only [piBMod]
  letI := TauCeti.Comodule.pi (R := R) (C := RationalGL2.OB R) (fun γ ↦ ↥(B γ))
    (fun γ ↦ (B γ).instComodule)
  exact TauCeti.ComoduleCat.ofHom R (RationalGL2.OB R)
    (TauCeti.Comodule.piProj (R := R) (C := RationalGL2.OB R) (fun γ ↦ ↥(B γ))
      (fun γ ↦ (B γ).instComodule) α)

def piBSingle (R : Type) [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod R) (α : ι) : B α ⟶ piBMod R B := by
  dsimp only [piBMod]
  letI := TauCeti.Comodule.pi (R := R) (C := RationalGL2.OB R) (fun γ ↦ ↥(B γ))
    (fun γ ↦ (B γ).instComodule)
  exact TauCeti.ComoduleCat.ofHom R (RationalGL2.OB R)
    (TauCeti.Comodule.piSingle (R := R) (C := RationalGL2.OB R) (fun γ ↦ ↥(B γ))
      (fun γ ↦ (B γ).instComodule) α)

def piBLift (R : Type) [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod R) (P : RationalGL2.BMod R) (f : ∀ α : ι, P ⟶ B α) :
    P ⟶ piBMod R B := by
  dsimp only [piBMod]
  letI := TauCeti.Comodule.pi (R := R) (C := RationalGL2.OB R) (fun γ ↦ ↥(B γ))
    (fun γ ↦ (B γ).instComodule)
  exact TauCeti.ComoduleCat.ofHom R (RationalGL2.OB R)
    (TauCeti.Comodule.piLift (R := R) (C := RationalGL2.OB R) (fun γ ↦ ↥(B γ))
      (fun γ ↦ (B γ).instComodule) f)

lemma piBSingle_apply (R : Type) [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod R) (α : ι) (x : B α) :
    (piBSingle R B α : B α ⟶ piBMod R B) x = Pi.single α x :=
  TauCeti.Comodule.piSingle_apply (R := R) (C := RationalGL2.OB R) (fun γ ↦ ↥(B γ))
    (fun γ ↦ (B γ).instComodule) α x

lemma borelCohomology_piBMod_subsingleton {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod ℤ) (i : ℕ)
    (h : ∀ α, Subsingleton (RationalGL2.borelCohomology ℤ (B α) i)) :
    Subsingleton (RationalGL2.borelCohomology ℤ (piBMod ℤ B) i) := by
  refine RationalGL2.borelCohomology_subsingleton_of_isInternal (piBMod ℤ B) B (piBSingle ℤ B)
    (fun α x y hxy ↦ by
      have h1 : (piBSingle ℤ B α) x α = (piBSingle ℤ B α) y α := congrFun hxy α
      rwa [piBSingle_apply, piBSingle_apply, Pi.single_eq_same, Pi.single_eq_same] at h1)
    ?_ i h
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro α
    rw [disjoint_iff]
    ext f
    simp only [Submodule.mem_inf, Submodule.mem_bot, LinearMap.mem_range]
    constructor
    · rintro ⟨⟨x, hx⟩, hf⟩
      have hα : f α = 0 := by
        refine @Submodule.iSup_induction _ _ _ _ _ _ _
          (fun v : piBMod ℤ B ↦ v α = 0) f hf ?_ rfl ?_
        · rintro β v hv
          refine @Submodule.iSup_induction _ _ _ _ _ _ _
            (fun w : piBMod ℤ B ↦ w α = 0) v hv ?_ rfl ?_
          · rintro hne _ ⟨y, rfl⟩
            change (piBSingle ℤ B β) y α = 0
            rw [piBSingle_apply, Pi.single, Function.update_of_ne hne.symm]; rfl
          · intro u w hu hw; change u α + w α = 0; rw [hu, hw, add_zero]
        · intro u w hu hw; change u α + w α = 0; rw [hu, hw, add_zero]
      have hx0 : x = 0 := by
        have hfx : (RationalGL2.toBLinearMap ℤ (piBSingle ℤ B α) x) α = f α := congrFun hx α
        change (piBSingle ℤ B α) x α = f α at hfx
        rwa [piBSingle_apply, Pi.single_eq_same, hα] at hfx
      rw [← hx, hx0, map_zero]
    · rintro rfl
      exact ⟨⟨0, map_zero _⟩, zero_mem _⟩
  · rw [eq_top_iff]
    intro f _
    have hsum : (f : ∀ α, B α) = ∑ α : ι, Pi.single α (f α) := (Finset.univ_sum_single f).symm
    rw [hsum]
    exact Submodule.sum_mem _ fun α _ ↦ Submodule.mem_iSup_of_mem α ⟨f α, piBSingle_apply ℤ B α _⟩

def tensorPowB (R : Type) [CommRing R] (M : RationalGL2.BMod R) : ℕ → RationalGL2.BMod R
  | 0 => RationalGL2.trivialB R
  | n + 1 => RationalGL2.tensorB R M (tensorPowB R M n)


end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
