module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper12b
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper16
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper16c
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.ExteriorPower.Basis

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section DoubleKoszul

def erase2Emb {k : ℕ} (i j : Fin (k + 2)) (hij : i < j) : Fin k ↪o Fin (k + 2) :=
  let j' : Fin (k + 1) := ⟨j.val - 1, by omega⟩
  (Fin.succAboveOrderEmb j').trans (Fin.succAboveOrderEmb i)

lemma erase2Emb_apply {k : ℕ} (i j : Fin (k + 2)) (hij : i < j) (x : Fin k) :
    erase2Emb i j hij x = i.succAbove ((⟨j.val - 1, by omega⟩ : Fin (k + 1)).succAbove x) := rfl

lemma succAbove_comm_lt {k : ℕ} {i j : Fin (k + 2)} (hij : i < j) (x : Fin k) :
    j.succAbove ((⟨i.val, by omega⟩ : Fin (k + 1)).succAbove x) =
      erase2Emb i j hij x := by
  ext
  simp only [erase2Emb_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  by_cases h1 : x.val < i.val
  · have h2 : x.val < j.val - 1 := by omega
    have h3 : x.val < j.val := by omega
    simp [h1, h2, h3]
  · by_cases h2 : x.val < j.val - 1
    · have h3 : x.val + 1 < j.val := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (x.val + 1 < j.val) := by omega
      have h4 : ¬ (x.val + 1 < i.val) := by omega
      simp [h1, h2, h3, h4]

lemma doubleKoszul_ιMulti {R F : Type*} [CommRing R] [AddCommGroup F] [Module R F]
    (u₀ u₁ : Module.Dual R F) (k : ℕ) (w : Fin (k + 2) → F) :
    TauCeti.koszulDifferential u₀ k
        (TauCeti.koszulDifferential u₁ (k + 1) (exteriorPower.ιMulti R (k + 2) w)) =
      ∑ p : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 },
        ((-1 : R) ^ (p.1.1.val + p.1.2.val) *
          (u₀ (w p.1.1) * u₁ (w p.1.2) - u₁ (w p.1.1) * u₀ (w p.1.2))) •
          exteriorPower.ιMulti R k (w ∘ erase2Emb p.1.1 p.1.2 p.2) := by
  rw [TauCeti.koszulDifferential_ιMulti, map_sum]
  simp_rw [map_smul, TauCeti.koszulDifferential_ιMulti, Finset.smul_sum, smul_smul]
  let idx := { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 }
  let fwd : (Fin (k + 2) × Fin (k + 1)) ≃ idx ⊕ idx :=
    { toFun := fun ⟨j, i⟩ ↦
        if h : i.val < j.val then Sum.inl ⟨(⟨i.val, by omega⟩, j), h⟩
        else Sum.inr ⟨(j, ⟨i.val + 1, by omega⟩), by simp [Fin.lt_def]; omega⟩
      invFun := fun
        | Sum.inl ⟨(a, b), hab⟩ => (b, ⟨a.val, by have : a.val < b.val := hab; omega⟩)
        | Sum.inr ⟨(a, b), hab⟩ => (a, ⟨b.val - 1, by have : a.val < b.val := hab; omega⟩)
      left_inv := fun ⟨j, i⟩ ↦ by
        dsimp only
        split_ifs with h
        · ext <;> simp
        · ext <;> simp
      right_inv := fun
        | Sum.inl ⟨(a, b), hab⟩ => by
          have h : a.val < b.val := hab
          simp [h]
        | Sum.inr ⟨(a, b), hab⟩ => by
          have h : ¬ (b.val - 1 < a.val) := by
            have : a.val < b.val := hab; omega
          simp only [h, ↓reduceDIte, Sum.inr.injEq]
          apply Subtype.ext
          refine Prod.ext rfl (Fin.ext ?_)
          have : a.val < b.val := hab; simp; omega }
  rw [← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp fwd.symm, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ ↦ ?_
  have hab' : a.val < b.val := hab
  have h1_succ : b.succAbove (⟨a.val, by omega⟩ : Fin (k + 1)) = a := by
    ext; simp [Fin.succAbove, Fin.lt_def, hab']
  have h2_succ : a.succAbove (⟨b.val - 1, by omega⟩ : Fin (k + 1)) = b := by
    ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    have hnot : ¬ (b.val - 1 < a.val) := by omega
    simp [hnot]; omega
  have hvec1 : (⟨a.val, by omega⟩ : Fin (k + 1)).removeNth (b.removeNth w) =
      w ∘ erase2Emb a b hab := by
    funext x; simp [Fin.removeNth, succAbove_comm_lt hab x]
  have hvec2 : (⟨b.val - 1, by omega⟩ : Fin (k + 1)).removeNth (a.removeNth w) =
      w ∘ erase2Emb a b hab := by
    funext x; rfl
  dsimp only [fwd, Equiv.coe_fn_symm_mk]
  rw [Fin.removeNth, Fin.removeNth, h1_succ, h2_succ, hvec1, hvec2, ← add_smul]
  congr 1
  have hs1 : (-1 : R) ^ b.val * (-1 : R) ^ a.val = (-1 : R) ^ (a.val + b.val) := by
    rw [← pow_add, add_comm]
  have hs2 : (-1 : R) ^ a.val * (-1 : R) ^ (b.val - 1) = -((-1 : R) ^ (a.val + b.val)) := by
    rw [← pow_add]
    have hb : a.val + b.val = (a.val + (b.val - 1)) + 1 := by omega
    rw [hb, pow_succ]; ring
  calc (-1 : R) ^ b.val * u₁ (w b) * ((-1 : R) ^ a.val * u₀ (w a)) +
        (-1 : R) ^ a.val * u₁ (w a) * ((-1 : R) ^ (b.val - 1) * u₀ (w b))
      = ((-1 : R) ^ b.val * (-1 : R) ^ a.val) * (u₀ (w a) * u₁ (w b)) +
        ((-1 : R) ^ a.val * (-1 : R) ^ (b.val - 1)) * (u₁ (w a) * u₀ (w b)) := by ring
    _ = _ := by rw [hs1, hs2]; ring

def eraseCard2 {ι : Type} [LinearOrder ι] {k : ℕ}
    (U : Set.powersetCard ι (k + 2)) (i j : Fin (k + 2)) (hij : i < j) :
    Set.powersetCard ι k :=
  ⟨(U.1.erase (U.1.orderEmbOfFin U.2 j)).erase (U.1.orderEmbOfFin U.2 i), by
    have hU : U.1.card = k + 2 := U.2
    have hmem_j : U.1.orderEmbOfFin hU j ∈ U.1 := Finset.orderEmbOfFin_mem U.1 hU j
    have hne : U.1.orderEmbOfFin hU i ≠ U.1.orderEmbOfFin hU j :=
      fun h ↦ ne_of_lt hij ((U.1.orderEmbOfFin hU).injective h)
    have hmem_i : U.1.orderEmbOfFin hU i ∈ U.1.erase (U.1.orderEmbOfFin hU j) :=
      Finset.mem_erase.mpr ⟨hne, Finset.orderEmbOfFin_mem U.1 hU i⟩
    change ((U.1.erase (U.1.orderEmbOfFin hU j)).erase (U.1.orderEmbOfFin hU i)).card = k
    rw [Finset.card_erase_of_mem hmem_i, Finset.card_erase_of_mem hmem_j, hU]; omega⟩

lemma orderEmbOfFin_eraseCard2 {ι : Type} [LinearOrder ι] {k : ℕ}
    (U : Set.powersetCard ι (k + 2)) (i j : Fin (k + 2)) (hij : i < j) (x : Fin k) :
    (eraseCard2 U i j hij).1.orderEmbOfFin (eraseCard2 U i j hij).2 x =
      U.1.orderEmbOfFin U.2 (erase2Emb i j hij x) := by
  let f : Fin k ↪o ι := (erase2Emb i j hij).trans (U.1.orderEmbOfFin U.2)
  have hmem : ∀ x : Fin k, f x ∈ (eraseCard2 U i j hij).1 := fun x ↦ by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem U.1 U.2 _⟩⟩
    · intro h
      have h1 : erase2Emb i j hij x = i := (U.1.orderEmbOfFin U.2).injective h
      exact Fin.succAbove_ne i _ h1
    · intro h
      have h1 : erase2Emb i j hij x = j := (U.1.orderEmbOfFin U.2).injective h
      rw [← succAbove_comm_lt hij x] at h1
      exact Fin.succAbove_ne j _ h1
  have huniq := Finset.orderEmbOfFin_unique' (eraseCard2 U i j hij).2 hmem
  exact congrFun (congrArg DFunLike.coe huniq.symm) x

def split2Equiv {k : ℕ} {α : Type*} (i j : Fin (k + 2)) (hij : i < j) :
    (Fin (k + 2) → α) ≃ (α × α) × (Fin k → α) :=
  let j' : Fin (k + 1) := ⟨j.val - 1, by omega⟩
  let e1 : (Fin (k + 2) → α) ≃ α × (Fin (k + 1) → α) :=
    (Fin.insertNthEquiv (fun _ ↦ α) i).symm
  let e2 : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
    (Fin.insertNthEquiv (fun _ ↦ α) j').symm
  (e1.trans (Equiv.prodCongr (Equiv.refl α) e2)).trans (Equiv.prodAssoc α α (Fin k → α)).symm

lemma prod_split2 {k : ℕ} {M : Type*} [CommMonoid M]
    (f : Fin (k + 2) → M) (i j : Fin (k + 2)) (hij : i < j) :
    ∏ x : Fin (k + 2), f x = f i * f j * ∏ x : Fin k, f (erase2Emb i j hij x) := by
  let j' : Fin (k + 1) := ⟨j.val - 1, by omega⟩
  rw [Fin.prod_univ_succAbove f i, Fin.prod_univ_succAbove (fun x ↦ f (i.succAbove x)) j']
  have hj : i.succAbove j' = j := by
    ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, j']
    have hnot : ¬ (j.val - 1 < i.val) := by have : i.val < j.val := hij; omega
    simp [hnot]; have : i.val < j.val := hij; omega
  rw [hj, mul_assoc]; rfl

end DoubleKoszul

section BRDSetupAndD1

lemma toIntLinearMapOfRPoly_apply {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N) (x : RPolyTensor sh M) :
    toIntLinearMapOfRPoly f x.val = (f x).val := rfl

lemma mapCoactB_toIntLinearMapOfRPoly_bTmul {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N)
    (x : RPolyTensor sh M) (c : RationalGL2.OB ℤ) :
    mapCoactB (toIntLinearMapOfRPoly f)
      (bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) M) x.val c) =
      bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) N) (f x).val c := rfl

abbrev fBRMat (sh : MatrixShape) (v : Fin sh.s) (σ : Fin (sh.m v)) :
    Matrix (Fin 2) (Fin 2) (RPoly sh) :=
  -(fRho sh (sh.colL ⟨v, σ⟩) - fX sh ⟨v, σ⟩ • 1).adjugate

def fBRMatEntry (sh : MatrixShape) (v : Fin sh.s) (σ : Fin (sh.m v)) (a b : Fin 2) : RPoly sh :=
  fBRMat sh v σ a b

def fBRDet2Entry (sh : MatrixShape) (v : Fin sh.s) (σ₁ σ₂ : Fin (sh.m v)) (b₁ b₂ : Fin 2) :
    RPoly sh :=
  fBRMatEntry sh v σ₁ 0 b₁ * fBRMatEntry sh v σ₂ 1 b₂ -
    fBRMatEntry sh v σ₁ 1 b₁ * fBRMatEntry sh v σ₂ 0 b₂

lemma coactB_fBRMatEntry (sh : MatrixShape) (v : Fin sh.s) (σ : Fin (sh.m v)) (a b : Fin 2) :
    coactB (RPolyBMod sh) ((fBRMatEntry sh v σ a b : RPoly sh) : ↥(RPolyBMod sh)) =
      ∑ p : Fin 2, ∑ q : Fin 2,
        bTmul (M := RPolyBMod sh) ((fBRMatEntry sh v σ p q : RPoly sh) : ↥(RPolyBMod sh))
          (cAd (a, b) (p, q)) := by
  rw [fBRMatEntry,
    coactB_rPoly_isAdMatR ℤ (R0Ring sh) sh.r sh.B0 (isAdMat_fBRMat sh ⟨v, σ⟩) a b]
  rfl

lemma coactB_fBRDet2Entry (sh : MatrixShape) (v : Fin sh.s) (σ₁ σ₂ : Fin (sh.m v)) (b₁ b₂ : Fin 2) :
    coactB (RPolyBMod sh) ((fBRDet2Entry sh v σ₁ σ₂ b₁ b₂ : RPoly sh) : ↥(RPolyBMod sh)) =
      ∑ q₁ : Fin 2, ∑ q₂ : Fin 2,
        bTmul (M := RPolyBMod sh) ((fBRDet2Entry sh v σ₁ σ₂ q₁ q₂ : RPoly sh) : ↥(RPolyBMod sh))
          ((RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) * cVmat b₁ q₁ * cVmat b₂ q₂) :=
  coactB_det2_of_isAdMat sh (isAdMat_fBRMat sh ⟨v, σ₁⟩) (isAdMat_fBRMat sh ⟨v, σ₂⟩) b₁ b₂

lemma fTildeBR_single_apply (sh : MatrixShape) (v : Fin sh.s) (σ : Fin (sh.m v)) (a b : Fin 2) :
    fTildeBR sh v (Pi.single σ (Pi.single b (1 : RPoly sh))) a = fBRMatEntry sh v σ a b := by
  dsimp only [fBRMatEntry]
  simp only [fTildeBR, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single σ]
  · fin_cases a <;> fin_cases b <;>
      simp [fBRMat, fRho, fB', fA, fB, fC, fD, RationalGL2.coordMat, RationalGL2.matA,
        RationalGL2.matB, RationalGL2.matC, RationalGL2.matD, Matrix.adjugate_fin_two]
  · intro τ _ hτ; fin_cases a <;> simp [hτ]
  · intro h; exact (h (Finset.mem_univ σ)).elim

abbrev brDMBase (sh : MatrixShape) (v : Fin sh.s) (k : ℕ) : RationalGL2.BMod ℤ :=
  piBMod ℤ (fun _ : Set.powersetCard (Fin (sh.m v)) k ↦ tensorPowB ℤ Vmat k)

def brDMEquiv (sh : MatrixShape) (v : Fin sh.s) (k : ℕ) :
    RPolyTensor sh (brDMBase sh v k) ≃ₗ[RPoly sh]
      Lib.General.Algebra.Determinantal.exteriorPowerDistinct (RPoly sh) (Fin (sh.m v))
        (Fin 2 → RPoly sh) k :=
  rPolyTensorBasisEquiv sh (brDMBase sh v k)
    (piBModProdBasis _ (tensorPowBBasis bVmat k))
    (exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.m v)) (Fin 2) k)

lemma brD_hd1 (sh : MatrixShape) (v : Fin sh.s) :
    IsBEquivRPoly sh
      (RationalGL2.tensorB ℤ (brDMBase sh v 2) (RationalGL2.charModule ℤ (-1) 1))
      (RationalGL2.trivialB ℤ)
      ((barBREquiv sh (fun k ↦ ModuleCat.of (RPoly sh)
          (Lib.General.Algebra.Determinantal.exteriorPowerDistinct (RPoly sh) (Fin (sh.m v))
            (Fin 2 → RPoly sh) k))
        (brDMBase sh v) (brDMEquiv sh v) 0).symm.toLinearMap.comp
        (((exteriorPower.map 2 (fTildeBR sh v)).comp
            (Lib.General.Algebra.Determinantal.exteriorPowerDistinct (RPoly sh) (Fin (sh.m v))
              (Fin 2 → RPoly sh) 2).subtype).comp
          ((brDMEquiv sh v 2).toLinearMap.comp
            (rPolyTensorCharEquiv sh (brDMBase sh v 2) (-1) 1).toLinearMap))) := by
  let bM := piBModProdBasis (ι := Set.powersetCard (Fin (sh.m v)) 2) (tensorPowB ℤ Vmat 2)
    (tensorPowBBasis bVmat 2)
  let bIn := (tensorBBasis bM (charModuleBasisR ℤ (-1) 1)).reindex (Equiv.prodPUnit _)
  have hbIn : ∀ (U : Set.powersetCard (Fin (sh.m v)) 2) (g : Fin 2 → Fin 2),
      bIn (U, g) = (bM (U, g) ⊗ₜ[ℤ] charModuleBasisR ℤ (-1) 1 PUnit.unit :
        RationalGL2.tensorB ℤ (brDMBase sh v 2) (RationalGL2.charModule ℤ (-1) 1)) := fun U g ↦ by
    rw [Module.Basis.reindex_apply, Equiv.prodPUnit_symm_apply, tensorBBasis_apply]
  let F := (barBREquiv sh (fun k ↦ ModuleCat.of (RPoly sh)
      (Lib.General.Algebra.Determinantal.exteriorPowerDistinct (RPoly sh) (Fin (sh.m v))
        (Fin 2 → RPoly sh) k))
      (brDMBase sh v) (brDMEquiv sh v) 0).symm.toLinearMap.comp
      (((exteriorPower.map 2 (fTildeBR sh v)).comp
          (Lib.General.Algebra.Determinantal.exteriorPowerDistinct (RPoly sh) (Fin (sh.m v))
            (Fin 2 → RPoly sh) 2).subtype).comp
        ((brDMEquiv sh v 2).toLinearMap.comp
          (rPolyTensorCharEquiv sh (brDMBase sh v 2) (-1) 1).toLinearMap))
  have hF_val : ∀ (U : Set.powersetCard (Fin (sh.m v)) 2) (g : Fin 2 → Fin 2),
      F (rPolyTensorTmul 1 (bIn (U, g))) =
        rPolyTensorTmul
          (fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U 0)
            (Set.powersetCard.ofFinEmbEquiv.symm U 1) (g 0) (g 1))
          (trivialBBasis PUnit.unit) := by
    intro U g
    dsimp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hbIn U g, rPolyTensorCharEquiv_tmul, brDMEquiv, rPolyTensorBasisEquiv_tmul, one_smul]
    have hmap : exteriorPower.map 2 (fTildeBR sh v)
        (exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.m v)) (Fin 2) 2 (U, g)).1 =
        fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U 0)
            (Set.powersetCard.ofFinEmbEquiv.symm U 1) (g 0) (g 1) •
          ext2Fin2Basis (RPoly sh) PUnit.unit := by
      rw [exteriorPowerDistinctBasis_apply, exteriorPower.map_apply_ιMulti]
      let eTop := (Pi.basisFun (RPoly sh) (Fin 2)).exteriorPowerTopEquiv
      apply eTop.injective
      rw [map_smul, ext2Fin2Basis_apply, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti,
        Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Pi.basisFun_det_apply,
        Pi.basisFun_det_apply, Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Function.comp_apply, fTildeBR_single_apply, Pi.single_apply,
        Fin.isValue, ↓reduceIte, Fin.zero_ne_one, one_ne_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, sub_zero, smul_eq_mul,
        fBRDet2Entry, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    change (barBREquiv _ _ _ _ 0).symm (exteriorPower.map 2 (fTildeBR sh v) _) = _
    rw [Submodule.coe_subtype, hmap, map_smul, barBREquiv, rPolyTensorBasisEquiv_symm_basis,
      rPolyTensor_smul_tmul, mul_one]
  refine isBEquivRPoly_of_basis bIn F fun ⟨U, g⟩ ↦ ?_
  have hcoIn : coactB (RationalGL2.tensorB ℤ (brDMBase sh v 2) (RationalGL2.charModule ℤ (-1) 1))
      (bIn (U, g)) =
      ∑ h : Fin 2 → Fin 2,
        bTmul (M := RationalGL2.tensorB ℤ (brDMBase sh v 2) (RationalGL2.charModule ℤ (-1) 1))
          (bIn (U, h))
          ((∏ i : Fin 2, cVmat (g i) (h i)) * (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ)) := by
    rw [hbIn U g]
    have hch1 : coactB (RationalGL2.charModule ℤ (-1) 1) (charModuleBasisR ℤ (-1) 1 PUnit.unit) =
        bTmul (charModuleBasisR ℤ (-1) 1 PUnit.unit)
          (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) := by
      rw [charModuleBasisR_apply]; exact coactB_charModule (-1) 1 1
    have h := coactB_tensorB_tmul_sum_single (M := brDMBase sh v 2) (N := RationalGL2.charModule ℤ (-1) 1)
      (bM (U, g)) Finset.univ (fun h : Fin 2 → Fin 2 ↦ bM (U, h))
      (fun h : Fin 2 → Fin 2 ↦ ∏ i : Fin 2, cVmat (g i) (h i))
      (charModuleBasisR ℤ (-1) 1 PUnit.unit) (charModuleBasisR ℤ (-1) 1 PUnit.unit)
      (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ)
      (coactB_piBModProdBasis _ _ _ (coactB_tensorPowBBasis bVmat cVmat coactB_Vmat 2) (U, g))
      hch1
    refine h.trans (Finset.sum_congr rfl fun h _ ↦ ?_)
    rw [← hbIn U h]
  rw [coactB_rPolyTensorTmul_one (bIn (U, g)) Finset.univ _ _ hcoIn, map_sum]
  have hLHS : ∑ h : Fin 2 → Fin 2,
      mapCoactB (toIntLinearMapOfRPoly F)
        (bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh)
          (RationalGL2.tensorB ℤ (brDMBase sh v 2) (RationalGL2.charModule ℤ (-1) 1)))
          (rPolyTensorTmul 1 (bIn (U, h))).val
          ((∏ i : Fin 2, cVmat (g i) (h i)) * (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ))) =
      ∑ q₀ : Fin 2, ∑ q₁ : Fin 2,
        bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (RationalGL2.trivialB ℤ))
          (rPolyTensorTmul
            (fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U 0)
              (Set.powersetCard.ofFinEmbEquiv.symm U 1) q₀ q₁)
            (trivialBBasis PUnit.unit)).val
          ((RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) *
            cVmat (g 0) q₀ * cVmat (g 1) q₁) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finTwoArrowEquiv (Fin 2)) _ _ fun h ↦ ?_
    rw [mapCoactB_toIntLinearMapOfRPoly_bTmul, hF_val U h, Fin.prod_univ_two]
    simp only [finTwoArrowEquiv, piFinTwoEquiv, Equiv.coe_fn_mk]
    congr 1; ring
  rw [hLHS, hF_val U g]
  have htriv1 : coactB (RationalGL2.trivialB ℤ) (trivialBBasis PUnit.unit) =
      bTmul (trivialBBasis PUnit.unit) (1 : RationalGL2.OB ℤ) := by
    rw [trivialBBasis_apply]; exact coactB_trivialB_oneR ℤ
  have hR := coactB_rPolyTensorTmul_sum_single (sh := sh) (M := RationalGL2.trivialB ℤ)
    (fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U 0)
      (Set.powersetCard.ofFinEmbEquiv.symm U 1) (g 0) (g 1))
    Finset.univ
    (fun q : Fin 2 × Fin 2 ↦ fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U 0)
      (Set.powersetCard.ofFinEmbEquiv.symm U 1) q.1 q.2)
    (fun q : Fin 2 × Fin 2 ↦ (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) *
      cVmat (g 0) q.1 * cVmat (g 1) q.2)
    (trivialBBasis PUnit.unit) (trivialBBasis PUnit.unit)
    (1 : RationalGL2.OB ℤ)
    (by rw [coactB_fBRDet2Entry, Fintype.sum_prod_type]) htriv1
  rw [hR, Fintype.sum_prod_type]
  simp only [mul_one]

end BRDSetupAndD1

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
