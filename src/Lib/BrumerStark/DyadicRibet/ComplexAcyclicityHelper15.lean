module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper14b
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section BarWordModBasis

abbrev bFin2Dual (R : Type) [CommRing R] :
    Module.Basis (Fin 2) R (Module.Dual R (Fin 2 → R)) :=
  (Pi.basisFun R (Fin 2)).dualBasis

instance instUniquePowersetCardFin2 : Unique (Set.powersetCard (Fin 2) 2) where
  default := ⟨Finset.univ, by simp⟩
  uniq s := Subtype.ext (Finset.eq_univ_of_card s.1 (by simp))

def ext2Fin2Basis (R : Type) [CommRing R] :
    Module.Basis PUnit.{1} R (⋀[R]^2 (Fin 2 → R)) :=
  ((Pi.basisFun R (Fin 2)).exteriorPower 2).reindex (Equiv.equivPUnit _)

lemma orderEmbOfFin_univ_fin2 (i : Fin 2) :
    (Finset.univ : Finset (Fin 2)).orderEmbOfFin (by simp) i = i := by
  let f : Fin 2 ↪o Fin 2 := (Finset.univ : Finset (Fin 2)).orderEmbOfFin (by simp)
  have hlt : (f 0).val < (f 1).val := f.strictMono (by decide : (0 : Fin 2) < 1)
  have h0 : (f 0).val < 2 := (f 0).isLt
  have h1 : (f 1).val < 2 := (f 1).isLt
  fin_cases i
  · exact Fin.ext (show (f 0).val = 0 by omega)
  · exact Fin.ext (show (f 1).val = 1 by omega)

lemma ext2Fin2Basis_apply (R : Type) [CommRing R] :
    ext2Fin2Basis R PUnit.unit =
      exteriorPower.ιMulti R 2 ![Pi.single 0 (1 : R), Pi.single 1 (1 : R)] := by
  rw [ext2Fin2Basis, Module.Basis.reindex_apply, Equiv.equivPUnit_symm_apply,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1; funext i
  fin_cases i <;>
    simp [Set.powersetCard.ofFinEmbEquiv_symm_apply, default, orderEmbOfFin_univ_fin2,
      Pi.basisFun_apply]

def ext1DualFin2Basis (R : Type) [CommRing R] :
    Module.Basis (Fin 2) R (⋀[R]^1 (Module.Dual R (Fin 2 → R))) :=
  (bFin2Dual R).map (exteriorPower.oneEquiv R (Module.Dual R (Fin 2 → R))).symm

lemma ext1DualFin2Basis_oneEquiv (R : Type) [CommRing R] (a : Fin 2) :
    exteriorPower.oneEquiv R (Module.Dual R (Fin 2 → R)) (ext1DualFin2Basis R a) =
      bFin2Dual R a := by
  simp [ext1DualFin2Basis]

def ext2DualFin2Basis (R : Type) [CommRing R] :
    Module.Basis PUnit.{1} R (⋀[R]^2 (Module.Dual R (Fin 2 → R))) :=
  ((bFin2Dual R).exteriorPower 2).reindex (Equiv.equivPUnit _)

lemma ext2DualFin2Basis_apply (R : Type) [CommRing R] :
    ext2DualFin2Basis R PUnit.unit =
      exteriorPower.ιMulti R 2 ![bFin2Dual R 0, bFin2Dual R 1] := by
  rw [ext2DualFin2Basis, Module.Basis.reindex_apply, Equiv.equivPUnit_symm_apply,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1; funext i
  fin_cases i <;>
    simp [Set.powersetCard.ofFinEmbEquiv_symm_apply, default, orderEmbOfFin_univ_fin2]

def wedge11Sign (a b : Fin 2) : ℤ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

lemma wedge11_ext1DualFin2Basis (R : Type) [CommRing R] (a b : Fin 2) :
    Lib.General.Algebra.Determinantal.wedge11 (Module.Dual R (Fin 2 → R))
      (ext1DualFin2Basis R a) (ext1DualFin2Basis R b) =
      wedge11Sign a b • ext2DualFin2Basis R PUnit.unit := by
  rw [Lib.General.Algebra.Determinantal.wedge11]
  simp only [LinearMap.mk₂_apply, ext1DualFin2Basis_oneEquiv, ext2DualFin2Basis_apply]
  fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, wedge11Sign, Fin.reduceEq, and_false, false_and,
      ↓reduceIte, zero_zsmul]
    exact (exteriorPower.ιMulti R 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl
      (by decide : (0 : Fin 2) ≠ 1)
  · simp [wedge11Sign]
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, wedge11Sign, Fin.reduceEq,
      and_self, ↓reduceIte, neg_smul, one_zsmul]
    have hsw := (exteriorPower.ιMulti R 2).map_swap ![bFin2Dual R 0, bFin2Dual R 1]
      (by decide : (0 : Fin 2) ≠ 1)
    have hfn : ![bFin2Dual R 0, bFin2Dual R 1] ∘ Equiv.swap 0 1 =
        ![bFin2Dual R 1, bFin2Dual R 0] := by
      funext i; fin_cases i <;> simp
    rw [hfn] at hsw
    exact hsw
  · simp only [Fin.mk_one, Fin.isValue, wedge11Sign, Fin.reduceEq, false_and, and_false,
      ↓reduceIte, zero_zsmul]
    exact (exteriorPower.ιMulti R 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl
      (by decide : (0 : Fin 2) ≠ 1)

def barWordModStepBasis (R : Type) [CommRing R] (c : Fin 2) :
    Module.Basis (if c = 0 then Fin 2 else PUnit.{1}) R
      (⋀[R]^(c.val + 1) (Module.Dual R (Fin 2 → R))) := by
  by_cases h : c = 0
  · subst h; exact ext1DualFin2Basis R
  · have h1 : c = 1 := by fin_cases c <;> simp_all
    subst h1; exact ext2DualFin2Basis R

def barWordModBasis (R : Type) [CommRing R] : ∀ (n : ℕ) (s : Fin n → Fin 2),
    Module.Basis (barWordIdx n s) R
      (Lib.General.Algebra.Determinantal.barWordMod R (Fin 2 → R) n s)
  | 0, _ => Module.Basis.singleton PUnit.{1} R
  | n + 1, s =>
    (barWordModBasis R n (Fin.init s)).tensorProduct (barWordModStepBasis R (s (Fin.last n)))

lemma barWordModStepBasis_zero (R : Type) [CommRing R] (c : Fin 2) (hc : c = 0)
    (a : Fin 2) :
    Lib.General.Algebra.Determinantal.extCast (by simp [hc])
      (barWordModStepBasis R c (by simpa [hc] using a)) = ext1DualFin2Basis R a := by
  subst hc; rfl

lemma barWordModStepBasis_one (R : Type) [CommRing R] (c : Fin 2) (hc : c = 1) :
    Lib.General.Algebra.Determinantal.extCast (by simp [hc])
      (barWordModStepBasis R c (by simpa [hc] using PUnit.unit)) = ext2DualFin2Basis R PUnit.unit := by
  subst hc; rfl

end BarWordModBasis

section BarWordDiffB

lemma bTmul_zero_left {R : Type} [CommRing R] {M : RationalGL2.BMod R} (c : RationalGL2.OB R) :
    bTmul (M := M) (0 : M) c = 0 :=
  TensorProduct.zero_tmul _ c

lemma bTmul_neg_left {R : Type} [CommRing R] {M : RationalGL2.BMod R} (m : M) (c : RationalGL2.OB R) :
    bTmul (M := M) (-m) c = -bTmul m c :=
  TensorProduct.neg_tmul m c

lemma bTmul_sub_right {R : Type} [CommRing R] {M : RationalGL2.BMod R} (m : M)
    (c₁ c₂ : RationalGL2.OB R) :
    bTmul m (c₁ - c₂) = bTmul m c₁ - bTmul m c₂ :=
  TensorProduct.tmul_sub m c₁ c₂

lemma bTmul_algMul_right {R : Type} [CommRing R] {M : RationalGL2.BMod R} (m : M) (r : R)
    (c : RationalGL2.OB R) :
    bTmul m (algebraMap R (RationalGL2.OB R) r * c) = bTmul (r • m) c := by
  rw [← Algebra.smul_def, bTmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

lemma bTmul_zsmul_right {M : RationalGL2.BMod ℤ} (m : M) (n : ℤ) (c : RationalGL2.OB ℤ) :
    bTmul m (n • c) = bTmul (n • m) c := by
  have h1 := bTmul_algMul_right (R := ℤ) m n c
  rw [eq_intCast, ← zsmul_eq_mul, intModule_smul_eq_zsmul _ n m] at h1
  exact h1

def mkBHom {R : Type} [CommRing R] {M N : RationalGL2.BMod R} (f : M →ₗ[R] N)
    (h : mapCoactB f ∘ₗ coactB M = coactB N ∘ₗ f) : M ⟶ N :=
  ofBHom { toLinearMap := f, map_coact := h }

lemma mkBHom_apply {R : Type} [CommRing R] {M N : RationalGL2.BMod R} (f : M →ₗ[R] N)
    (h : mapCoactB f ∘ₗ coactB M = coactB N ∘ₗ f) (m : M) :
    mkBHom f h m = f m := rfl

def wedge11BLin :
    ↥(RationalGL2.tensorB ℤ VmatDual VmatDual) →ₗ[ℤ] ↥(RationalGL2.charModule ℤ (-1) 1) :=
  (tensorBBasis bVmatDual bVmatDual).constr ℤ fun p ↦
    ((wedge11Sign p.1 p.2 : ℤ) : ↥(RationalGL2.charModule ℤ (-1) 1))

lemma wedge11BLin_apply (a b : Fin 2) :
    wedge11BLin (bVmatDual a ⊗ₜ[ℤ] bVmatDual b) =
      ((wedge11Sign a b : ℤ) : ↥(RationalGL2.charModule ℤ (-1) 1)) := by
  rw [← tensorBBasis_apply bVmatDual bVmatDual (a, b)]
  exact Module.Basis.constr_basis (tensorBBasis bVmatDual bVmatDual) ℤ _ (a, b)

def wedge11B :
    RationalGL2.tensorB ℤ VmatDual VmatDual ⟶ RationalGL2.charModule ℤ (-1) 1 :=
  mkBHom wedge11BLin <| by
    refine (tensorBBasis bVmatDual bVmatDual).ext fun ⟨a, b⟩ ↦ ?_
    change mapCoactB wedge11BLin (coactB (RationalGL2.tensorB ℤ VmatDual VmatDual)
        (tensorBBasis bVmatDual bVmatDual (a, b))) =
      coactB (RationalGL2.charModule ℤ (-1) 1)
        (wedge11BLin (tensorBBasis bVmatDual bVmatDual (a, b)))
    rw [tensorBBasis_apply, wedge11BLin_apply a b, coactB_charModule]
    have hco := coactB_tensorB_tmul_sum (M := VmatDual) (N := VmatDual)
      (bVmatDual a) (bVmatDual b) Finset.univ Finset.univ
      bVmatDual (cVmatDual a) bVmatDual (cVmatDual b) (coactB_VmatDual a) (coactB_VmatDual b)
    rw [hco, map_sum]
    have hsum : ∑ p : Fin 2, mapCoactB wedge11BLin
        (∑ q : Fin 2, bTmul (M := RationalGL2.tensorB ℤ VmatDual VmatDual)
          (bVmatDual p ⊗ₜ[ℤ] bVmatDual q) (cVmatDual a p * cVmatDual b q)) =
        ∑ p : Fin 2, ∑ q : Fin 2, bTmul (M := RationalGL2.charModule ℤ (-1) 1)
          ((wedge11Sign p q : ℤ) : ↥(RationalGL2.charModule ℤ (-1) 1))
          (cVmatDual a p * cVmatDual b q) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      exact (mapCoactB_bTmul wedge11BLin (bVmatDual p ⊗ₜ[ℤ] bVmatDual q) _).trans
        (congrArg (fun m ↦ bTmul (M := RationalGL2.charModule ℤ (-1) 1) m _)
          (wedge11BLin_apply p q))
    rw [hsum]
    conv_lhs =>
      simp only [Fin.sum_univ_two, wedge11Sign, Fin.isValue, Fin.reduceEq, and_false, false_and,
        and_self, ↓reduceIte]
    let oneC : ↥(RationalGL2.charModule ℤ (-1) 1) := (1 : ℤ)
    change bTmul (M := RationalGL2.charModule ℤ (-1) 1) (0 : ↥(RationalGL2.charModule ℤ (-1) 1)) _ +
        bTmul (M := RationalGL2.charModule ℤ (-1) 1) oneC _ +
        (bTmul (M := RationalGL2.charModule ℤ (-1) 1) (-oneC) _ +
          bTmul (M := RationalGL2.charModule ℤ (-1) 1) (0 : ↥(RationalGL2.charModule ℤ (-1) 1)) _) =
      bTmul (M := RationalGL2.charModule ℤ (-1) 1)
        ((wedge11Sign a b : ℤ) : ↥(RationalGL2.charModule ℤ (-1) 1)) _
    rw [bTmul_zero_left, bTmul_zero_left, zero_add, add_zero, bTmul_neg_left, ← sub_eq_add_neg,
      ← bTmul_sub_right, cVmatDual_wedge a b]
    change bTmul (M := RationalGL2.charModule ℤ (-1) 1) oneC
        (wedge11Sign a b • (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ)) = _
    rw [bTmul_zsmul_right]
    congr 1
    change wedge11Sign a b • (1 : ℤ) = wedge11Sign a b
    simp

lemma wedge11B_apply (a b : Fin 2) :
    wedge11B (bVmatDual a ⊗ₜ[ℤ] bVmatDual b) =
      ((wedge11Sign a b : ℤ) : ↥(RationalGL2.charModule ℤ (-1) 1)) :=
  (mkBHom_apply wedge11BLin _ _).trans (wedge11BLin_apply a b)

def barWordStepCast {c₁ c₂ : Fin 2} (h : c₁ = c₂) :
    (if c₁ = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1) ⟶
      (if c₂ = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1) :=
  eqToHom (by rw [h])

def barWordBaseCast {n : ℕ} {s₁ s₂ : Fin n → Fin 2} (h : s₁ = s₂) :
    barWordBase n s₁ ⟶ barWordBase n s₂ :=
  eqToHom (by rw [h])

def barWordDiffB : ∀ (n : ℕ) (s : Fin (n + 2) → Fin 2) (t : Fin (n + 1) → Fin 2),
    barWordBase (n + 2) s ⟶ barWordBase (n + 1) t
  | 0, s, t =>
    if h : s 0 = 0 ∧ s 1 = 0 ∧ t 0 = 1 then
      let e1 : barWordBase 2 s ⟶
          RationalGL2.tensorB ℤ (RationalGL2.trivialB ℤ) (RationalGL2.tensorB ℤ VmatDual VmatDual) :=
        tensorBMap ℤ (tensorBMap ℤ (𝟙 _) (eqToHom (by simp [Fin.init_def, h.1])))
          (eqToHom (by simp [h.2.1])) ≫ (tensorBAssoc ℤ _ _ _).hom
      let e2 : RationalGL2.tensorB ℤ (RationalGL2.trivialB ℤ)
            (RationalGL2.tensorB ℤ VmatDual VmatDual) ⟶ barWordBase 1 t :=
        tensorBMap ℤ (𝟙 _) wedge11B ≫
          tensorBMap ℤ (𝟙 _) (eqToHom (by simp [h.2.2]))
      (-1 : ℤ) • (e1 ≫ e2)
    else 0
  | n + 1, s, t =>
    let pre : barWordBase (n + 3) s ⟶ barWordBase (n + 2) t :=
      if hlast : s (Fin.last (n + 2)) = t (Fin.last (n + 1)) then
        tensorBMap ℤ (barWordDiffB n (Fin.init s) (Fin.init t)) (barWordStepCast hlast)
      else 0
    let tail : barWordBase (n + 3) s ⟶ barWordBase (n + 2) t :=
      if htail : Fin.init (Fin.init s) = Fin.init t ∧
          s (Fin.last (n + 1)).castSucc = 0 ∧ s (Fin.last (n + 2)) = 0 ∧ t (Fin.last (n + 1)) = 1 then
        let e1 : barWordBase (n + 3) s ⟶
            RationalGL2.tensorB ℤ (barWordBase (n + 1) (Fin.init (Fin.init s)))
              (RationalGL2.tensorB ℤ VmatDual VmatDual) :=
          tensorBMap ℤ (tensorBMap ℤ (𝟙 _) (eqToHom (by simp [Fin.init_def, htail.2.1])))
            (eqToHom (by simp [htail.2.2.1])) ≫ (tensorBAssoc ℤ _ _ _).hom
        let e2 : RationalGL2.tensorB ℤ (barWordBase (n + 1) (Fin.init (Fin.init s)))
              (RationalGL2.tensorB ℤ VmatDual VmatDual) ⟶ barWordBase (n + 2) t :=
          tensorBMap ℤ (barWordBaseCast htail.1) wedge11B ≫
            tensorBMap ℤ (𝟙 _) (eqToHom (by simp [htail.2.2.2]))
        ((-1 : ℤ) ^ (n + 2)) • (e1 ≫ e2)
      else 0
    pre + tail

def barWordEquiv (sh : MatrixShape) (n : ℕ) (s : Fin n → Fin 2) :
    RPolyTensor sh (barWordBase n s) ≃ₗ[RPoly sh]
      (Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) n s : Type) :=
  rPolyTensorBasisEquiv sh (barWordBase n s) (barWordBaseBasis n s)
    (barWordModBasis (RPoly sh) n s)

lemma barWordEquiv_tmul_succ (sh : MatrixShape) (n : ℕ) (s : Fin (n + 1) → Fin 2)
    (p : RPoly sh) (x : barWordBase n (Fin.init s))
    (y : ↥(if s (Fin.last n) = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1 :
      RationalGL2.BMod ℤ)) :
    barWordEquiv sh (n + 1) s (rPolyTensorTmul p (x ⊗ₜ[ℤ] y)) =
      barWordEquiv sh n (Fin.init s) (rPolyTensorTmul p x) ⊗ₜ[RPoly sh]
        (rPolyTensorBasisEquiv sh _ (barWordStepBasis (s (Fin.last n)))
          (barWordModStepBasis (RPoly sh) (s (Fin.last n))) (rPolyTensorTmul 1 y)) := by
  let mkPair (i : barWordIdx n (Fin.init s)) (j : if s (Fin.last n) = 0 then Fin 2 else PUnit.{1}) :
      barWordIdx (n + 1) s := (i, j)
  have hL : rPolyTensorTmul (sh := sh) p (M := barWordBase (n + 1) s) (x ⊗ₜ[ℤ] y) =
      ∑ i, ∑ j, ((barWordBaseBasis n (Fin.init s)).repr x i *
        (barWordStepBasis (s (Fin.last n))).repr y j) •
          rPolyTensorTmul p (barWordBaseBasis (n + 1) s (mkPair i j)) := by
    have hxy : (x ⊗ₜ[ℤ] y : ↥(barWordBase (n + 1) s)) =
        ∑ i, ∑ j, ((barWordBaseBasis n (Fin.init s)).repr x i *
          (barWordStepBasis (s (Fin.last n))).repr y j) •
            barWordBaseBasis (n + 1) s (mkPair i j) := by
      conv_lhs =>
        rw [← (barWordBaseBasis n (Fin.init s)).sum_repr x,
          ← (barWordStepBasis (s (Fin.last n))).sum_repr y]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hbas : barWordBaseBasis (n + 1) s (mkPair i j) =
          (barWordBaseBasis n (Fin.init s) i ⊗ₜ[ℤ] barWordStepBasis (s (Fin.last n)) j :
            ↥(RationalGL2.tensorB ℤ (barWordBase n (Fin.init s))
              (if s (Fin.last n) = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1))) :=
        tensorBBasis_apply (barWordBaseBasis n (Fin.init s)) (barWordStepBasis (s (Fin.last n))) (i, j)
      rw [hbas]
      change (((barWordBaseBasis n (Fin.init s)).repr x i • barWordBaseBasis n (Fin.init s) i) ⊗ₜ[ℤ]
        ((barWordStepBasis (s (Fin.last n))).repr y j • barWordStepBasis (s (Fin.last n)) j)) =
        (((barWordBaseBasis n (Fin.init s)).repr x i * (barWordStepBasis (s (Fin.last n))).repr y j) •
          (barWordBaseBasis n (Fin.init s) i ⊗ₜ[ℤ] barWordStepBasis (s (Fin.last n)) j))
      rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        smul_smul, mul_comm]
    apply rPolyTensor_ext
    rw [hxy, rPolyTensor_sum_val]
    change ((p : RPoly sh) : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] (∑ i, ∑ j, _) = ∑ i, _
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rPolyTensor_sum_val, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_smul]; rfl
  have h1 : rPolyTensorTmul (sh := sh) p x =
      ∑ i, (barWordBaseBasis n (Fin.init s)).repr x i •
        rPolyTensorTmul p (barWordBaseBasis n (Fin.init s) i) := by
    apply rPolyTensor_ext
    conv_lhs => rw [← (barWordBaseBasis n (Fin.init s)).sum_repr x]
    rw [rPolyTensor_sum_val]
    change ((p : RPoly sh) : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] _ = _
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.tmul_smul]; rfl
  have h2 : rPolyTensorTmul (sh := sh) 1 y =
      ∑ j, (barWordStepBasis (s (Fin.last n))).repr y j •
        rPolyTensorTmul 1 (barWordStepBasis (s (Fin.last n)) j) := by
    apply rPolyTensor_ext
    conv_lhs => rw [← (barWordStepBasis (s (Fin.last n))).sum_repr y]
    rw [rPolyTensor_sum_val]
    change ((1 : RPoly sh) : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] _ = _
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_smul]; rfl
  rw [hL, h1, h2, map_sum, map_sum, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, map_zsmul, map_zsmul, barWordEquiv, rPolyTensorBasisEquiv_tmul,
    barWordEquiv, rPolyTensorBasisEquiv_tmul, rPolyTensorBasisEquiv_tmul, one_smul]
  have hmbas : barWordModBasis (RPoly sh) (n + 1) s (mkPair i j) =
      barWordModBasis (RPoly sh) n (Fin.init s) i ⊗ₜ[RPoly sh]
        barWordModStepBasis (RPoly sh) (s (Fin.last n)) j :=
    Module.Basis.tensorProduct_apply (barWordModBasis (RPoly sh) n (Fin.init s))
      (barWordModStepBasis (RPoly sh) (s (Fin.last n))) i j
  rw [hmbas]
  let u := barWordModBasis (RPoly sh) n (Fin.init s) i
  let v := barWordModStepBasis (RPoly sh) (s (Fin.last n)) j
  let a := (barWordBaseBasis n (Fin.init s)).repr x i
  let b := (barWordStepBasis (s (Fin.last n))).repr y j
  change (a * b) • (p • (u ⊗ₜ[RPoly sh] v)) = (a • (p • u)) ⊗ₜ[RPoly sh] (b • v)
  rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    TensorProduct.smul_tmul', smul_smul, mul_comm]

lemma rPolyTensor_linearMap_ext_basis {sh : MatrixShape} {M : RationalGL2.BMod ℤ}
    {N : Type} [AddCommGroup N] [Module (RPoly sh) N]
    {ι : Type} [Fintype ι] [DecidableEq ι] (bM : Module.Basis ι ℤ M)
    {f g : RPolyTensor sh M →ₗ[RPoly sh] N}
    (h : ∀ i : ι, f (rPolyTensorTmul 1 (bM i)) = g (rPolyTensorTmul 1 (bM i))) :
    f = g := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : x = ∑ i : ι, rPolyTensorFunEquiv sh M bM x i • rPolyTensorTmul 1 (bM i) := by
    have h1 := (rPolyTensorFunEquiv sh M bM).symm_apply_apply x
    conv_lhs => rw [← h1]
    change ∑ i : ι, rPolyTensorTmul (rPolyTensorFunEquiv sh M bM x i) (bM i) = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rPolyTensor_smul_tmul, mul_one]
  rw [hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, h i]

end BarWordDiffB

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
