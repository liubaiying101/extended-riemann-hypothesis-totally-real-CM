module

public import Lib.General.Algebra.Determinantal.UniversalAcyclicityIntMap
import Lib.General.Algebra.Determinantal.GradedKoszulUCT
import Lib.General.Algebra.Determinantal.UniversalAcyclicityField
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Universal `ℤ` Acyclicity of the Generic `2 × m` Eagon–Northcott Complex

Proves `genericEagonNorthcottComplex_exactAt_int_aux` by decomposing
`eagonNorthcottComplex (genericTwoByMLin ℤ m)` into its finite-rank free graded subcomplexes
`enChain m n` and applying `exactAt_of_forall_prime_tensorZMod` together with
`genericEagonNorthcottComplex_exactAt_field (ZMod p)`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace Lib.General.Algebra.Determinantal

section GenericIntAcyclicity

open CategoryTheory.MonoidalCategory
attribute [local instance] MvPolynomial.gradedAlgebra

private lemma enπ_enι (p m n k : ℕ) (x : enSubmod m k n ⊗[ℤ] ZMod p) :
    enπ p m n k (enι p m n k x) = x := by
  let S := TwoByMMatrixPoly ℤ m
  let Rp := TwoByMMatrixPoly (ZMod p) m
  let inc : S →+* Rp := MvPolynomial.map (Int.castRingHom (ZMod p))
  induction x using TensorProduct.inductionOn with
  | tmul w t =>
    cases k with
    | zero =>
      rw [enι_tmul, enπ_zero]
      change ((enSubmodEquivZero m n).symm.toLinearMap.rTensor (ZMod p))
        (rpDegProj m n ((MvPolynomial.C t : Rp) * inc (enSubmodEquivZero m n w).1)) = w ⊗ₜ[ℤ] t
      rw [rpDegProj_C_mul_map m n n t ((enSubmodEquivZero m n w).2)]
      simp only [↓reduceDIte, LinearMap.rTensor_tmul]; rfl
    | succ j =>
      rw [enι_tmul, enπ_succ]
      by_cases hn : j + 2 ≤ n
      · simp only [hn, ↓reduceIte]
        have hmem (a : Fin (j + 1)) (s : Set.powersetCard (Fin m) (j + 2)) :
            (extB S m (j + 2)).repr ((w.1 : Fin (j + 1) → _) a) s ∈
              MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ (n - (j + 2)) := by
          have h := (enSubmodEquivSucc m j n w a s).2; simp only [hn, ↓reduceIte] at h; exact h
        have hrepr (a : Fin (j + 1)) (s : Set.powersetCard (Fin m) (j + 2)) :
            (extB Rp m (j + 2)).repr
              ((((MvPolynomial.C t : Rp) • enBC (Int.castRingHom (ZMod p)) m (j + 1) w.1 :
                (eagonNorthcottComplex (genericTwoByMLin (ZMod p) m)).X (j + 1)) : Fin (j + 1) → _) a) s =
              MvPolynomial.C t * inc ((extB S m (j + 2)).repr ((w.1 : Fin (j + 1) → _) a) s) := by
          rw [enX_smul_apply, enBC_succ_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, extB_repr_extBC]
        have hstep (a : Fin (j + 1)) (s : Set.powersetCard (Fin m) (j + 2)) :
            (coordToEnSubmod m j n a s).rTensor (ZMod p)
              (rpDegProj m (n - (j + 2)) ((extB Rp m (j + 2)).repr
                ((((MvPolynomial.C t : Rp) • enBC (Int.castRingHom (ZMod p)) m (j + 1) w.1 :
                  (eagonNorthcottComplex (genericTwoByMLin (ZMod p) m)).X (j + 1)) : Fin (j + 1) → _) a) s)) =
              coordToEnSubmod m j n a s ⟨_, hmem a s⟩ ⊗ₜ[ℤ] t := by
          rw [hrepr a s, rpDegProj_C_mul_map m (n - (j + 2)) (n - (j + 2)) t (hmem a s)]
          simp only [↓reduceDIte, LinearMap.rTensor_tmul]
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => hstep a s]
        simp_rw [← TensorProduct.sum_tmul]
        congr 1; apply Subtype.ext; funext b
        have hsum_val (s : Finset (Fin (j + 1))) :
            (((∑ a ∈ s, ∑ t', coordToEnSubmod m j n a t' ⟨_, hmem a t'⟩ : enSubmod m (j + 1) n).1 :
              Fin (j + 1) → _) b) =
            ∑ a ∈ s, ∑ t', ((coordToEnSubmod m j n a t' ⟨_, hmem a t'⟩).1 : Fin (j + 1) → _) b := by
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            refine congrArg₂ (· + ·) ?_ ih
            induction (Finset.univ : Finset (Set.powersetCard (Fin m) (j + 2))) using Finset.induction_on with
            | empty => rfl
            | insert t' ts ht' ih' =>
              rw [Finset.sum_insert ht', Finset.sum_insert ht']; exact congrArg₂ (· + ·) rfl ih'
        change (((∑ a, ∑ t', coordToEnSubmod m j n a t' ⟨_, hmem a t'⟩ : enSubmod m (j + 1) n).1 :
          Fin (j + 1) → _) b) = (w.1 : Fin (j + 1) → _) b
        rw [hsum_val, Finset.sum_eq_single b]
        · simp only [coordToEnSubmod, LinearMap.coe_mk, AddHom.coe_mk, hn, true_and, ↓reduceIte]
          exact (extB S m (j + 2)).sum_repr ((w.1 : Fin (j + 1) → _) b)
        · intro a _ hab; simp [coordToEnSubmod, hab.symm]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · have hw0 : w = 0 := Subtype.ext (funext fun a => by
          rw [← (mem_enSubmod_iff m (j + 1) n w.1).mp w.2, enProj_succ_apply]; simp [projExt, hn]; rfl)
        subst hw0; simp [hn]
  | add _ _ h1 h2 => rw [map_add, map_add, h1, h2]

private lemma enι_d (p m n k : ℕ) (x : enSubmod m (k + 1) n ⊗[ℤ] ZMod p) :
    ((eagonNorthcottComplex (genericTwoByMLin (ZMod p) m)).d (k + 1) k).hom (enι p m n (k + 1) x) =
      enι p m n k ((enDiff m n k).rTensor (ZMod p) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul w t =>
    rw [enι_tmul, LinearMap.rTensor_tmul, enι_tmul, en_d_smul, ← enBC_d _ m k w.1, enDiff_val]
  | add _ _ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]

private lemma enπ_d (p m n k : ℕ) (u : (eagonNorthcottComplex (genericTwoByMLin (ZMod p) m)).X (k + 1)) :
    enπ p m n k (((eagonNorthcottComplex (genericTwoByMLin (ZMod p) m)).d (k + 1) k).hom u) =
      (enDiff m n k).rTensor (ZMod p) (enπ p m n (k + 1) u) := by
  let S := TwoByMMatrixPoly ℤ m
  let Rp := TwoByMMatrixPoly (ZMod p) m
  let A := MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ
  let E := eagonNorthcottComplex (genericTwoByMLin ℤ m)
  let Ep := eagonNorthcottComplex (genericTwoByMLin (ZMod p) m)
  let g : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let inc : S →+* Rp := MvPolynomial.map g
  let u' : Fin (k + 1) → ⋀[Rp]^(k + 2) (Fin m → Rp) := u
  let eB (a : Fin (k + 1)) (s : Set.powersetCard (Fin m) (k + 2)) : ↑(Ep.X (k + 1)) :=
    fun b => if b = a then extB Rp m (k + 2) s else 0
  let eBS (a : Fin (k + 1)) (s : Set.powersetCard (Fin m) (k + 2)) : ↑(E.X (k + 1)) :=
    fun b => if b = a then extB S m (k + 2) s else 0
  have heB_bc (a s) : enBC g m (k + 1) (eBS a s) = eB a s := funext fun b => by
    rw [enBC_succ_apply]
    change extBC inc m (k + 2) (if b = a then extB S m (k + 2) s else 0) =
      if b = a then extB Rp m (k + 2) s else 0
    split_ifs <;> [exact extBC_extB inc m (k + 2) s; simp]
  have hu_eq : u = ∑ a : Fin (k + 1), ∑ s : Set.powersetCard (Fin m) (k + 2),
      ((extB Rp m (k + 2)).repr (u' a) s) • eB a s := funext fun b => by
    change u' b = (∑ a, ∑ s, ((extB Rp m (k + 2)).repr (u' a) s) •
      (fun b => if b = a then extB Rp m (k + 2) s else 0)) b
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte]; exact ((extB Rp m (k + 2)).sum_repr (u' b)).symm
    · intro a _ hab; simp [hab.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  conv_lhs => rw [hu_eq]
  conv_rhs => rw [hu_eq]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
  set c := (extB Rp m (k + 2)).repr (u' a) s
  rw [← c.support_sum_monomial_coeff]
  simp only [Finset.sum_smul, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  set t := c.coeff α
  have hmon : MvPolynomial.monomial α t = MvPolynomial.C t * inc (MvPolynomial.monomial α 1) := by
    rw [MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one]
  have ha₀ : (MvPolynomial.monomial α (1 : ℤ)) ∈ A α.degree := MvPolynomial.isHomogeneous_monomial 1 rfl
  by_cases hcond : k + 2 ≤ n ∧ α.degree = n - (k + 2)
  · let z₀ : enSubmod m (k + 1) n := coordToEnSubmod m k n a s ⟨MvPolynomial.monomial α 1, hcond.2 ▸ ha₀⟩
    have hterm : (MvPolynomial.monomial α t) • eB a s = enι p m n (k + 1) (z₀ ⊗ₜ[ℤ] t) := by
      rw [enι_tmul, hmon]; funext b
      rw [enX_smul_apply, enX_smul_apply, enBC_succ_apply]
      change (MvPolynomial.C t * inc (MvPolynomial.monomial α 1)) • (if b = a then extB Rp m (k + 2) s else 0) =
        MvPolynomial.C t • extBC inc m (k + 2) (if k + 2 ≤ n ∧ b = a then MvPolynomial.monomial α 1 • extB S m (k + 2) s else 0)
      simp only [hcond.1, true_and]; split_ifs <;> simp [extBC_smul, extBC_extB, mul_smul]
    rw [hterm, enι_d, enπ_enι, enπ_enι]
  · have hrhs : enπ p m n (k + 1) ((MvPolynomial.monomial α t) • eB a s) = 0 := by
      rw [enπ_succ]
      split_ifs with hn
      · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun t' _ => ?_
        have hne : α.degree ≠ n - (k + 2) := fun h => hcond ⟨hn, h⟩
        rw [enX_smul_apply]
        by_cases hba : b = a <;> by_cases hts : t' = s
        · subst hba hts
          change (coordToEnSubmod m k n b t').rTensor (ZMod p) (rpDegProj m (n - (k + 2))
            ((extB Rp m (k + 2)).repr (MvPolynomial.monomial α t • (if b = b then extB Rp m (k + 2) t' else 0)) t')) = 0
          simp only [↓reduceIte, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            Module.Basis.repr_self, Finsupp.single_apply, mul_one, hmon]
          rw [rpDegProj_C_mul_map m (n - (k + 2)) α.degree t ha₀]; simp [hne]
        · change (coordToEnSubmod m k n b t').rTensor (ZMod p) (rpDegProj m (n - (k + 2))
            ((extB Rp m (k + 2)).repr (MvPolynomial.monomial α t • (if b = a then extB Rp m (k + 2) s else 0)) t')) = 0
          simp [hba, hts]
        · change (coordToEnSubmod m k n b t').rTensor (ZMod p) (rpDegProj m (n - (k + 2))
            ((extB Rp m (k + 2)).repr (MvPolynomial.monomial α t • (if b = a then extB Rp m (k + 2) s else 0)) t')) = 0
          simp [hba]
        · change (coordToEnSubmod m k n b t').rTensor (ZMod p) (rpDegProj m (n - (k + 2))
            ((extB Rp m (k + 2)).repr (MvPolynomial.monomial α t • (if b = a then extB Rp m (k + 2) s else 0)) t')) = 0
          simp [hba]
      · rfl
    have hlhs : enπ p m n k ((Ep.d (k + 1) k).hom ((MvPolynomial.monomial α t) • eB a s)) = 0 := by
      rw [← heB_bc a s, hmon, mul_smul, en_d_smul, en_d_smul, ← enBC_d g m k (eBS a s)]
      cases k with
      | zero =>
        let y0 : S := (E.d 1 0).hom (eBS a s)
        have hd0 : y0 ∈ A 2 := by
          let v := ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)
          have hdet : y0 = MvPolynomial.X (0, v 0) * MvPolynomial.X (1, v 1) -
              MvPolynomial.X (0, v 1) * MvPolynomial.X (1, v 0) := by
            have h1 : eBS a s = (fun _ : Fin 1 => extB S m 2 s) := funext fun b => by
              change (if b = a then extB S m 2 s else 0) = _; simp [Fin.eq_zero b, Fin.eq_zero a]
            change (E.d 1 0).hom (eBS a s) = _; rw [h1]
            change ((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d 1 0).hom (fun _ => extB S m 2 s) = _
            rw [show extB S m 2 s = exteriorPower.ιMulti S 2 ![Pi.single (v 0) 1, Pi.single (v 1) 1] by
              rw [extB_eq_ιMulti]; congr 1; funext j; fin_cases j <;> rfl, eagonNorthcottComplex_d_zero_ιMulti]
            simp only [genericTwoByMLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
              Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]; rfl
          rw [hdet]; simpa [show (2 : ℕ) = 1 + 1 from rfl] using (A 2).sub_mem
            ((MvPolynomial.isHomogeneous_X ℤ (0, v 0)).mul (MvPolynomial.isHomogeneous_X ℤ (1, v 1)))
            ((MvPolynomial.isHomogeneous_X ℤ (0, v 1)).mul (MvPolynomial.isHomogeneous_X ℤ (1, v 0)))
        rw [enπ_zero]
        change ((enSubmodEquivZero m n).symm.toLinearMap.rTensor (ZMod p))
          (rpDegProj m n (MvPolynomial.C t * (inc (MvPolynomial.monomial α 1) * inc y0))) = 0
        have hne2 : α.degree + 2 ≠ n := by omega
        rw [← map_mul inc, rpDegProj_C_mul_map m n (α.degree + 2) t (SetLike.GradedMul.mul_mem ha₀ hd0)]
        simp [hne2]
      | succ j =>
        rw [enπ_succ]
        split_ifs with hn
        · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun t' _ => ?_
          have hcoef : (extB S m (j + 2)).repr (((E.d (j + 2) (j + 1)).hom (eBS a s) : Fin (j + 1) → _) b) t' ∈ A 1 := by
            rw [en_d_succ_apply ℤ m j (eBS a s) b, map_add, Finsupp.coe_add, Pi.add_apply]
            refine (A 1).add_mem ?_ ?_ <;> dsimp [eBS] <;> split_ifs <;>
              first | exact extB_repr_koszulDiff_mem 0 (j + 2) s t' | exact extB_repr_koszulDiff_mem 1 (j + 2) s t' | simp
          have hrepr : (extB Rp m (j + 2)).repr
              ((((MvPolynomial.C t : Rp) • (inc (MvPolynomial.monomial α 1) •
                enBC g m (j + 1) ((E.d (j + 2) (j + 1)).hom (eBS a s))) : Ep.X (j + 1)) : Fin (j + 1) → _) b) t' =
              MvPolynomial.C t * inc (MvPolynomial.monomial α 1 *
                (extB S m (j + 2)).repr (((E.d (j + 2) (j + 1)).hom (eBS a s) : Fin (j + 1) → _) b) t') := by
            rw [enX_smul_apply, enX_smul_apply, enBC_succ_apply, map_smul, map_smul,
              Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply,
              smul_eq_mul, smul_eq_mul, extB_repr_extBC, map_mul]
          have hne1 : α.degree + 1 ≠ n - (j + 2) := by omega
          rw [hrepr, rpDegProj_C_mul_map m (n - (j + 2)) (α.degree + 1) t (SetLike.GradedMul.mul_mem ha₀ hcoef)]
          simp [hne1]
        · rfl
    rw [hlhs, hrhs, map_zero]

private lemma free_ite_submod {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (P : Prop) [Decidable P] (S : Submodule R M) [Module.Free R S] :
    Module.Free R ↥(if P then S else (⊥ : Submodule R M)) := by
  by_cases h : P
  · exact Module.Free.of_equiv (LinearEquiv.ofEq _ _ (ite_eq_left h)).symm
  · have : Module.Free R (⊥ : Submodule R M) := Module.Free.of_subsingleton R _
    exact Module.Free.of_equiv (LinearEquiv.ofEq _ _ (ite_eq_right h)).symm

private lemma finite_ite_submod {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (P : Prop) [Decidable P] (S : Submodule R M) [Module.Finite R S] :
    Module.Finite R ↥(if P then S else (⊥ : Submodule R M)) := by
  by_cases h : P
  · exact Module.Finite.equiv (LinearEquiv.ofEq _ _ (ite_eq_left h)).symm
  · exact Module.Finite.equiv (LinearEquiv.ofEq _ _ (ite_eq_right h)).symm

private lemma enChain_d_hom (m n k : ℕ) : ((enChain m n).d (k + 1) k).hom = enDiff m n k := by
  simp [enChain]; rfl

private lemma enChain_d_val (m n k : ℕ) (w : enSubmod m (k + 1) n) :
    (((enChain m n).d (k + 1) k).hom w : enSubmod m k n).1 =
      ((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d (k + 1) k).hom w.1 :=
  congrArg Subtype.val (LinearMap.congr_fun (enChain_d_hom m n k) w)

private lemma enChain_free (m n k : ℕ) : Module.Free ℤ ((enChain m n).X k) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ
  have hAfree (d : ℕ) : Module.Free ℤ (A d) :=
    Module.Free.of_equiv ((LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported _ ℤ d)).trans
      (AddMonoidAlgebra.supportedEquivFinsupp _)).symm
  cases k with
  | zero => exact Module.Free.of_equiv (enSubmodEquivZero m n).symm
  | succ j =>
    have : Module.Free ℤ (A (n - (j + 2))) := hAfree _
    have : Module.Free ℤ ↥(if j + 2 ≤ n then A (n - (j + 2)) else ⊥) := free_ite_submod (j + 2 ≤ n) (A (n - (j + 2)))
    exact Module.Free.of_equiv (enSubmodEquivSucc m j n).symm

private lemma enChain_finite (m n k : ℕ) : Module.Finite ℤ ((enChain m n).X k) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ
  have hAfin (d : ℕ) : Module.Finite ℤ (A d) := Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg _ ℤ d)
  cases k with
  | zero => exact Module.Finite.equiv (enSubmodEquivZero m n).symm
  | succ j =>
    have : Module.Finite ℤ (A (n - (j + 2))) := hAfin _
    have : Module.Finite ℤ ↥(if j + 2 ≤ n then A (n - (j + 2)) else ⊥) := finite_ite_submod (j + 2 ≤ n) (A (n - (j + 2)))
    exact Module.Finite.equiv (enSubmodEquivSucc m j n).symm

private lemma tensorZMod_d_eq (m n p k : ℕ) (x : (tensorZModComplex (enChain m n) p).X (k + 1)) :
    (((tensorZModComplex (enChain m n) p).d (k + 1) k).hom x : enSubmod m k n ⊗[ℤ] ZMod p) =
      (enDiff m n k).rTensor (ZMod p) (x : enSubmod m (k + 1) n ⊗[ℤ] ZMod p) := by
  have hf : ((tensorZModComplex (enChain m n) p).d (k + 1) k).hom =
      ((enChain m n).d (k + 1) k).hom.rTensor (ZMod p) :=
    TensorProduct.ext' fun a b => by
      change (((enChain m n).d (k + 1) k ▷ ModuleCat.of ℤ (ZMod p)).hom (a ⊗ₜ[ℤ] b)) = _
      exact ModuleCat.MonoidalCategory.whiskerRight_apply _ _ a b
  rw [hf, enChain_d_hom]; rfl

private lemma rTensor_enDiff_exact (m n q p : ℕ) [Fact p.Prime] :
    Function.Exact ((enDiff m n (q + 1)).rTensor (ZMod p)) ((enDiff m n q).rTensor (ZMod p)) := by
  let E := eagonNorthcottComplex (genericTwoByMLin ℤ m)
  let Ep := eagonNorthcottComplex (genericTwoByMLin (ZMod p) m)
  have hcomp0 (y : enSubmod m (q + 1 + 1) n ⊗[ℤ] ZMod p) :
      (enDiff m n q).rTensor (ZMod p) ((enDiff m n (q + 1)).rTensor (ZMod p) y) = 0 := by
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearMap.rTensor_tmul]
      rw [show enDiff m n q (enDiff m n (q + 1) a) = 0 from Subtype.ext (E.d_comp_d_apply (q + 1 + 1) (q + 1) q a.1),
        TensorProduct.zero_tmul]
    | add _ _ h1 h2 => rw [map_add, map_add, h1, h2, add_zero]
  intro x; constructor
  · intro hx
    have hcyc : (Ep.d (q + 1) q).hom (enι p m n (q + 1) x) = 0 := by
      rw [enι_d]; exact (congrArg (enι p m n q) hx).trans (map_zero _)
    obtain ⟨u, hu⟩ := (exact_genericEN_field (ZMod p) m q (enι p m n (q + 1) x)).1 hcyc
    exact ⟨enπ p m n (q + 1 + 1) u, by
      rw [← enπ_d p m n (q + 1) u]; exact (congrArg (enπ p m n (q + 1)) hu).trans (enπ_enι p m n (q + 1) x)⟩
  · rintro ⟨a, ha⟩; rw [← ha]; exact hcomp0 a

private lemma enChain_tensorZMod_exactAt (m n q p : ℕ) (hprime : p.Prime) :
    (tensorZModComplex (enChain m n) p).ExactAt (q + 1) := by
  have : Fact p.Prime := ⟨hprime⟩
  rw [HomologicalComplex.exactAt_iff' _ (q + 1 + 1) (q + 1) q (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  intro x
  change ((tensorZModComplex (enChain m n) p).d (q + 1) q).hom x = 0 ↔
    ∃ u : (tensorZModComplex (enChain m n) p).X (q + 1 + 1),
      ((tensorZModComplex (enChain m n) p).d (q + 1 + 1) (q + 1)).hom u = x
  simp_rw [tensorZMod_d_eq]
  exact rTensor_enDiff_exact m n q p x

theorem genericEagonNorthcottComplex_exactAt_int_aux (m q : ℕ) :
    (eagonNorthcottComplex (genericTwoByMLin ℤ m)).ExactAt (q + 1) := by
  classical
  let S := TwoByMMatrixPoly ℤ m
  let A := MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ
  let E := eagonNorthcottComplex (genericTwoByMLin ℤ m)
  rw [HomologicalComplex.exactAt_iff' E (q + 2) (q + 1) q (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change Function.Exact (E.d (q + 2) (q + 1)).hom (E.d (q + 1) q).hom
  refine LinearMap.exact_of_comp_of_mem_range (LinearMap.ext fun z => E.d_comp_d_apply (q + 2) (q + 1) q z) fun z hz => ?_
  let z' : Fin (q + 1) → ⋀[S]^(q + 2) (Fin m → S) := z
  let M := Finset.univ.sup fun a : Fin (q + 1) => Finset.univ.sup fun s : Set.powersetCard (Fin m) (q + 2) =>
    (DirectSum.decompose A ((extB S m (q + 2)).repr (z' a) s)).support.sup id
  have hz_sum : ∑ n ∈ Finset.range (q + 2 + M + 1), enProj m (q + 1) n z = z := funext fun a => by
    have hsum_app (s : Finset ℕ) : ((∑ n ∈ s, enProj m (q + 1) n z : E.X (q + 1)) : Fin (q + 1) → _) a =
        ∑ n ∈ s, projExt m (q + 2) n (z' a) := by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        exact congrArg₂ (· + ·) (enProj_succ_apply m q k z a) ih
    change ((∑ n ∈ Finset.range (q + 2 + M + 1), enProj m (q + 1) n z : E.X (q + 1)) : Fin (q + 1) → _) a = z' a
    rw [hsum_app]; conv_rhs => rw [← (extB S m (q + 2)).sum_repr (z' a)]
    dsimp only [projExt, LinearMap.coe_mk, AddHom.coe_mk]
    have hsub : ∀ s, (DirectSum.decompose A ((extB S m (q + 2)).repr (z' a) s)).support ⊆ Finset.range (M + 1) := fun s d hd =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := id) hd)
        (le_trans (Finset.le_sup (f := fun t => (DirectSum.decompose A ((extB S m (q + 2)).repr (z' a) t)).support.sup id)
          (Finset.mem_univ s)) (Finset.le_sup (f := fun b => Finset.univ.sup fun t =>
            (DirectSum.decompose A ((extB S m (q + 2)).repr (z' b) t)).support.sup id) (Finset.mem_univ a)))))
    have hsum1 (s) : (∑ n ∈ Finset.range (q + 2 + M + 1), if q + 2 ≤ n then
        GradedAlgebra.proj A (n - (q + 2)) ((extB S m (q + 2)).repr (z' a) s) else 0) = (extB S m (q + 2)).repr (z' a) s := by
      have hbij : (∑ n ∈ Finset.range (q + 2 + M + 1), if q + 2 ≤ n then
          GradedAlgebra.proj A (n - (q + 2)) ((extB S m (q + 2)).repr (z' a) s) else 0) =
          ∑ d ∈ Finset.range (M + 1), GradedAlgebra.proj A d ((extB S m (q + 2)).repr (z' a) s) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_bij (fun n _ => n - (q + 2)) (fun n hn => by simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega)
          (fun n₁ hn₁ n₂ hn₂ heq => by simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂; omega)
          (fun d hd => ⟨q + 2 + d, by simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega, by omega⟩) (fun _ _ => rfl)
      rw [hbij]
      exact (Finset.sum_subset (hsub s) fun d _ hd => by simp [DFinsupp.notMem_support_iff.mp hd]).symm.trans
        (DirectSum.sum_support_decompose A _)
    calc (∑ n ∈ Finset.range (q + 2 + M + 1), if q + 2 ≤ n then
            ∑ s, GradedAlgebra.proj A (n - (q + 2)) ((extB S m (q + 2)).repr (z' a) s) • extB S m (q + 2) s else 0)
        = ∑ n ∈ Finset.range (q + 2 + M + 1), ∑ s, (if q + 2 ≤ n then
            GradedAlgebra.proj A (n - (q + 2)) ((extB S m (q + 2)).repr (z' a) s) else 0) • extB S m (q + 2) s :=
          Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
      _ = ∑ s, (∑ n ∈ Finset.range (q + 2 + M + 1), if q + 2 ≤ n then
            GradedAlgebra.proj A (n - (q + 2)) ((extB S m (q + 2)).repr (z' a) s) else 0) • extB S m (q + 2) s := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => Finset.sum_smul.symm
      _ = ∑ s, (extB S m (q + 2)).repr (z' a) s • extB S m (q + 2) s := Finset.sum_congr rfl fun s _ => by rw [hsum1 s]
  suffices hdeg : ∀ n, ∃ w : E.X (q + 2), (E.d (q + 2) (q + 1)).hom w = enProj m (q + 1) n z by
    choose ws hws using hdeg
    exact ⟨∑ n ∈ Finset.range (q + 2 + M + 1), ws n, by rw [map_sum]; simpa [hws] using hz_sum⟩
  intro n
  have hCex := exactAt_of_forall_prime_tensorZMod (enChain m n) (enChain_free m n) (enChain_finite m n) q
    (enChain_tensorZMod_exactAt m n q)
  have hexn := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((HomologicalComplex.exactAt_iff' (enChain m n) (q + 2) (q + 1) q (by simp) (by simp)).1 hCex)
  change Function.Exact ((enChain m n).d (q + 2) (q + 1)).hom ((enChain m n).d (q + 1) q).hom at hexn
  obtain ⟨w, hw⟩ := (hexn ⟨enProj m (q + 1) n z, ⟨z, rfl⟩⟩).1 (Subtype.ext (by
    rw [enChain_d_val, ← enProj_d m q n z, hz, map_zero]; rfl))
  exact ⟨w.1, (enChain_d_val m n (q + 1) w).symm.trans (congrArg Subtype.val hw)⟩

end GenericIntAcyclicity

end Lib.General.Algebra.Determinantal
