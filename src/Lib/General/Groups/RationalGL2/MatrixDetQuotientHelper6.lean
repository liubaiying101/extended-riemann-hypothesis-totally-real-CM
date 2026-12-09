module

public import Lib.General.Groups.RationalGL2.GL2Monoidal
public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper5
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper part 6 for `MatrixDetQuotient`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixDetQuotientHelper

universe u

section

variable (k : Type u) [Field k]

noncomputable def splitRingEquiv (r : ℕ) :
    matrixCoordRing k r ⊗[k] matrixCoordRing k 1 ≃ₐ[k] matrixCoordRing k (r + 1) :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift
      (MvPolynomial.rename (fun v ↦ (splitVarEquiv r).symm (Sum.inl v)))
      (MvPolynomial.rename (fun w ↦ (splitVarEquiv r).symm (Sum.inr w)))
      (fun _ _ ↦ Commute.all _ _))
    (MvPolynomial.aeval (Sum.elim
      (fun v ↦ MvPolynomial.X v ⊗ₜ[k] (1 : matrixCoordRing k 1))
      (fun w ↦ (1 : matrixCoordRing k r) ⊗ₜ[k] MvPolynomial.X w) ∘ splitVarEquiv r))
    (MvPolynomial.algHom_ext fun v ↦ by
      cases h : splitVarEquiv r v with
      | inl x =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, Function.comp_apply, h,
          Sum.elim_inl, Algebra.TensorProduct.lift_tmul, MvPolynomial.rename_X, map_one, mul_one]
        exact congrArg MvPolynomial.X ((splitVarEquiv r).symm_apply_eq.mpr h.symm)
      | inr y =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, Function.comp_apply, h,
          Sum.elim_inr, Algebra.TensorProduct.lift_tmul, MvPolynomial.rename_X, map_one, one_mul]
        exact congrArg MvPolynomial.X ((splitVarEquiv r).symm_apply_eq.mpr h.symm))
    (Algebra.TensorProduct.ext
      (MvPolynomial.algHom_ext fun v ↦ by simp)
      (MvPolynomial.algHom_ext fun w ↦ by simp))

lemma isHomogeneous_rename {σ τ : Type*} (f : σ → τ) {n : ℕ}
    {p : MvPolynomial σ k} (hp : p.IsHomogeneous n) :
    (MvPolynomial.rename f p).IsHomogeneous n := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hdeg : s.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact (MvPolynomial.mem_homogeneousSubmodule n p).mp hp (MvPolynomial.mem_support_iff.mp hs)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.rename_C]
  have hprod : (MvPolynomial.rename f (s.prod fun v e ↦ (MvPolynomial.X v : MvPolynomial σ k) ^ e)).IsHomogeneous s.degree := by
    clear hs hdeg
    induction s using Finsupp.induction with
    | zero => simp [MvPolynomial.isHomogeneous_one]
    | single_add v e s hv he ih =>
      rw [Finsupp.degree_eq_weight_one, map_add, ← Finsupp.degree_eq_weight_one,
        Finsupp.degree_single,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      simp only [Finsupp.prod_single_index, pow_zero]
      rw [map_mul, map_pow, MvPolynomial.rename_X]
      exact (by simp [one_mul] : 1 * e + s.degree = e + s.degree) ▸
        ((MvPolynomial.isHomogeneous_X k (f v)).pow e).mul ih
  rw [hdeg] at hprod
  exact zero_add n ▸ (MvPolynomial.isHomogeneous_C _ _).mul hprod

noncomputable def projDegHom (r n : ℕ) : matrixCoordObj k r ⟶ matrixCoordDegObj k r n :=
  let _ := (matrixCoordObj k r).instComodule
  let _ := (matrixCoordDegObj k r n).instComodule
  let φ : matrixCoordObj k r →ₗ[k] matrixCoordDegObj k r n :=
    { toFun := fun (p : matrixCoordObj k r) ↦
        let p0 : matrixCoordRing k r := p
        ⟨(MvPolynomial.homogeneousComponent n p0 : matrixCoordExtObj k k r),
          (MvPolynomial.mem_homogeneousSubmodule n _).mpr
            (MvPolynomial.homogeneousComponent_isHomogeneous n p0)⟩
      map_add' := fun a b ↦ Subtype.ext (by
        let a0 : matrixCoordRing k r := a
        let b0 : matrixCoordRing k r := b
        exact map_add (MvPolynomial.homogeneousComponent n) a0 b0)
      map_smul' := fun c a ↦ Subtype.ext (by
        let a0 : matrixCoordRing k r := a
        exact map_smul (MvPolynomial.homogeneousComponent n) c a0) }
  { toLinearMap := φ
    map_coact := LinearMap.ext fun (p : matrixCoordObj k r) ↦ by
      let p0 : matrixCoordRing k r := p
      change φ.rTensor (OGL2 k) (matrixCoordCoactAlgHom k k r p0) =
        TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := matrixCoordDegObj k r n) (φ p)
      have hφ_sum : φ p = ∑ s ∈ p0.support,
          φ (MvPolynomial.monomial s (p0.coeff s) : matrixCoordExtObj k k r) := by
        apply Subtype.ext
        have hcoe : (∑ s ∈ p0.support, φ (MvPolynomial.monomial s (p0.coeff s) : matrixCoordExtObj k k r) :
            matrixCoordDegObj k r n).1 =
            ∑ s ∈ p0.support, (φ (MvPolynomial.monomial s (p0.coeff s) : matrixCoordExtObj k k r)).1 :=
          map_sum (SMulMemClass.subtype (matrixCoordDegSubcomodule k k r n)) _ _
        erw [hcoe]
        change MvPolynomial.homogeneousComponent n p0 =
          ∑ s ∈ p0.support, MvPolynomial.homogeneousComponent n (MvPolynomial.monomial s (p0.coeff s))
        conv_lhs => rw [p0.as_sum]
        exact map_sum (MvPolynomial.homogeneousComponent n) _ _
      conv_rhs => rw [hφ_sum, map_sum]
      conv_lhs => rw [p0.as_sum, map_sum]
      erw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      let m := s.degree
      let q : matrixCoordDegObj k r m :=
        ⟨(MvPolynomial.monomial s (p0.coeff s) : matrixCoordExtObj k k r),
          (MvPolynomial.mem_homogeneousSubmodule m _).mpr
            (MvPolynomial.isHomogeneous_monomial (p0.coeff s) (by rfl) :
              (MvPolynomial.monomial s (p0.coeff s)).IsHomogeneous m)⟩
      let sub_m : matrixCoordDegObj k r m →ₗ[k] matrixCoordObj k r :=
        SMulMemClass.subtype (matrixCoordDegSubcomodule k k r m)
      have hco_q : matrixCoordCoactAlgHom k k r (q.1 : matrixCoordRing k r) =
          sub_m.rTensor (OGL2 k)
            (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := matrixCoordDegObj k r m) q) := by
        erw [TauCeti.Subcomodule.subtype_rTensor_coact]; rfl
      have hq_val : (q.1 : matrixCoordRing k r) = MvPolynomial.monomial s (p0.coeff s) := rfl
      rw [← hq_val, hco_q, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
      by_cases hmn : m = n
      · subst hmn
        have hcomp : φ.comp sub_m = LinearMap.id := by
          ext x
          apply Subtype.ext
          change MvPolynomial.homogeneousComponent m (x.1 : matrixCoordRing k r) = x.1
          rw [MvPolynomial.homogeneousComponent_of_mem x.2]
          exact ite_eq_left rfl
        rw [hcomp, LinearMap.rTensor_id_apply]
        congr 1
        apply Subtype.ext
        change q.1 = MvPolynomial.homogeneousComponent m (q.1 : matrixCoordRing k r)
        rw [MvPolynomial.homogeneousComponent_of_mem q.2]
        exact (ite_eq_left rfl).symm
      · have hzero (x : matrixCoordDegObj k r m) :
            MvPolynomial.homogeneousComponent n (x.1 : matrixCoordRing k r) = 0 := by
          rw [MvPolynomial.homogeneousComponent_of_mem x.2]
          exact ite_eq_right (Ne.symm hmn)
        have hcomp : φ.comp sub_m = 0 := by
          ext x; exact Subtype.ext (hzero x)
        rw [hcomp, LinearMap.rTensor_zero, LinearMap.zero_apply]
        have hq0 : φ (q.1 : matrixCoordObj k r) = 0 := Subtype.ext (hzero q)
        rw [hq0, map_zero] }

lemma tensor_map_quot_lift {A B C D W : GL2Mod k}
    (qA : A ⟶ C) (hqA : Function.Surjective qA)
    (qB : B ⟶ D) (hqB : Function.Surjective qB)
    (f : tensorGL2 k A B ⟶ W)
    (hkerA : ∀ a : A, ∀ b : B, qA a = 0 → f (a ⊗ₜ[k] b) = 0)
    (hkerB : ∀ a : A, ∀ b : B, qB b = 0 → f (a ⊗ₜ[k] b) = 0) :
    ∃ g : tensorGL2 k C D ⟶ W,
      tensorMapGL2 k qA qB ≫ g = f := by
  let _ := A.instComodule; let _ := B.instComodule; let _ := C.instComodule; let _ := D.instComodule
  let _ := TauCeti.Comodule.tensor k (OGL2 k) A B
  let _ := TauCeti.Comodule.tensor k (OGL2 k) C B
  let _ := TauCeti.Comodule.tensor k (OGL2 k) C D
  let K₁ := LinearMap.ker qA.toLinearMap
  have hqA_lin : LinearMap.range qA.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hqA
  let e₁ : (A ⧸ K₁) ≃ₗ[k] C := LinearMap.quotKerEquivOfSurjective qA.toLinearMap hqA
  have he₁_mk (a : A) : e₁ (Submodule.Quotient.mk a) = qA a := rfl
  let fLin : (A ⊗[k] B) →ₗ[k] W := f.toLinearMap
  let g₁_cur : C →ₗ[k] (B →ₗ[k] W) :=
    (K₁.liftQ (TensorProduct.curry fLin) (fun a ha ↦ LinearMap.ext fun b ↦ hkerA a b (LinearMap.mem_ker.mp ha))).comp
      e₁.symm.toLinearMap
  let g₁Lin : (C ⊗[k] B) →ₗ[k] W := TensorProduct.lift g₁_cur
  have hg₁_tmul (a : A) (b : B) : g₁Lin (qA a ⊗ₜ[k] b) = f (a ⊗ₜ[k] b) := by
    simp only [g₁Lin, g₁_cur, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← he₁_mk a, LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun (Submodule.liftQ_apply K₁ (TensorProduct.curry fLin) a) b
  have hsurj₁ : Function.Surjective (TensorProduct.map qA.toLinearMap (LinearMap.id : B →ₗ[k] B)) :=
    TensorProduct.map_surjective hqA Function.surjective_id
  let g₁HomLin : tensorGL2 k C B →ₗ[k] W := g₁Lin
  let g₁ : tensorGL2 k C B ⟶ W :=
    TauCeti.ComoduleCat.ofHom k (OGL2 k)
      { toLinearMap := g₁HomLin
        map_coact := LinearMap.ext fun cb ↦ by
          obtain ⟨ab, rfl⟩ := hsurj₁ (cb : C ⊗[k] B)
          have hcomp : g₁Lin.comp (TensorProduct.map qA.toLinearMap (LinearMap.id : B →ₗ[k] B)) = fLin :=
            TensorProduct.ext' fun a b ↦ hg₁_tmul a b
          have h1 : g₁Lin.rTensor (OGL2 k)
              (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := tensorGL2 k C B)
                (TensorProduct.map qA.toLinearMap LinearMap.id ab)) =
              fLin.rTensor (OGL2 k)
                (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := tensorGL2 k A B) ab) := by
            have hc := (TauCeti.Comodule.Hom.tensorMap qA (TauCeti.Comodule.Hom.id k (OGL2 k) B)).map_coact_apply ab
            erw [← hc, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp]
            rfl
          have h2 : TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := W)
              (g₁Lin (TensorProduct.map qA.toLinearMap LinearMap.id ab)) =
              fLin.rTensor (OGL2 k)
                (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := tensorGL2 k A B) ab) := by
            have hEq : g₁Lin (TensorProduct.map qA.toLinearMap LinearMap.id ab) = fLin ab := by
              rw [← LinearMap.comp_apply, hcomp]
            rw [hEq]
            exact (f.map_coact_apply ab).symm
          exact h1.trans h2.symm }
  let K₂ := LinearMap.ker qB.toLinearMap
  let e₂ : (B ⧸ K₂) ≃ₗ[k] D := LinearMap.quotKerEquivOfSurjective qB.toLinearMap hqB
  have he₂_mk (b : B) : e₂ (Submodule.Quotient.mk b) = qB b := rfl
  let fFlip : B →ₗ[k] (C →ₗ[k] W) :=
    { toFun := fun b ↦
        { toFun := fun c ↦ g₁Lin (c ⊗ₜ[k] b)
          map_add' := fun c₁ c₂ ↦ by rw [TensorProduct.add_tmul, map_add]
          map_smul' := fun r c ↦ by dsimp; rw [← TensorProduct.smul_tmul', map_smul] }
      map_add' := fun b₁ b₂ ↦ LinearMap.ext fun c ↦ by dsimp; rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun r b ↦ LinearMap.ext fun c ↦ by dsimp; rw [TensorProduct.tmul_smul, map_smul] }
  have hker₂ : ∀ b ∈ K₂, fFlip b = 0 := fun b hb ↦ LinearMap.ext fun c ↦ by
    obtain ⟨a, rfl⟩ := hqA c
    change g₁Lin (qA a ⊗ₜ[k] b) = 0
    rw [hg₁_tmul]
    exact hkerB a b hb
  let g₂_cur : D →ₗ[k] (C →ₗ[k] W) :=
    (K₂.liftQ fFlip (fun b hb ↦ hker₂ b (LinearMap.mem_ker.mp hb))).comp e₂.symm.toLinearMap
  let g₂Lin : (C ⊗[k] D) →ₗ[k] W :=
    TensorProduct.lift
      { toFun := fun c ↦
          { toFun := fun d ↦ g₂_cur d c
            map_add' := fun d₁ d₂ ↦ by rw [map_add]; rfl
            map_smul' := fun r d ↦ by rw [map_smul]; rfl }
        map_add' := fun c₁ c₂ ↦ LinearMap.ext fun d ↦ by simp [map_add]
        map_smul' := fun r c ↦ LinearMap.ext fun d ↦ by simp [map_smul] }
  have hg₂_tmul (c : C) (b : B) : g₂Lin (c ⊗ₜ[k] qB b) = g₁Lin (c ⊗ₜ[k] b) := by
    simp only [g₂Lin, g₂_cur, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← he₂_mk b, LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun (Submodule.liftQ_apply K₂ fFlip b) c
  have hsurj₂ : Function.Surjective (TensorProduct.map (LinearMap.id : C →ₗ[k] C) qB.toLinearMap) :=
    TensorProduct.map_surjective Function.surjective_id hqB
  let g₂HomLin : tensorGL2 k C D →ₗ[k] W := g₂Lin
  let g₂ : tensorGL2 k C D ⟶ W :=
    TauCeti.ComoduleCat.ofHom k (OGL2 k)
      { toLinearMap := g₂HomLin
        map_coact := LinearMap.ext fun cd ↦ by
          obtain ⟨cb, rfl⟩ := hsurj₂ (cd : C ⊗[k] D)
          have hcomp : g₂Lin.comp (TensorProduct.map (LinearMap.id : C →ₗ[k] C) qB.toLinearMap) = g₁Lin :=
            TensorProduct.ext' fun c b ↦ hg₂_tmul c b
          have h1 : g₂Lin.rTensor (OGL2 k)
              (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := tensorGL2 k C D)
                (TensorProduct.map LinearMap.id qB.toLinearMap cb)) =
              g₁Lin.rTensor (OGL2 k)
                (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := tensorGL2 k C B) cb) := by
            have hc := (TauCeti.Comodule.Hom.tensorMap (TauCeti.Comodule.Hom.id k (OGL2 k) C) qB).map_coact_apply cb
            erw [← hc, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp]
            rfl
          have h2 : TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := W)
              (g₂Lin (TensorProduct.map LinearMap.id qB.toLinearMap cb)) =
              g₁Lin.rTensor (OGL2 k)
                (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := tensorGL2 k C B) cb) := by
            have hEq : g₂Lin (TensorProduct.map LinearMap.id qB.toLinearMap cb) = g₁Lin cb := by
              rw [← LinearMap.comp_apply, hcomp]
            rw [hEq]
            exact (g₁.map_coact_apply cb).symm
          exact h1.trans h2.symm }
  refine ⟨g₂, ?_⟩
  ext ab
  induction ab using TensorProduct.inductionOn with
  | add x y hx hy => erw [map_add, map_add]; rw [hx, hy]
  | tmul a b =>
    change g₂Lin (qA a ⊗ₜ[k] qB b) = f (a ⊗ₜ[k] b)
    rw [hg₂_tmul, hg₁_tmul]

end

end MatrixDetQuotientHelper

end RationalGL2
