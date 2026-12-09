module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper11
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper5
import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper7
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section BasisCoactions

abbrev bTmul {R : Type} [CommRing R] {M : RationalGL2.BMod R}
    (m : M) (c : RationalGL2.OB R) : ↥M ⊗[R] RationalGL2.OB R :=
  m ⊗ₜ[R] c

def tensorCombineB {R : Type} [CommRing R] {M N : RationalGL2.BMod R} :
    ((↥M ⊗[R] RationalGL2.OB R) ⊗[R] (↥N ⊗[R] RationalGL2.OB R)) →ₗ[R]
      (↥(RationalGL2.tensorB R M N) ⊗[R] RationalGL2.OB R) :=
  TauCeti.Comodule.tensorCombine (R := R) (C := RationalGL2.OB R) (M := M) (N := N)

lemma tensorCombineB_tmul {R : Type} [CommRing R] {M N : RationalGL2.BMod R}
    (m : M) (n : N) (c₁ c₂ : RationalGL2.OB R) :
    tensorCombineB (M := M) (N := N) (bTmul m c₁ ⊗ₜ[R] bTmul n c₂) =
      bTmul (M := RationalGL2.tensorB R M N) (m ⊗ₜ[R] n) (c₁ * c₂) :=
  TauCeti.Comodule.tensorCombine_tmul_tmul m c₁ n c₂

lemma mapCoactB_bTmul {R : Type} [CommRing R] {M N : RationalGL2.BMod R}
    (f : M →ₗ[R] N) (m : M) (c : RationalGL2.OB R) :
    mapCoactB f (bTmul m c) = bTmul (f m) c := rfl

lemma bTmul_zero_right {R : Type} [CommRing R] {M : RationalGL2.BMod R} (m : M) :
    bTmul m (0 : RationalGL2.OB R) = 0 :=
  TensorProduct.tmul_zero _ m

lemma bTmul_smul_left {R : Type} [CommRing R] {M : RationalGL2.BMod R}
    (r : R) (m : M) (c : RationalGL2.OB R) :
    bTmul (r • m) c = r • bTmul m c :=
  TensorProduct.smul_tmul' r m c

lemma bTmul_zsmul_left {M : RationalGL2.BMod ℤ} (n : ℤ) (m : M) (c : RationalGL2.OB ℤ) :
    bTmul (n • m) c = n • bTmul m c := by
  have h := bTmul_smul_left (R := ℤ) n m c
  rwa [intModule_smul_eq_zsmul, intModule_smul_eq_zsmul] at h

lemma bTmul_sum_left {R : Type} [CommRing R] {M : RationalGL2.BMod R} {ι : Type*}
    (s : Finset ι) (f : ι → M) (c : RationalGL2.OB R) :
    bTmul (∑ i ∈ s, f i) c = ∑ i ∈ s, bTmul (f i) c :=
  TensorProduct.sum_tmul s f c

lemma bTmul_sum_right {R : Type} [CommRing R] {M : RationalGL2.BMod R} {ι : Type*}
    (s : Finset ι) (m : M) (f : ι → RationalGL2.OB R) :
    bTmul m (∑ i ∈ s, f i) = ∑ i ∈ s, bTmul m (f i) := by
  rw [bTmul, TensorProduct.tmul_sum]

abbrev bStdR (R : Type) [CommRing R] : Module.Basis (Fin 2) R (RationalGL2.Std R) :=
  Pi.basisFun R (Fin 2)

abbrev bStdDualR (R : Type) [CommRing R] : Module.Basis (Fin 2) R (RationalGL2.StdDual R) :=
  (bStdR R).dualBasis

abbrev bStd : Module.Basis (Fin 2) ℤ (RationalGL2.Std ℤ) := bStdR ℤ

abbrev bStdDual : Module.Basis (Fin 2) ℤ (RationalGL2.StdDual ℤ) := bStdDualR ℤ

lemma coactB_resB_stdR (R : Type) [CommRing R] (j : Fin 2) :
    coactB ((RationalGL2.resB R).obj (RationalGL2.stdObj R)) (bStdR R j) =
      ∑ p : Fin 2, bTmul (M := (RationalGL2.resB R).obj (RationalGL2.stdObj R))
        (bStdR R p) (RationalGL2.borelEntry R p j) := by
  let _instS := RationalGL2.stdComodule R
  have hcoS :
      TauCeti.Comodule.coact (R := R) (C := RationalGL2.OGL2 R) (M := RationalGL2.Std R)
        (bStdR R j) = ∑ p : Fin 2, bStdR R p ⊗ₜ[R] RationalGL2.matEntry R p j := by
    rw [TauCeti.GeneralLinear.standardComodule_coact]
    simp [bStdR, RationalGL2.matEntry, TauCeti.GeneralLinear.genericMatrix_apply]
  change TauCeti.Comodule.corestrictCoact (M := RationalGL2.Std R)
    (RationalGL2.gl2ToB R).hom.toCoalgHom (bStdR R j) = _
  rw [TauCeti.Comodule.corestrictCoact_apply, hcoS, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rfl

lemma coactB_resB_std (j : Fin 2) :
    coactB ((RationalGL2.resB ℤ).obj (RationalGL2.stdObj ℤ)) (bStd j) =
      ∑ p : Fin 2, bTmul (M := (RationalGL2.resB ℤ).obj (RationalGL2.stdObj ℤ))
        (bStd p) (RationalGL2.borelEntry ℤ p j) :=
  coactB_resB_stdR ℤ j

lemma coactB_resB_stdDualR (R : Type) [CommRing R] (b : Fin 2) :
    coactB ((RationalGL2.resB R).obj (RationalGL2.stdDualObj R)) (bStdDualR R b) =
      ∑ q : Fin 2, bTmul (M := (RationalGL2.resB R).obj (RationalGL2.stdDualObj R))
        (bStdDualR R q)
        ((RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R b q))) := by
  let _instS := RationalGL2.stdComodule R
  let _instD := RationalGL2.stdDualComodule R
  have hcoS (k : Fin 2) :
      TauCeti.Comodule.coact (R := R) (C := RationalGL2.OGL2 R) (M := RationalGL2.Std R)
        (bStdR R k) = ∑ p : Fin 2, bStdR R p ⊗ₜ[R] RationalGL2.matEntry R p k := by
    rw [TauCeti.GeneralLinear.standardComodule_coact]
    simp [bStdR, RationalGL2.matEntry, TauCeti.GeneralLinear.genericMatrix_apply]
  have hcoD :
      TauCeti.Comodule.coact (R := R) (C := RationalGL2.OGL2 R) (M := RationalGL2.StdDual R)
        (bStdDualR R b) =
        ∑ q : Fin 2, bStdDualR R q ⊗ₜ[R] HopfAlgebra.antipode R (RationalGL2.matEntry R b q) := by
    rw [TauCeti.Comodule.dual_coact, TauCeti.Comodule.dualCoact_eq_sum (bStdR R) (bStdDualR R b)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hmc : TauCeti.Comodule.matrixCoefficient (R := R) (C := RationalGL2.OGL2 R)
        (M := RationalGL2.Std R) (bStdDualR R b) (bStdR R q) = RationalGL2.matEntry R b q := by
      rw [TauCeti.Comodule.matrixCoefficient_def, hcoS q, map_sum]
      fin_cases b <;> simp [bStdDualR, bStdR]
    rw [hmc]
  change TauCeti.Comodule.corestrictCoact (M := RationalGL2.StdDual R)
    (RationalGL2.gl2ToB R).hom.toCoalgHom (bStdDualR R b) = _
  rw [TauCeti.Comodule.corestrictCoact_apply, hcoD, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rfl

lemma coactB_resB_stdDual (b : Fin 2) :
    coactB ((RationalGL2.resB ℤ).obj (RationalGL2.stdDualObj ℤ)) (bStdDual b) =
      ∑ q : Fin 2, bTmul (M := (RationalGL2.resB ℤ).obj (RationalGL2.stdDualObj ℤ))
        (bStdDual q)
        ((RationalGL2.gl2ToB ℤ).hom (HopfAlgebra.antipode ℤ (RationalGL2.matEntry ℤ b q))) :=
  coactB_resB_stdDualR ℤ b

def tensorBBasis {R : Type} [CommRing R] {M N : RationalGL2.BMod R} {ι κ : Type}
    (bM : Module.Basis ι R M) (bN : Module.Basis κ R N) :
    Module.Basis (ι × κ) R (RationalGL2.tensorB R M N) :=
  bM.tensorProduct bN

lemma tensorBBasis_apply {R : Type} [CommRing R] {M N : RationalGL2.BMod R} {ι κ : Type}
    (bM : Module.Basis ι R M) (bN : Module.Basis κ R N) (p : ι × κ) :
    tensorBBasis bM bN p = (bM p.1 ⊗ₜ[R] bN p.2 : RationalGL2.tensorB R M N) :=
  Module.Basis.tensorProduct_apply bM bN p.1 p.2

def bStdBMod (R : Type) [CommRing R] :
    Module.Basis (Fin 2) R ((RationalGL2.resB R).obj (RationalGL2.stdObj R)) :=
  Pi.basisFun R (Fin 2)

def bStdDualBMod (R : Type) [CommRing R] :
    Module.Basis (Fin 2) R ((RationalGL2.resB R).obj (RationalGL2.stdDualObj R)) :=
  (Pi.basisFun R (Fin 2)).dualBasis

def adBasisR (R : Type) [CommRing R] :
    Module.Basis (Fin 2 × Fin 2) R ((RationalGL2.resB R).obj (RationalGL2.adObj R)) :=
  tensorBBasis (bStdBMod R) (bStdDualBMod R)

abbrev adBasis : Module.Basis (Fin 2 × Fin 2) ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) :=
  adBasisR ℤ

lemma coactB_resB_adR (R : Type) [CommRing R] (p : Fin 2 × Fin 2) :
    coactB ((RationalGL2.resB R).obj (RationalGL2.adObj R)) (adBasisR R p) =
      ∑ a : Fin 2, ∑ b : Fin 2,
        bTmul (M := (RationalGL2.resB R).obj (RationalGL2.adObj R)) (adBasisR R (a, b))
          (RationalGL2.borelEntry R a p.1 *
            (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R p.2 b))) := by
  let _instS := RationalGL2.stdComodule R
  let _instD := RationalGL2.stdDualComodule R
  let _instT := TauCeti.Comodule.tensor R (RationalGL2.OGL2 R)
    (RationalGL2.Std R) (RationalGL2.StdDual R)
  have hcoS :
      TauCeti.Comodule.coact (R := R) (C := RationalGL2.OGL2 R) (M := RationalGL2.Std R)
        (bStdR R p.1) = ∑ a : Fin 2, bStdR R a ⊗ₜ[R] RationalGL2.matEntry R a p.1 := by
    rw [TauCeti.GeneralLinear.standardComodule_coact]
    simp [bStdR, RationalGL2.matEntry, TauCeti.GeneralLinear.genericMatrix_apply]
  have hcoD :
      TauCeti.Comodule.coact (R := R) (C := RationalGL2.OGL2 R) (M := RationalGL2.StdDual R)
        (bStdDualR R p.2) =
        ∑ b : Fin 2, bStdDualR R b ⊗ₜ[R] HopfAlgebra.antipode R (RationalGL2.matEntry R p.2 b) := by
    rw [TauCeti.Comodule.dual_coact, TauCeti.Comodule.dualCoact_eq_sum (bStdR R) (bStdDualR R p.2)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hmc : TauCeti.Comodule.matrixCoefficient (R := R) (C := RationalGL2.OGL2 R)
        (M := RationalGL2.Std R) (bStdDualR R p.2) (bStdR R b) = RationalGL2.matEntry R p.2 b := by
      rw [TauCeti.Comodule.matrixCoefficient_def]
      have hS' : TauCeti.Comodule.coact (R := R) (C := RationalGL2.OGL2 R) (M := RationalGL2.Std R)
          (bStdR R b) = ∑ a : Fin 2, bStdR R a ⊗ₜ[R] RationalGL2.matEntry R a b := by
        rw [TauCeti.GeneralLinear.standardComodule_coact]
        simp [bStdR, RationalGL2.matEntry, TauCeti.GeneralLinear.genericMatrix_apply]
      rw [hS', map_sum]
      rcases p with ⟨_, p2⟩; fin_cases p2 <;> simp [bStdDualR, bStdR]
    rw [hmc]
  have had_eq : adBasisR R p = (bStdR R p.1 ⊗ₜ[R] bStdDualR R p.2 :
      (RationalGL2.resB R).obj (RationalGL2.adObj R)) :=
    tensorBBasis_apply (bStdBMod R) (bStdDualBMod R) p
  rw [had_eq]
  change TauCeti.Comodule.corestrictCoact
    (M := RationalGL2.Std R ⊗[R] RationalGL2.StdDual R)
    (RationalGL2.gl2ToB R).hom.toCoalgHom (bStdR R p.1 ⊗ₜ[R] bStdDualR R p.2) = _
  rw [TauCeti.Comodule.corestrictCoact_apply, TauCeti.Comodule.tensor_coact,
    TauCeti.Comodule.tensorCoact_tmul, hcoS, hcoD]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    TauCeti.Comodule.tensorCombine_tmul_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have had_ab : adBasisR R (a, b) = (bStdR R a ⊗ₜ[R] bStdDualR R b :
      (RationalGL2.resB R).obj (RationalGL2.adObj R)) :=
    tensorBBasis_apply (bStdBMod R) (bStdDualBMod R) (a, b)
  rw [had_ab]
  change (bStdR R a ⊗ₜ[R] bStdDualR R b) ⊗ₜ[R]
    ((RationalGL2.gl2ToB R).hom
      (RationalGL2.matEntry R a p.1 * HopfAlgebra.antipode R (RationalGL2.matEntry R p.2 b))) = _
  rw [map_mul]; rfl

lemma coactB_resB_ad (p : Fin 2 × Fin 2) :
    coactB ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) (adBasis p) =
      ∑ a : Fin 2, ∑ b : Fin 2,
        bTmul (M := (RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) (adBasis (a, b))
          (RationalGL2.borelEntry ℤ a p.1 *
            (RationalGL2.gl2ToB ℤ).hom (HopfAlgebra.antipode ℤ (RationalGL2.matEntry ℤ p.2 b))) :=
  coactB_resB_adR ℤ p

lemma coactB_charModuleR (R : Type) [CommRing R] (a b : ℤ) (x : R) :
    coactB (RationalGL2.charModule R a b) x =
      bTmul (M := RationalGL2.charModule R a b) x (RationalGL2.weightChar R a b : RationalGL2.OB R) :=
  TauCeti.Comodule.groupLike_coact_apply (RationalGL2.weightChar R a b) x

lemma coactB_charModule (a b : ℤ) (x : ℤ) :
    coactB (RationalGL2.charModule ℤ a b) x =
      bTmul (M := RationalGL2.charModule ℤ a b) x (RationalGL2.weightChar ℤ a b : RationalGL2.OB ℤ) :=
  coactB_charModuleR ℤ a b x

lemma coactB_piBSingle {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod R) (i : ι) (x : B i) :
    coactB (piBMod R B) (piBSingle R B i x) =
      mapCoactB (RationalGL2.toBLinearMap R (piBSingle R B i)) (coactB (B i) x) :=
  (bHom_coactB (piBSingle R B i) x).symm

lemma coactB_tensorB_tmul {R : Type} [CommRing R] {M N : RationalGL2.BMod R} (m : M) (n : N) :
    coactB (RationalGL2.tensorB R M N) (m ⊗ₜ[R] n) =
      tensorCombineB (M := M) (N := N) (coactB M m ⊗ₜ[R] coactB N n) :=
  (LinearMap.congr_fun (TauCeti.Comodule.tensor_coact (R := R) (C := RationalGL2.OB R)
    (M := M) (N := N)) (m ⊗ₜ[R] n)).trans (TauCeti.Comodule.tensorCoact_tmul m n)

end BasisCoactions

section GenericBasisTools

lemma rPolyTensor_ext {sh : MatrixShape} {M : RationalGL2.BMod ℤ}
    {x y : RPolyTensor sh M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

def rPolyTensorFunEquiv (sh : MatrixShape) (M : RationalGL2.BMod ℤ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (bM : Module.Basis ι ℤ M) :
    RPolyTensor sh M ≃ₗ[RPoly sh] (ι → RPoly sh) := by
  let fwdInt : ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) M) →ₗ[ℤ] (ι → RPoly sh) :=
    TensorProduct.lift
      { toFun := fun p ↦
          let p' : RPoly sh := p
          { toFun := fun m i ↦ p' * (bM.repr m i : RPoly sh)
            map_add' := fun m₁ m₂ ↦ funext fun i ↦ by simp [map_add, mul_add]
            map_smul' := fun c m ↦ funext fun i ↦ by
              dsimp only [RingHom.id_apply, Pi.smul_apply]
              rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id,
                Int.cast_mul, zsmul_eq_mul]
              ring }
        map_add' := fun p₁ p₂ ↦ LinearMap.ext fun m ↦ funext fun i ↦ by
          let p₁' : RPoly sh := p₁
          let p₂' : RPoly sh := p₂
          change (p₁' + p₂') * (bM.repr m i : RPoly sh) =
            p₁' * (bM.repr m i : RPoly sh) + p₂' * (bM.repr m i : RPoly sh)
          ring
        map_smul' := fun c p ↦ LinearMap.ext fun m ↦ funext fun i ↦ by
          let p' : RPoly sh := p
          change (c • p') * (bM.repr m i : RPoly sh) = c • (p' * (bM.repr m i : RPoly sh))
          simp [zsmul_eq_mul, mul_assoc] }
  let fwd : RPolyTensor sh M →ₗ[RPoly sh] (ι → RPoly sh) :=
    { toFun := fun x ↦ fwdInt x.val
      map_add' := fun x y ↦ map_add fwdInt x.val y.val
      map_smul' := fun r x ↦ by
        refine rPolyTensor_induction (motive := fun x ↦
          fwdInt (r • x).val = r • fwdInt x.val) (fun p m ↦ ?_) (fun a b ha hb ↦ ?_) x
        · funext i
          rw [rPolyTensor_smul_tmul]
          change (r * p) * (bM.repr m i : RPoly sh) = r * (p * (bM.repr m i : RPoly sh))
          ring
        · rw [smul_add, show (r • a + r • b).val = (r • a).val + (r • b).val from rfl,
            map_add, ha, hb, show (a + b).val = a.val + b.val from rfl, map_add, smul_add] }
  let bwd : (ι → RPoly sh) →ₗ[RPoly sh] RPolyTensor sh M :=
    { toFun := fun v ↦ ∑ i : ι, rPolyTensorTmul (v i) (bM i)
      map_add' := fun v w ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        apply rPolyTensor_ext
        exact TensorProduct.add_tmul (v i) (w i) (bM i)
      map_smul' := fun r v ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (rPolyTensor_smul_tmul r (v i) (bM i)).symm }
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun v ↦ funext fun j ↦ ?_)
    (LinearMap.ext fun x ↦ ?_)
  · change fwdInt (∑ i : ι, rPolyTensorTmul (v i) (bM i)).val j = v j
    rw [rPolyTensor_sum_val, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · change v j * (bM.repr (bM j) j : RPoly sh) = v j
      simp
    · intro i _ hij
      change v i * (bM.repr (bM i) j : RPoly sh) = 0
      simp [hij]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · refine rPolyTensor_induction (motive := fun x ↦ bwd (fwd x) = x) (fun p m ↦ ?_)
      (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb]) x
    apply rPolyTensor_ext
    change (∑ i : ι, rPolyTensorTmul (p * (bM.repr m i : RPoly sh)) (bM i)).val =
      (p : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] m
    rw [rPolyTensor_sum_val]
    have hm : m = ∑ i : ι, bM.repr m i • bM i := (bM.sum_repr m).symm
    conv_rhs => rw [hm, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : (p * (bM.repr m i : RPoly sh) : RPoly sh) = bM.repr m i • p := by
      rw [zsmul_eq_mul, mul_comm]
    change ((p * (bM.repr m i : RPoly sh) : RPoly sh) : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] (bM i) =
      (p : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] (bM.repr m i • bM i)
    rw [hmul, show ((bM.repr m i • p : RPoly sh) : ↥(RPolyBMod sh)) =
      bM.repr m i • (p : ↥(RPolyBMod sh)) from rfl]
    exact TensorProduct.smul_tmul (bM.repr m i) (p : ↥(RPolyBMod sh)) (bM i)

def rPolyTensorBasisEquiv (sh : MatrixShape) (M : RationalGL2.BMod ℤ)
    {N : Type} [AddCommGroup N] [Module (RPoly sh) N]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (bM : Module.Basis ι ℤ M) (bN : Module.Basis ι (RPoly sh) N) :
    RPolyTensor sh M ≃ₗ[RPoly sh] N :=
  (rPolyTensorFunEquiv sh M bM).trans bN.equivFun.symm

lemma rPolyTensorBasisEquiv_tmul (sh : MatrixShape) (M : RationalGL2.BMod ℤ)
    {N : Type} [AddCommGroup N] [Module (RPoly sh) N]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (bM : Module.Basis ι ℤ M) (bN : Module.Basis ι (RPoly sh) N)
    (p : RPoly sh) (i : ι) :
    rPolyTensorBasisEquiv sh M bM bN (rPolyTensorTmul p (bM i)) = p • bN i := by
  rw [rPolyTensorBasisEquiv, LinearEquiv.trans_apply, Module.Basis.equivFun_symm_apply]
  rw [Finset.sum_eq_single i]
  · congr 1
    change p * (bM.repr (bM i) i : RPoly sh) = p
    simp
  · intro j _ hji
    change (p * (bM.repr (bM i) j : RPoly sh)) • bN j = 0
    simp [Ne.symm hji]
  · intro h; exact (h (Finset.mem_univ i)).elim

lemma rPolyTensorBasisEquiv_symm_basis (sh : MatrixShape) (M : RationalGL2.BMod ℤ)
    {N : Type} [AddCommGroup N] [Module (RPoly sh) N]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (bM : Module.Basis ι ℤ M) (bN : Module.Basis ι (RPoly sh) N) (i : ι) :
    (rPolyTensorBasisEquiv sh M bM bN).symm (bN i) = rPolyTensorTmul 1 (bM i) := by
  apply (rPolyTensorBasisEquiv sh M bM bN).injective
  rw [LinearEquiv.apply_symm_apply, rPolyTensorBasisEquiv_tmul, one_smul]

lemma isBEquivRPoly_of_basis {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    {ι : Type} [Fintype ι] (bM : Module.Basis ι ℤ M)
    (f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N)
    (h : ∀ i : ι,
      mapCoactB (toIntLinearMapOfRPoly f)
        (coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) M)
          ((rPolyTensorTmul (sh := sh) 1 (bM i)).val)) =
      coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) N)
        (f (rPolyTensorTmul 1 (bM i))).val) :
    IsBEquivRPoly sh M N f := by
  refine isBEquivRPoly_of_one_tmul f fun m ↦ ?_
  have h2 : rPolyTensorTmul (sh := sh) 1 m = ∑ i : ι, bM.repr m i • rPolyTensorTmul 1 (bM i) := by
    apply rPolyTensor_ext
    rw [rPolyTensor_sum_val]
    change ((1 : RPoly sh) : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] m = _
    conv_lhs => rw [← bM.sum_repr m, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.tmul_smul]; rfl
  change mapCoactB (toIntLinearMapOfRPoly f)
      (coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) M) (rPolyTensorTmul (sh := sh) 1 m).val) =
    coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) N) (f (rPolyTensorTmul 1 m)).val
  rw [h2, rPolyTensor_sum_val, map_sum, map_sum, map_sum, rPolyTensor_sum_val, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (bM.repr m i • rPolyTensorTmul (sh := sh) 1 (bM i)).val =
    bM.repr m i • (rPolyTensorTmul (sh := sh) 1 (bM i)).val from rfl,
    map_zsmul f,
    show (bM.repr m i • f (rPolyTensorTmul 1 (bM i))).val =
    bM.repr m i • (f (rPolyTensorTmul 1 (bM i))).val from rfl,
    map_zsmul, map_zsmul, map_zsmul, h i]

end GenericBasisTools

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
