module

public import Lib.General.Groups.RationalGL2.KempfVanishingHelper1
public import Lib.General.Groups.RationalGL2.KempfVanishingHelper2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Equivariance of the evaluation functional and of multiplication by `x₀`

Split off from `KempfVanishing` to keep every file under 400 lines.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

namespace KempfVanishingHelper

lemma sdEv_coact (n : ℕ) (y : symPowStd R n) :
    ((sdEv R n).rTensor (OB R)) (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R n))
        (y : (resB R).obj (symPowStd R n))) =
      (sdEv R n) y ⊗ₜ[R] (weightChar R 0 n : OB R) := by
  let b := Pi.basisFun R (Fin 2)
  let eMv := SymmetricAlgebra.equivMvPolynomial b
  let x0 : SymmetricAlgebra R (Std R) := SymmetricAlgebra.ι R (Std R) (Pi.single 0 (1 : R))
  let x1 : SymmetricAlgebra R (Std R) := SymmetricAlgebra.ι R (Std R) (Pi.single 1 (1 : R))
  let _instStd := stdComodule R
  let _instSym := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let evAlg : SymmetricAlgebra R (Std R) →ₐ[R] R :=
    (MvPolynomial.aeval (![0, 1] : Fin 2 → R)).comp eMv.toAlgHom
  let ev : symPowStd R n →ₗ[R] R :=
    evAlg.toLinearMap.comp (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) n).toSubmodule.subtype
  have hx0_ev : eMv x0 = MvPolynomial.X 0 := sdEMv_x0 R
  have hx1_ev : eMv x1 = MvPolynomial.X 1 := sdEMv_x1 R
  have hev_x0 : evAlg x0 = 0 := sdEvAlg_x0 R
  have hev_x1 : evAlg x1 = 1 := sdEvAlg_x1 R
  let ρB : SymmetricAlgebra R (Std R) →ₐ[R] SymmetricAlgebra R (Std R) ⊗[R] OB R :=
    (Algebra.TensorProduct.map (AlgHom.id R _) (gl2ToB R).hom.toAlgHom).comp
      (TauCeti.Comodule.symmetricAlgebraCoact R (OGL2 R) (Std R))
  have hρB_x0 : ρB x0 = x0 ⊗ₜ[R] (weightChar R 1 0 : OB R) := sdRhoB_x0 R
  have hρB_sub (m : ℕ) (y : symPowStd R m) :
      (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) m).toSubmodule.subtype.rTensor (OB R)
          (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R m))
            (y : (resB R).obj (symPowStd R m))) =
        ρB y.1 := sdRhoB_sub R m y
  change (ev.rTensor (OB R)) (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R n))
        (y : (resB R).obj (symPowStd R n))) =
      ev y ⊗ₜ[R] (weightChar R 0 n : OB R)
  let ψ : SymmetricAlgebra R (Std R) →ₐ[R] R ⊗[R] OB R :=
    (Algebra.TensorProduct.map evAlg (AlgHom.id R (OB R))).comp ρB
  let χ₀ := (weightChar R 0 1 : OB R)
  let ψ' : MvPolynomial (Fin 2) R →ₐ[R] R ⊗[R] OB R :=
    MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then 0 else (1 : R) ⊗ₜ[R] χ₀)
  have hψ' : ψ.comp eMv.symm.toAlgHom = ψ' := by
    apply MvPolynomial.algHom_ext; intro i
    have hx0b : eMv.symm (MvPolynomial.X 0) = x0 := by rw [← hx0_ev, eMv.symm_apply_apply]
    have hx1b : eMv.symm (MvPolynomial.X 1) = x1 := by rw [← hx1_ev, eMv.symm_apply_apply]
    fin_cases i
    · simp [ψ, ψ', eMv, hx0b, hρB_x0, hev_x0]
    · have hco1 : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := Std R) (Pi.single 1 (1 : R)) =
          (Pi.single 0 (1 : R) : Std R) ⊗ₜ[R] matEntry R 0 1 +
            (Pi.single 1 (1 : R) : Std R) ⊗ₜ[R] matEntry R 1 1 := by
        rw [TauCeti.GeneralLinear.standardComodule_coact,
          TauCeti.GeneralLinear.standardCoact_apply_basisFun]
        simp [Fin.sum_univ_two, matEntry]
      have hι1 : (TauCeti.Comodule.symmetricAlgebraCoact R (OGL2 R) (Std R)) x1 =
          x0 ⊗ₜ[R] matEntry R 0 1 + x1 ⊗ₜ[R] matEntry R 1 1 := by
        rw [TauCeti.Comodule.symmetricAlgebraCoact_ι, hco1, map_add,
          LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      have hρ1 : ρB x1 = x0 ⊗ₜ[R] borelEntry R 0 1 + x1 ⊗ₜ[R] χ₀ := by
        change Algebra.TensorProduct.map (AlgHom.id R _) (gl2ToB R).hom.toAlgHom
          (TauCeti.Comodule.symmetricAlgebraCoact R (OGL2 R) (Std R) x1) = _
        rw [hι1, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
        simp [χ₀, weightChar, borelDiagGroupLike, borelEntry]
      simp [ψ, ψ', eMv, hx1b, hρ1, hev_x0, hev_x1]
  have hψ : ψ = ψ'.comp eMv.toAlgHom := AlgHom.ext fun z ↦ by
    have h := AlgHom.congr_fun hψ' (eMv z)
    simpa [eMv] using h
  have hmon (d : Fin 2 →₀ ℕ) (hd : d.degree = n) :
      ψ' (MvPolynomial.monomial d (1 : R)) =
        MvPolynomial.aeval (![0, 1] : Fin 2 → R) (MvPolynomial.monomial d (1 : R)) ⊗ₜ[R] (χ₀ ^ n) := by
    have hdsum : d 0 + d 1 = n := by
      rw [← hd, Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (by simp),
        Fin.sum_univ_two]
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_1, map_one, one_mul,
      map_mul, map_one, one_mul]
    simp only [ψ']
    by_cases h0 : d 0 = 0
    · have h1 : d 1 = n := by omega
      simp [Finsupp.prod_of_support_subset d (Finset.subset_univ _), Fin.prod_univ_two,
        h0, h1, Algebra.TensorProduct.tmul_pow]
    · simp [Finsupp.prod_of_support_subset d (Finset.subset_univ _), Fin.prod_univ_two,
        zero_pow h0]
  have hhomog : ψ' (eMv y.1) =
      MvPolynomial.aeval (![0, 1] : Fin 2 → R) (eMv y.1) ⊗ₜ[R] (χ₀ ^ n) := by
    have hp : eMv y.1 ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R n := by
      rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial R (Std R) b n]
      exact ⟨y.1, TauCeti.Comodule.mem_symmetricPowerSubcomodule.1 y.2, rfl⟩
    conv_lhs => rw [(eMv y.1).as_sum]
    conv_rhs => rw [(eMv y.1).as_sum]
    simp only [map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hddeg : d.degree = n := by
      rw [Finsupp.degree_eq_weight_one]; exact hp (by simpa using hd)
    have hsm : MvPolynomial.monomial d ((eMv y.1).coeff d) =
        (eMv y.1).coeff d • MvPolynomial.monomial d (1 : R) := by
      simp [MvPolynomial.smul_monomial]
    rw [hsm, map_smul, map_smul, hmon d hddeg, TensorProduct.smul_tmul']
  have hχn : χ₀ ^ n = (weightChar R 0 n : OB R) := by
    change ((weightChar R 0 1 ^ n : GroupLike R (OB R)) : OB R) = _
    congr 1
    suffices hpow : ∀ k : ℕ, (weightChar R 0 1 : GroupLike R (OB R)) ^ k = weightChar R 0 k from hpow n
    intro k
    induction k with
    | zero => simp [weightChar_zero]
    | succ k ih => rw [pow_succ, ih, ← weightChar_add]; simp
  have hL : (ev.rTensor (OB R)) (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R n))
        (y : (resB R).obj (symPowStd R n))) = ψ y.1 := by
    let inc := (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) n).toSubmodule.subtype
    have hc : (ev.rTensor (OB R)) (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R n))
          (y : (resB R).obj (symPowStd R n))) =
        (evAlg.toLinearMap.rTensor (OB R))
          (inc.rTensor (OB R)
            (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R n))
              (y : (resB R).obj (symPowStd R n)))) := by
      change ((evAlg.toLinearMap ∘ₗ inc).rTensor (OB R)) _ = _
      rw [LinearMap.rTensor_comp]; rfl
    rw [hc, hρB_sub n y]; rfl
  rw [hL, hψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hhomog, hχn]
  rfl

/-- The functional `ev` as a linear map out of the character module `χ(0, -n)`. -/
noncomputable abbrev sdFLin (n : ℕ) :
    charModule R 0 (-(n : ℤ)) →ₗ[R] (resB R).obj (dualG R (symPowStd R n)) :=
  (LinearMap.ringLmapEquivSelf R R (Module.Dual R (symPowStd R n))).symm (sdEv R n)

lemma sdFLin_coact (n : ℕ) :
    TensorProduct.map (sdFLin R n) LinearMap.id ∘ₗ
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R 0 (-(n : ℤ))) =
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (dualG R (symPowStd R n))) ∘ₗ
      (sdFLin R n) := by
  let b := Pi.basisFun R (Fin 2)
  let eMv := SymmetricAlgebra.equivMvPolynomial b
  let _instStd := stdComodule R
  let _instSym := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let evAlg : SymmetricAlgebra R (Std R) →ₐ[R] R :=
    (MvPolynomial.aeval (![0, 1] : Fin 2 → R)).comp eMv.toAlgHom
  let ev : symPowStd R n →ₗ[R] R :=
    evAlg.toLinearMap.comp (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) n).toSubmodule.subtype
  have hev_coact (y : symPowStd R n) :
      (ev.rTensor (OB R)) (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R n))
          (y : (resB R).obj (symPowStd R n))) =
        ev y ⊗ₜ[R] (weightChar R 0 n : OB R) := sdEv_coact R n y
  let fLin : charModule R 0 (-(n : ℤ)) →ₗ[R] (resB R).obj (dualG R (symPowStd R n)) :=
    (LinearMap.ringLmapEquivSelf R R (Module.Dual R (symPowStd R n))).symm ev
  change TensorProduct.map fLin LinearMap.id ∘ₗ
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R 0 (-(n : ℤ))) =
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (dualG R (symPowStd R n))) ∘ₗ
      fLin
  refine LinearMap.ext fun (r : charModule R 0 (-(n : ℤ))) ↦
    (dualTensorHomEquiv R (symPowStd R n) (OB R)).injective (LinearMap.ext fun y ↦ ?_)
  let r' : R := r
  have hf_eq : fLin r = r' • ev := rfl
  change dualTensorHom R (symPowStd R n) (OB R)
      (TensorProduct.map fLin LinearMap.id (TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := charModule R 0 (-(n : ℤ))) r)) y =
    dualTensorHom R (symPowStd R n) (OB R)
      (TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := (resB R).obj (dualG R (symPowStd R n))) (fLin r)) y
  have hcr : TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R 0 (-(n : ℤ))) r =
      r ⊗ₜ[R] (weightChar R 0 (-(n : ℤ)) : OB R) :=
    TauCeti.Comodule.groupLike_coact_apply (weightChar R 0 (-(n : ℤ))) r'
  rw [hcr, TensorProduct.map_tmul, LinearMap.id_apply, resB_dualG_coact, hf_eq]
  have h1 : ((r' • ev).rTensor (OB R))
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R n))
          (y : (resB R).obj (symPowStd R n))) =
      r' • (ev y ⊗ₜ[R] (weightChar R 0 n : OB R)) := by
    rw [← hev_coact y]
    let cy : symPowStd R n ⊗[R] OB R :=
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R n))
        (y : (resB R).obj (symPowStd R n))
    change ((r' • ev).rTensor (OB R)) cy = r' • (ev.rTensor (OB R)) cy
    induction cy using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add, map_add, smul_add, hx, hy]
    | tmul u b => rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.smul_apply, TensorProduct.smul_tmul']
  rw [h1, map_smul, TensorProduct.lid_tmul, map_smul, map_smul, antipode_weightChar, neg_zero]
  change dualTensorHom R (symPowStd R n) (OB R)
      ((r' • ev) ⊗ₜ[R] (weightChar R 0 (-(n : ℤ)) : OB R)) y =
    r' • (ev y • (weightChar R 0 (-(n : ℤ)) : OB R))
  rw [dualTensorHom_apply, LinearMap.smul_apply, smul_eq_mul, smul_smul, mul_comm]

lemma sdMulX0_coact (n : ℕ) (hn : 1 ≤ n) (x : symPowStd R (n - 1)) :
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R n))
        (((sdMulX0 R n hn) x : symPowStd R n) : (resB R).obj (symPowStd R n)) =
      TensorProduct.map (sdMulX0 R n hn) (LinearMap.mulRight R (weightChar R 1 0 : OB R))
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R (n - 1)))
          (x : (resB R).obj (symPowStd R (n - 1)))) := by
  let x0 : SymmetricAlgebra R (Std R) := SymmetricAlgebra.ι R (Std R) (Pi.single 0 (1 : R))
  let _instStd := stdComodule R
  let _instSym := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let mulX0 : symPowStd R (n - 1) →ₗ[R] symPowStd R n := sdMulX0 R n hn
  let ρB : SymmetricAlgebra R (Std R) →ₐ[R] SymmetricAlgebra R (Std R) ⊗[R] OB R :=
    (Algebra.TensorProduct.map (AlgHom.id R _) (gl2ToB R).hom.toAlgHom).comp
      (TauCeti.Comodule.symmetricAlgebraCoact R (OGL2 R) (Std R))
  have hρB_x0 : ρB x0 = x0 ⊗ₜ[R] (weightChar R 1 0 : OB R) := sdRhoB_x0 R
  have hρB_sub (m : ℕ) (y : symPowStd R m) :
      (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) m).toSubmodule.subtype.rTensor (OB R)
          (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R m))
            (y : (resB R).obj (symPowStd R m))) =
        ρB y.1 := sdRhoB_sub R m y
  change TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R n))
        ((mulX0 x : symPowStd R n) : (resB R).obj (symPowStd R n)) =
      TensorProduct.map mulX0 (LinearMap.mulRight R (weightChar R 1 0 : OB R))
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R (n - 1)))
          (x : (resB R).obj (symPowStd R (n - 1))))
  let inc := (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) n).toSubmodule.subtype
  have hinj : Function.Injective (inc.rTensor (OB R)) :=
    Module.Flat.rTensor_preserves_injective_linearMap inc Subtype.coe_injective
  apply hinj
  rw [hρB_sub n (mulX0 x)]
  change ρB (x0 * x.1) = _
  rw [map_mul, hρB_x0, ← hρB_sub (n - 1) x]
  let N1 := TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) (n - 1)
  let inc1 := N1.toSubmodule.subtype
  let mulX0' : N1.toSubmodule →ₗ[R]
      (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) n).toSubmodule := mulX0
  let cx : N1.toSubmodule ⊗[R] OB R :=
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R (n - 1)))
      (x : (resB R).obj (symPowStd R (n - 1)))
  change (x0 ⊗ₜ[R] (weightChar R 1 0 : OB R)) * (inc1.rTensor (OB R)) cx =
    (inc.rTensor (OB R)) (TensorProduct.map mulX0' (LinearMap.mulRight R (weightChar R 1 0 : OB R)) cx)
  induction cx using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, mul_add, hx, hy, map_add, map_add]
  | tmul u b =>
    rw [LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.mulRight_apply,
      LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    exact congrArg₂ (· ⊗ₜ[R] ·) rfl (mul_comm (weightChar R 1 0 : OB R) b)

noncomputable def tensorMapIsoG {A₁ A₂ B₁ B₂ : GL2Mod R} (e₁ : A₁ ≅ A₂) (e₂ : B₁ ≅ B₂) :
    tensorGL2 R A₁ B₁ ≅ tensorGL2 R A₂ B₂ where
  hom := tensorMapG R e₁.hom e₂.hom
  inv := tensorMapG R e₁.inv e₂.inv
  hom_inv_id := TauCeti.Comodule.Hom.toLinearMap_injective (by
    change TensorProduct.map e₁.inv.toLinearMap e₂.inv.toLinearMap ∘ₗ
        TensorProduct.map e₁.hom.toLinearMap e₂.hom.toLinearMap =
      LinearMap.id
    have h1 : e₁.inv.toLinearMap ∘ₗ e₁.hom.toLinearMap = LinearMap.id :=
      congrArg TauCeti.Comodule.Hom.toLinearMap e₁.hom_inv_id
    have h2 : e₂.inv.toLinearMap ∘ₗ e₂.hom.toLinearMap = LinearMap.id :=
      congrArg TauCeti.Comodule.Hom.toLinearMap e₂.hom_inv_id
    rw [← TensorProduct.map_comp, h1, h2, TensorProduct.map_id])
  inv_hom_id := TauCeti.Comodule.Hom.toLinearMap_injective (by
    change TensorProduct.map e₁.hom.toLinearMap e₂.hom.toLinearMap ∘ₗ
        TensorProduct.map e₁.inv.toLinearMap e₂.inv.toLinearMap =
      LinearMap.id
    have h1 : e₁.hom.toLinearMap ∘ₗ e₁.inv.toLinearMap = LinearMap.id :=
      congrArg TauCeti.Comodule.Hom.toLinearMap e₁.inv_hom_id
    have h2 : e₂.hom.toLinearMap ∘ₗ e₂.inv.toLinearMap = LinearMap.id :=
      congrArg TauCeti.Comodule.Hom.toLinearMap e₂.inv_hom_id
    rw [← TensorProduct.map_comp, h1, h2, TensorProduct.map_id])

noncomputable def dualG_iso_trivial_of_iso {V : GL2Mod R}
    [Module.Finite R V] [Module.Projective R V] (e : V ≅ trivialGL2 R) :
    dualG R V ≅ trivialGL2 R := by
  dsimp only [dualG]
  let _instDual := TauCeti.Comodule.dual R (OGL2 R) V
  let toR : trivialGL2 R →ₗ[R] R := LinearMap.id
  let ofR : R →ₗ[R] trivialGL2 R := LinearMap.id
  let v₀ : V := e.inv (ofR 1)
  have hv₀ : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v₀ = v₀ ⊗ₜ[R] (1 : OGL2 R) := by
    have h1 := e.inv.map_coact_apply (ofR 1)
    have ht : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := trivialGL2 R) (ofR 1) =
        ofR 1 ⊗ₜ[R] (1 : OGL2 R) :=
      @TauCeti.Comodule.trivial_coact_apply R (OGL2 R) R _ _ _ _ _ (1 : R)
    exact h1.symm.trans ((congrArg (TensorProduct.map e.inv.toLinearMap LinearMap.id) ht).trans
      (TensorProduct.map_tmul e.inv.toLinearMap LinearMap.id (ofR 1) (1 : OGL2 R)))
  have hv_eq (v : V) : v = toR (e.hom v) • v₀ := by
    have hv1 : e.inv (e.hom v) = v := congrArg (fun g : V ⟶ V ↦ g v) e.hom_inv_id
    let r : R := toR (e.hom v)
    have hr : e.inv (r • ofR 1) = r • e.inv (ofR 1) :=
      map_smul e.inv.toLinearMap r (ofR 1)
    have hr1 : r • ofR 1 = e.hom v := by
      change r • (1 : R) = toR (e.hom v)
      rw [smul_eq_mul, mul_one]
    conv_lhs => rw [← hv1, ← hr1, hr]
  let eLin : Module.Dual R V ≃ₗ[R] R :=
    LinearEquiv.ofLinearMap
      { toFun φ := φ v₀, map_add' _ _ := rfl, map_smul' _ _ := rfl }
      ((LinearMap.ringLmapEquivSelf R R (Module.Dual R V)).symm (toR ∘ₗ e.hom.toLinearMap))
      (LinearMap.ext fun (r : R) ↦ by
        have he1 : toR (e.hom v₀) = 1 :=
          congrArg (fun φ : trivialGL2 R ⟶ trivialGL2 R ↦ toR (φ (ofR 1))) e.inv_hom_id
        change r • toR (e.hom v₀) = r
        rw [he1, smul_eq_mul, mul_one])
      (LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦ by
        conv_rhs => rw [hv_eq v]
        simp [smul_eq_mul, mul_comm])
  refine TauCeti.ComoduleCat.isoOfLinearEquiv R (OGL2 R) eLin (LinearMap.ext fun ψ ↦ ?_)
  have hco : TauCeti.Comodule.dualCoact (R := R) (H := OGL2 R) (M := V) ψ = ψ ⊗ₜ[R] (1 : OGL2 R) := by
    apply (dualTensorHomEquiv R V (OGL2 R)).injective
    apply LinearMap.ext; intro v
    rw [hv_eq v, map_smul, map_smul]; congr 1
    simp only [dualTensorHomEquiv, LinearEquiv.ofBijective_apply]
    rw [TauCeti.Comodule.dualTensorHom_dualCoact_apply, TauCeti.Comodule.matrixCoefficient_def,
      hv₀, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
      map_smul, HopfAlgebra.antipode_one]
    simp [dualTensorHom_apply]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TauCeti.ComoduleCat.of_coact,
    TauCeti.Comodule.dual_coact, hco, TensorProduct.map_tmul, LinearMap.id_apply]
  exact (@TauCeti.Comodule.trivial_coact_apply R (OGL2 R) R _ _ _ _ _ (eLin ψ)).symm

end KempfVanishingHelper

end RationalGL2
