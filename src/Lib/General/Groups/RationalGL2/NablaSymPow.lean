module

public import Lib.General.Groups.RationalGL2.KempfVanishingCore
public import Lib.General.Groups.RationalGL2.NablaSymPowCore
import Lib.General.Groups.RationalGL2.CharCechModel
import Lib.General.Groups.RationalGL2.TensorIdentity
import Mathlib.Tactic.Convert
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Identification of costandard modules with twisted symmetric powers
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

open NablaSymPowCore

private lemma nablaIsoSymPow_aux (n : ℕ) : Nonempty (symPowStd R n ≅ nabla R n) := by
  let Φ := symPowToNabla R n
  let M := charModule R 0 (n : ℤ)
  let e0 : cech0 R M ≃ₗ[R] Polynomial R :=
    cotensorCharEquiv R 0 (n : ℤ) (ou0LeftBCoact R).toLinearMap (eU0 R).toLinearEquiv (eU0_coact R)
  let e1 : cech1 R M ≃ₗ[R] Polynomial R :=
    cotensorCharEquiv R 0 (n : ℤ) (ou1LeftBCoact R).toLinearMap (eU1 R).toLinearEquiv (eU1_coact R)
  let e01 : cech01 R M ≃ₗ[R] LaurentPolynomial R :=
    cotensorCharEquiv R 0 (n : ℤ) (ou01LeftBCoact R).toLinearMap (eU01 R).toLinearEquiv (eU01_coact R)
  let ψ : nabla R n →ₗ[R] Polynomial R × Polynomial R :=
    (e0.prodCongr e1).toLinearMap ∘ₗ indToCech01 R M
  have hψ_inj : Function.Injective ψ :=
    (e0.prodCongr e1).injective.comp (indToCech01_inj_exact R M).1
  have hcech (t : nabla R n) : charCechModel R 0 (n : ℤ) (ψ t) = 0 := by
    let p := e0 (indToCech01 R M t).1
    let q := e1 (indToCech01 R M t).2
    let χ := (weightChar R 0 (n : ℤ) : OB R)
    let z := ou0ToOU01 R ((eU0 R).symm (χ ⊗ₜ[R] p)) - ou1ToOU01 R ((eU1 R).symm (χ ⊗ₜ[R] q))
    have hp_eq : e0.symm p = (indToCech01 R M t).1 := e0.symm_apply_apply _
    have hq_eq : e1.symm q = (indToCech01 R M t).2 := e1.symm_apply_apply _
    have hdiff0 : cechDiff R M ⟨e0.symm p, e1.symm q⟩ = 0 := by
      rw [hp_eq, hq_eq, Prod.mk.eta]
      apply Subtype.ext
      change (ou0ToOU01 R).toLinearMap.lTensor M ((toOU0 R).toLinearMap.lTensor M t.1) -
        (ou1ToOU01 R).toLinearMap.lTensor M ((toOU1 R).toLinearMap.lTensor M t.1) = 0
      rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply,
        show (ou0ToOU01 R).toLinearMap ∘ₗ (toOU0 R).toLinearMap =
          (ou1ToOU01 R).toLinearMap ∘ₗ (toOU1 R).toLinearMap from LinearMap.ext fun a ↦
          (show ou0ToOU01 R (toOU0 R a) = toOU01 R a from IsLocalization.lift_eq _ a).trans
          (show ou1ToOU01 R (toOU1 R a) = toOU01 R a from IsLocalization.lift_eq _ a).symm, sub_self]
    have hdiff' : TensorProduct.lid R (OU01 R) (cechDiff R M ⟨e0.symm p, e1.symm q⟩).1 = z := by
      let one : M := (1 : R)
      have h1 : (cechDiff R M ⟨e0.symm p, e1.symm q⟩).1 = one ⊗ₜ[R] z := by
        change (ou0ToOU01 R).toLinearMap.lTensor M (one ⊗ₜ[R] (eU0 R).symm (χ ⊗ₜ[R] p)) -
          (ou1ToOU01 R).toLinearMap.lTensor M (one ⊗ₜ[R] (eU1 R).symm (χ ⊗ₜ[R] q)) = _
        simp [z, TensorProduct.tmul_sub]
      have h' : (cechDiff R M ⟨e0.symm p, e1.symm q⟩).1 = (1 : R) ⊗ₜ[R] z := h1
      simpa using congrArg (TensorProduct.lid R (OU01 R)) h'
    have h0' : eU01 R (ou0ToOU01 R ((eU0 R).symm (χ ⊗ₜ[R] p))) = χ ⊗ₜ[R] Polynomial.toLaurent p := by
      simpa using AlgHom.congr_fun (ou0ToOU01_eU0_symm R) (χ ⊗ₜ[R] p)
    have hval : eU01 R z = χ ⊗ₜ[R] (Polynomial.toLaurent p -
        LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.invert (Polynomial.toLaurent q)) := by
      dsimp only [z]; rw [map_sub, h0', ou1ToOU01_eU1_symm R 0 (n : ℤ) q, sub_zero, TensorProduct.tmul_sub]
    have he01_val : e01 (cechDiff R M ⟨e0.symm p, e1.symm q⟩) = Polynomial.toLaurent p -
        LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.invert (Polynomial.toLaurent q) := by
      change TensorProduct.lid R (LaurentPolynomial R)
        ((Coalgebra.counit (R := R) (A := OB R)).rTensor (LaurentPolynomial R)
          (eU01 R (TensorProduct.lid R (OU01 R) (cechDiff R M ⟨e0.symm p, e1.symm q⟩).1))) = _
      rw [hdiff', hval, LinearMap.rTensor_tmul,
        (weightChar R 0 (n : ℤ)).isGroupLikeElem_val.counit_eq_one, TensorProduct.lid_tmul, one_smul]
    rw [hdiff0, map_zero] at he01_val
    change charCechModel R 0 (n : ℤ) (p, q) = 0
    rw [charCechModel_apply, Int.natAbs_zero, pow_zero, one_smul, sub_zero]
    exact he01_val.symm
  have hbasis (k : ℕ) (hk : k ≤ n) :
      ψ (Φ (symPowBasisVec R n k hk)) = (Polynomial.X ^ k, Polynomial.X ^ (n - k)) := by
    have hlid := lid_symPowToNabla_basisVec R n k hk
    have hprod_lid (A : Type u) [CommRing A] [Algebra R A] (f : OGL2 R →ₐ[R] A)
        (x : M ⊗[R] OGL2 R) :
        TensorProduct.lid R A (f.toLinearMap.lTensor M x) = f (TensorProduct.lid R (OGL2 R) x) := by
      let x' : R ⊗[R] OGL2 R := x
      change TensorProduct.lid R A (f.toLinearMap.lTensor R x') = f (TensorProduct.lid R (OGL2 R) x')
      induction x' using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, ha, hb, ← map_add, ← map_add]
      | tmul r a => simp [map_smul]
    have hw_pow : (borelEntry R 1 1) ^ n = (weightChar R 0 (n : ℤ) : OB R) := by
      have hw0 : (weightChar R 0 (n : ℤ) : OB R) = (borelDiagGroupLike R 1 : OB R) ^ n := by
        rw [← groupLike_val_zpow_nat]; simp [weightChar]
      rw [hw0]; rfl
    refine Prod.ext ?_ ?_
    · change TensorProduct.lid R (Polynomial R)
        ((Coalgebra.counit (R := R) (A := OB R)).rTensor (Polynomial R)
          (eU0 R (TensorProduct.lid R (OU0 R) ((toOU0 R).toLinearMap.lTensor M
            (Φ (symPowBasisVec R n k hk)).1)))) = Polynomial.X ^ k
      rw [hprod_lid (OU0 R) (toOU0 R), hlid, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow]
      change TensorProduct.lid R (Polynomial R)
        ((Coalgebra.counit (R := R) (A := OB R)).rTensor (Polynomial R)
          (eU0 R (algebraMap (OGL2 R) (OU0 R) (matEntry R 1 0)) ^ k *
            eU0 R (algebraMap (OGL2 R) (OU0 R) (matEntry R 1 1)) ^ (n - k))) = _
      rw [eU0_matEntry, eU0_matEntry]
      simp [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, ← pow_add,
        show k + (n - k) = n by omega, hw_pow,
        (weightChar R 0 (n : ℤ)).isGroupLikeElem_val.counit_eq_one]
    · change TensorProduct.lid R (Polynomial R)
        ((Coalgebra.counit (R := R) (A := OB R)).rTensor (Polynomial R)
          (eU1 R (TensorProduct.lid R (OU1 R) ((toOU1 R).toLinearMap.lTensor M
            (Φ (symPowBasisVec R n k hk)).1)))) = Polynomial.X ^ (n - k)
      rw [hprod_lid (OU1 R) (toOU1 R), hlid, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow]
      change TensorProduct.lid R (Polynomial R)
        ((Coalgebra.counit (R := R) (A := OB R)).rTensor (Polynomial R)
          (eU1 R (algebraMap (OGL2 R) (OU1 R) (matEntry R 1 0)) ^ k *
            eU1 R (algebraMap (OGL2 R) (OU1 R) (matEntry R 1 1)) ^ (n - k))) = _
      rw [eU1_matEntry, eU1_matEntry]
      simp [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, ← pow_add,
        show k + (n - k) = n by omega, hw_pow,
        (weightChar R 0 (n : ℤ)).isGroupLikeElem_val.counit_eq_one]
  refine ⟨isoOfBijectiveHom R Φ ⟨?_, ?_⟩⟩
  · intro x y hxy
    obtain ⟨c, hc⟩ := symPowStd_span R n (x - y)
    have hψ0 : ψ (Φ (x - y)) = 0 := by rw [map_sub, hxy, sub_self, map_zero]
    rw [hc, map_sum, map_sum] at hψ0
    have hp0 : ∑ k ∈ Finset.range (n + 1), c k • (Polynomial.X : Polynomial R) ^ k = 0 := by
      have hfst := congrArg Prod.fst hψ0
      simp only [Prod.fst_sum, Prod.fst_zero] at hfst
      convert hfst using 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show (if hk : k ≤ n then symPowBasisVec R n k hk else 0) =
        symPowBasisVec R n k hkn from dite_eq_left_of_eq_true (eq_true hkn),
        map_smul, map_smul, Prod.smul_fst, hbasis k hkn]
    have hc0 : ∀ k ∈ Finset.range (n + 1), c k = 0 := fun k hk ↦ by
      have h := congrArg (fun p : Polynomial R ↦ p.coeff k) hp0
      rw [← Polynomial.lcoeff_apply, map_sum, Polynomial.coeff_zero,
        Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun hmem ↦ absurd hk hmem)] at h
      simpa using h
    exact sub_eq_zero.mp (by rw [hc]; exact Finset.sum_eq_zero fun k hk ↦ by rw [hc0 k hk, zero_smul])
  · intro t
    obtain ⟨hp, hq⟩ := charCechModel_zero_ker_span R n (ψ t).1 (ψ t).2 (hcech t)
    refine ⟨∑ k ∈ Finset.range (n + 1),
      (ψ t).1.coeff k • (if hk : k ≤ n then symPowBasisVec R n k hk else 0), hψ_inj ?_⟩
    rw [map_sum, map_sum]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum, map_smul, Prod.smul_fst,
        Prod.smul_snd]
    · conv_rhs => rw [hp]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show (if hk : k ≤ n then symPowBasisVec R n k hk else 0) =
        symPowBasisVec R n k hkn from dite_eq_left_of_eq_true (eq_true hkn), hbasis k hkn,
        Algebra.smul_def, Polynomial.algebraMap_eq]
    · conv_rhs => rw [hq]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show (if hk : k ≤ n then symPowBasisVec R n k hk else 0) =
        symPowBasisVec R n k hkn from dite_eq_left_of_eq_true (eq_true hkn), hbasis k hkn,
        Algebra.smul_def, Polynomial.algebraMap_eq]

private noncomputable def tensorCommIso (A B : GL2Mod R) : tensorGL2 R A B ≅ tensorGL2 R B A := by
  dsimp only [tensorGL2]
  exact TauCeti.ComoduleCat.isoOfLinearEquiv R (OGL2 R) (TensorProduct.comm R A B)
    (TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
        TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
      exact TauCeti.Comodule.tensorCombine_comm (R := R) (C := OGL2 R) _ _)

private noncomputable def tensorMapIsoH {H : Type u} [CommRing H] [Bialgebra R H]
    {A A' B B' : TauCeti.ComoduleCat.{u, u, u} R H} (e₁ : A ≅ A') (e₂ : B ≅ B') :
    letI := TauCeti.Comodule.tensor R H A B
    letI := TauCeti.Comodule.tensor R H A' B'
    TauCeti.ComoduleCat.of R H (A ⊗[R] B) ≅ TauCeti.ComoduleCat.of R H (A' ⊗[R] B') :=
  letI := TauCeti.Comodule.tensor R H A B
  letI := TauCeti.Comodule.tensor R H A' B'
  { hom := TauCeti.ComoduleCat.ofHom R H (TauCeti.Comodule.Hom.tensorMap e₁.hom e₂.hom)
    inv := TauCeti.ComoduleCat.ofHom R H (TauCeti.Comodule.Hom.tensorMap e₁.inv e₂.inv)
    hom_inv_id := TauCeti.ComoduleCat.hom_ext R H (fun z ↦ LinearMap.congr_fun
      (TensorProduct.ext' fun a b ↦
        congrArg₂ (· ⊗ₜ[R] ·) (ConcreteCategory.congr_hom e₁.hom_inv_id a)
          (ConcreteCategory.congr_hom e₂.hom_inv_id b)) z)
    inv_hom_id := TauCeti.ComoduleCat.hom_ext R H (fun z ↦ LinearMap.congr_fun
      (TensorProduct.ext' fun a b ↦
        congrArg₂ (· ⊗ₜ[R] ·) (ConcreteCategory.congr_hom e₁.inv_hom_id a)
          (ConcreteCategory.congr_hom e₂.inv_hom_id b)) z) }

/-- Identification of costandard modules with twisted symmetric powers:
`∇(m, m + n) ≅ Symⁿ(std) ⊗ det^m` over every commutative ring `R`. -/
theorem nablaWeight_iso_symPow_det (n : ℕ) (m : ℤ) :
    Nonempty (nablaWeight R m (m + (n : ℤ)) ≅ tensorGL2 R (symPowStd R n) (detPowModule R m)) := by
  let _ : Module.Flat R (detPowModule R m) := inferInstanceAs (Module.Flat R R)
  obtain ⟨eSym⟩ := nablaIsoSymPow_aux R n
  obtain ⟨eTen⟩ := tensor_identity R (detPowModule R m) (charModule R 0 (n : ℤ))
  have eDetB : (resB R).obj (detPowModule R m) ≅ charModule R m m := by
    refine TauCeti.ComoduleCat.isoOfLinearEquiv R (OB R) (LinearEquiv.refl R R)
      (LinearMap.ext fun (r : R) ↦ ?_)
    let r' : detPowModule R m := r
    change TauCeti.Comodule.corestrictCoact (gl2ToB R).hom.toCoalgHom (M := detPowModule R m) r' =
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R m m) r
    rw [TauCeti.Comodule.corestrictCoact_apply]
    have h1 : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := detPowModule R m) r' =
        r' ⊗ₜ[R] ((detGroupLike R ^ m : GroupLike R (OGL2 R)) : OGL2 R) :=
      TauCeti.Comodule.groupLike_coact_apply (detGroupLike R ^ m) r'
    rw [h1, TensorProduct.map_tmul, LinearMap.id_apply]
    change r ⊗ₜ[R] (gl2ToB R).hom ((detGroupLike R ^ m : GroupLike R (OGL2 R)) : OGL2 R) =
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R m m) r
    rw [map_detGroupLike_zpow_gl2ToB]
    exact (TauCeti.Comodule.groupLike_coact_apply (weightChar R m m) r).symm
  have eChar : tensorB R (charModule R m m) (charModule R 0 (n : ℤ)) ≅
      charModule R m (m + (n : ℤ)) := by
    dsimp only [tensorB, charModule]
    refine TauCeti.ComoduleCat.isoOfLinearEquiv R (OB R) (TensorProduct.rid R R)
      (TensorProduct.ext' fun (a b : R) ↦ ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      LinearMap.id_apply, TensorProduct.rid_tmul, TauCeti.Comodule.tensor_coact,
      TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.groupLike_coact_apply,
      TauCeti.Comodule.tensorCombine_tmul_tmul, smul_eq_mul]
    rw [← GroupLike.val_mul, ← weightChar_add, add_zero]
  have eB : charModule R m (m + (n : ℤ)) ≅
      tensorB R ((resB R).obj (detPowModule R m)) (charModule R 0 (n : ℤ)) :=
    eChar.symm.trans (tensorMapIsoH R eDetB.symm (Iso.refl _))
  exact ⟨((indBToGL2 R).mapIso eB).trans (eTen.trans
    ((tensorCommIso R (detPowModule R m) (nabla R n)).trans
      (tensorMapIsoH R eSym.symm (Iso.refl _))))⟩

/-- `∇(0) = ∇₀(0) ≅ R` is the trivial `GL₂`-module. -/
theorem nabla_zero_iso_trivial :
    Nonempty (nabla R 0 ≅ trivialGL2 R) := by
  let _ := stdComodule R
  let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  obtain ⟨eSym⟩ := nablaIsoSymPow_aux R 0
  let φ : SymmetricAlgebra R (Std R) →ₐ[R] R :=
    SymmetricAlgebra.lift (0 : Std R →ₗ[R] R)
  let N0 := TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) 0
  let fwd : symPowStd R 0 ⟶ trivialGL2 R :=
    { toLinearMap := φ.toLinearMap.comp (SMulMemClass.subtype N0)
      map_coact := LinearMap.ext fun (p : N0) ↦ by
        obtain ⟨r, hr⟩ := by
          simpa [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_zero] using
            TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp p.2
        have hp1 : p.1 = algebraMap R _ r := hr.symm
        have hco : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := N0) p =
            p ⊗ₜ[R] (1 : OGL2 R) := by
          apply Module.Flat.rTensor_preserves_injective_linearMap (SMulMemClass.subtype N0)
            Subtype.val_injective
          rw [TauCeti.Subcomodule.subtype_rTensor_coact N0 p, TauCeti.ComoduleCat.of_coact,
            TauCeti.Comodule.symmetricAlgebra_coact, AlgHom.toLinearMap_apply, hp1,
            AlgHom.commutes, LinearMap.rTensor_tmul, SMulMemClass.subtype_apply, hp1]
          rfl
        change TensorProduct.map (φ.toLinearMap.comp (SMulMemClass.subtype N0)) LinearMap.id
            (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := N0) p) =
          TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := trivialGL2 R) (φ p.1)
        rw [hco, TensorProduct.map_tmul, LinearMap.id_apply]
        exact (TauCeti.Comodule.trivial_coact_apply (R := R) (C := OGL2 R) (M := R) (φ p.1)).symm }
  have hbij : Function.Bijective fwd := by
    refine ⟨fun x y hxy ↦ Subtype.ext ?_, fun (r : R) ↦ ?_⟩
    · obtain ⟨rx, hrx⟩ := by
        simpa [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_zero] using
          TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp x.2
      obtain ⟨ry, hry⟩ := by
        simpa [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_zero] using
          TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp y.2
      have h : φ x.1 = φ y.1 := hxy
      rw [← hrx, ← hry] at h ⊢
      simpa using h
    · refine ⟨⟨algebraMap R _ r, ?_⟩, by change φ (algebraMap R _ r) = r; simp⟩
      rw [TauCeti.Comodule.mem_symmetricPowerSubcomodule]
      simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_zero]
  exact ⟨eSym.symm.trans (isoOfBijectiveHom R fwd hbij)⟩

/-- `∇(1) ≅ std` is the standard `GL₂`-module. -/
theorem nabla_one_iso_std :
    Nonempty (nabla R 1 ≅ stdObj R) := by
  let _ := stdComodule R
  let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  obtain ⟨eSym⟩ := nablaIsoSymPow_aux R 1
  have hmem (v : Std R) :
      TauCeti.Comodule.Hom.symmetricAlgebraι R (OGL2 R) (Std R) v ∈
        TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) 1 := by
    rw [TauCeti.Comodule.mem_symmetricPowerSubcomodule]
    simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_one]
  let fwdHom : TauCeti.Comodule.Hom R (OGL2 R) (Std R)
      (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) 1) :=
    (TauCeti.Comodule.Hom.symmetricAlgebraι R (OGL2 R) (Std R)).codRestrict
      (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) 1) hmem
  let fwd : stdObj R ⟶ symPowStd R 1 := TauCeti.ComoduleCat.ofHom R (OGL2 R) fwdHom
  let ψ : SymmetricAlgebra R (Std R) →ₐ[R] Std R :=
    SymmetricAlgebra.lift (LinearMap.id : Std R →ₗ[R] Std R)
  have hbij : Function.Bijective fwd := by
    refine ⟨fun v₁ v₂ h ↦ ?_, fun p ↦ ?_⟩
    · have h' := congrArg (fun x : symPowStd R 1 ↦ ψ x.1) h
      have hv (v : Std R) : ψ ((fwd v).1) = v := by
        change ψ (fwdHom v).1 = v
        rw [TauCeti.Comodule.Hom.codRestrict_apply, TauCeti.Comodule.Hom.symmetricAlgebraι_apply]
        simp [ψ]
      rwa [hv v₁, hv v₂] at h'
    · obtain ⟨v, hv⟩ := show p.1 ∈ LinearMap.range (SymmetricAlgebra.ι R (Std R)) by
        simpa [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_one] using
          TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp p.2
      exact ⟨v, Subtype.ext (by
        change (fwdHom v).1 = p.1
        rw [TauCeti.Comodule.Hom.codRestrict_apply, TauCeti.Comodule.Hom.symmetricAlgebraι_apply]
        exact hv)⟩
  exact ⟨eSym.symm.trans (isoOfBijectiveHom R fwd hbij).symm⟩

end RationalGL2
