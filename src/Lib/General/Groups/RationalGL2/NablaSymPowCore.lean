module

public import Lib.General.Groups.RationalGL2.BigCellTrivExplicit
public import Lib.General.Groups.RationalGL2.InductionCofree
public import Lib.General.Groups.RationalGL2.KempfVanishingCore
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Core lemmas for `NablaSymPow`: the comparison map `Symⁿ(std) ⟶ ∇(n)`

Split off from `NablaSymPow` to keep every file under 400 lines.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

namespace NablaSymPowCore

noncomputable def isoOfBijectiveHom {A B : GL2Mod R} (φ : A ⟶ B)
    (hbij : Function.Bijective φ) : A ≅ B :=
  haveI : IsIso ((forget (GL2Mod R)).map φ) := (isIso_iff_bijective _).mpr hbij
  haveI : IsIso φ := isIso_of_reflects_iso φ (forget (GL2Mod R))
  asIso φ

lemma groupLike_val_zpow_nat {A : Type u} [CommRing A] [HopfAlgebra R A]
    (g : GroupLike R A) (n : ℕ) :
    ((g ^ (n : ℤ) : GroupLike R A) : A) = (g : A) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, zpow_add, zpow_one, GroupLike.val_mul, ih, pow_succ]

lemma map_detGroupLike_zpow_gl2ToB (m : ℤ) :
    (gl2ToB R).hom ((detGroupLike R ^ m : GroupLike R (OGL2 R)) : OGL2 R) =
      (weightChar R m m : OB R) := by
  have hinv : (gl2ToB R).hom (((detGroupLike R)⁻¹ : GroupLike R (OGL2 R)) : OGL2 R) =
      (weightChar R (-1) (-1) : OB R) := by
    apply (GroupLike.toUnits R (weightChar R 1 1)).isUnit.mul_left_cancel
    change (weightChar R 1 1 : OB R) * _ = (weightChar R 1 1 : OB R) * _
    rw [← map_detGroupLike_gl2ToB, ← map_mul, ← GroupLike.val_mul, mul_inv_cancel,
      GroupLike.val_one, map_one, map_detGroupLike_gl2ToB, ← GroupLike.val_mul, ← weightChar_add,
      add_neg_cancel, weightChar_zero, GroupLike.val_one]
  refine Int.induction_on m ?_ (fun k ih ↦ ?_) (fun k ih ↦ ?_)
  · simp [weightChar_zero]
  · rw [zpow_add, zpow_one, GroupLike.val_mul, map_mul, ih, map_detGroupLike_gl2ToB,
      ← GroupLike.val_mul, ← weightChar_add]
  · rw [sub_eq_add_neg, zpow_add, zpow_neg_one, GroupLike.val_mul, map_mul, ih, hinv,
      ← GroupLike.val_mul, ← weightChar_add]

noncomputable def symPowBCharHom (n : ℕ) :
    (resB R).obj (symPowStd R n) ⟶ charModule R 0 (n : ℤ) := by
  let _ := stdComodule R
  let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let φ : SymmetricAlgebra R (Std R) →ₐ[R] R :=
    SymmetricAlgebra.lift (LinearMap.proj (R := R) (1 : Fin 2))
  let ρB : SymmetricAlgebra R (Std R) →ₐ[R] SymmetricAlgebra R (Std R) ⊗[R] OB R :=
    (Algebra.TensorProduct.map (AlgHom.id R _) (gl2ToB R).hom.toAlgHom).comp
      (TauCeti.Comodule.symmetricAlgebraCoact R (OGL2 R) (Std R))
  have hcoact_sub (p : (resB R).obj (symPowStd R n)) :
      (SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) n)).rTensor (OB R)
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R n)) p) = ρB p.1 := by
    let p' : symPowStd R n := p
    erw [LinearMap.congr_fun
      (TauCeti.Comodule.corestrictCoact_eq_lTensor (M := symPowStd R n) (gl2ToB R).hom.toCoalgHom) p']
    have hl : ((SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) n)).rTensor (OB R)).comp
          ((gl2ToB R).hom.toCoalgHom.toLinearMap.lTensor (symPowStd R n)) =
        (TensorProduct.map LinearMap.id (gl2ToB R).hom.toLinearMap).comp
          ((SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) n)).rTensor (OGL2 R)) :=
      TensorProduct.ext' fun _ _ ↦ rfl
    rw [LinearMap.comp_apply ((gl2ToB R).hom.toCoalgHom.toLinearMap.lTensor (symPowStd R n))]
    erw [← LinearMap.comp_apply, hl, LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]
    rw [TauCeti.ComoduleCat.of_coact, TauCeti.Comodule.symmetricAlgebra_coact]; rfl
  have hρB_tmul (j : Fin 2) :
      ρB (SymmetricAlgebra.ι R (Std R) (Pi.single j 1)) =
        ∑ i : Fin 2, SymmetricAlgebra.ι R (Std R) (Pi.single i 1) ⊗ₜ[R] borelEntry R i j := by
    simp only [ρB, AlgHom.comp_apply, TauCeti.Comodule.symmetricAlgebraCoact_ι,
      TauCeti.GeneralLinear.standardComodule_coact, TauCeti.GeneralLinear.standardCoact_apply_basisFun,
      Fin.sum_univ_two, map_add, LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, ← TauCeti.GeneralLinear.genericMatrix_apply]; rfl
  let ψ : SymmetricAlgebra R (Std R) →ₐ[R] OB R :=
    SymmetricAlgebra.lift ((weightChar R 0 1 : OB R) •
      ((Algebra.linearMap R (OB R)).comp (LinearMap.proj (R := R) (1 : Fin 2))))
  have hLψ : (Algebra.TensorProduct.lid R (OB R)).toAlgHom.comp
      ((Algebra.TensorProduct.map φ (AlgHom.id R (OB R))).comp ρB) = ψ := by
    apply SymmetricAlgebra.algHom_ext; refine LinearMap.ext fun v ↦ ?_
    have hv : v = v 0 • (Pi.single 0 1 : Std R) + v 1 • (Pi.single 1 1 : Std R) :=
      funext fun i ↦ by fin_cases i <;> simp
    have hpt (j : Fin 2) : ((Algebra.TensorProduct.lid R (OB R)).toAlgHom.comp
        ((Algebra.TensorProduct.map φ (AlgHom.id R (OB R))).comp ρB))
          (SymmetricAlgebra.ι R (Std R) (Pi.single j 1)) =
        ψ (SymmetricAlgebra.ι R (Std R) (Pi.single j 1)) := by
      dsimp only [AlgHom.comp_apply]; rw [hρB_tmul j, Fin.sum_univ_two, map_add]
      fin_cases j <;> simp [ψ, φ, borelEntry_one_zero, weightChar, borelDiagGroupLike]
    rw [hv]; simp only [LinearMap.comp_apply, map_add, map_smul]; erw [hpt 0, hpt 1]; rfl
  have hψ_hom : ∀ (m : ℕ) {x : SymmetricAlgebra R (Std R)},
      x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Std R) m →
      ψ x = φ x • (weightChar R 0 1 : OB R) ^ m := by
    intro m x hx; induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
    | add x y m hx hy ihx ihy => simp [map_add, ihx, ihy, add_smul]
    | mem_mul y hy m x hx ihx =>
      obtain ⟨v, rfl⟩ := hy
      have hv : ψ (SymmetricAlgebra.ι R (Std R) v) =
          φ (SymmetricAlgebra.ι R (Std R) v) • (weightChar R 0 1 : OB R) := by
        simp [ψ, φ, Algebra.smul_def, mul_comm]
      rw [map_mul, map_mul, ihx, hv, smul_mul_smul_comm, pow_succ']
  exact
    { toLinearMap := φ.toLinearMap.comp (SMulMemClass.subtype _)
      map_coact := LinearMap.ext fun (p : (resB R).obj (symPowStd R n)) ↦ by
        dsimp only [LinearMap.comp_apply]
        have h1 : TensorProduct.map φ.toLinearMap LinearMap.id
            ((SMulMemClass.subtype _).rTensor (OB R)
              (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R n)) p)) =
            (TensorProduct.lid R (OB R)).symm (ψ p.1) := by
          erw [hcoact_sub p]; apply (TensorProduct.lid R (OB R)).injective
          rw [LinearEquiv.apply_symm_apply, ← hLψ]; rfl
        have h2 : TensorProduct.map (φ.toLinearMap.comp (SMulMemClass.subtype
              (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) n))) LinearMap.id =
            (TensorProduct.map φ.toLinearMap LinearMap.id).comp ((SMulMemClass.subtype _).rTensor (OB R)) :=
          TensorProduct.ext' fun _ _ ↦ rfl
        erw [LinearMap.congr_fun h2 (TauCeti.Comodule.coact (R := R) (C := OB R)
          (M := (resB R).obj (symPowStd R n)) p), LinearMap.comp_apply, h1,
          hψ_hom n (TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp p.2)]
        have hw : (weightChar R 0 1 : OB R) ^ n = (weightChar R 0 (n : ℤ) : OB R) := by
          have hw0 : (weightChar R 0 (n : ℤ) : OB R) = (borelDiagGroupLike R 1 : OB R) ^ n := by
            rw [← groupLike_val_zpow_nat]; simp [weightChar]
          rw [hw0]; simp [weightChar]
        erw [hw, LinearMap.comp_apply, LinearMap.comp_apply, TauCeti.ComoduleCat.of_coact,
          TauCeti.Comodule.groupLike_coact_apply]
        apply (TensorProduct.lid R (OB R)).injective
        erw [LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul, SMulMemClass.subtype_apply]; rfl }

noncomputable def symPowToNabla (n : ℕ) : symPowStd R n ⟶ nabla R n :=
  letI := (symPowStd R n).instComodule
  letI := TauCeti.Comodule.Corestrict (M := symPowStd R n) (gl2ToB R).hom.toCoalgHom
  TauCeti.ComoduleCat.ofHom R (OGL2 R)
    (TauCeti.Comodule.inducedLift (gl2ToB R).hom.toCoalgHom (symPowBCharHom R n))

lemma symPowToNabla_coe (n : ℕ) (x : symPowStd R n) :
    (symPowToNabla R n x).1 =
      (symPowBCharHom R n).toLinearMap.rTensor (OGL2 R)
        (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := symPowStd R n) x) :=
  letI := (symPowStd R n).instComodule
  letI := TauCeti.Comodule.Corestrict (M := symPowStd R n) (gl2ToB R).hom.toCoalgHom
  let g : TauCeti.Comodule.Hom R (OB R) (symPowStd R n) (charModule R 0 (n : ℤ)) :=
    symPowBCharHom R n
  TauCeti.Comodule.coe_inducedLift_apply (gl2ToB R).hom.toCoalgHom g x

noncomputable def symPowBasisVec (n k : ℕ) (hk : k ≤ n) : symPowStd R n :=
  letI := stdComodule R
  letI := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let eMv := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 2))
  let x₀ := SymmetricAlgebra.ι R (Std R) (Pi.single 0 1)
  let x₁ := SymmetricAlgebra.ι R (Std R) (Pi.single 1 1)
  ⟨x₀ ^ k * x₁ ^ (n - k), by
    have hdeg : eMv (x₀ ^ k * x₁ ^ (n - k)) ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R n := by
      rw [map_mul, map_pow, map_pow, show eMv x₀ = MvPolynomial.X 0 by simp [eMv, x₀],
        show eMv x₁ = MvPolynomial.X 1 by simp [eMv, x₁], MvPolynomial.mem_homogeneousSubmodule]
      convert (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).pow k |>.mul
        ((MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow (n - k)) using 1
      omega
    rw [TauCeti.Comodule.mem_symmetricPowerSubcomodule]
    obtain ⟨z, hz, hze⟩ := (TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial
      R (Std R) (Pi.basisFun R (Fin 2)) n).symm ▸ hdeg
    exact eMv.injective hze ▸ hz⟩

lemma symPowStd_span (n : ℕ) (p : symPowStd R n) :
    ∃ c : ℕ → R, p = ∑ k ∈ Finset.range (n + 1),
      c k • (if hk : k ≤ n then symPowBasisVec R n k hk else 0) := by
  let _ := stdComodule R
  let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let eMv := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 2))
  let x₀ := SymmetricAlgebra.ι R (Std R) (Pi.single 0 1)
  let x₁ := SymmetricAlgebra.ι R (Std R) (Pi.single 1 1)
  let q : MvPolynomial (Fin 2) R := eMv p.1
  have hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R n := by
    rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial R (Std R)
      (Pi.basisFun R (Fin 2)) n]
    exact ⟨p.1, TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp p.2, rfl⟩
  have hq_deg : ∀ d ∈ q.support, d 0 + d 1 = n := fun d hd ↦ by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      (MvPolynomial.mem_homogeneousSubmodule n q).mp hq (MvPolynomial.mem_support_iff.mp hd)
  let c : ℕ → R := fun k ↦ q.coeff (Finsupp.single 0 k + Finsupp.single 1 (n - k))
  let S := (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) n).toSubmodule
  let f : ℕ → S := fun k ↦ if hk : k ≤ n then symPowBasisVec R n k hk else 0
  have hrhs : eMv (∑ k ∈ Finset.range (n + 1), c k • f k).1 =
      ∑ k ∈ Finset.range (n + 1),
        MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 (n - k)) (c k) := by
    rw [Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Submodule.coe_smul, show f k = symPowBasisVec R n k hkn from
      dite_eq_left_of_eq_true (eq_true hkn), map_smul]
    change c k • eMv (x₀ ^ k * x₁ ^ (n - k)) = _
    rw [map_mul, map_pow, map_pow, show eMv x₀ = MvPolynomial.X 0 by simp [eMv, x₀],
      show eMv x₁ = MvPolynomial.X 1 by simp [eMv, x₁],
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  refine ⟨c, Subtype.ext (eMv.injective ?_)⟩
  change q = eMv (∑ k ∈ Finset.range (n + 1), c k • f k).1
  rw [hrhs]; ext d
  by_cases hd : d ∈ q.support
  · have hdeg := hq_deg d hd
    have hd0 : d 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hd_eq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (n - d 0) := by
      ext i; fin_cases i <;> simp; omega
    rw [← MvPolynomial.lcoeff_apply, ← MvPolynomial.lcoeff_apply, map_sum, Finset.sum_eq_single (d 0)]
    · simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
      split_ifs with h
      · exact congrArg q.coeff hd_eq
      · exact absurd hd_eq.symm h
    · intro k _ hkne
      simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro hcon; exfalso; apply hkne
      simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hcon
    · exact fun hmem ↦ absurd hd0 hmem
  · rw [Finsupp.notMem_support_iff.mp hd, ← MvPolynomial.lcoeff_apply, map_sum, Finset.sum_eq_zero]
    intro k _; simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; exact Finsupp.notMem_support_iff.mp hd
    · rfl

lemma lid_symPowToNabla_basisVec (n k : ℕ) (hk : k ≤ n) :
    TensorProduct.lid R (OGL2 R) (symPowToNabla R n (symPowBasisVec R n k hk)).1 =
      matEntry R 1 0 ^ k * matEntry R 1 1 ^ (n - k) := by
  let _ := stdComodule R
  let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let φ : SymmetricAlgebra R (Std R) →ₐ[R] R :=
    SymmetricAlgebra.lift (LinearMap.proj (R := R) (1 : Fin 2))
  let ev : SymmetricAlgebra R (Std R) →ₐ[R] OGL2 R :=
    (Algebra.TensorProduct.lid R (OGL2 R)).toAlgHom.comp
      ((Algebra.TensorProduct.map φ (AlgHom.id R (OGL2 R))).comp
        (TauCeti.Comodule.symmetricAlgebraCoact R (OGL2 R) (Std R)))
  have hev (j : Fin 2) :
      ev (SymmetricAlgebra.ι R (Std R) (Pi.single j 1)) = matEntry R 1 j := by
    simp only [ev, AlgHom.comp_apply, TauCeti.Comodule.symmetricAlgebraCoact_ι,
      TauCeti.GeneralLinear.standardComodule_coact, TauCeti.GeneralLinear.standardCoact_apply_basisFun,
      Fin.sum_univ_two, map_add, LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, AlgEquiv.coe_toAlgHom, ← TauCeti.GeneralLinear.genericMatrix_apply]
    fin_cases j <;> simp [φ, matEntry]
  let N := TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) n
  let b : N := symPowBasisVec R n k hk
  have hlid := symPowToNabla_coe R n b
  have hcomp (w : ↥N ⊗[R] OGL2 R) :
      (symPowBCharHom R n).toLinearMap.rTensor (OGL2 R) w =
        (φ.toLinearMap.rTensor (OGL2 R)) ((SMulMemClass.subtype N).rTensor (OGL2 R) w) := by
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => erw [map_add, map_add, map_add, hx, hy]; rfl
    | tmul m a => rfl
  let w : ↥N ⊗[R] OGL2 R := TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := N) b
  erw [hlid, hcomp w, TauCeti.Subcomodule.subtype_rTensor_coact N b, TauCeti.ComoduleCat.of_coact,
    TauCeti.Comodule.symmetricAlgebra_coact]
  change ev (SymmetricAlgebra.ι R (Std R) (Pi.single 0 1) ^ k *
    SymmetricAlgebra.ι R (Std R) (Pi.single 1 1) ^ (n - k)) = _
  rw [map_mul, map_pow, map_pow, hev 0, hev 1]

lemma laurent_T_mul_coeff (a k : ℤ) (f : LaurentPolynomial R) :
    (LaurentPolynomial.T a * f).coeff k = f.coeff (k - a) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | C_mul_T m r =>
    rw [LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> try rfl
    all_goals omega

lemma toLaurent_coeff (p : Polynomial R) (k : ℤ) :
    (Polynomial.toLaurent p).coeff k = if 0 ≤ k then p.coeff k.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]
    split_ifs <;> simp
  | monomial n r =>
    rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Polynomial.coeff_monomial]
    split_ifs <;> try rfl
    all_goals omega

lemma charCechModel_zero_ker_span (n : ℕ) (p q : Polynomial R)
    (hpq : charCechModel R 0 (n : ℤ) (p, q) = 0) :
    p = ∑ k ∈ Finset.range (n + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k ∧
      q = ∑ k ∈ Finset.range (n + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ (n - k) := by
  rw [charCechModel_apply, sub_eq_zero] at hpq
  have hcoeff (k : ℤ) : (Polynomial.toLaurent p).coeff k = (Polynomial.toLaurent q).coeff (n - k) := by
    have h := congrArg (fun f : LaurentPolynomial R ↦ f.coeff k) hpq
    simp only [Int.natAbs_zero, pow_zero, one_smul, sub_zero] at h
    rw [h, laurent_T_mul_coeff, LaurentPolynomial.invert_apply, neg_sub]
  have hp_hi (j : ℕ) (hj : n < j) : p.coeff j = 0 := by
    have h := hcoeff (j : ℤ)
    rw [toLaurent_coeff, toLaurent_coeff] at h
    split_ifs at h <;> try omega
    simpa using h
  have hq_hi (j : ℕ) (hj : n < j) : q.coeff j = 0 := by
    have h := hcoeff ((n : ℤ) - j)
    rw [toLaurent_coeff, toLaurent_coeff] at h
    split_ifs at h <;> try omega
    simpa [show ((n : ℤ) - ((n : ℤ) - j)).toNat = j by omega] using h.symm
  have hpq_eq (k : ℕ) (hk : k ≤ n) : q.coeff (n - k) = p.coeff k := by
    have h := hcoeff (k : ℤ)
    rw [toLaurent_coeff, toLaurent_coeff] at h
    split_ifs at h <;> try omega
    simpa [show ((n : ℤ) - k).toNat = n - k by omega] using h.symm
  refine ⟨?_, ?_⟩
  · ext j
    by_cases hj : j < n + 1
    · rw [← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum,
        Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm])
          (fun hmem ↦ absurd (Finset.mem_range.mpr hj) hmem)]
      simp
    · rw [hp_hi j (by omega), ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_zero]
      intro k hk; simp [show j ≠ k from by have := Finset.mem_range.mp hk; omega]
  · ext j
    by_cases hj : j < n + 1
    · rw [← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum,
        Finset.sum_eq_single (n - j)]
      · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          show n - (n - j) = j by omega, ↓reduceIte, mul_one]
        simpa [show n - (n - j) = j by omega] using hpq_eq (n - j) (by omega)
      · intro k hk hkj
        have hkn : k < n + 1 := Finset.mem_range.mp hk
        simp [show j ≠ n - k by omega]
      · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem
    · rw [hq_hi j (by omega), ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_zero]
      intro k hk; have hkn : k < n + 1 := Finset.mem_range.mp hk
      simp [show j ≠ n - k by omega]

end NablaSymPowCore

end RationalGL2
