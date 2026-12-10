module

public import Lib.General.Groups.RationalGL2.InductionCofree
public import Lib.General.Groups.RationalGL2.KempfVanishingHelper4
public import Lib.General.Groups.RationalGL2.NablaSLProperties
import Lib.General.Groups.RationalGL2.InductionBasic
import Lib.General.Groups.RationalGL2.KempfVanishingCore
import Lib.General.Groups.RationalGL2.KempfVanishingHelper3
import Lib.General.Groups.RationalGL2.NablaSymPow
import Lib.General.Groups.RationalGL2.RightDerivedLES
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Serre duality `R¹ Ind_B^{GL₂}(χ(j, -j)) ≅ Δ₀(2j - 2)`

Re-exports `KempfVanishingCore`, `NablaSymPow`, and `NablaSLProperties`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

open KempfVanishingHelper

private noncomputable def rightDerivedInd_zero_iso_ind (M : BMod R) :
    (rightDerivedInd R 0).obj M ≅ (indBToGL2 R).obj M := by
  haveI : (indBToGL2 R).IsRightAdjoint := ⟨_, ⟨frobeniusReciprocity R⟩⟩
  exact (indBToGL2 R).rightDerivedZeroIsoSelf.app M

private noncomputable def rightDerivedInd_tensor_iso (V : GL2Mod R) [Module.Flat R V]
    (M : BMod R) (i : ℕ) :
    (rightDerivedInd R i).obj (tensorB R ((resB R).obj V) M) ≅
      tensorGL2 R V ((rightDerivedInd R i).obj M) :=
  (rightDerivedInd_tensor_identity_natural R M i).choose V

/-- Base case `j = 1` of Serre duality: `R¹ Ind_B^{GL₂}(χ(1, -1)) ≅ trivialGL2 R` as `GL₂`-modules
(from twisting `0 → χ(1, 0) → std|_B → χ(0, 1) → 0` by `χ(0, -1)`). -/
theorem rightDerivedInd_twistChar_one :
    Nonempty ((rightDerivedInd R 1).obj (charModule R 1 (-1)) ≅ trivialGL2 R) := by
  obtain ⟨f, g, hfg, hS⟩ := exists_shortExact_stdBTwist R
  let M := charModule R 1 (-1)
  have : Module.Flat R M := inferInstanceAs (Module.Flat R R)
  have hSM := tensorB_right_shortExact R M hS
  let eX₂ : tensorB R (stdBTwist R) M ≅
      tensorB R ((resB R).obj (stdObj R)) (charModule R 0 (-1)) :=
    (tensorB_assoc R ((resB R).obj (stdObj R)) (charModule R (-1) 0) M).trans
      ((tensorMapIsoB R (Iso.refl _) (tensorB_charModule_iso R (-1) 0 1 (-1))).trans
        (eqToIso (congrArg (tensorB R ((resB R).obj (stdObj R)))
          (congrArg₂ (charModule R) (by norm_num) (by norm_num)))))
  have : Module.Flat R (stdObj R) := inferInstanceAs (Module.Flat R (Std R))
  have h0_pred : Limits.IsZero ((rightDerivedInd R 0).obj (charModule R 0 (-1))) :=
    Limits.IsZero.of_iso (nablaWeight_isZero_of_gt R (by omega : (-1 : ℤ) < 0))
      (rightDerivedInd_zero_iso_ind R (charModule R 0 (-1)))
  have h0_mid : Limits.IsZero ((rightDerivedInd R 0).obj (tensorB R (stdBTwist R) M)) :=
    Limits.IsZero.of_iso
      (tensorGL2_isZero_right R (stdObj R) _ h0_pred)
      (((rightDerivedInd R 0).mapIso eX₂).trans
        (rightDerivedInd_tensor_iso R (stdObj R) (charModule R 0 (-1)) 0))
  have h1_mid : Limits.IsZero ((rightDerivedInd R 1).obj (tensorB R (stdBTwist R) M)) :=
    Limits.IsZero.of_iso
      (tensorGL2_isZero_right R (stdObj R) _ (rightDerivedInd_char_pred_isZero R (-1)))
      (((rightDerivedInd R 1).mapIso eX₂).trans
        (rightDerivedInd_tensor_iso R (stdObj R) (charModule R 0 (-1)) 1))
  obtain ⟨δ, _, _, hδex₁, hδex₂⟩ := exists_rightDerived_connecting (indBToGL2 R) hSM 0
  obtain ⟨_, hex₂⟩ := rightDerived_shortExact_exact₂ (indBToGL2 R) hSM 0
  have hδ_mono : Mono δ :=
    (ShortComplex.exact_iff_mono _ (h0_mid.eq_of_src _ 0)).1 hδex₁
  have hδ_epi : Epi δ :=
    (ShortComplex.exact_iff_epi _ (h1_mid.eq_of_tgt _ 0)).1 hδex₂
  have : IsIso δ := isIso_of_mono_of_epi δ
  let eX₁ : tensorB R (trivialB R) M ≅ charModule R 1 (-1) := tensorB_lid R M
  let eX₃ : tensorB R (charModule R (-1) 1) M ≅ charModule R 0 0 :=
    (tensorB_charModule_iso R (-1) 1 1 (-1)).trans
      (eqToIso (congrArg₂ (charModule R) (by norm_num) (by norm_num)))
  obtain ⟨eTriv⟩ := nabla_zero_iso_trivial R
  exact ⟨((rightDerivedInd R 1).mapIso eX₁.symm).trans
    ((asIso δ).symm.trans
      (((rightDerivedInd R 0).mapIso eX₃).trans
        ((rightDerivedInd_zero_iso_ind R (charModule R 0 0)).trans eTriv)))⟩

private lemma symPowStd_dual_shortExact (n : ℕ) (hn : 1 ≤ n) :
    ∃ (f : charModule R 0 (-(n : ℤ)) ⟶ (resB R).obj (dualG R (symPowStd R n)))
      (g : (resB R).obj (dualG R (symPowStd R n)) ⟶
        tensorB R ((resB R).obj (dualG R (symPowStd R (n - 1)))) (charModule R (-1) 0))
      (h : f ≫ g = 0), (ShortComplex.mk f g h).ShortExact := by
  let b := Pi.basisFun R (Fin 2)
  let eMv := SymmetricAlgebra.equivMvPolynomial b
  let x0 : SymmetricAlgebra R (Std R) := SymmetricAlgebra.ι R (Std R) (Pi.single 0 (1 : R))
  let x1 : SymmetricAlgebra R (Std R) := SymmetricAlgebra.ι R (Std R) (Pi.single 1 (1 : R))
  have hx1_mem : x1 ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Std R) 1 :=
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Std R) _
  let _instStd := stdComodule R
  let _instSym := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let mulX0 : symPowStd R (n - 1) →ₗ[R] symPowStd R n := sdMulX0 R n hn
  let evAlg : SymmetricAlgebra R (Std R) →ₐ[R] R :=
    (MvPolynomial.aeval (![0, 1] : Fin 2 → R)).comp eMv.toAlgHom
  let ev : symPowStd R n →ₗ[R] R :=
    evAlg.toLinearMap.comp (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) n).toSubmodule.subtype
  have hx0_ev : eMv x0 = MvPolynomial.X 0 := sdEMv_x0 R
  have hev_x0 : evAlg x0 = 0 := sdEvAlg_x0 R
  have hev_x1 : evAlg x1 = 1 := sdEvAlg_x1 R
  let fLin : charModule R 0 (-(n : ℤ)) →ₗ[R] (resB R).obj (dualG R (symPowStd R n)) :=
    (LinearMap.ringLmapEquivSelf R R (Module.Dual R (symPowStd R n))).symm ev
  have hf_coact : TensorProduct.map fLin LinearMap.id ∘ₗ
        TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R 0 (-(n : ℤ))) =
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (dualG R (symPowStd R n))) ∘ₗ
        fLin := sdFLin_coact R n
  let f : charModule R 0 (-(n : ℤ)) ⟶ (resB R).obj (dualG R (symPowStd R n)) :=
    { toLinearMap := fLin, map_coact := hf_coact }
  let gLin : (resB R).obj (dualG R (symPowStd R n)) →ₗ[R]
      tensorB R ((resB R).obj (dualG R (symPowStd R (n - 1)))) (charModule R (-1) 0) :=
    (TensorProduct.rid R (Module.Dual R (symPowStd R (n - 1)))).symm.toLinearMap ∘ₗ mulX0.dualMap
  have hg_coact : TensorProduct.map gLin LinearMap.id ∘ₗ
        TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (dualG R (symPowStd R n))) =
      TauCeti.Comodule.coact (R := R) (C := OB R)
          (M := tensorB R ((resB R).obj (dualG R (symPowStd R (n - 1)))) (charModule R (-1) 0)) ∘ₗ
        gLin := sdGLin_coact R n hn
  let g : (resB R).obj (dualG R (symPowStd R n)) ⟶
      tensorB R ((resB R).obj (dualG R (symPowStd R (n - 1)))) (charModule R (-1) 0) :=
    { toLinearMap := gLin, map_coact := hg_coact }
  have hev_mul (y : symPowStd R (n - 1)) : ev (mulX0 y) = 0 := by
    change evAlg (x0 * y.1) = 0
    rw [map_mul, hev_x0, zero_mul]
  have hfg : f ≫ g = 0 := by
    ext r
    let r' : R := r
    change ((r' • ev) ∘ₗ mulX0) ⊗ₜ[R] (1 : R) = 0
    have hz : (r' • ev) ∘ₗ mulX0 = 0 := LinearMap.ext fun y ↦ by simp [hev_mul y]
    rw [hz, TensorProduct.zero_tmul]
  refine ⟨f, g, hfg, TauCeti.ComoduleCat.shortComplex_shortExact _ ?_ ?_ ?_⟩
  · intro φ
    refine ⟨fun hgφ ↦ ?_, fun ⟨r, hr⟩ ↦ by rw [← hr]; exact congrArg (· (r : charModule R 0 (-(n : ℤ)))) hfg⟩
    let φ' : Module.Dual R (symPowStd R n) := φ
    have h0 : φ' ∘ₗ mulX0 = 0 := by
      have h1 := congrArg (TensorProduct.rid R (Module.Dual R (symPowStd R (n - 1)))) hgφ
      exact (LinearEquiv.apply_symm_apply (TensorProduct.rid R _) _).symm.trans h1
    let one_s : symPowStd R n := ⟨x1 ^ n,
      TauCeti.Comodule.mem_symmetricPowerSubcomodule.2 (by simpa using SetLike.pow_mem_graded n hx1_mem)⟩
    have hs1 : ev one_s = 1 := by
      change evAlg (x1 ^ n) = 1
      rw [map_pow, hev_x1, one_pow]
    refine ⟨φ' one_s, LinearMap.ext fun y ↦ ?_⟩
    let z : symPowStd R n := y - (ev y) • one_s
    have hz_ev : ev z = 0 := by simp [z, hs1]
    have hz_hom : divX0 R (eMv z.1) ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R (n - 1) :=
      divX0_homog R hn (by
        rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial R (Std R) b n]
        exact ⟨z.1, TauCeti.Comodule.mem_symmetricPowerSubcomodule.1 z.2, rfl⟩)
    let w : symPowStd R (n - 1) := ⟨eMv.symm (divX0 R (eMv z.1)), by
      have hz' := hz_hom
      rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial R (Std R) b (n - 1)] at hz'
      rcases hz' with ⟨u, hu, hu_eq⟩
      exact TauCeti.Comodule.mem_symmetricPowerSubcomodule.2
        (by rwa [show eMv.symm (divX0 R (eMv z.1)) = u from eMv.injective (by
          rw [AlgEquiv.apply_symm_apply]; exact hu_eq.symm)])⟩
    have hw : mulX0 w = z := Subtype.ext (eMv.injective (by
      change eMv (x0 * eMv.symm (divX0 R (eMv z.1))) = eMv z.1
      rw [map_mul, hx0_ev, AlgEquiv.apply_symm_apply]
      exact X_mul_divX0_of_aeval_zero R
        (by rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial R (Std R) b n]
            exact ⟨z.1, TauCeti.Comodule.mem_symmetricPowerSubcomodule.1 z.2, rfl⟩) hz_ev))
    have hφz : φ' z = 0 := by rw [← hw]; exact LinearMap.congr_fun h0 w
    have hφy : φ' y = ev y * φ' one_s := by
      rw [map_sub, map_smul, smul_eq_mul] at hφz
      exact sub_eq_zero.1 hφz
    exact (smul_eq_mul (φ' one_s) (ev y)).trans (mul_comm (φ' one_s) (ev y) ▸ hφy.symm)
  · intro r₁ r₂ hr
    let one_s : symPowStd R n := ⟨x1 ^ n,
      TauCeti.Comodule.mem_symmetricPowerSubcomodule.2 (by simpa using SetLike.pow_mem_graded n hx1_mem)⟩
    have hs1 : ev one_s = 1 := by
      change evAlg (x1 ^ n) = 1; rw [map_pow, hev_x1, one_pow]
    let r₁' : R := r₁
    let r₂' : R := r₂
    let eval1 (ψ : Module.Dual R (symPowStd R n)) : R := ψ one_s
    have h1 := congrArg (fun (ψ : (resB R).obj (dualG R (symPowStd R n))) ↦ eval1 ψ) hr
    change (r₁' • ev) one_s = (r₂' • ev) one_s at h1
    simp only [LinearMap.smul_apply, hs1, smul_eq_mul, mul_one] at h1
    exact h1
  · intro z
    let ψ : Module.Dual R (symPowStd R (n - 1)) :=
      TensorProduct.rid R (Module.Dual R (symPowStd R (n - 1))) z
    have hz : z = ψ ⊗ₜ[R] (1 : R) := ((TensorProduct.rid R _).symm_apply_apply z).symm
    let ret : symPowStd R n →ₗ[R] symPowStd R (n - 1) :=
      { toFun y := ⟨eMv.symm (divX0 R (eMv y.1)), by
          have hy := divX0_homog R hn (by
            rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial R (Std R) b n]
            exact ⟨y.1, TauCeti.Comodule.mem_symmetricPowerSubcomodule.1 y.2, rfl⟩)
          rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial R (Std R) b (n - 1)] at hy
          rcases hy with ⟨u, hu, hu_eq⟩
          exact TauCeti.Comodule.mem_symmetricPowerSubcomodule.2
            (by rwa [show eMv.symm (divX0 R (eMv y.1)) = u from eMv.injective (by
              rw [AlgEquiv.apply_symm_apply]; exact hu_eq.symm)])⟩
        map_add' x y := Subtype.ext (by
          change eMv.symm (divX0 R (eMv (x.1 + y.1))) =
            eMv.symm (divX0 R (eMv x.1)) + eMv.symm (divX0 R (eMv y.1))
          simp only [map_add])
        map_smul' r x := Subtype.ext (by
          change eMv.symm (divX0 R (eMv (r • x.1))) = r • eMv.symm (divX0 R (eMv x.1))
          simp only [map_smul]) }
    refine ⟨ψ ∘ₗ ret, ?_⟩
    rw [hz]
    change ((ψ ∘ₗ ret) ∘ₗ mulX0) ⊗ₜ[R] (1 : R) = ψ ⊗ₜ[R] (1 : R)
    congr 1
    refine LinearMap.ext fun y ↦ congrArg ψ (Subtype.ext (eMv.injective ?_))
    change eMv (eMv.symm (divX0 R (eMv (x0 * y.1)))) = eMv y.1
    rw [AlgEquiv.apply_symm_apply, map_mul, hx0_ev]
    exact divX0_X_mul R (eMv y.1)

private lemma finite_degree_eq' (n : ℕ) : Finite {d : Fin 2 →₀ ℕ // d.degree = n} := by
  have hsum : ∀ d : {d : Fin 2 →₀ ℕ // d.degree = n}, d.1 0 + d.1 1 = n := fun d ↦ by
    have h := d.2
    rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (by simp),
      Fin.sum_univ_two] at h
    exact h
  refine Finite.of_injective
    (f := fun d : {d : Fin 2 →₀ ℕ // d.degree = n} ↦
      ((⟨d.1 0, Nat.lt_succ_of_le (by have := hsum d; omega)⟩,
        ⟨d.1 1, Nat.lt_succ_of_le (by have := hsum d; omega)⟩) : Fin (n + 1) × Fin (n + 1))) ?_
  intro a b hab
  apply Subtype.ext; ext i; fin_cases i
  · exact congrArg (fun p ↦ p.1.val) hab
  · exact congrArg (fun p ↦ p.2.val) hab

/-- For `j ≥ 1`, `Ind_B^{GL₂}(χ(j, -j)) = 0` and `R¹ Ind_B^{GL₂}(χ(j, -j)) ≅ Δ₀(2j - 2)`
(`BS2_selfcontained_lead.md` L660). -/
theorem rightDerivedInd_twistChar (j : ℕ) (hj : 1 ≤ j) :
    Limits.IsZero (nablaWeight R (j : ℤ) (-(j : ℤ))) ∧
      Nonempty ((rightDerivedInd R 1).obj (charModule R (j : ℤ) (-(j : ℤ))) ≅
        weylSL R (j - 1)) := by
  refine ⟨nablaWeight_isZero_of_gt R (by omega : -(j : ℤ) < (j : ℤ)), ?_⟩
  rcases Nat.eq_or_lt_of_le hj with rfl | hj2
  · obtain ⟨e1⟩ := rightDerivedInd_twistChar_one R
    obtain ⟨eN0⟩ := nabla_zero_iso_trivial R
    obtain ⟨eSym0⟩ := nablaWeight_iso_symPow_det R 0 0
    let eSym0' : symPowStd R 0 ≅ trivialGL2 R :=
      (tensorGL2_rid R (symPowStd R 0)).symm.trans
        ((tensorMapIsoG R (Iso.refl _) (detPowModule_zero_iso R).symm).trans
          (eSym0.symm.trans ((eqToIso (by simp [nabla])).trans eN0)))
    let eDual0 : dualG R (symPowStd R 0) ≅ trivialGL2 R := dualG_iso_trivial_of_iso R eSym0'
    let eW0 : weylSL R 0 ≅ trivialGL2 R :=
      (tensorMapIsoG R eDual0 (detPowModule_zero_iso R)).trans (tensorGL2_rid R (trivialGL2 R))
    exact ⟨e1.trans eW0.symm⟩
  · let k : ℕ := j - 1
    have hk : 1 ≤ k := by omega
    obtain ⟨f, g, hfg, hS⟩ := symPowStd_dual_shortExact R (2 * k) (by omega)
    let M := charModule R ((k : ℤ) + 1) ((k : ℤ) - 1)
    have : Module.Flat R M := inferInstanceAs (Module.Flat R R)
    have hSM := tensorB_right_shortExact R M hS
    let V' := dualG R (symPowStd R (2 * k - 1))
    have : Finite {d : Fin 2 →₀ ℕ // d.degree = 2 * k - 1} := finite_degree_eq' (2 * k - 1)
    have hV'_free : Module.Free R V' := Module.Free.of_basis (symPowStdBasis R (2 * k - 1)).dualBasis
    have : Module.Flat R V' := Module.Flat.of_free
    let eX₁ : tensorB R (charModule R 0 (-((2 * k : ℕ) : ℤ))) M ≅
        charModule R (j : ℤ) (-(j : ℤ)) :=
      (tensorB_charModule_iso R 0 (-((2 * k : ℕ) : ℤ)) ((k : ℤ) + 1) ((k : ℤ) - 1)).trans
        (eqToIso (congrArg₂ (charModule R) (by omega) (by omega)))
    let eM : tensorB R (charModule R (k : ℤ) (k : ℤ)) (charModule R 1 (-1)) ≅ M :=
      (tensorB_charModule_iso R (k : ℤ) (k : ℤ) 1 (-1)).trans
        (eqToIso (congrArg₂ (charModule R) rfl (by omega)))
    let eX₂ : tensorB R ((resB R).obj (dualG R (symPowStd R (2 * k)))) M ≅
        tensorB R ((resB R).obj (weylSL R k)) (charModule R 1 (-1)) :=
      (tensorMapIsoB R (Iso.refl _)
        (eM.symm.trans (tensorMapIsoB R (resB_detPowModule_iso R (k : ℤ)).symm (Iso.refl _)))).trans
        ((tensorB_assoc R ((resB R).obj (dualG R (symPowStd R (2 * k))))
          ((resB R).obj (detPowModule R (k : ℤ))) (charModule R 1 (-1))).symm.trans
          (tensorMapIsoB R (resBTensorIso R (dualG R (symPowStd R (2 * k)))
            (detPowModule R (k : ℤ))).symm (Iso.refl _)))
    let eX₃ : tensorB R (tensorB R ((resB R).obj V') (charModule R (-1) 0)) M ≅
        tensorB R ((resB R).obj V') (charModule R (k : ℤ) ((k : ℤ) - 1)) :=
      (tensorB_assoc R ((resB R).obj V') (charModule R (-1) 0) M).trans
        ((tensorMapIsoB R (Iso.refl _) (tensorB_charModule_iso R (-1) 0 ((k : ℤ) + 1) ((k : ℤ) - 1))).trans
          (eqToIso (congrArg (tensorB R ((resB R).obj V'))
            (congrArg₂ (charModule R) (by omega) (by omega)))))
    have h0_pred : Limits.IsZero ((rightDerivedInd R 0).obj (charModule R (k : ℤ) ((k : ℤ) - 1))) :=
      Limits.IsZero.of_iso (nablaWeight_isZero_of_gt R (by omega : (k : ℤ) - 1 < (k : ℤ)))
        (rightDerivedInd_zero_iso_ind R _)
    have h0_X₃ : Limits.IsZero ((rightDerivedInd R 0).obj
        (tensorB R (tensorB R ((resB R).obj V') (charModule R (-1) 0)) M)) :=
      Limits.IsZero.of_iso (tensorGL2_isZero_right R V' _ h0_pred)
        (((rightDerivedInd R 0).mapIso eX₃).trans
          (rightDerivedInd_tensor_iso R V' (charModule R (k : ℤ) ((k : ℤ) - 1)) 0))
    have h1_pred : Limits.IsZero ((rightDerivedInd R 1).obj (charModule R (k : ℤ) ((k : ℤ) - 1))) := by
      have heq : charModule R (k : ℤ) ((k : ℤ) - 1) = charModule R (((k : ℤ) - 1) + 1) ((k : ℤ) - 1) :=
        congrArg₂ (charModule R) (by omega) rfl
      rw [heq]
      exact rightDerivedInd_char_pred_isZero R ((k : ℤ) - 1)
    have h1_X₃ : Limits.IsZero ((rightDerivedInd R 1).obj
        (tensorB R (tensorB R ((resB R).obj V') (charModule R (-1) 0)) M)) :=
      Limits.IsZero.of_iso (tensorGL2_isZero_right R V' _ h1_pred)
        (((rightDerivedInd R 1).mapIso eX₃).trans
          (rightDerivedInd_tensor_iso R V' (charModule R (k : ℤ) ((k : ℤ) - 1)) 1))
    obtain ⟨e12⟩ := iso_of_rightDerived_one_of_zero_flank R hSM h0_X₃ h1_X₃
    have : Finite {d : Fin 2 →₀ ℕ // d.degree = 2 * k} := finite_degree_eq' (2 * k)
    have hW_free : Module.Free R (weylSL R k) := by
      change Module.Free R (Module.Dual R (symPowStd R (2 * k)) ⊗[R] R)
      have := Module.Free.of_basis (symPowStdBasis R (2 * k)).dualBasis
      infer_instance
    have : Module.Flat R (weylSL R k) := Module.Flat.of_free
    obtain ⟨eBase⟩ := rightDerivedInd_twistChar_one R
    exact ⟨((rightDerivedInd R 1).mapIso eX₁.symm).trans
      (e12.trans (((rightDerivedInd R 1).mapIso eX₂).trans
        ((rightDerivedInd_tensor_iso R (weylSL R k) (charModule R 1 (-1)) 1).trans
          ((tensorMapIsoG R (Iso.refl _) eBase).trans (tensorGL2_rid R (weylSL R k))))))⟩

end RationalGL2
