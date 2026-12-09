module

public import Lib.HilbertModularForms.Geometry.RMModuli.CartierIsoDeg1EtaleBase
public import Lib.HilbertModularForms.Geometry.RMModuli.CartierIsoDeg1Map
import Lib.HilbertModularForms.Geometry.RMModuli.CartierIsoDeg1EtaleH1
import Lib.HilbertModularForms.Geometry.RMModuli.CartierIsoDeg1Poly
import TauCeti.LinearAlgebra.ExteriorPower.Localization

/-!
# Degree-1 Cartier Isomorphism for Étale Algebras Over Polynomial Rings

Proves `bijective_invCartier1_of_etale`: if `P → A` is an étale map of `R`-algebras over an
`𝔽_p`-ring `R` (including `p = 2` and singular `R`) and `invCartier1` is bijective for `P`,
then `invCartier1` is bijective for `A`. Specializing to `P = R[X₁, ..., X_g]` gives
`bijective_invCartier1_of_etale_mvPolynomial` and `invCartier1EtaleEquiv`.
-/

@[expose] public section

noncomputable section

open KaehlerDifferential TensorProduct TauCeti TauCeti.DeRham
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.RMModuli

universe u

section EtaleCartierSingle

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  {p : ℕ} [Fact p.Prime] {hR : (p : R) = 0}

local instance instAlgFrobTwistSelf : Algebra (FrobTwist R B p hR) B :=
  (relFrobHom R B p hR).toAlgebra

end EtaleCartierSingle

section EtaleCartierLocal

attribute [local instance] instAlgFrobTwistSelf

variable (R P A : Type u) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0)

local instance instAlgFrobTwist : Algebra (FrobTwist R P p hR) (FrobTwist R A p hR) :=
  frobTwistAlgebra R P A p hR

local instance instAlgFrobTwistPA : Algebra (FrobTwist R P p hR) A :=
  ((algebraMap P A).comp (relFrobHom R P p hR)).toAlgebra

local instance instTowerPPA : IsScalarTower (FrobTwist R P p hR) P A :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

local instance instTowerPAA : IsScalarTower (FrobTwist R P p hR) (FrobTwist R A p hR) A :=
  IsScalarTower.of_algebraMap_eq fun x ↦ relFrob_comm_etale p hR x

local instance instTowerFPA :
    IsScalarTower (FrobBase R p hR) (FrobTwist R P p hR) (FrobTwist R A p hR) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    change c ⊗ₜ[R] (1 : A) = frobTwistAlgHom R P A p hR (c ⊗ₜ[R] (1 : P))
    rw [frobTwistAlgHom_tmul, map_one]

local instance instIsPushoutRelFrob [Algebra.Etale P A] :
    Algebra.IsPushout (FrobTwist R P p hR) (FrobTwist R A p hR) P A :=
  ⟨IsBaseChange.of_equiv (etaleRelFrobPushoutEquiv R P A p hR).toLinearEquiv fun q ↦ by
    rw [AlgEquiv.toLinearEquiv_apply, etaleRelFrobPushoutEquiv_tmul, map_one, one_mul]; rfl⟩

private def etaleFormsEquiv [Algebra.Etale P A] (n : ℕ) :
    FrobTwist R A p hR ⊗[FrobTwist R P p hR] Forms R P n ≃ₗ[FrobTwist R A p hR] Forms R A n :=
  (Algebra.IsPushout.cancelBaseChange (FrobTwist R P p hR) (FrobTwist R A p hR) P A
      (Forms R P n)).symm ≪≫ₗ
    ((KaehlerDifferential.isBaseChange_of_formallyEtale R P A).exteriorPowerEquiv n).restrictScalars
      (FrobTwist R A p hR)

private theorem etaleFormsEquiv_tmul_elementary [Algebra.Etale P A] (n : ℕ)
    (a' : FrobTwist R A p hR) (c : P) (v : Fin n → P) :
    etaleFormsEquiv R P A p hR n (a' ⊗ₜ[FrobTwist R P p hR] elementary R c v) =
      elementary R (relFrobHom R A p hR a' * algebraMap P A c) (algebraMap P A ∘ v) := by
  simp only [etaleFormsEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    Algebra.IsPushout.cancelBaseChange_symm_tmul, elementary_def]
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, IsBaseChange.exteriorPowerEquiv_tmul_ιMulti,
    mul_comm (algebraMap P A c)]
  congr 2; ext i; exact KaehlerDifferential.map_D _ _ _ _ (v i)

private theorem etaleFormsEquiv_tmul_smul_P [Algebra.Etale P A] (n : ℕ)
    (a' : FrobTwist R A p hR) (q : P) (ω : Forms R P n) :
    etaleFormsEquiv R P A p hR n (a' ⊗ₜ[FrobTwist R P p hR] (q • ω)) =
      algebraMap P A q • etaleFormsEquiv R P A p hR n (a' ⊗ₜ[FrobTwist R P p hR] ω) := by
  simp only [etaleFormsEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    Algebra.IsPushout.cancelBaseChange_symm_tmul]
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul, ← TensorProduct.smul_tmul',
    map_smul]

private theorem etaleFormsEquiv_d [Algebra.Etale P A] (n : ℕ)
    (x : FrobTwist R A p hR ⊗[FrobTwist R P p hR] Forms R P n) :
    etaleFormsEquiv R P A p hR (n + 1) ((dFrobLinear R P p hR n).baseChange (FrobTwist R A p hR) x) =
      dFrobLinear R A p hR n (etaleFormsEquiv R P A p hR n x) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | tmul a' ω =>
    have ha : a' ⊗ₜ[FrobTwist R P p hR] ω = a' • ((1 : FrobTwist R A p hR) ⊗ₜ[FrobTwist R P p hR] ω) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ha, map_smul, map_smul, map_smul, map_smul]; congr 1
    let f1 : Forms R P n →ₗ[R] Forms R A (n + 1) :=
      { toFun := fun η ↦ etaleFormsEquiv R P A p hR (n + 1)
          ((1 : FrobTwist R A p hR) ⊗ₜ[FrobTwist R P p hR] TauCeti.DeRham.d R P n η)
        map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.tmul_add, map_add]
        map_smul' := fun r η ↦ by
          dsimp only [RingHom.id_apply]
          rw [map_smul, ← algebraMap_smul P r (TauCeti.DeRham.d R P n η),
            etaleFormsEquiv_tmul_smul_P, ← IsScalarTower.algebraMap_apply R P A, algebraMap_smul] }
    let f2 : Forms R P n →ₗ[R] Forms R A (n + 1) :=
      { toFun := fun η ↦ TauCeti.DeRham.d R A n
          (etaleFormsEquiv R P A p hR n ((1 : FrobTwist R A p hR) ⊗ₜ[FrobTwist R P p hR] η))
        map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, map_add, map_add]
        map_smul' := fun r η ↦ by
          dsimp only [RingHom.id_apply]
          rw [← algebraMap_smul P r η, etaleFormsEquiv_tmul_smul_P,
            ← IsScalarTower.algebraMap_apply R P A, algebraMap_smul, map_smul] }
    have hEq := TauCeti.DeRham.forms_hom_ext (f := f1) (g := f2) fun c v ↦ by
      change etaleFormsEquiv R P A p hR (n + 1)
          ((1 : FrobTwist R A p hR) ⊗ₜ[FrobTwist R P p hR] TauCeti.DeRham.d R P n (elementary R c v)) =
        TauCeti.DeRham.d R A n (etaleFormsEquiv R P A p hR n
          ((1 : FrobTwist R A p hR) ⊗ₜ[FrobTwist R P p hR] elementary R c v))
      rw [TauCeti.DeRham.d_elementary, etaleFormsEquiv_tmul_elementary, map_one, one_mul,
        TauCeti.DeRham.d_elementary]
      have he1 : elementary R (1 : P) (Fin.cons c v) =
          exteriorPower.ιMulti P (n + 1)
            (Fin.cons (KaehlerDifferential.D R P c) fun i ↦ KaehlerDifferential.D R P (v i)) := by
        rw [elementary_def, one_smul]; congr 1; ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [← he1, etaleFormsEquiv_tmul_elementary, map_one, map_one, one_mul, elementary_def, one_smul]
      congr 1; ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    exact LinearMap.congr_fun hEq ω

/-- Étale descent of the degree-1 Cartier isomorphism: if `P → A` is an étale map of `R`-algebras
over an `𝔽_p`-ring `R` and `invCartier1` is bijective for `P`, then it is bijective for `A`. -/
theorem bijective_invCartier1_of_etale [Algebra.Etale P A]
    (hP_bij : Function.Bijective (invCartier1 R P p hR)) :
    Function.Bijective (invCartier1 R A p hR) := by
  let P' := FrobTwist R P p hR
  let A' := FrobTwist R A p hR
  let F := FrobBase R p hR
  have _ : Algebra.Etale P' A' := frobTwist_etale R P A p hR
  have _ : Module.Flat P' A' := Algebra.Smooth.flat P' A'
  have hddP : (dFrobLinear R P p hR 1).comp (dFrobLinear R P p hR 0) = 0 :=
    LinearMap.ext fun ω ↦ TauCeti.DeRham.d_d ω
  let eH1 : A' ⊗[P'] DeRhamH1Frob R P p hR ≃ₗ[A'] DeRhamH1Frob R A p hR :=
    ((deRhamH1FrobEquivKerQuot R P p hR).baseChange P' A' _ _).trans
      ((flatBaseChangeH1Equiv (dFrobLinear R P p hR 0) (dFrobLinear R P p hR 1) hddP).trans
        ((h1EquivOfComplexEquiv (etaleFormsEquiv R P A p hR 0) (etaleFormsEquiv R P A p hR 1)
          (etaleFormsEquiv R P A p hR 2) (etaleFormsEquiv_d R P A p hR 0)
          (etaleFormsEquiv_d R P A p hR 1)).trans (deRhamH1FrobEquivKerQuot R A p hR).symm))
  let eKaehler : A' ⊗[P'] Ω[P' ⁄ F] ≃ₗ[A'] Ω[A' ⁄ F] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale F P' A'
  have hP_twist_bij : Function.Bijective (invCartier1Twist R P p hR) :=
    ⟨fun x y h ↦ hP_bij.1 (congrArg DeRhamH1Frob.val h),
     fun ⟨m⟩ ↦ by obtain ⟨ω, hω⟩ := hP_bij.2 m; exact ⟨ω, DeRhamH1Frob.equiv.injective hω⟩⟩
  let eCartP : Ω[P' ⁄ F] ≃ₗ[P'] DeRhamH1Frob R P p hR :=
    LinearEquiv.ofBijective (invCartier1Twist R P p hR) hP_twist_bij
  let eCartBase : A' ⊗[P'] Ω[P' ⁄ F] ≃ₗ[A'] A' ⊗[P'] DeRhamH1Frob R P p hR :=
    eCartP.baseChange P' A' _ _
  have hsq : (invCartier1Twist R A p hR).comp eKaehler.toLinearMap =
      eH1.toLinearMap.comp eCartBase.toLinearMap := by
    let _ : Module P' (DeRhamH1Frob R A p hR) :=
      Module.compHom (DeRhamH1Frob R A p hR) (algebraMap P' A')
    have _ : IsScalarTower P' A' (DeRhamH1Frob R A p hR) :=
      ⟨fun x a' m ↦ by
        rw [Algebra.smul_def]
        exact mul_smul (algebraMap P' A' x) a' m⟩
    apply TensorProduct.AlgebraTensorModule.curry_injective
    apply LinearMap.ext_ring; apply LinearMap.ext; intro ω
    suffices h : ∀ x : P',
        invCartier1Twist R A p hR (eKaehler ((1 : A') ⊗ₜ[P'] (x • ω))) =
          eH1 (eCartBase ((1 : A') ⊗ₜ[P'] (x • ω))) by
      simpa [one_smul] using h 1
    have hmem : ω ∈ Submodule.span P' (Set.range (KaehlerDifferential.D F P')) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ (fun _ ↦ by simp)
      (fun _ _ _ _ h₁ h₂ x ↦ by
        rw [smul_add, TensorProduct.tmul_add, map_add, map_add, map_add, map_add, h₁, h₂])
      (fun w _ _ hω x ↦ by rw [← mul_smul]; exact hω (x * w)) hmem
    rintro _ ⟨y, rfl⟩ x
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, smul_add, TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hy₁, hy₂]
    | tmul c q =>
      have hc : c ⊗ₜ[R] q = c • ((1 : F) ⊗ₜ[R] q) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc, Derivation.map_smul, smul_comm x c,
        show c • (x • KaehlerDifferential.D F P' ((1 : F) ⊗ₜ[R] q)) =
          (algebraMap F P' c * x) • KaehlerDifferential.D F P' ((1 : F) ⊗ₜ[R] q) by
          rw [mul_smul, algebraMap_smul]]
      set z : P' := algebraMap F P' c * x
      apply DeRhamH1Frob.equiv.injective
      dsimp only [DeRhamH1Frob.equiv, Equiv.coe_fn_mk]
      have hLHS : (invCartier1Twist R A p hR (eKaehler ((1 : A') ⊗ₜ[P']
            (z • KaehlerDifferential.D F P' ((1 : F) ⊗ₜ[R] q))))).val =
          deRhamH1Mk R A ⟨relFrobHom R A p hR (frobTwistAlgHom R P A p hR z) •
            cartierElemForm R A p (algebraMap P A q),
            relFrobHom_smul_mem_cycles1 R A p hR _ (cartierElemForm_mem_cycles1 _ _ _ _)⟩ := by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
          KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
        change invCartier1 R A p hR (frobTwistAlgHom R P A p hR z •
          KaehlerDifferential.D F A' (frobTwistAlgHom R P A p hR ((1 : F) ⊗ₜ[R] q))) = _
        rw [frobTwistAlgHom_tmul]
        exact invCartier1_smul_D R A p hR (frobTwistAlgHom R P A p hR z) (algebraMap P A q)
      have hPval : eCartP (z • KaehlerDifferential.D F P' ((1 : F) ⊗ₜ[R] q)) =
          ⟨deRhamH1Mk R P ⟨relFrobHom R P p hR z • cartierElemForm R P p q,
            relFrobHom_smul_mem_cycles1 R P p hR z (cartierElemForm_mem_cycles1 _ _ _ _)⟩⟩ :=
        DeRhamH1Frob.equiv.injective (invCartier1_smul_D R P p hR z q)
      have hRHS : (eH1 (eCartBase ((1 : A') ⊗ₜ[P']
            (z • KaehlerDifferential.D F P' ((1 : F) ⊗ₜ[R] q))))).val =
          deRhamH1Mk R A ⟨etaleFormsEquiv R P A p hR 1 ((1 : A') ⊗ₜ[P']
            (relFrobHom R P p hR z • cartierElemForm R P p q)),
            by
              have hcl := relFrobHom_smul_mem_cycles1 R P p hR z
                (cartierElemForm_mem_cycles1 R P p q)
              rw [LinearMap.mem_ker]; change dFrobLinear R A p hR 1 _ = 0
              rw [← etaleFormsEquiv_d R P A p hR 1, LinearMap.baseChange_tmul]
              change etaleFormsEquiv R P A p hR 2 ((1 : A') ⊗ₜ[P'] TauCeti.DeRham.d R P 1 _) = 0
              rw [LinearMap.mem_ker.mp hcl, TensorProduct.tmul_zero, map_zero]⟩ := by
        dsimp only [eCartBase, eH1, LinearEquiv.trans_apply]
        rw [LinearEquiv.baseChange_tmul, hPval, LinearEquiv.baseChange_tmul,
          deRhamH1FrobEquivKerQuot_mk, flatBaseChangeH1Equiv_tmul,
          h1EquivOfComplexEquiv_mk]
        erw [deRhamH1FrobEquivKerQuot_symm_mk]
      rw [hLHS, hRHS]; congr 1; apply Subtype.ext
      have hform : etaleFormsEquiv R P A p hR 1 ((1 : A') ⊗ₜ[P']
            (relFrobHom R P p hR z • cartierElemForm R P p q)) =
          relFrobHom R A p hR (frobTwistAlgHom R P A p hR z) •
            cartierElemForm R A p (algebraMap P A q) := by
        have hcP : relFrobHom R P p hR z • cartierElemForm R P p q =
            elementary R (relFrobHom R P p hR z * q ^ (p - 1)) ![q] := by
          apply (exteriorPower.oneEquiv P Ω[P⁄R]).injective
          simp [cartierElemForm, elementary_def, mul_smul]
        have hcA : relFrobHom R A p hR (frobTwistAlgHom R P A p hR z) •
              cartierElemForm R A p (algebraMap P A q) =
            elementary R (relFrobHom R A p hR (frobTwistAlgHom R P A p hR z) *
              (algebraMap P A q) ^ (p - 1)) ![algebraMap P A q] := by
          apply (exteriorPower.oneEquiv A Ω[A⁄R]).injective
          simp [cartierElemForm, elementary_def, mul_smul]
        rw [hcP, hcA, etaleFormsEquiv_tmul_elementary, map_one, one_mul, map_mul, map_pow,
          relFrob_comm_etale]
        congr 1; ext i; fin_cases i; rfl
      exact hform.symm
  have hTwist_bij : Function.Bijective (invCartier1Twist R A p hR) := by
    have hcomp : Function.Bijective ((invCartier1Twist R A p hR).comp eKaehler.toLinearMap) := by
      rw [hsq]; exact eH1.bijective.comp eCartBase.bijective
    exact (Function.Bijective.of_comp_iff _ eKaehler.bijective).mp hcomp
  exact ⟨fun x y h ↦ hTwist_bij.1 (DeRhamH1Frob.equiv.injective h),
    fun m ↦ by obtain ⟨ω, hω⟩ := hTwist_bij.2 ⟨m⟩; exact ⟨ω, congrArg DeRhamH1Frob.val hω⟩⟩

end EtaleCartierLocal

section EtaleMvPolynomialCartier

/-- **Degree-1 Cartier isomorphism for étale algebras over `R[X₁, ..., X_g]`** over ANY
`𝔽_p`-ring `R` (including `p = 2` and singular `R`). -/
theorem bijective_invCartier1_of_etale_mvPolynomial (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) (g : ℕ)
    [Algebra (MvPolynomial (Fin g) R) A] [IsScalarTower R (MvPolynomial (Fin g) R) A]
    [Algebra.Etale (MvPolynomial (Fin g) R) A] :
    Function.Bijective (invCartier1 R A p hR) :=
  bijective_invCartier1_of_etale R (MvPolynomial (Fin g) R) A p hR
    (bijective_invCartier1_mvPolynomial R p hR g)

/-- Degree-1 Cartier isomorphism as a `LinearEquiv` over `FrobBase.toRingEquiv` for any étale
algebra over `R[X₁, ..., X_g]` in characteristic `p` (including `p = 2` and singular `R`). -/
def invCartier1EtaleEquiv (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) (g : ℕ)
    [Algebra (MvPolynomial (Fin g) R) A] [IsScalarTower R (MvPolynomial (Fin g) R) A]
    [Algebra.Etale (MvPolynomial (Fin g) R) A] :
    Ω[FrobTwist R A p hR ⁄ FrobBase R p hR]
      ≃ₛₗ[(FrobBase.toRingEquiv (hR := hR)).toRingHom]
      DeRhamH1 R A :=
  LinearEquiv.ofBijective (invCartier1 R A p hR)
    (bijective_invCartier1_of_etale_mvPolynomial R A p hR g)

end EtaleMvPolynomialCartier

end Lib.HilbertModularForms.Geometry.RMModuli
