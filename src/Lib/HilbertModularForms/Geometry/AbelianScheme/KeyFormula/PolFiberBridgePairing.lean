module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.AffineGluing
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieAlgebra
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Determinant–Dual Pairing on Exterior Powers

Constructs the canonical `R`-linear map
`detDualLinear R Ω g : ⋀[R]^g (Module.Dual R Ω) →ₗ[R] Module.Dual R (⋀[R]^g Ω)`
sending `f₁ ∧ ⋯ ∧ f_g` to `(ω₁ ∧ ⋯ ∧ ω_g ↦ det (f_i (ω_j)))`, proves base-change compatibility,
and shows it is bijective whenever `Ω` is finite projective of constant rank `g` at every prime.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section DetDualMap

variable (R Ω : Type*) [CommRing R] [AddCommGroup Ω] [Module R Ω] (g : ℕ)

/-- Determinant pairing in the second tuple `(ω₁, …, ω_g)` for fixed `f : Fin g → Dual R Ω`. -/
def detDualSingle (f : Fin g → Module.Dual R Ω) : Ω [⋀^Fin g]→ₗ[R] R where
  toFun ω := Matrix.det (Matrix.of fun i j ↦ f i (ω j))
  map_update_add' := by
    intro hdec ω j x y
    obtain rfl : hdec = instDecidableEqFin g := Subsingleton.elim _ _
    have h1 : Matrix.of (fun i k ↦ f i (Function.update ω j (x + y) k)) =
        Matrix.updateCol (Matrix.of fun i k ↦ f i (ω k)) j (fun i ↦ f i x + f i y) := by
      ext i k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    have h2 : Matrix.of (fun i k ↦ f i (Function.update ω j x k)) =
        Matrix.updateCol (Matrix.of fun i k ↦ f i (ω k)) j (fun i ↦ f i x) := by
      ext i k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    have h3 : Matrix.of (fun i k ↦ f i (Function.update ω j y k)) =
        Matrix.updateCol (Matrix.of fun i k ↦ f i (ω k)) j (fun i ↦ f i y) := by
      ext i k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [h1, h2, h3]
    exact Matrix.det_updateCol_add (Matrix.of fun i k ↦ f i (ω k)) j _ _
  map_update_smul' := by
    intro hdec ω j c x
    obtain rfl : hdec = instDecidableEqFin g := Subsingleton.elim _ _
    have h1 : Matrix.of (fun i k ↦ f i (Function.update ω j (c • x) k)) =
        Matrix.updateCol (Matrix.of fun i k ↦ f i (ω k)) j ((c • fun i ↦ f i x) : Fin g → R) := by
      ext i k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    have h2 : Matrix.of (fun i k ↦ f i (Function.update ω j x k)) =
        Matrix.updateCol (Matrix.of fun i k ↦ f i (ω k)) j (fun i ↦ f i x) := by
      ext i k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [h1, h2]
    simpa [RingHom.id_apply, smul_eq_mul] using
      Matrix.det_updateCol_smul (Matrix.of fun i k ↦ f i (ω k)) j c (fun i ↦ f i x)
  map_eq_zero_of_eq' ω i₁ i₂ hij hne :=
    Matrix.det_zero_of_column_eq hne fun k ↦ by change f k (ω i₁) = f k (ω i₂); rw [hij]

@[simp]
lemma detDualSingle_apply (f : Fin g → Module.Dual R Ω) (ω : Fin g → Ω) :
    detDualSingle R Ω g f ω = Matrix.det (Matrix.of fun i j ↦ f i (ω j)) := rfl

/-- Determinant pairing as an alternating map in `(f₁, …, f_g) : Fin g → Dual R Ω`. -/
def detDualAlt : (Module.Dual R Ω) [⋀^Fin g]→ₗ[R] Module.Dual R (⋀[R]^g Ω) where
  toFun f := exteriorPower.alternatingMapLinearEquiv (detDualSingle R Ω g f)
  map_update_add' := by
    intro hdec f i u v
    obtain rfl : hdec = instDecidableEqFin g := Subsingleton.elim _ _
    apply exteriorPower.linearMap_ext; ext ω
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, detDualSingle_apply]
    have h1 : Matrix.of (fun k j ↦ Function.update f i (u + v) k (ω j)) =
        Matrix.updateRow (Matrix.of fun k j ↦ f k (ω j)) i (fun j ↦ u (ω j) + v (ω j)) := by
      ext k j
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have h2 : Matrix.of (fun k j ↦ Function.update f i u k (ω j)) =
        Matrix.updateRow (Matrix.of fun k j ↦ f k (ω j)) i (fun j ↦ u (ω j)) := by
      ext k j
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have h3 : Matrix.of (fun k j ↦ Function.update f i v k (ω j)) =
        Matrix.updateRow (Matrix.of fun k j ↦ f k (ω j)) i (fun j ↦ v (ω j)) := by
      ext k j
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    rw [h1, h2, h3]
    exact Matrix.det_updateRow_add (Matrix.of fun k j ↦ f k (ω j)) i _ _
  map_update_smul' := by
    intro hdec f i c u
    obtain rfl : hdec = instDecidableEqFin g := Subsingleton.elim _ _
    apply exteriorPower.linearMap_ext; ext ω
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.smul_apply,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, detDualSingle_apply, smul_eq_mul]
    have h1 : Matrix.of (fun k j ↦ Function.update f i (c • u) k (ω j)) =
        Matrix.updateRow (Matrix.of fun k j ↦ f k (ω j)) i ((c • fun j ↦ u (ω j)) : Fin g → R) := by
      ext k j
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have h2 : Matrix.of (fun k j ↦ Function.update f i u k (ω j)) =
        Matrix.updateRow (Matrix.of fun k j ↦ f k (ω j)) i (fun j ↦ u (ω j)) := by
      ext k j
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    rw [h1, h2]
    simpa [RingHom.id_apply, smul_eq_mul] using
      Matrix.det_updateRow_smul (Matrix.of fun k j ↦ f k (ω j)) i c (fun j ↦ u (ω j))
  map_eq_zero_of_eq' f i₁ i₂ hij hne := by
    apply exteriorPower.linearMap_ext; ext ω
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.zero_apply,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, detDualSingle_apply]
    exact Matrix.det_zero_of_row_eq hne (funext fun j ↦ by change f i₁ (ω j) = f i₂ (ω j); rw [hij])

/-- Canonical `R`-linear pairing `⋀[R]^g (Dual R Ω) →ₗ[R] Dual R (⋀[R]^g Ω)`. -/
def detDualLinear : ⋀[R]^g (Module.Dual R Ω) →ₗ[R] Module.Dual R (⋀[R]^g Ω) :=
  exteriorPower.alternatingMapLinearEquiv (detDualAlt R Ω g)

@[simp]
lemma detDualLinear_ιMulti_ιMulti (f : Fin g → Module.Dual R Ω) (ω : Fin g → Ω) :
    detDualLinear R Ω g (exteriorPower.ιMulti R g f) (exteriorPower.ιMulti R g ω) =
      Matrix.det (Matrix.of fun i j ↦ f i (ω j)) := by
  rw [detDualLinear, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change exteriorPower.alternatingMapLinearEquiv (detDualSingle R Ω g f)
    (exteriorPower.ιMulti R g ω) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, detDualSingle_apply]

end DetDualMap

section FieldAndBaseChange

lemma detDualLinear_injective_field (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (g : ℕ) [Module.Finite K V] (hdim : Module.finrank K V = g) :
    Function.Injective (detDualLinear K V g) := by
  let b : Module.Basis (Fin g) K V := Module.finBasisOfFinrankEq K V hdim
  have hdim_dual : Module.finrank K (Module.Dual K V) = g :=
    (Subspace.dual_finrank_eq (K := K) (V := V)).trans hdim
  let bd : Module.Basis (Fin g) K (Module.Dual K V) :=
    Module.finBasisOfFinrankEq K (Module.Dual K V) hdim_dual
  let bExt := bd.exteriorPower g
  have hcard : Fintype.card (Set.powersetCard (Fin g) g) = 1 := by
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin, Nat.choose_self]
  have hfin1 : Module.finrank K (⋀[K]^g (Module.Dual K V)) = 1 := by
    rw [Module.finrank_eq_card_basis bExt, hcard]
  have hne : detDualLinear K V g (exteriorPower.ιMulti K g b.dualBasis) ≠ 0 := by
    intro h0
    have hval := congrArg (fun φ : Module.Dual K (⋀[K]^g V) ↦ φ (exteriorPower.ιMulti K g b)) h0
    rw [detDualLinear_ιMulti_ιMulti, LinearMap.zero_apply] at hval
    have hmat : Matrix.of (fun i j : Fin g ↦ b.dualBasis i (b j)) = (1 : Matrix (Fin g) (Fin g) K) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [hmat, Matrix.det_one] at hval
    exact one_ne_zero hval
  have hinj : LinearMap.ker (detDualLinear K V g) = ⊥ := by
    by_contra hbot
    have hlt : ⊥ < LinearMap.ker (detDualLinear K V g) := bot_lt_iff_ne_bot.mpr hbot
    by_cases htop : LinearMap.ker (detDualLinear K V g) = ⊤
    · exact hne (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
    · have hlt2 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
      rw [finrank_top, hfin1] at hlt2
      have hk0 : Module.finrank K (LinearMap.ker (detDualLinear K V g)) = 0 := by omega
      exact (ne_of_gt (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hbot))) hk0
  exact LinearMap.ker_eq_bot.mp hinj

lemma detDualLinear_baseChange_comp (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R']
    (Ω : Type) [AddCommGroup Ω] [Module R Ω] [Module.Finite R Ω] [Module.Projective R Ω]
    (g : ℕ) :
    let eDual : (R' ⊗[R] Module.Dual R Ω) ≃ₗ[R'] Module.Dual R' (R' ⊗[R] Ω) :=
      dualBaseChangeEquiv R R' Ω
    let eExtDual : (R' ⊗[R] ⋀[R]^g (Module.Dual R Ω)) ≃ₗ[R'] ⋀[R']^g (Module.Dual R' (R' ⊗[R] Ω)) :=
      (TauCeti.exteriorPower.equivBaseChange R' g).symm.trans (LinearEquiv.exteriorPower eDual g)
    let eExt : (R' ⊗[R] ⋀[R]^g Ω) ≃ₗ[R'] ⋀[R']^g (R' ⊗[R] Ω) :=
      (TauCeti.exteriorPower.equivBaseChange R' g).symm
    let eDualExt : (R' ⊗[R] Module.Dual R (⋀[R]^g Ω)) ≃ₗ[R'] Module.Dual R' (⋀[R']^g (R' ⊗[R] Ω)) :=
      (dualBaseChangeEquiv R R' (⋀[R]^g Ω)).trans eExt.symm.dualMap
    eDualExt.toLinearMap.comp ((detDualLinear R Ω g).baseChange R') =
      (detDualLinear R' (R' ⊗[R] Ω) g).comp eExtDual.toLinearMap := by
  intro eDual eExtDual eExt eDualExt
  refine TensorProduct.AlgebraTensorModule.ext fun r' x ↦ ?_
  induction exteriorPower.mem_span_ιMulti x using Submodule.span_induction with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add x y _ _ hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
  | smul c x _ hx =>
    have hsmul : r' ⊗ₜ[R] (c • x) = algebraMap R R' c • (r' ⊗ₜ[R] x) := by
      rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul (R := R) (A := R')]
    rw [hsmul, LinearMap.map_smul, LinearMap.map_smul, hx]
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    apply LinearMap.ext; intro y
    obtain ⟨y', rfl⟩ := eExt.surjective y
    have hbase : y' ∈
        Submodule.span R' (Set.range fun ω : Fin g → Ω ↦ (1 : R') ⊗ₜ[R] exteriorPower.ιMulti R g ω) := by
      have hspan := exteriorPower.ιMulti_span R g Ω
      induction y' using TensorProduct.inductionOn with
      | add a b ha hb => exact Submodule.add_mem _ ha hb
      | tmul s' w =>
        have hw : w ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R g)) := hspan ▸ Submodule.mem_top
        induction hw using Submodule.span_induction with
        | zero => simp
        | add u v _ _ hu hv => simpa [TensorProduct.tmul_add] using Submodule.add_mem _ hu hv
        | smul a u _ hu =>
          have hsmul : s' ⊗ₜ[R] (a • u) = algebraMap R R' a • (s' ⊗ₜ[R] u) := by
            rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul (R := R) (A := R')]
          rw [hsmul]
          exact Submodule.smul_mem _ (algebraMap R R' a) hu
        | mem u hu =>
          obtain ⟨ω, rfl⟩ := hu
          have : s' ⊗ₜ[R] exteriorPower.ιMulti R g ω =
              s' • ((1 : R') ⊗ₜ[R] exteriorPower.ιMulti R g ω) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [this]
          exact Submodule.smul_mem _ s' (Submodule.subset_span ⟨ω, rfl⟩)
    induction hbase using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [map_add, LinearMap.comp_apply] at ha hb ⊢; rw [ha, hb]
    | smul a b _ hb =>
      simp only [LinearMap.comp_apply, map_smul] at hb ⊢
      rw [hb]
    | mem z hz =>
      obtain ⟨ω, rfl⟩ := hz
      have hL : (eDualExt (((detDualLinear R Ω g).baseChange R') (r' ⊗ₜ[R] exteriorPower.ιMulti R g f)))
          (eExt ((1 : R') ⊗ₜ[R] exteriorPower.ιMulti R g ω)) =
          r' * algebraMap R R' (Matrix.det (Matrix.of fun i j ↦ f i (ω j))) := by
        simp [eDualExt, LinearEquiv.dualMap_apply, LinearMap.baseChange_tmul,
          dualBaseChangeEquiv_tmul_tmul, mul_one]
      have hR : (detDualLinear R' (R' ⊗[R] Ω) g (eExtDual (r' ⊗ₜ[R] exteriorPower.ιMulti R g f)))
          (eExt ((1 : R') ⊗ₜ[R] exteriorPower.ιMulti R g ω)) =
          r' * algebraMap R R' (Matrix.det (Matrix.of fun i j ↦ f i (ω j))) := by
        have he1 : eExtDual (r' ⊗ₜ[R] exteriorPower.ιMulti R g f) =
            r' • exteriorPower.ιMulti R' g (fun i ↦ eDual ((1 : R') ⊗ₜ[R] f i)) := by
          simp [eExtDual, TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti,
            LinearEquiv.exteriorPower]
          rfl
        have he2 : eExt ((1 : R') ⊗ₜ[R] exteriorPower.ιMulti R g ω) =
            exteriorPower.ιMulti R' g (fun j ↦ (1 : R') ⊗ₜ[R] ω j) := by
          simp [eExt, TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti]
        rw [he1, he2, map_smul, LinearMap.smul_apply, detDualLinear_ιMulti_ιMulti]
        simp only [eDual, dualBaseChangeEquiv_tmul_tmul, one_mul, smul_eq_mul, RingHom.map_det]
        rfl
      exact hL.trans hR.symm

lemma exteriorPower_rankAtStalk_top {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (g : ℕ)
    (hrk : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = g)
    (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (⋀[R]^g M) p = 1 := by
  let K := p.asIdeal.ResidueField
  have : Module.Flat R (⋀[R]^g M) := Module.Flat.of_projective
  have : Module.Flat R M := Module.Flat.of_projective
  rw [Module.rankAtStalk_eq (M := ⋀[R]^g M) p,
    (TauCeti.exteriorPower.equivBaseChange K g).symm.finrank_eq]
  have hdim : Module.finrank K (K ⊗[R] M) = g := by
    rw [← Module.rankAtStalk_eq (M := M) p, hrk p]
  let b := (Module.finBasisOfFinrankEq K (K ⊗[R] M) hdim).exteriorPower g
  rw [Module.finrank_eq_card_basis b, Fintype.card_eq_nat_card, Set.powersetCard.card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Nat.choose_self]

theorem detDualLinear_bijective (R Ω : Type) [CommRing R] [AddCommGroup Ω] [Module R Ω]
    [Module.Finite R Ω] [Module.Projective R Ω] (g : ℕ)
    (hrk : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) Ω p = g) :
    Function.Bijective (detDualLinear R Ω g) := by
  have hrkDual : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (Module.Dual R Ω) p = g := fun p ↦ by
    let K := p.asIdeal.ResidueField
    have : Module.Flat R (Module.Dual R Ω) := Module.Flat.of_projective
    have : Module.Flat R Ω := Module.Flat.of_projective
    rw [Module.rankAtStalk_eq (M := Module.Dual R Ω) p,
      (dualBaseChangeEquiv R K Ω).finrank_eq, Subspace.dual_finrank_eq,
      ← Module.rankAtStalk_eq (M := Ω) p, hrk p]
  have hrkL : ∀ p : PrimeSpectrum R,
      Module.rankAtStalk (R := R) (⋀[R]^g (Module.Dual R Ω)) p = 1 :=
    exteriorPower_rankAtStalk_top g hrkDual
  have hrkR : ∀ p : PrimeSpectrum R,
      Module.rankAtStalk (R := R) (Module.Dual R (⋀[R]^g Ω)) p = 1 := fun p ↦ by
    let K := p.asIdeal.ResidueField
    have : Module.Flat R (Module.Dual R (⋀[R]^g Ω)) := Module.Flat.of_projective
    have : Module.Flat R (⋀[R]^g Ω) := Module.Flat.of_projective
    rw [Module.rankAtStalk_eq (M := Module.Dual R (⋀[R]^g Ω)) p,
      (dualBaseChangeEquiv R K (⋀[R]^g Ω)).finrank_eq, Subspace.dual_finrank_eq,
      ← Module.rankAtStalk_eq (M := ⋀[R]^g Ω) p, exteriorPower_rankAtStalk_top g hrk p]
  refine bijective_of_residueField_baseChange_injective_proj (detDualLinear R Ω g)
    (fun p ↦ (hrkL p).trans (hrkR p).symm) fun p ↦ ?_
  let K := p.asIdeal.ResidueField
  have : Module.Flat R Ω := Module.Flat.of_projective
  have hdim : Module.finrank K (K ⊗[R] Ω) = g := by
    rw [← Module.rankAtStalk_eq (M := Ω) p, hrk p]
  have hcomp := detDualLinear_baseChange_comp R K Ω g
  dsimp only at hcomp
  have hinj_lhs : Function.Injective
      ((detDualLinear K (K ⊗[R] Ω) g).comp
        ((TauCeti.exteriorPower.equivBaseChange K g).symm.trans
          (LinearEquiv.exteriorPower (dualBaseChangeEquiv R K Ω) g)).toLinearMap) :=
    (detDualLinear_injective_field K (K ⊗[R] Ω) g hdim).comp
      ((TauCeti.exteriorPower.equivBaseChange K g).symm.trans
        (LinearEquiv.exteriorPower (dualBaseChangeEquiv R K Ω) g)).injective
  rw [← hcomp, LinearMap.coe_comp] at hinj_lhs
  exact Function.Injective.of_comp hinj_lhs

/-- Canonical `R`-linear isomorphism `⋀[R]^g (Dual R Ω) ≃ₗ[R] Dual R (⋀[R]^g Ω)` when `Ω` is
finite projective of constant rank `g`. -/
def detDualEquiv (R Ω : Type) [CommRing R] [AddCommGroup Ω] [Module R Ω]
    [Module.Finite R Ω] [Module.Projective R Ω] (g : ℕ)
    (hrk : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) Ω p = g) :
    ⋀[R]^g (Module.Dual R Ω) ≃ₗ[R] Module.Dual R (⋀[R]^g Ω) :=
  LinearEquiv.ofBijective (detDualLinear R Ω g) (detDualLinear_bijective R Ω g hrk)

end FieldAndBaseChange

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
