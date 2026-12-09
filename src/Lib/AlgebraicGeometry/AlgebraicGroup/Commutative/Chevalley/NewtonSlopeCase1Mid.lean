module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeAddAux
public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeCase1Aux
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Mid-level Infrastructure for Case 1 of Brion's Lemma 4.3.1 (`NewtonSlopeCase1Mid`)

Provides generic-pair dominance (`evUnit_ne_zero_of_mvPoly`, `gmGenericPair`,
`gmGenericPair_isDominant`) and the generic `𝔾_m` rational map & `K⟦t⟧`-lift theorem
(`exists_lead_and_psLift_of_case1`).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory TauCeti
open scoped Classical TensorProduct CategoryTheory.MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

private lemma laurent_div_of_order_ge {E : Type} [Field E] {f g : LaurentSeries E} (d : ℤ)
    {c_f c_g : E} (hc_g : c_g ≠ 0) (hf_lt : ∀ m < d, f.coeff m = 0) (hf_d : f.coeff d = c_f)
    (hg_lt : ∀ m < d, g.coeff m = 0) (hg_d : g.coeff d = c_g) :
    ∃ z : PowerSeries E, HahnSeries.ofPowerSeries ℤ E z = f * g⁻¹ ∧ z.constantCoeff = c_f / c_g := by
  let shift (x : LaurentSeries E) : PowerSeries E := PowerSeries.mk fun k : ℕ ↦ x.coeff (d + k)
  have hshift (x : LaurentSeries E) (hx : ∀ m < d, x.coeff m = 0) :
      HahnSeries.single d (1 : E) * HahnSeries.ofPowerSeries ℤ E (shift x) = x := by
    ext n; rw [HahnSeries.coeff_single_mul, _root_.one_mul]
    by_cases hn : n - d < 0
    · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support, hx n (by omega)]
      rintro ⟨k, -, hk⟩; change (k : ℤ) = n - d at hk; omega
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n - d = k := ⟨(n - d).toNat, by omega⟩
      rw [hk, HahnSeries.ofPowerSeries_apply_coeff]; simp [shift, show d + k = n by omega]
  have hu : IsUnit (shift g) := PowerSeries.isUnit_iff_constantCoeff.mpr <|
    IsUnit.mk0 _ (by simpa [shift, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hg_d] using hc_g)
  let v := (hu.unit⁻¹ : (PowerSeries E)ˣ)
  have hv_mul : shift g * (v : PowerSeries E) = 1 := hu.unit_spec ▸ hu.unit.mul_inv
  have hv_c : (v : PowerSeries E).constantCoeff = c_g⁻¹ := eq_inv_of_mul_eq_one_right <| by
    have h1 := congrArg PowerSeries.constantCoeff hv_mul
    rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, show (shift g).coeff 0 = c_g by simp [shift, hg_d]] at h1; exact h1
  have hsd : HahnSeries.single d (1 : E) * HahnSeries.single (-d) (1 : E) = 1 := by
    rw [HahnSeries.single_mul_single, add_neg_cancel, _root_.mul_one, HahnSeries.single_zero_one]
  have hginv : g⁻¹ = HahnSeries.single (-d) (1 : E) * HahnSeries.ofPowerSeries ℤ E (v : PowerSeries E) :=
    inv_eq_of_mul_eq_one_right <| by
      conv_lhs => lhs; rw [← hshift g hg_lt]
      calc (HahnSeries.single d (1 : E) * HahnSeries.ofPowerSeries ℤ E (shift g)) *
            (HahnSeries.single (-d) (1 : E) * HahnSeries.ofPowerSeries ℤ E (v : PowerSeries E))
          = (HahnSeries.single d (1 : E) * HahnSeries.single (-d) (1 : E)) *
              HahnSeries.ofPowerSeries ℤ E (shift g * (v : PowerSeries E)) := by rw [map_mul]; ring
        _ = 1 := by rw [hsd, _root_.one_mul, hv_mul, map_one]
  refine ⟨shift f * (v : PowerSeries E), ?_, ?_⟩
  · conv_rhs => lhs; rw [← hshift f hf_lt]
    rw [hginv, map_mul, ← _root_.one_mul (HahnSeries.ofPowerSeries ℤ E (shift f) * _), ← hsd]; ring
  · rw [map_mul, hv_c, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, show (shift f).coeff 0 = c_f by simp [shift, hf_d], div_eq_mul_inv]

private lemma laurent_pow_order_and_lead {E : Type} [Field E] {f : LaurentSeries E} {d : ℤ} {c : E} (hc : c ≠ 0)
    (h_lt : ∀ m < d, f.coeff m = 0) (h_d : f.coeff d = c) (n : ℕ) :
    (∀ m < (n : ℤ) * d, (f ^ n).coeff m = 0) ∧ (f ^ n).coeff ((n : ℤ) * d) = c ^ n := by
  induction n with
  | zero => refine ⟨fun m hm ↦ ?_, by simp⟩; simp only [pow_zero, HahnSeries.coeff_one]; split_ifs with h0 <;> [subst h0; rfl]; simp at hm
  | succ n ih =>
    have hsucc : (n : ℤ) * d + d = ((n + 1 : ℕ) : ℤ) * d := by push_cast; ring
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [pow_succ, HahnSeries.coeff_mul]; refine Finset.sum_eq_zero fun ij hij ↦ ?_
      obtain ⟨h1, h2, hsum⟩ := Finset.mem_antidiagonal.mp hij
      have hi := not_lt.mp fun hlt ↦ h1 (ih.1 ij.1 hlt); have hj := not_lt.mp fun hlt ↦ h2 (h_lt ij.2 hlt); omega
    · rw [pow_succ, HahnSeries.coeff_mul, ← hsucc, Finset.sum_eq_single ((n : ℤ) * d, d)]
      · rw [ih.2, h_d, pow_succ]
      · intro ij hij hne; by_contra h0
        have hi := not_lt.mp fun hlt ↦ left_ne_zero_of_mul h0 (ih.1 ij.1 hlt)
        have hj := not_lt.mp fun hlt ↦ right_ne_zero_of_mul h0 (h_lt ij.2 hlt)
        have hsum := (Finset.mem_antidiagonal.mp hij).2.2; exact hne (Prod.ext (by omega) (by omega))
      · intro hnot; by_contra; exact hnot (Finset.mem_antidiagonal.mpr ⟨by
          rw [HahnSeries.mem_support, ih.2]; exact pow_ne_zero _ hc, by rw [HahnSeries.mem_support, h_d]; exact hc, rfl⟩)

lemma evUnit_ne_zero_of_mvPoly {K : Type} [Field K] {H : A_Gm K} (hH : H ≠ 0)
    (c : (FractionRing (MvPolynomial (Fin 2) K))ˣ) (x : MvPolynomial (Fin 2) K)
    (hx : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) x = (c : FractionRing (MvPolynomial (Fin 2) K)))
    (σ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K) (hσ : σ x = Polynomial.X) : evUnit c H ≠ 0 := by
  let A₂ := MvPolynomial (Fin 2) K; let E := FractionRing A₂
  obtain ⟨⟨p, m, n, hm⟩, hp⟩ := IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial K)) H
  dsimp only at hp; rw [← hm] at hp
  have hp0 : p ≠ 0 := fun h0 ↦ hH <| by
    have hmul : H * (uX K : A_Gm K) ^ n = 0 := by simpa [h0, map_pow] using hp
    have := congrArg (· * ((((uX K ^ n)⁻¹ : (A_Gm K)ˣ) : A_Gm K))) hmul
    rw [mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, zero_mul] at this
    exact this
  have hev_comp : (evUnit c).comp (IsScalarTower.toAlgHom K (Polynomial K) (A_Gm K)) = Polynomial.aeval (c : E) :=
    Polynomial.algHom_ext <| by
      rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, Polynomial.aeval_X]
      change evUnit c (uX K : A_Gm K) = (c : E); rw [evUnit_uX]
  have hap := congrArg (evUnit c) hp; rw [map_mul, map_pow, map_pow] at hap
  have h1 : evUnit c (algebraMap (Polynomial K) (A_Gm K) Polynomial.X) = (c : E) := by rw [← uX_val, evUnit_uX]
  have h2 : evUnit c (algebraMap (Polynomial K) (A_Gm K) p) = Polynomial.aeval (c : E) p := AlgHom.congr_fun hev_comp p
  rw [h1, h2] at hap; intro h0; rw [h0, zero_mul] at hap
  have hzero : algebraMap A₂ E (Polynomial.aeval x p) = 0 := by
    have hcomp := AlgHom.congr_fun (Polynomial.algHom_ext <| by
      rw [AlgHom.comp_apply, Polynomial.aeval_X, IsScalarTower.toAlgHom_apply, hx, Polynomial.aeval_X] :
      (IsScalarTower.toAlgHom K A₂ E).comp (Polynomial.aeval x) = Polynomial.aeval (c : E)) p
    exact hcomp.trans hap.symm
  have hp_aeval : Polynomial.aeval x p = 0 := IsFractionRing.injective A₂ E (hzero.trans (map_zero _).symm)
  have hp_X : Polynomial.aeval (Polynomial.X : Polynomial K) p = 0 := by
    have hcomp : σ.comp (Polynomial.aeval x) = Polynomial.aeval (Polynomial.X : Polynomial K) := Polynomial.algHom_ext <| by simp [hσ]
    rw [← hcomp, AlgHom.comp_apply, hp_aeval, map_zero]
  exact hp0 ((AlgHom.congr_fun (Polynomial.aeval_X_left (R := K)) p).symm.trans hp_X)

private def agmTensorToFrac (K : Type) [Field K] :
    A_Gm K ⊗[K] A_Gm K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  let A₂ := MvPolynomial (Fin 2) K; let E := FractionRing A₂
  let c₁ : Eˣ := Units.mk0 (algebraMap A₂ E (MvPolynomial.X 0))
    (fun h0 ↦ MvPolynomial.X_ne_zero (0 : Fin 2) (IsFractionRing.injective A₂ E (h0.trans (map_zero _).symm)))
  let c₂ : Eˣ := Units.mk0 (algebraMap A₂ E (MvPolynomial.X 1))
    (fun h0 ↦ MvPolynomial.X_ne_zero (1 : Fin 2) (IsFractionRing.injective A₂ E (h0.trans (map_zero _).symm)))
  tensorLiftAlgHom (evUnit c₁) (evUnit c₂) (fun _ _ ↦ Commute.all _ _)

private lemma agmTensorToFrac_injective (K : Type) [Field K] : Function.Injective (agmTensorToFrac K) := by
  let A₂ := MvPolynomial (Fin 2) K; let E := FractionRing A₂
  let u₁ : (A_Gm K ⊗[K] A_Gm K)ˣ :=
    ⟨(uX K : A_Gm K) ⊗ₜ[K] 1, ((uX K)⁻¹ : (A_Gm K)ˣ) ⊗ₜ[K] 1,
      by rw [Algebra.TensorProduct.tmul_mul_tmul, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]; exact Algebra.TensorProduct.one_def.symm,
      by rw [Algebra.TensorProduct.tmul_mul_tmul, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]; exact Algebra.TensorProduct.one_def.symm⟩
  let u₂ : (A_Gm K ⊗[K] A_Gm K)ˣ :=
    ⟨1 ⊗ₜ[K] (uX K : A_Gm K), 1 ⊗ₜ[K] ((uX K)⁻¹ : (A_Gm K)ˣ),
      by rw [Algebra.TensorProduct.tmul_mul_tmul, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]; exact Algebra.TensorProduct.one_def.symm,
      by rw [Algebra.TensorProduct.tmul_mul_tmul, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]; exact Algebra.TensorProduct.one_def.symm⟩
  let ι₂ : A₂ →ₐ[K] A_Gm K ⊗[K] A_Gm K := MvPolynomial.aeval ![(u₁ : A_Gm K ⊗[K] A_Gm K), (u₂ : A_Gm K ⊗[K] A_Gm K)]
  have hcomp : (agmTensorToFrac K).comp ι₂ = IsScalarTower.toAlgHom K A₂ E := MvPolynomial.algHom_ext fun i ↦ by
    fin_cases i
    · rw [Fin.zero_eta, AlgHom.comp_apply, MvPolynomial.aeval_X]; dsimp only [Matrix.cons_val_zero]
      change agmTensorToFrac K ((uX K : A_Gm K) ⊗ₜ[K] 1) = algebraMap A₂ E (MvPolynomial.X 0)
      dsimp only [agmTensorToFrac]; rw [tensorLiftAlgHom_tmul, evUnit_uX, map_one, mul_one]; rfl
    · rw [Fin.mk_one, AlgHom.comp_apply, MvPolynomial.aeval_X]; dsimp only [Matrix.cons_val_one]
      change agmTensorToFrac K (1 ⊗ₜ[K] (uX K : A_Gm K)) = algebraMap A₂ E (MvPolynomial.X 1)
      dsimp only [agmTensorToFrac]; rw [tensorLiftAlgHom_tmul, evUnit_uX, map_one, one_mul]; rfl
  have hclear : ∀ z : A_Gm K ⊗[K] A_Gm K, ∃ n₁ n₂ : ℕ, ∃ P : A₂,
      (u₁ : A_Gm K ⊗[K] A_Gm K) ^ n₁ * (u₂ : A_Gm K ⊗[K] A_Gm K) ^ n₂ * z = ι₂ P := by
    intro z; induction z using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨⟨p₁, m₁, n₁, hm₁⟩, hpa⟩ := IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial K)) a
      obtain ⟨⟨p₂, m₂, n₂, hm₂⟩, hpb⟩ := IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial K)) b
      dsimp only at hpa hpb; rw [← hm₁] at hpa; rw [← hm₂] at hpb
      refine ⟨n₁, n₂, Polynomial.aeval (MvPolynomial.X 0) p₁ * Polynomial.aeval (MvPolynomial.X 1) p₂, ?_⟩
      have ha' : (uX K : A_Gm K) ^ n₁ * a = algebraMap (Polynomial K) (A_Gm K) p₁ := by simpa [mul_comm, map_pow] using hpa
      have hb' : (uX K : A_Gm K) ^ n₂ * b = algebraMap (Polynomial K) (A_Gm K) p₂ := by simpa [mul_comm, map_pow] using hpb
      have hpow1 : ∀ k : ℕ, (u₁ : A_Gm K ⊗[K] A_Gm K) ^ k = ((uX K : A_Gm K) ^ k) ⊗ₜ[K] 1 := fun k ↦ by
        induction k with | zero => exact Algebra.TensorProduct.one_def.symm | succ k ih => rw [pow_succ, ih, pow_succ]; simp [u₁, Algebra.TensorProduct.tmul_mul_tmul]
      have hpow2 : ∀ k : ℕ, (u₂ : A_Gm K ⊗[K] A_Gm K) ^ k = 1 ⊗ₜ[K] ((uX K : A_Gm K) ^ k) := fun k ↦ by
        induction k with | zero => exact Algebra.TensorProduct.one_def.symm | succ k ih => rw [pow_succ, ih, pow_succ]; simp [u₂, Algebra.TensorProduct.tmul_mul_tmul]
      rw [hpow1 n₁, hpow2 n₂, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ha', hb', map_mul]
      have hp1 : ι₂ (Polynomial.aeval (MvPolynomial.X 0) p₁) = (algebraMap (Polynomial K) (A_Gm K) p₁) ⊗ₜ[K] 1 := by
        have hcomp1 : ι₂.comp (Polynomial.aeval (MvPolynomial.X 0)) =
            (Algebra.TensorProduct.includeLeft (R := K) (A := A_Gm K) (B := A_Gm K)).comp (IsScalarTower.toAlgHom K (Polynomial K) (A_Gm K)) :=
          Polynomial.algHom_ext <| by
            rw [AlgHom.comp_apply, AlgHom.comp_apply, Polynomial.aeval_X, IsScalarTower.toAlgHom_apply]
            dsimp only [ι₂]; rw [MvPolynomial.aeval_X]; rfl
        exact AlgHom.congr_fun hcomp1 p₁
      have hp2 : ι₂ (Polynomial.aeval (MvPolynomial.X 1) p₂) = 1 ⊗ₜ[K] (algebraMap (Polynomial K) (A_Gm K) p₂) := by
        have hcomp2 : ι₂.comp (Polynomial.aeval (MvPolynomial.X 1)) =
            (Algebra.TensorProduct.includeRight (R := K) (A := A_Gm K) (B := A_Gm K)).comp (IsScalarTower.toAlgHom K (Polynomial K) (A_Gm K)) :=
          Polynomial.algHom_ext <| by
            rw [AlgHom.comp_apply, AlgHom.comp_apply, Polynomial.aeval_X, IsScalarTower.toAlgHom_apply]
            dsimp only [ι₂]; rw [MvPolynomial.aeval_X]; rfl
        exact AlgHom.congr_fun hcomp2 p₂
      rw [hp1, hp2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy =>
      obtain ⟨n₁, n₂, P₁, h₁⟩ := hx; obtain ⟨m₁, m₂, P₂, h₂⟩ := hy
      refine ⟨n₁ + m₁, n₂ + m₂, MvPolynomial.X 0 ^ m₁ * MvPolynomial.X 1 ^ m₂ * P₁ + MvPolynomial.X 0 ^ n₁ * MvPolynomial.X 1 ^ n₂ * P₂, ?_⟩
      simp only [map_add, map_mul, map_pow]
      have hx0 : ι₂ (MvPolynomial.X 0) = (u₁ : A_Gm K ⊗[K] A_Gm K) := by dsimp only [ι₂]; rw [MvPolynomial.aeval_X]; rfl
      have hx1 : ι₂ (MvPolynomial.X 1) = (u₂ : A_Gm K ⊗[K] A_Gm K) := by dsimp only [ι₂]; rw [MvPolynomial.aeval_X]; rfl
      rw [hx0, hx1, ← h₁, ← h₂]; ring
  rw [injective_iff_map_eq_zero]; intro z hz
  obtain ⟨n₁, n₂, P, hP⟩ := hclear z
  have hE : algebraMap A₂ E P = 0 := by
    change IsScalarTower.toAlgHom K A₂ E P = 0; rw [← hcomp, AlgHom.comp_apply, ← hP, map_mul, hz, mul_zero]
  have hP0 : P = 0 := IsFractionRing.injective A₂ E (by simpa using hE)
  rw [hP0, map_zero, mul_assoc] at hP
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val] at hP
  exact (u₂ ^ n₂).mul_right_eq_zero.mp ((u₁ ^ n₁).mul_right_eq_zero.mp hP)

/-- Generic pair `Spec K(X₁, X₂) ⟶ mulDomain 𝔾_m D(H_lead_X)`. -/
def gmGenericPair {K : Type} [Field K] (H_lead_X : A_Gm K)
    {c₁ c₂ : (FractionRing (MvPolynomial (Fin 2) K))ˣ}
    (hc₁ : evUnit c₁ H_lead_X ≠ 0) (hc₂ : evUnit c₂ H_lead_X ≠ 0) (hc₁₂ : evUnit (c₁ * c₂) H_lead_X ≠ 0) :
    (Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin 2) K)))).asOver (Spec (CommRingCat.of K)) ⟶
      Over.mk ((mulDomain (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X (gmBasicOpen K H_lead_X)).ι ≫
        ((TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X ⊗
         (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X).hom) :=
  let W := gmBasicOpen K H_lead_X
  let p₁ := gmPointOfEval H_lead_X c₁ (IsUnit.mk0 _ hc₁)
  let p₂ := gmPointOfEval H_lead_X c₂ (IsUnit.mk0 _ hc₂)
  let p₁₂ := gmPointOfEval H_lead_X (c₁ * c₂) (IsUnit.mk0 _ hc₁₂)
  let p_lift := lift (p₁ ≫ openι W) (p₂ ≫ openι W)
  liftToOpen (mulDomain (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X W) p_lift fun t ↦ ⟨⟨
    by change (p_lift ≫ fst _ _).left t ∈ W; rw [lift_fst, Over.comp_left, Scheme.Hom.comp_apply]; exact (p₁.left t).2,
    by change (p_lift ≫ snd _ _).left t ∈ W; rw [lift_snd, Over.comp_left, Scheme.Hom.comp_apply]; exact (p₂.left t).2⟩,
    by change (p_lift ≫ μ[_]).left t ∈ W
       have hmul : p_lift ≫ μ[(TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X] = p₁₂ ≫ openι W := by
         change (p₁ ≫ openι W) * (p₂ ≫ openι W) = p₁₂ ≫ openι W
         rw [gmPointOfEval_comp_openι, gmPointOfEval_comp_openι, gmPointOfEval_comp_openι, ← map_mul]
       rw [hmul, Over.comp_left, Scheme.Hom.comp_apply]; exact (p₁₂.left t).2⟩

lemma gmGenericPair_isDominant {K : Type} [Field K] (H_lead_X : A_Gm K)
    (hc₁ : evUnit (Units.mk0 (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 0))
      (fun h0 ↦ MvPolynomial.X_ne_zero (0 : Fin 2) (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)))) H_lead_X ≠ 0)
    (hc₂ : evUnit (Units.mk0 (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 1))
      (fun h0 ↦ MvPolynomial.X_ne_zero (1 : Fin 2) (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)))) H_lead_X ≠ 0)
    (hc₁₂ : evUnit (Units.mk0 (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 0))
        (fun h0 ↦ MvPolynomial.X_ne_zero (0 : Fin 2) (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))) *
      Units.mk0 (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 1))
        (fun h0 ↦ MvPolynomial.X_ne_zero (1 : Fin 2) (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)))) H_lead_X ≠ 0) :
    IsDominant (gmGenericPair H_lead_X hc₁ hc₂ hc₁₂).left := by
  let A₂ := MvPolynomial (Fin 2) K; let E := FractionRing A₂; let W := gmBasicOpen K H_lead_X
  let c₁ : Eˣ := Units.mk0 (algebraMap A₂ E (MvPolynomial.X 0)) (fun h0 ↦ MvPolynomial.X_ne_zero (0 : Fin 2) (IsFractionRing.injective A₂ E (h0.trans (map_zero _).symm)))
  let c₂ : Eˣ := Units.mk0 (algebraMap A₂ E (MvPolynomial.X 1)) (fun h0 ↦ MvPolynomial.X_ne_zero (1 : Fin 2) (IsFractionRing.injective A₂ E (h0.trans (map_zero _).symm)))
  let p₁ := gmPointOfEval H_lead_X c₁ (IsUnit.mk0 _ hc₁); let p₂ := gmPointOfEval H_lead_X c₂ (IsUnit.mk0 _ hc₂)
  let H_Gm := (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X; let p_lift := lift (p₁ ≫ openι W) (p₂ ≫ openι W)
  have hp_comp : (gmGenericPair H_lead_X hc₁ hc₂ hc₁₂).left ≫ (mulDomain H_Gm W).ι = p_lift.left := IsOpenImmersion.lift_fac _ _ _
  suffices IsDominant p_lift.left by rw [← hp_comp] at this; exact IsDominant.of_comp_of_isOpenImmersion _ (mulDomain H_Gm W).ι
  let e_gm_pb : pullback H_Gm.hom H_Gm.hom ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap K (A_Gm K)))) (Spec.map (CommRingCat.ofHom (algebraMap K (A_Gm K)))) :=
    { hom := pullback.map _ _ _ _ (gmIso K).hom (gmIso K).hom (𝟙 _) (by rw [Category.comp_id, gmIso_over]) (by rw [Category.comp_id, gmIso_over])
      inv := pullback.map _ _ _ _ (gmIso K).inv (gmIso K).inv (𝟙 _) (by rw [Category.comp_id, ← gmIso_over, Iso.inv_hom_id_assoc]) (by rw [Category.comp_id, ← gmIso_over, Iso.inv_hom_id_assoc])
      hom_inv_id := pullback.hom_ext (by dsimp only [pullback.map]; rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
        (by dsimp only [pullback.map]; rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
      inv_hom_id := pullback.hom_ext (by dsimp only [pullback.map]; rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp])
        (by dsimp only [pullback.map]; rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]) }
  let e_prod : pullback H_Gm.hom H_Gm.hom ≅ Spec (CommRingCat.of (A_Gm K ⊗[K] A_Gm K)) := e_gm_pb ≪≫ pullbackSpecIso K (A_Gm K) (A_Gm K)
  let p_lift_left : Spec (CommRingCat.of E) ⟶ pullback H_Gm.hom H_Gm.hom := p_lift.left
  have hp_eq : p_lift_left = Spec.map (CommRingCat.ofHom (agmTensorToFrac K).toRingHom) ≫ e_prod.inv := by
    apply pullback.hom_ext
    · rw [← cancel_mono (gmIso K).hom, show p_lift_left ≫ pullback.fst H_Gm.hom H_Gm.hom = (p₁ ≫ openι W).left by change (p_lift ≫ fst H_Gm H_Gm).left = _; rw [lift_fst]]
      erw [gmPointOfEval_comp_openι, gmPoint_comp_gmIso]
      simp only [e_prod, e_gm_pb, Iso.trans_inv, Category.assoc, pullback.lift_fst, Iso.inv_hom_id, Category.comp_id, pullbackSpecIso_inv_fst_assoc, ← Spec.map_comp]
      symm; congr 1; apply CommRingCat.hom_ext
      exact congrArg AlgHom.toRingHom (AlgHom.ext fun a ↦ by simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, agmTensorToFrac, tensorLiftAlgHom_tmul, map_one, mul_one]; rfl :
        (agmTensorToFrac K).comp Algebra.TensorProduct.includeLeft = evUnit c₁)
    · rw [← cancel_mono (gmIso K).hom, show p_lift_left ≫ pullback.snd H_Gm.hom H_Gm.hom = (p₂ ≫ openι W).left by change (p_lift ≫ snd H_Gm H_Gm).left = _; rw [lift_snd]]
      erw [gmPointOfEval_comp_openι, gmPoint_comp_gmIso]
      simp only [e_prod, e_gm_pb, Iso.trans_inv, Category.assoc, pullback.lift_snd, Iso.inv_hom_id, Category.comp_id, pullbackSpecIso_inv_snd_assoc, ← Spec.map_comp]
      symm; congr 1; apply CommRingCat.hom_ext
      exact congrArg AlgHom.toRingHom (AlgHom.ext fun b ↦ by simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply, agmTensorToFrac, tensorLiftAlgHom_tmul, map_one, one_mul]; rfl :
        (agmTensorToFrac K).comp Algebra.TensorProduct.includeRight = evUnit c₂)
  have hdom : IsDominant (Spec.map (CommRingCat.ofHom (agmTensorToFrac K).toRingHom)) := ⟨RingHom.denseRange_comap_of_injective _ (agmTensorToFrac_injective K)⟩
  change IsDominant p_lift_left; rw [hp_eq]; exact ⟨e_prod.inv.surjective.denseRange.comp hdom.denseRange e_prod.inv.continuous⟩

lemma exists_lead_and_psLift_of_case1 {K : Type} [Field K]
    {M : ℕ} {R_U R_V : Type} [CommRing R_U] [Algebra K R_U] [CommRing R_V] [Algebra K R_V]
    (y : Fin M → R_U) (hy_gen : Algebra.adjoin K (Set.range y) = ⊤) (γ_V : R_V →ₐ[K] LaurentSeries K)
    (f_diff : R_V ⊗[K] R_V) (num : Fin M → R_V ⊗[K] R_V) (e : Fin M → ℕ)
    (Φ_diff : R_U →ₐ[K] Localization.Away f_diff)
    (hΦ_y : ∀ j : Fin M, Φ_diff (y j) = algebraMap (R_V ⊗[K] R_V) (Localization.Away f_diff) (num j) * (IsLocalization.Away.invSelf f_diff) ^ (e j))
    (c₀ : LaurentSeries K) (_ : c₀ = tensorLiftAlgHom γ_V γ_V (fun _ _ ↦ Commute.all _ _) f_diff) (hc₀ : c₀ ≠ 0)
    (h : BivBounded K) (hh0 : h.1.constantCoeff = 1) (hh_eq : h = laurentCBounded K c₀⁻¹ * bivPair γ_V f_diff)
    (q : Fin M → BivBounded K) (hq_eq : ∀ j : Fin M, q j = laurentCBounded K (c₀⁻¹ ^ (e j)) * bivPair γ_V (num j))
    (hmin : ∀ j : Fin M, (q j).1 ≠ 0 → (e j : ℤ) * minTOrder h.1 ≤ minTOrder (q j).1) :
    let d := minTOrder h.1
    let h_gm := mapLaurentSeries (Algebra.ofId K (A_Gm K)) c₀⁻¹ * gmPair γ_V f_diff
    let q_gm (j : Fin M) := mapLaurentSeries (Algebra.ofId K (A_Gm K)) (c₀⁻¹ ^ (e j)) * gmPair γ_V (num j)
    let H_lead_X := h_gm.coeff d
    let Q_lead_X (j : Fin M) := (q_gm j).coeff ((e j : ℤ) * d)
    H_lead_X ≠ 0 ∧
      ∃ ψ_lead : R_U →ₐ[K] Localization.Away H_lead_X,
        (∀ j : Fin M, ψ_lead (y j) = algebraMap (A_Gm K) (Localization.Away H_lead_X) (Q_lead_X j) * (IsLocalization.Away.invSelf H_lead_X) ^ (e j)) ∧
        (∀ {E : Type} [Field E] [Algebra K E] (c : Eˣ) (hc : evUnit c H_lead_X ≠ 0),
          let γ₁ := (scaleLaurentE (K := K) c).comp γ_V
          let γ₂ := (mapLaurentSeries (IsScalarTower.toAlgHom K K E)).comp γ_V
          ∃ (hf_ne : tensorLiftAlgHom γ₁ γ₂ (fun _ _ ↦ Commute.all _ _) f_diff ≠ 0),
            let S_diff := IsLocalization.Away.liftAlgHom (S := Localization.Away f_diff) f_diff (IsUnit.mk0 _ hf_ne)
            ∃ ψ_c : R_U →ₐ[K] PowerSeries E,
              (ofPowerSeriesAlgHom K E).comp ψ_c = S_diff.comp Φ_diff ∧
              (constantCoeffAlgHom K E).comp ψ_c = (IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead_X) H_lead_X (IsUnit.mk0 _ hc)).comp ψ_lead) := by
  intro d h_gm q_gm H_lead_X Q_lead_X
  have hh_compat : BivGmCompat h_gm h := hh_eq ▸ (bivGmCompat_C c₀⁻¹).mul (bivGmCompat_pair γ_V f_diff)
  have hq_compat (j : Fin M) : BivGmCompat (q_gm j) (q j) := hq_eq j ▸ (bivGmCompat_C (c₀⁻¹ ^ (e j))).mul (bivGmCompat_pair γ_V (num j))
  have hh_ne : h.1 ≠ 0 := fun h0 ↦ by simp [h0] at hh0
  have hH_ne : H_lead_X ≠ 0 := fun h0 ↦ by
    obtain ⟨α, hα⟩ := exists_coeff_minTOrder_ne_zero h.2 hh_ne
    exact hα ((bivGmCompat_coeff_eq_zero_iff hh_compat d).mp h0 α)
  have hh_lt : ∀ β < d, h_gm.coeff β = 0 := fun β hβ ↦ (bivGmCompat_coeff_eq_zero_iff hh_compat β).mpr fun α ↦ coeff_eq_zero_of_lt_minTOrder h.2 hh_ne α hβ
  have hq_lt (j : Fin M) : ∀ β < (e j : ℤ) * d, (q_gm j).coeff β = 0 := fun β hβ ↦
    (bivGmCompat_coeff_eq_zero_iff (hq_compat j) β).mpr fun α ↦ by
      by_cases hqj0 : (q j).1 = 0; · simp [hqj0]
      · exact coeff_eq_zero_of_lt_minTOrder (q j).2 hqj0 α (lt_of_lt_of_le hβ (hmin j hqj0))
  have hspec : ∀ {E : Type} [Field E] [Algebra K E] (c : Eˣ) (hc : evUnit c H_lead_X ≠ 0),
      let γ₁ := (scaleLaurentE (K := K) c).comp γ_V; let γ₂ := (mapLaurentSeries (IsScalarTower.toAlgHom K K E)).comp γ_V
      ∃ (hf_ne : tensorLiftAlgHom γ₁ γ₂ (fun _ _ ↦ Commute.all _ _) f_diff ≠ 0),
        let S_diff := IsLocalization.Away.liftAlgHom (S := Localization.Away f_diff) f_diff (IsUnit.mk0 _ hf_ne)
        ∀ j : Fin M, ∃ z : PowerSeries E, HahnSeries.ofPowerSeries ℤ E z = S_diff (Φ_diff (y j)) ∧
          z.constantCoeff = evUnit c (Q_lead_X j) / (evUnit c H_lead_X) ^ (e j) := by
    intro E _ _ c hc γ₁ γ₂
    let h_E := mapLaurentSeries (evUnit c) h_gm; let q_E (j : Fin M) := mapLaurentSeries (evUnit c) (q_gm j)
    let ι_E := IsScalarTower.toAlgHom K K E; let c₀_E : LaurentSeries E := mapLaurentSeries ι_E c₀
    have hc₀_E : c₀_E ≠ 0 := fun h0 ↦ hc₀ <| by
      ext n; apply (algebraMap K E).injective
      simpa [c₀_E, ι_E, map_zero] using congrArg (fun f : LaurentSeries E ↦ f.coeff n) h0
    have hcomp_c₀ (x : LaurentSeries K) : mapLaurentSeries (evUnit c) (mapLaurentSeries (Algebra.ofId K (A_Gm K)) x) = mapLaurentSeries ι_E x := by
      ext n; simp [ι_E]
    have hh_E_eq : h_E = c₀_E⁻¹ * tensorLiftAlgHom γ₁ γ₂ (fun _ _ ↦ Commute.all _ _) f_diff := by
      dsimp only [h_E, h_gm]; rw [map_mul, hcomp_c₀, map_inv₀ (mapLaurentSeries ι_E), mapLaurentSeries_evUnit_gmPair]
    have hh_E_ne : h_E ≠ 0 := fun h0 ↦ hc <| by simpa [h_E, H_lead_X] using congrArg (fun f : LaurentSeries E ↦ f.coeff d) h0
    have hf_ne : tensorLiftAlgHom γ₁ γ₂ (fun _ _ ↦ Commute.all _ _) f_diff ≠ 0 := fun h0 ↦ hh_E_ne (by simp [hh_E_eq, h0])
    refine ⟨hf_ne, fun j ↦ ?_⟩
    let S_diff := IsLocalization.Away.liftAlgHom (S := Localization.Away f_diff) f_diff (IsUnit.mk0 _ hf_ne)
    obtain ⟨hpow_lt, hpow_d⟩ := laurent_pow_order_and_lead (f := h_E) (d := d) hc
      (fun m hm ↦ by change evUnit c (h_gm.coeff m) = 0; rw [hh_lt m hm, map_zero]) rfl (e j)
    obtain ⟨z, hzf, hzc⟩ := laurent_div_of_order_ge (f := q_E j) (g := h_E ^ e j) ((e j : ℤ) * d) (pow_ne_zero _ hc)
      (fun m hm ↦ by change evUnit c ((q_gm j).coeff m) = 0; rw [hq_lt j m hm, map_zero]) rfl hpow_lt hpow_d
    refine ⟨z, hzf.trans ?_, hzc⟩
    have hq_E_eq : q_E j = (c₀_E⁻¹) ^ (e j) * tensorLiftAlgHom γ₁ γ₂ (fun _ _ ↦ Commute.all _ _) (num j) := by
      dsimp only [q_E, q_gm]; rw [map_mul, hcomp_c₀, map_pow, map_inv₀ (mapLaurentSeries ι_E), mapLaurentSeries_evUnit_gmPair]
    change q_E j * (h_E ^ e j)⁻¹ = S_diff (Φ_diff (y j))
    rw [hq_E_eq, hh_E_eq, mul_pow, inv_pow, mul_inv, inv_inv, hΦ_y j, map_mul, map_pow,
      IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq, away_lift_invSelf (IsUnit.mk0 _ hf_ne), inv_pow]
    calc _ = ((c₀_E ^ e j)⁻¹ * c₀_E ^ e j) * ((tensorLiftAlgHom γ₁ γ₂ (fun _ _ ↦ Commute.all _ _) (num j)) *
          (tensorLiftAlgHom γ₁ γ₂ (fun _ _ ↦ Commute.all _ _) f_diff ^ e j)⁻¹) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hc₀_E), one_mul]; rfl
  let E_f := FractionRing (A_Gm K); let c_gen : E_fˣ := Units.map (algebraMap (A_Gm K) E_f).toMonoidHom (uX K)
  have hev_gen : evUnit c_gen = IsScalarTower.toAlgHom K (A_Gm K) E_f := IsLocalization.algHom_ext (L := A_Gm K)
    (Submonoid.powers (Polynomial.X : Polynomial K)) (Polynomial.algHom_ext <| by
      change evUnit c_gen (uX K : A_Gm K) = algebraMap (A_Gm K) E_f (uX K : A_Gm K); rw [evUnit_uX]; simp [c_gen])
  have hc_gen : evUnit c_gen H_lead_X ≠ 0 := by
    rw [hev_gen]; exact fun h0 ↦ hH_ne (IsFractionRing.injective (A_Gm K) E_f (by simpa using h0))
  obtain ⟨hf_gen, hz_gen⟩ := hspec c_gen hc_gen
  let S_gen := IsLocalization.Away.liftAlgHom (S := Localization.Away f_diff) f_diff (IsUnit.mk0 _ hf_gen)
  let huH_E : IsUnit (IsScalarTower.toAlgHom K (A_Gm K) E_f H_lead_X) := IsUnit.mk0 _ (by simpa [hev_gen] using hc_gen)
  let ι_E : Localization.Away H_lead_X →ₐ[K] E_f :=
    IsLocalization.Away.liftAlgHom (f := IsScalarTower.toAlgHom K (A_Gm K) E_f) H_lead_X huH_E
  have hι_inj : Function.Injective ι_E := fun a b hab ↦ by
    rw [← sub_eq_zero, ← map_sub] at hab
    have hsurj := IsLocalization.surj (Submonoid.powers H_lead_X) (a - b)
    have hpsE := congrArg ι_E hsurj.choose_spec
    rw [map_mul, hab, zero_mul, show ι_E (algebraMap (A_Gm K) (Localization.Away H_lead_X) hsurj.choose.1) =
      algebraMap (A_Gm K) E_f hsurj.choose.1 from IsLocalization.Away.lift_eq (S := Localization.Away H_lead_X) H_lead_X huH_E _] at hpsE
    have hp0 : hsurj.choose.1 = 0 := IsFractionRing.injective (A_Gm K) E_f (hpsE.symm.trans (map_zero _).symm)
    have hps0 := hsurj.choose_spec; rw [hp0, map_zero] at hps0
    exact sub_eq_zero.mp ((IsLocalization.map_units (Localization.Away H_lead_X) hsurj.choose.2).mul_left_eq_zero.mp hps0)
  let vals (j : Fin M) : Localization.Away H_lead_X :=
    algebraMap (A_Gm K) (Localization.Away H_lead_X) (Q_lead_X j) * (IsLocalization.Away.invSelf H_lead_X) ^ (e j)
  let g₀ : MvPolynomial (Fin M) K →ₐ[K] R_U := MvPolynomial.aeval y
  have hg₀_surj : Function.Surjective g₀ := fun r ↦
    (hy_gen ▸ (Algebra.adjoin_le fun _ ⟨j, hj⟩ ↦ hj ▸ ⟨MvPolynomial.X j, MvPolynomial.aeval_X y j⟩ :
      Algebra.adjoin K (Set.range y) ≤ g₀.range)) Algebra.mem_top
  choose z_gen hz_f hz_c using hz_gen
  have hker : RingHom.ker g₀.toRingHom ≤ RingHom.ker (MvPolynomial.aeval vals).toRingHom := fun P hP ↦ by
    rw [RingHom.mem_ker] at hP ⊢; apply hι_inj; rw [map_zero]
    have h1 : ι_E (MvPolynomial.aeval vals P) = (constantCoeffAlgHom K E_f) (MvPolynomial.aeval z_gen P) := by
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext; intro j
      rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      dsimp only [vals]; rw [map_mul, map_pow]
      change ι_E (algebraMap (A_Gm K) (Localization.Away H_lead_X) (Q_lead_X j)) *
        (ι_E (IsLocalization.Away.invSelf H_lead_X)) ^ e j = (z_gen j).constantCoeff
      rw [show ι_E (algebraMap (A_Gm K) (Localization.Away H_lead_X) (Q_lead_X j)) =
          algebraMap (A_Gm K) E_f (Q_lead_X j) from IsLocalization.Away.lift_eq (S := Localization.Away H_lead_X) H_lead_X huH_E _,
        away_lift_invSelf huH_E, inv_pow, hz_c j, hev_gen]
      simp [div_eq_mul_inv]
    have h2 : HahnSeries.ofPowerSeries ℤ E_f (MvPolynomial.aeval z_gen P) = 0 := by
      change (ofPowerSeriesAlgHom K E_f) (MvPolynomial.aeval z_gen P) = 0
      rw [← AlgHom.comp_apply (ofPowerSeriesAlgHom K E_f)]
      have hcomp : (ofPowerSeriesAlgHom K E_f).comp (MvPolynomial.aeval z_gen) = (S_gen.comp Φ_diff).comp g₀ :=
        MvPolynomial.algHom_ext fun j ↦ by simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, g₀]; exact hz_f j
      rw [hcomp, AlgHom.comp_apply]; change S_gen (Φ_diff (g₀ P)) = 0; rw [show g₀ P = 0 from hP, map_zero, map_zero]
    change ι_E (MvPolynomial.aeval vals P) = 0; rw [h1]
    change (MvPolynomial.aeval z_gen P).constantCoeff = 0
    rw [HahnSeries.ofPowerSeries_injective (h2.trans (map_zero _).symm), map_zero]
  let ψ_lead := AlgHom.liftOfSurjective g₀ hg₀_surj (MvPolynomial.aeval vals) hker
  have hψ_y (j : Fin M) : ψ_lead (y j) = vals j := by simpa [g₀, ψ_lead] using AlgHom.liftOfSurjective_apply g₀ hg₀_surj (MvPolynomial.aeval vals) hker (MvPolynomial.X j)
  refine ⟨hH_ne, ψ_lead, hψ_y, fun c hc ↦ ?_⟩
  obtain ⟨hf_ne, hz⟩ := hspec c hc
  let hu_c : IsUnit (evUnit c H_lead_X) := IsUnit.mk0 _ hc
  let S_diff := IsLocalization.Away.liftAlgHom (S := Localization.Away f_diff) f_diff (IsUnit.mk0 _ hf_ne)
  let g_E := (IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead_X) H_lead_X hu_c).comp ψ_lead
  have hz' (j : Fin M) : ∃ z : PowerSeries _, HahnSeries.ofPowerSeries ℤ _ z = (S_diff.comp Φ_diff) (y j) ∧ z.constantCoeff = g_E (y j) := by
    obtain ⟨z, hzf, hzc⟩ := hz j; refine ⟨z, hzf, hzc.trans ?_⟩
    change _ = IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead_X) H_lead_X hu_c (ψ_lead (y j))
    rw [hψ_y j, map_mul, map_pow, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq, away_lift_invSelf hu_c, inv_pow, div_eq_mul_inv]; rfl
  obtain ⟨ψ_c, hψ_j, hψ_π⟩ := lift_ofPowerSeries_of_adjoin hy_gen (S_diff.comp Φ_diff) g_E hz'
  exact ⟨hf_ne, ψ_c, hψ_j, hψ_π⟩

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
