module

public import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelDef
public import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import Lib.HilbertModularForms.Geometry.DelignePappas.CodimTwoSmooth
import Lib.HilbertModularForms.Geometry.DelignePappas.FlatLCI
import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelFunctoriality
import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelProd
import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChartCover
import Lib.HilbertModularForms.Geometry.DelignePappas.UnramifiedEisenstein
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Generic-Fiber Smoothness and Global Codimension-2 Singular Locus

Proves:
* `smooth_dpChartRing_of_separable`: for separable `E ∈ K[T]`, `DPChartRing E r s` is smooth over
  `K` (the generic fiber is smooth everywhere);
* `two_le_coheight_of_notMem_smoothLocus_specialFiber`: globally in `DPLocalModelSpecialFiber F p`,
  every non-smooth point has codimension (`Order.coheight`) at least `2`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial Polynomial
open TauCeti TauCeti.AlgebraicGeometry NumberField

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

private lemma one_mem_of_dvd_sep {L : Type u} [Field L] {E : Polynomial L} (hsep : E.Separable)
    (I : Ideal (Polynomial L)) (h : ∀ d : Polynomial L, (∀ P ∈ I, d ∣ P) → d * d ∣ E) : (1 : Polynomial L) ∈ I := by
  obtain ⟨d, hd⟩ := (inferInstance : IsPrincipalIdealRing (Polynomial L)).principal I
  have hdd := h d fun P hP ↦ by rwa [hd, Ideal.mem_span_singleton] at hP
  rw [← Ideal.eq_top_iff_one, hd, Ideal.span_singleton_eq_top]; exact hsep.squarefree d hdd

private lemma smooth_dpChartRing_of_separable_aux {K : Type u} [Field K] {E : Polynomial K} {r s : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = r + s) (hsep : E.Separable) (q : PrimeSpectrum (DPChartRing E r s)) :
    ∃ (τ : Fin (r + s) → ChartVar r s), Function.Injective τ ∧
      Ideal.Quotient.mk (chartIdeal E r s) ((dpJacobianMatrix K r s).submatrix id τ).det ∉ q.asIdeal := by
  let A := DPChartRing E r s; let L := FractionRing (A ⧸ q.asIdeal); let : Field L := inferInstance
  let π : A →ₐ[K] L := ((Algebra.ofId (A ⧸ q.asIdeal) L).restrictScalars K).comp (Ideal.Quotient.mkₐ K q.asIdeal)
  let v : ChartVar r s → L := fun c ↦ π (Ideal.Quotient.mk (chartIdeal E r s) (MvPolynomial.X c))
  let φ : MvPolynomial (ChartVar r s) K →+* L := (MvPolynomial.aeval v).toRingHom
  have hAlg : MvPolynomial.aeval v = π.comp (Ideal.Quotient.mkₐ K (chartIdeal E r s)) := MvPolynomial.algHom_ext fun c ↦ by simp [v]; rfl
  have hπ_mk (f) : φ f = π (Ideal.Quotient.mk (chartIdeal E r s) f) := AlgHom.congr_fun hAlg f
  have hv_rel (k : Fin (r + s)) : MvPolynomial.aeval v (chartRelation E r s k) = 0 := by
    have hmem : chartRelation E r s k ∈ chartIdeal E r s := Ideal.subset_span ⟨k, rfl⟩
    change φ (chartRelation E r s k) = 0; rw [hπ_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  have hpoly := (chartHom_iff_polyEq hE hdeg v).mp hv_rel; set P₁ := (polyP₁ K r s).map φ; set P₂ := (polyP₂ K r s).map φ
  set Q₁ := (polyQ₁ K r s).map φ; set Q₂ := (polyQ₂ K r s).map φ; set EL := E.map (algebraMap K L)
  have hEL_monic : EL.Monic := hE.map (algebraMap K L); have hdp := poly_monic_deg φ
  have hJ_eq (k : Fin (r + s)) :
      (∀ i : Fin r, φ (dpJacobianMatrix K r s k (varA i)) = -(P₂ * Polynomial.X ^ (i : ℕ)).coeff k) ∧
      (∀ j : Fin s, φ (dpJacobianMatrix K r s k (varB j)) = -(Q₂ * Polynomial.X ^ (j : ℕ)).coeff k) ∧
      (∀ j : Fin s, φ (dpJacobianMatrix K r s k (varC j)) = -(P₁ * Polynomial.X ^ (j : ℕ)).coeff k) ∧
      (∀ i : Fin r, φ (dpJacobianMatrix K r s k (varD i)) = -(Q₁ * Polynomial.X ^ (i : ℕ)).coeff k) := by
    have h := pderiv_chartRelation (Polynomial.X ^ (r + s) : Polynomial K) k; refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩ <;>
    · simp only [dpJacobianMatrix]; first | rw [h.1 i] | rw [h.2.1 j] | rw [h.2.2.1 j] | rw [h.2.2.2 i]
      rw [Polynomial.coeff_neg, map_neg, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  let J : Matrix (Fin (r + s)) (ChartVar r s) L := (dpJacobianMatrix K r s).map φ
  let col : ChartVar r s → (Fin (r + s) → L) := fun c k ↦ J k c; let W : Submodule L (Fin (r + s) → L) := Submodule.span L (Set.range col)
  have hW_top : W = ⊤ := by
    by_cases hrs : r + s = 0
    · exact Submodule.eq_top_iff'.mpr fun y ↦ by rw [show y = 0 from funext fun k ↦ absurd k.isLt (by omega)]; exact W.zero_mem
    let gen : ChartVar r s → Polynomial L := Sum.elim (Sum.elim (fun i ↦ P₂ * Polynomial.X ^ (i : ℕ)) (fun j ↦ P₁ * Polynomial.X ^ (j : ℕ)))
      (Sum.elim (fun j ↦ Q₂ * Polynomial.X ^ (j : ℕ)) (fun i ↦ Q₁ * Polynomial.X ^ (i : ℕ)))
    let πE := Ideal.Quotient.mkₐ L (Ideal.span {EL}); let I_pre := ((Submodule.span L (Set.range gen)).map πE.toLinearMap).comap πE.toLinearMap
    have hgen_mem (c) : gen c ∈ I_pre := Submodule.mem_comap.mpr (Submodule.mem_map_of_mem (Submodule.subset_span ⟨c, rfl⟩))
    have hEL_mem : EL ∈ I_pre := by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply]; change Ideal.Quotient.mk (Ideal.span {EL}) EL ∈ _
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self EL)]; exact Submodule.zero_mem _
    have hφX (c : ChartVar r s) : φ (MvPolynomial.X c) = v c := MvPolynomial.aeval_X v c
    have hP1 : Polynomial.X ^ r = P₁ + ∑ i : Fin r, Polynomial.C (v (varA i)) * Polynomial.X ^ (i : ℕ) := by
      simp only [P₁, polyP₁, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, hφX]; ring
    have hP2 : Polynomial.X ^ s = P₂ + ∑ j : Fin s, Polynomial.C (v (varC j)) * Polynomial.X ^ (j : ℕ) := by
      simp only [P₂, polyP₂, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, hφX]; ring
    have hQ1 : Q₁ = ∑ j : Fin s, Polynomial.C (v (varB j)) * Polynomial.X ^ (j : ℕ) := by
      simp only [Q₁, polyQ₁, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hφX]
    have hQ2 : Q₂ = ∑ i : Fin r, Polynomial.C (v (varD i)) * Polynomial.X ^ (i : ℕ) := by
      simp only [Q₂, polyQ₂, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hφX]
    have hsum_mem {d : ℕ} (w : Fin d → L) {P : Polynomial L} (hP : ∀ i : Fin d, P * Polynomial.X ^ (i : ℕ) ∈ I_pre) :
        (∑ i : Fin d, Polynomial.C (w i) * Polynomial.X ^ (i : ℕ)) * P ∈ I_pre := by
      rw [Finset.sum_mul]; exact Submodule.sum_mem _ fun i _ ↦ by
        rw [mul_assoc, mul_comm (Polynomial.X ^ (i : ℕ)) P]; simpa [Algebra.smul_def] using I_pre.smul_mem (w i) (hP i)
    have hP1P2 : P₁ * P₂ ∈ I_pre := by
      rw [show P₁ * P₂ = EL + Q₁ * Q₂ from by linear_combination hpoly, hQ1]
      exact I_pre.add_mem hEL_mem (hsum_mem _ fun j ↦ by simpa [gen] using hgen_mem (varB j))
    have hX_gen (c : ChartVar r s) : Polynomial.X * gen c ∈ I_pre := by
      rcases c with (i | j) | (j | i) <;> dsimp only [gen, Sum.elim_inl, Sum.elim_inr] <;> rw [mul_left_comm, ← pow_succ']
      · by_cases hi : i.1 + 1 < r
        · simpa [gen] using hgen_mem (varA ⟨i.1 + 1, hi⟩)
        · rw [show i.1 + 1 = r by omega, mul_comm P₂ _, hP1, add_mul]; exact I_pre.add_mem hP1P2 (hsum_mem _ fun i' ↦ by simpa [gen] using hgen_mem (varA i'))
      · by_cases hj : j.1 + 1 < s
        · simpa [gen] using hgen_mem (varC ⟨j.1 + 1, hj⟩)
        · rw [show j.1 + 1 = s by omega, mul_comm P₁ _, hP2, add_mul, mul_comm P₂ P₁]; exact I_pre.add_mem hP1P2 (hsum_mem _ fun j' ↦ by simpa [gen] using hgen_mem (varC j'))
      · by_cases hj : j.1 + 1 < s
        · simpa [gen] using hgen_mem (varB ⟨j.1 + 1, hj⟩)
        · rw [show j.1 + 1 = s by omega, mul_comm Q₂ _, hP2, add_mul, hQ2, Finset.mul_sum]
          refine I_pre.add_mem (Submodule.sum_mem _ fun i _ ↦ ?_) (hsum_mem _ fun j' ↦ by simpa [gen, ← hQ2] using hgen_mem (varB j'))
          rw [mul_left_comm]; simpa [Algebra.smul_def, gen] using I_pre.smul_mem _ (hgen_mem (varA i))
      · by_cases hi : i.1 + 1 < r
        · simpa [gen] using hgen_mem (varD ⟨i.1 + 1, hi⟩)
        · rw [show i.1 + 1 = r by omega, mul_comm Q₁ _, hP1, add_mul, hQ1, Finset.mul_sum]
          refine I_pre.add_mem (Submodule.sum_mem _ fun j _ ↦ ?_) (hsum_mem _ fun i' ↦ by simpa [gen, ← hQ1] using hgen_mem (varD i'))
          rw [mul_left_comm]; simpa [Algebra.smul_def, gen] using I_pre.smul_mem _ (hgen_mem (varC j))
    have hmulX {G : Polynomial L} (hG : G ∈ I_pre) : Polynomial.X * G ∈ I_pre := by
      obtain ⟨H, hH, hGH⟩ := Submodule.mem_map.mp hG
      have hXH : Polynomial.X * H ∈ I_pre := by
        clear hGH; induction hH using Submodule.span_induction with
        | mem _ h => obtain ⟨c, rfl⟩ := h; exact hX_gen c | zero => simp
        | add _ _ _ _ h1 h2 => rw [mul_add]; exact I_pre.add_mem h1 h2 | smul a _ _ h1 => rw [mul_smul_comm]; exact I_pre.smul_mem a h1
      rwa [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul, ← show πE H = πE G from hGH, ← map_mul]
    let I : Ideal (Polynomial L) :=
      { I_pre with
        smul_mem' := fun F G hG ↦ by
          induction F using Polynomial.induction_on' with
          | add F₁ F₂ h1 h2 => change (F₁ + F₂) * G ∈ I_pre; rw [add_mul]; exact I_pre.add_mem h1 h2
          | monomial n a =>
            change Polynomial.monomial n a * G ∈ I_pre; rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
            have hpow : ∀ m : ℕ, Polynomial.X ^ m * G ∈ I_pre := fun m ↦ by
              induction m with | zero => simpa using hG | succ m ih => rw [pow_succ', mul_assoc]; exact hmulX ih
            simpa [Algebra.smul_def] using I_pre.smul_mem a (hpow n) }
    have hone : (1 : Polynomial L) ∈ I := by
      rcases eq_or_ne r 0 with rfl | hr0
      · have hs0 : 0 < s := by omega
        have hP1' : P₁ = 1 := by simpa [Finset.univ_eq_empty, Finset.sum_empty] using hP1.symm
        change (1 : Polynomial L) ∈ I_pre; simpa [gen, hP1'] using hgen_mem (varC ⟨0, hs0⟩)
      · rcases eq_or_ne s 0 with rfl | hs0
        · have hP2' : P₂ = 1 := by simpa [Finset.univ_eq_empty, Finset.sum_empty] using hP2.symm
          change (1 : Polynomial L) ∈ I_pre; simpa [gen, hP2'] using hgen_mem (varA ⟨0, Nat.pos_of_ne_zero hr0⟩)
        · refine one_mem_of_dvd_sep (E := EL) hsep.map I fun d hdvd ↦ ?_
          have hd {P : Polynomial L} (hP : P ∈ I_pre) : d ∣ P := hdvd P hP
          rw [← hpoly]; exact dvd_sub
            (mul_dvd_mul (hd (by simpa [gen] using hgen_mem (varC ⟨0, Nat.pos_of_ne_zero hs0⟩))) (hd (by simpa [gen] using hgen_mem (varA ⟨0, Nat.pos_of_ne_zero hr0⟩))))
            (mul_dvd_mul (hd (by simpa [gen] using hgen_mem (varD ⟨0, Nat.pos_of_ne_zero hr0⟩))) (hd (by simpa [gen] using hgen_mem (varB ⟨0, Nat.pos_of_ne_zero hs0⟩))))
    have hdeg_gen (c : ChartVar r s) : ∀ m ≥ r + s, (gen c).coeff m = 0 := fun m hm ↦ by
      rcases c with (i | j) | (j | i) <;> dsimp only [gen, Sum.elim_inl, Sum.elim_inr] <;> rw [Polynomial.coeff_mul_X_pow'] <;> split_ifs with h <;> try rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdp.2.2.2.1]; omega)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdp.2.1]; omega)
      · exact hdp.2.2.2.2.2 _ (by omega)
      · exact hdp.2.2.2.2.1 _ (by omega)
    rw [eq_top_iff]; intro y _; let F : Polynomial L := ∑ k : Fin (r + s), Polynomial.C (y k) * Polynomial.X ^ (k : ℕ)
    obtain ⟨H, hHS, hFH⟩ := Submodule.mem_map.mp ((Ideal.eq_top_iff_one I).mpr hone ▸ Submodule.mem_top : F ∈ I)
    have hH_deg : ∀ m ≥ r + s, H.coeff m = 0 := by
      clear hFH; induction hHS using Submodule.span_induction with
      | mem _ h => obtain ⟨c, rfl⟩ := h; exact hdeg_gen c | zero => simp
      | add _ _ _ _ h1 h2 => exact fun m hm ↦ by simp [h1 m hm, h2 m hm] | smul a _ _ h1 => exact fun m hm ↦ by simp [h1 m hm]
    have hF_deg : ∀ m ≥ r + s, F.coeff m = 0 := fun m hm ↦ by
      simp only [F, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; exact Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> [omega; simp]
    have hdvd : EL ∣ F - H := by rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact hFH.symm
    have hdeg_lt : (F - H).degree < EL.degree := by
      rw [Polynomial.degree_eq_natDegree hEL_monic.ne_zero, hE.natDegree_map, hdeg]
      rcases eq_or_ne (F - H) 0 with h0 | _
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm; simp [hF_deg m hm, hH_deg m hm]
    rw [← sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg_lt)] at hHS; obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hHS
    have hcol : ∑ x, (-c x) • col x = y := by
      ext k; have hk := congrArg (fun p : Polynomial L ↦ p.coeff (k : ℕ)) hc
      have hk2 : F.coeff (k : ℕ) = y k := by simp [F, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj]
      rw [hk2] at hk; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul, col, J, Matrix.map_apply]
      rw [← hk, Polynomial.finsetSum_coeff]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]; rcases x with (i | j) | (j | i) <;>
        · dsimp only [gen, Sum.elim_inl, Sum.elim_inr]
          (first | rw [(hJ_eq k).1] | rw [(hJ_eq k).2.1] | rw [(hJ_eq k).2.2.1] | rw [(hJ_eq k).2.2.2]); ring
    exact hcol ▸ Submodule.sum_mem _ fun x _ ↦ W.smul_mem _ (Submodule.subset_span ⟨x, rfl⟩)
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' L col; change Submodule.span L (Set.range (col ∘ a)) = W at ha_span; rw [hW_top] at ha_span
  have : Finite κ := Finite.of_injective a ha_inj; let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = r + s := by have h1 := Module.finrank_eq_card_basis (Module.Basis.mk ha_li ha_span.ge); rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, eq_comm] at h1
  let e : Fin (r + s) ≃ κ := (finCongr hcard.symm).trans (Fintype.equivFin κ).symm; refine ⟨a ∘ e, ha_inj.comp e.injective, fun hmem ↦ ?_⟩
  have hdet0 : (J.submatrix id (a ∘ e)).det = 0 := by
    have h2 : π (Ideal.Quotient.mk (chartIdeal E r s) ((dpJacobianMatrix K r s).submatrix id (a ∘ e)).det) = 0 := by
      simp only [π, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    rw [← hπ_mk] at h2; rw [RingHom.map_det] at h2; exact h2
  obtain ⟨u, hu0, hMu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hu0 (funext (Fintype.linearIndependent_iff.mp (ha_li.comp e e.injective) u (by ext k; simpa [Matrix.mulVec, dotProduct, col, mul_comm] using congr_fun hMu k)))

/-- For a monic separable polynomial `E ∈ K[T]` (the generic fiber), `DPChartRing E r s` is smooth
everywhere over `K`. -/
theorem smooth_dpChartRing_of_separable {K : Type u} [Field K] {E : Polynomial K} {r s : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = r + s) (hsep : E.Separable) : Algebra.Smooth K (DPChartRing E r s) := by
  have : Algebra.FinitePresentation K (DPChartRing E r s) := (dpChartPresentation E r s).finitePresentation_of_isFinite
  refine ⟨?_, inferInstance⟩; rw [← Algebra.smoothLocus_eq_univ_iff]; refine Set.eq_univ_iff_forall.mpr fun q ↦ ?_
  obtain ⟨τ, hτ, hg⟩ := smooth_dpChartRing_of_separable_aux hE hdeg hsep q
  let g := Ideal.Quotient.mk (chartIdeal E r s) ((dpJacobianMatrix K r s).submatrix id τ).det
  have : Algebra.IsStandardSmoothOfRelativeDimension (r + s) K (Localization.Away g) := isStandardSmooth_localizationAway_minor τ hτ
  have : Algebra.IsStandardSmooth K (Localization.Away g) := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (r + s)
  exact ((Algebra.basicOpen_subset_smoothLocus_iff_smooth (R := K) (A := DPChartRing E r s) (f := g)).mpr inferInstance) (by simpa using hg)

private lemma coheight_cast {k A : Type} [Field k] [CommRing A] [Algebra k A] {d₁ d₂ : ℕ}
    (h : d₁ = d₂) (x : dpLocalModel k A d₁) : Order.coheight (h ▸ x) = Order.coheight x := by subst h; rfl

private lemma notMem_smoothLocus_cast {k A : Type} [Field k] [CommRing A] [Algebra k A] [Module.Finite k A] [Module.Free k A]
    {d₁ d₂ : ℕ} (h : d₁ = d₂) {x : dpLocalModel k A d₁} (hx : x ∉ (dpLocalModelToSpec k A d₁).smoothLocus) :
    h ▸ x ∉ (dpLocalModelToSpec k A d₂).smoothLocus := by subst h; exact hx

private lemma finite_pi_adjoinRoot_pow {k : Type} [Field k] (n : ℕ) (e : Fin n → ℕ) :
    Module.Finite k (∀ i : Fin n, AdjoinRoot (Polynomial.X ^ e i : Polynomial k)) := by
  have : ∀ i : Fin n, Module.Finite k (AdjoinRoot (Polynomial.X ^ e i : Polynomial k)) := fun _ ↦
    (AdjoinRoot.powerBasis (Polynomial.monic_X_pow _).ne_zero).finite
  exact Module.Finite.pi

private lemma two_le_coheight_dpLocalModel_adjoinRoot_pow_chart {k : Type} [Field k] (e r0 s : ℕ) (hrs : r0 + s = e)
    [LocallyOfFinitePresentation (dpLocalModelToSpec k (AdjoinRoot (Polynomial.X ^ e : Polynomial k)) e)]
    (U_r : (dpLocalModel k (AdjoinRoot (Polynomial.X ^ e : Polynomial k)) e).Opens)
    (iso : Spec (.of (DPChartRing (Polynomial.X ^ e : Polynomial k) r0 s)) ≅ U_r.toScheme)
    (hiso : iso.hom ≫ U_r.ι ≫ dpLocalModelToSpec k (AdjoinRoot (Polynomial.X ^ e : Polynomial k)) e = Spec.map (CommRingCat.ofHom (algebraMap k _)))
    (x : dpLocalModel k (AdjoinRoot (Polynomial.X ^ e : Polynomial k)) e) (hxr : x ∈ U_r)
    (hx : x ∉ (dpLocalModelToSpec k (AdjoinRoot (Polynomial.X ^ e : Polynomial k)) e).smoothLocus) : 2 ≤ Order.coheight x := by
  subst hrs; let A := DPChartRing (Polynomial.X ^ (r0 + s) : Polynomial k) r0 s; let j := iso.hom ≫ U_r.ι
  have : Module.Finite k (AdjoinRoot (Polynomial.X ^ (r0 + s) : Polynomial k)) := (AdjoinRoot.powerBasis (Polynomial.monic_X_pow (r0 + s)).ne_zero).finite
  have hx_range : x ∈ Set.range j := by
    have : Set.range j = (U_r : Set _) := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        (Set.range_eq_univ.mpr (Scheme.Hom.homeomorph iso.hom).surjective : Set.range ⇑iso.hom = Set.univ), Set.image_univ, Scheme.Opens.range_ι]
    exact this ▸ hxr
  obtain ⟨q, rfl⟩ := hx_range
  have hq_not_sm : q ∉ (Spec.map (CommRingCat.ofHom (algebraMap k A))).smoothLocus := fun hq ↦ hx <| by
    rw [← Scheme.Hom.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.mem_smoothLocus]; have h1 := Scheme.Hom.mem_smoothLocus.mp hq
    rwa [show Spec.map (CommRingCat.ofHom (algebraMap k A)) = j ≫ dpLocalModelToSpec k _ (r0 + s) from ((Category.assoc _ _ _).trans hiso).symm] at h1
  have : q.asIdeal.IsPrime := q.isPrime
  have hnotMem_away {g : A} (hg : Algebra.IsStandardSmoothOfRelativeDimension (r0 + s) k (Localization.Away g)) : g ∈ q.asIdeal := by
    by_contra hgn; have hd := (Ideal.disjoint_powers_iff_notMem_of_isPrime g).mpr hgn
    let q' : Spec (.of (Localization.Away g)) := ⟨_, IsLocalization.isPrime_of_isPrime_disjoint (.powers g) _ q.asIdeal q.isPrime hd⟩
    let i := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))
    have hi_q' : i q' = q := PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint (.powers g) _ q.isPrime hd)
    have : Algebra.IsStandardSmooth k (Localization.Away g) := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (r0 + s)
    have hsmA : Algebra.Smooth k (Localization.Away g) := inferInstance
    have : Smooth (i ≫ Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (by
        rw [← IsScalarTower.algebraMap_eq k A (Localization.Away g)]; exact (RingHom.smooth_algebraMap (R := k) (S := Localization.Away g)).mpr hsmA)
    have hsm : q' ∈ (i ≫ Spec.map (CommRingCat.ofHom (algebraMap k A))).smoothLocus := by rw [Scheme.Hom.smoothLocus_eq_top]; trivial
    rw [← Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.mem_preimage, hi_q'] at hsm; exact hq_not_sm hsm
  have hE' : (Polynomial.X ^ (r0 + s) : Polynomial k).Monic := Polynomial.monic_X_pow _
  have hdeg' : (Polynomial.X ^ (r0 + s) : Polynomial k).natDegree = r0 + s := Polynomial.natDegree_X_pow _
  have hht := two_le_height_of_singIdeal_le q.asIdeal (singIdeal_le_of_jacDet_mem q.asIdeal
    (hnotMem_away (isStandardSmooth_localizationAway_jacDetLeft hE' hdeg')) (hnotMem_away (isStandardSmooth_localizationAway_jacDetRight hE' hdeg')))
  rwa [coheight_eq_of_isOpenImmersion j, ← idealHeight_eq_coheight (.of A) q]

private lemma two_le_coheight_dpLocalModel_adjoinRoot_pow {k : Type} [Field k] (e : ℕ)
    [LocallyOfFinitePresentation (dpLocalModelToSpec k (AdjoinRoot (Polynomial.X ^ e : Polynomial k)) e)]
    (x : dpLocalModel k (AdjoinRoot (Polynomial.X ^ e : Polynomial k)) e)
    (hx : x ∉ (dpLocalModelToSpec k (AdjoinRoot (Polynomial.X ^ e : Polynomial k)) e).smoothLocus) : 2 ≤ Order.coheight x := by
  have : Module.Finite k (AdjoinRoot (Polynomial.X ^ e : Polynomial k)) := (AdjoinRoot.powerBasis (Polynomial.monic_X_pow e).ne_zero).finite
  obtain ⟨U, hU, hchart⟩ := exists_affineOpenCover_dpLocalModel_adjoinRoot (R := k) (Polynomial.monic_X_pow e) (Polynomial.natDegree_X_pow e)
  obtain ⟨r, hxr⟩ := TopologicalSpace.Opens.mem_iSup.mp (hU.symm ▸ trivial : x ∈ ⨆ r, U r); obtain ⟨iso, hiso⟩ := hchart r
  exact two_le_coheight_dpLocalModel_adjoinRoot_pow_chart e r.val (e - r.val) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp r.isLt)) (U r) iso hiso x hxr hx

private lemma two_le_coheight_dpLocalModel_pi_adjoinRoot_pow {k : Type} [Field k] :
    ∀ (n : ℕ) (e : Fin n → ℕ) (_ : 0 < n)
      [LocallyOfFinitePresentation (dpLocalModelToSpec k (∀ i : Fin n, AdjoinRoot (Polynomial.X ^ e i : Polynomial k)) (∑ i, e i))]
      (x : dpLocalModel k (∀ i : Fin n, AdjoinRoot (Polynomial.X ^ e i : Polynomial k)) (∑ i, e i))
      (_ : x ∉ (dpLocalModelToSpec k _ (∑ i, e i)).smoothLocus), 2 ≤ Order.coheight x
  | 0, _, hn, _, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, e, _, _, x, hx => by
    have : Module.Finite k (∀ i : Fin 1, AdjoinRoot (Polynomial.X ^ e i : Polynomial k)) := finite_pi_adjoinRoot_pow 1 e
    have : Module.Finite k (AdjoinRoot (Polynomial.X ^ e 0 : Polynomial k)) := (AdjoinRoot.powerBasis (Polynomial.monic_X_pow _).ne_zero).finite
    let e1 : (∀ i : Fin 1, AdjoinRoot (Polynomial.X ^ e i : Polynomial k)) ≃ₐ[k] AdjoinRoot (Polynomial.X ^ e 0 : Polynomial k) :=
      { toFun := fun f ↦ f 0, invFun := fun a i ↦ Fin.cases a (fun j ↦ j.elim0) i, left_inv := fun _ ↦ funext (Fin.cases rfl fun j ↦ j.elim0)
        right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    obtain ⟨iso, hiso⟩ := exists_iso_dpLocalModel_of_algEquiv e1 (e 0); have hsum : (∑ i : Fin 1, e i) = e 0 := by simp
    let x' := hsum ▸ x
    have h0 : 2 ≤ Order.coheight (iso.hom x') := two_le_coheight_dpLocalModel_adjoinRoot_pow (e 0) (iso.hom x') fun hmem ↦ (notMem_smoothLocus_cast hsum hx) <| by
      have h1 : ((iso.hom ≫ dpLocalModelToSpec k _ (e 0)).stalkMap x').hom.FormallySmooth := by rw [← Scheme.Hom.mem_smoothLocus, ← Scheme.Hom.preimage_smoothLocus_eq]; exact hmem
      rw [hiso] at h1; exact Scheme.Hom.mem_smoothLocus.mpr h1
    exact (h0.trans_eq (coheight_eq_of_isOpenImmersion iso.hom)).trans_eq (coheight_cast hsum x)
  | n' + 2, e, _, _, x, hx => by
    let e2 : Fin (n' + 1) → ℕ := fun i ↦ e i.succ; let A := ∀ i : Fin (n' + 2), AdjoinRoot (Polynomial.X ^ e i : Polynomial k)
    let A₁ := AdjoinRoot (Polynomial.X ^ e 0 : Polynomial k); let A₂ := ∀ i : Fin (n' + 1), AdjoinRoot (Polynomial.X ^ e2 i : Polynomial k)
    let eProd : A ≃ₐ[k] A₁ × A₂ :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ), invFun := fun p ↦ Fin.cons p.1 p.2, left_inv := fun _ ↦ funext (Fin.cases rfl fun _ ↦ rfl)
        right_inv := fun _ ↦ Prod.ext rfl rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : Module.Finite k A := finite_pi_adjoinRoot_pow (n' + 2) e; have : Module.Finite k A₁ := (AdjoinRoot.powerBasis (Polynomial.monic_X_pow _).ne_zero).finite
    have : ∀ i : Fin (n' + 1), Module.Finite k (AdjoinRoot (Polynomial.X ^ e2 i : Polynomial k)) := fun _ ↦ (AdjoinRoot.powerBasis (Polynomial.monic_X_pow _).ne_zero).finite
    have : Module.Finite k A₂ := Module.Finite.pi; have hsum : (∑ i : Fin (n' + 2), e i) = e 0 + ∑ i : Fin (n' + 1), e2 i := Fin.sum_univ_succ e
    have hfr1 : Module.finrank k A₁ = e 0 := by rw [(AdjoinRoot.powerBasis (Polynomial.monic_X_pow _).ne_zero).finrank, AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow]
    have hfr2 : Module.finrank k A₂ = ∑ i : Fin (n' + 1), e2 i := by
      rw [Module.finrank_pi_fintype]; exact Finset.sum_congr rfl fun (i : Fin (n' + 1)) _ ↦ by rw [(AdjoinRoot.powerBasis (Polynomial.monic_X_pow _).ne_zero).finrank, AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow]
    obtain ⟨iso1, hiso1⟩ := exists_iso_dpLocalModel_of_algEquiv eProd (e 0 + ∑ i : Fin (n' + 1), e2 i)
    obtain ⟨iso2, hiso2⟩ := exists_iso_dpLocalModel_prod (R := k) (e 0) (∑ i : Fin (n' + 1), e2 i) hfr1 hfr2
    let f₁ := dpLocalModelToSpec k A₁ (e 0); let f₂ := dpLocalModelToSpec k A₂ (∑ i : Fin (n' + 1), e2 i)
    have : SyntomicOfRelativeDimension (e 0) f₁ := syntomic_dpLocalModel_adjoinRoot (Polynomial.monic_X_pow _) (Polynomial.natDegree_X_pow _)
    have : Flat f₁ := inferInstance; let x' : dpLocalModel k A (e 0 + ∑ i : Fin (n' + 1), e2 i) := hsum ▸ x; let y := iso2.hom (iso1.hom x')
    have hy_not_sm : y ∉ (pullback.fst f₁ f₂ ≫ f₁).smoothLocus := fun hmem ↦ (notMem_smoothLocus_cast hsum hx) <| by
      have h1 : ((iso1.hom ≫ iso2.hom ≫ pullback.fst f₁ f₂ ≫ f₁).stalkMap x').hom.FormallySmooth := by
        rw [← Scheme.Hom.mem_smoothLocus, ← Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.mem_preimage, ← Scheme.Hom.preimage_smoothLocus_eq]; exact hmem
      rw [hiso2, hiso1] at h1; exact Scheme.Hom.mem_smoothLocus.mpr h1
    have hy_split : pullback.fst f₁ f₂ y ∉ f₁.smoothLocus ∨ pullback.snd f₁ f₂ y ∉ f₂.smoothLocus := by
      by_contra hboth; rw [not_or, not_not, not_not] at hboth
      have h1 := Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd f₁ f₂ hboth.1; have h2 := hboth.2; rw [Scheme.Hom.mem_smoothLocus] at h1 h2
      let φ₁ := f₂.stalkMap (pullback.snd f₁ f₂ y); let φ₂ := (pullback.snd f₁ f₂).stalkMap y
      let R₀ := (Spec (.of k)).presheaf.stalk (f₂ (pullback.snd f₁ f₂ y)); let R₁ := (dpLocalModel k A₂ (∑ i : Fin (n' + 1), e2 i)).presheaf.stalk (pullback.snd f₁ f₂ y); let R₂ := (pullback f₁ f₂).presheaf.stalk y
      let := φ₂.hom.toAlgebra; let := φ₁.hom.toAlgebra; let := (φ₁ ≫ φ₂).hom.toAlgebra
      have : IsScalarTower R₀ R₁ R₂ := IsScalarTower.of_algebraMap_eq' rfl
      have : Algebra.FormallySmooth R₀ R₁ := RingHom.formallySmooth_algebraMap.mp h2; have : Algebra.FormallySmooth R₁ R₂ := RingHom.formallySmooth_algebraMap.mp h1
      have hfs : (φ₁ ≫ φ₂).hom.FormallySmooth := by rw [← RingHom.algebraMap_toAlgebra (φ₁ ≫ φ₂).hom]; exact RingHom.formallySmooth_algebraMap.mpr (Algebra.FormallySmooth.comp R₀ R₁ R₂)
      have hcomp : y ∈ (pullback.snd f₁ f₂ ≫ f₂).smoothLocus := by rw [Scheme.Hom.mem_smoothLocus]; erw [Scheme.Hom.stalkMap_comp]; exact hfs
      rw [Scheme.Hom.mem_smoothLocus] at hcomp; rw [Scheme.Hom.stalkMap_congr_hom _ _ pullback.condition.symm, CommRingCat.hom_comp] at hcomp
      exact hy_not_sm (Scheme.Hom.mem_smoothLocus.mpr ((RingHom.FormallySmooth.respectsIso.cancel_left_isIso ((Spec (.of k)).presheaf.stalkCongr _).hom _).mp hcomp))
    have hy_co : 2 ≤ Order.coheight y := by
      rcases hy_split with h1 | h2
      · exact (two_le_coheight_dpLocalModel_adjoinRoot_pow (e 0) _ h1).trans ((Flat.generalizingMap (pullback.fst f₁ f₂)).coheight_apply_le_coheight (pullback.fst f₁ f₂).continuous y)
      · exact (two_le_coheight_dpLocalModel_pi_adjoinRoot_pow (n' + 1) e2 (Nat.succ_pos _) _ h2).trans ((Flat.generalizingMap (pullback.snd f₁ f₂)).coheight_apply_le_coheight (pullback.snd f₁ f₂).continuous y)
    exact ((hy_co.trans_eq (coheight_eq_of_isOpenImmersion iso2.hom)).trans_eq (coheight_eq_of_isOpenImmersion iso1.hom)).trans_eq (coheight_cast hsum x)

/-- Global codimension-`≥ 2` singular locus in the mod-`p` special fiber: every non-smooth point
of `DPLocalModelSpecialFiber F p` has codimension (`Order.coheight`) at least `2`. -/
theorem two_le_coheight_of_notMem_smoothLocus_specialFiber (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (x : DPLocalModelSpecialFiber F p)
    (hx : x ∉ (DPLocalModelSpecialFiberToSpec F p).smoothLocus) : 2 ≤ Order.coheight x := by
  open scoped TensorProduct in
  obtain ⟨W, _, _, _, _, _, _, _, ι, _, E, ⟨eW⟩, hsum⟩ := exists_unramified_eisenstein_splitting F p
  let k := IsLocalRing.ResidueField W; let L₀ := IsLocalRing.ResidueField ℤ_[p]
  have : IsLocalHom (algebraMap ℤ_[p] W) := Module.FaithfullyFlat.isLocalHom ℤ_[p] W
  have hcard₀ : Nat.card L₀ = p := (Nat.card_congr (IsLocalRing.ResidueField.mapEquiv (Padic.integerRingEquiv p)).toEquiv).symm.trans (Padic.natCard_residueField p)
  have hfinL₀ : Finite L₀ := Nat.finite_of_card_ne_zero (hcard₀ ▸ (Fact.out : p.Prime).ne_zero); let : Fintype L₀ := Fintype.ofFinite L₀
  have : CharP L₀ p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
    rw [← map_natCast (IsLocalRing.residue ℤ_[p]), IsLocalRing.residue_eq_zero_iff]; exact (IsLocalRing.mem_maximalIdeal _).mpr (PadicInt.irreducible_p (p := p)).not_isUnit
  let eZ : ZMod p ≃+* L₀ := RingEquiv.ofBijective (ZMod.castHom (dvd_refl p) L₀)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨RingHom.injective _, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard₀]⟩)
  let : Algebra (ZMod p) k := ((IsLocalRing.ResidueField.map (algebraMap ℤ_[p] W)).comp eZ.toRingHom).toAlgebra
  let : Algebra ℤ_[p] (ZMod p) := (eZ.symm.toRingHom.comp (IsLocalRing.residue ℤ_[p])).toAlgebra
  have : IsScalarTower ℤ_[p] (ZMod p) k := IsScalarTower.of_algebraMap_eq fun r ↦ by simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]; rfl
  have : Algebra.FiniteType ℤ_[p] k := Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom ℤ_[p] W k) IsLocalRing.residue_surjective
  have : Algebra.FiniteType (ZMod p) k := Algebra.FiniteType.of_restrictScalars_finiteType ℤ_[p] _ _
  have : Algebra.IsAlgebraic (ZMod p) k := by
    obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp ‹_›
    rw [Algebra.isAlgebraic_iff_isIntegral, ← algebraMap_isIntegral_iff, show algebraMap (ZMod p) k = f.toRingHom.comp MvPolynomial.C from by ext; simp]
    exact MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing f.toRingHom hf
  have : PerfectField (ZMod p) := PerfectRing.toPerfectField (ZMod p) p; have : Algebra.IsSeparable (ZMod p) k := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.Etale (ZMod p) k := ⟨Algebra.FormallyEtale.of_isSeparable (ZMod p) k, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let g_spec := Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k))
  have : Etale g_spec := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have : Surjective g_spec := ⟨fun _ ↦ ⟨⟨⊥, inferInstance⟩, Subsingleton.elim _ _⟩⟩
  let g := Module.finrank ℚ F; let A₀ := TensorProduct ℤ (ZMod p) (𝓞 F)
  have : Module.Finite (ZMod p) A₀ := Module.Finite.base_change ℤ (ZMod p) (𝓞 F); have : Module.Free (ZMod p) A₀ := Module.Free.of_divisionRing (ZMod p) A₀
  obtain ⟨u₀, hu₀⟩ := exists_isPullback_dpLocalModel_baseChange (R := ZMod p) (R' := k) (A := A₀) g
  have : Etale u₀ := MorphismProperty.of_isPullback hu₀.flip inferInstance; have : Surjective u₀ := MorphismProperty.of_isPullback hu₀.flip inferInstance
  obtain ⟨x₀, rfl⟩ := u₀.surjective x; have : Module.Finite k (TensorProduct (ZMod p) k A₀) := Module.Finite.base_change (ZMod p) k A₀
  have hx₀_not_sm : x₀ ∉ (dpLocalModelToSpec k (TensorProduct (ZMod p) k A₀) g).smoothLocus := fun hmem ↦ by
    have : IsRegularLocalRing ((dpLocalModel k (TensorProduct (ZMod p) k A₀) g).presheaf.stalk x₀) := Scheme.mem_regularLocus.mp
      ((dpLocalModelToSpec k (TensorProduct (ZMod p) k A₀) g).mem_regularLocus_of_mem_smoothLocus hmem (Scheme.mem_regularLocus.mpr (isRegularLocalRing_stalk_Spec (.of k) _)))
    have : IsRegularLocalRing ((DPLocalModelSpecialFiber F p).presheaf.stalk (u₀ x₀)) := u₀.isRegularLocalRing_stalk_of_flat x₀
    exact hx (DPLocalModelSpecialFiberToSpec F p).mem_smoothLocus_of_isRegularLocalRing_stalk
  have hco_eq : Order.coheight (u₀ x₀) = Order.coheight x₀ := by
    have : IsLocallyNoetherian (DPLocalModelSpecialFiber F p) := LocallyOfFiniteType.isLocallyNoetherian (DPLocalModelSpecialFiberToSpec F p)
    have : IsNoetherianRing ((DPLocalModelSpecialFiber F p).presheaf.stalk (u₀ x₀)) := inferInstance
    rw [← WithBot.coe_inj, ← ringKrullDim_stalk_eq_coheight, ← ringKrullDim_stalk_eq_coheight]; let := (u₀.stalkMap x₀).hom.toAlgebra
    have : IsLocalHom (algebraMap ((DPLocalModelSpecialFiber F p).presheaf.stalk (u₀ x₀)) ((dpLocalModel k (TensorProduct (ZMod p) k A₀) g).presheaf.stalk x₀)) := inferInstanceAs (IsLocalHom (u₀.stalkMap x₀).hom)
    have : Module.Flat _ ((dpLocalModel k (TensorProduct (ZMod p) k A₀) g).presheaf.stalk x₀) := Flat.stalkMap u₀ x₀
    have : Algebra.EssFiniteType _ ((dpLocalModel k (TensorProduct (ZMod p) k A₀) g).presheaf.stalk x₀) := RingHom.essFiniteType_algebraMap.mp (LocallyOfFiniteType.stalkMap u₀ x₀)
    have : Algebra.FormallyUnramified _ ((dpLocalModel k (TensorProduct (ZMod p) k A₀) g).presheaf.stalk x₀) := RingHom.formallyUnramified_algebraMap.mp (FormallyUnramified.stalkMap u₀ x₀)
    have : IsNoetherianRing ((dpLocalModel k (TensorProduct (ZMod p) k A₀) g).presheaf.stalk x₀) := Algebra.EssFiniteType.isNoetherianRing ((DPLocalModelSpecialFiber F p).presheaf.stalk (u₀ x₀)) _
    exact (TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq (Algebra.FormallyUnramified.map_maximalIdeal)).symm
  rw [hco_eq]; have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := ZMod p) (A := k) fun n ↦ by simp
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := W) (A := k) fun n ↦ by simp
  let n := Fintype.card ι; have hn_pos : 0 < n := by by_contra h0; have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega); exact Module.finrank_pos (R := ℚ) (M := F).ne' (by rw [← hsum]; simp)
  let σ : Fin n ≃ ι := (Fintype.equivFin ι).symm; let e' : Fin n → ℕ := fun i ↦ (E (σ i)).poly.natDegree
  have hsum' : (∑ i : Fin n, e' i) = g := by dsimp only [g]; rw [← hsum]; exact Fintype.sum_equiv σ e' (fun i ↦ (E i).poly.natDegree) fun _ ↦ rfl
  have hEmap (i : ι) : (E i).poly.map (algebraMap W k) = Polynomial.X ^ (E i).poly.natDegree := by
    ext m; rcases eq_or_ne m (E i).poly.natDegree with rfl | hm
    · rw [Polynomial.coeff_map, Polynomial.coeff_X_pow_self, (E i).monic.coeff_natDegree, map_one]
    · rw [Polynomial.coeff_map, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hm]; rcases lt_or_gt_of_ne hm with hlt | hgt
      · rw [← RingHom.mem_ker, IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ker_residue]; exact (E i).eisenstein.mem hlt
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
  let e_fac (i : ι) : (TensorProduct W k (AdjoinRoot (E i).poly)) ≃ₐ[k] AdjoinRoot (Polynomial.X ^ (E i).poly.natDegree : Polynomial k) := by
    let q_i : Polynomial k := Polynomial.X ^ (E i).poly.natDegree
    let fR : AdjoinRoot (E i).poly →ₐ[W] AdjoinRoot q_i := AdjoinRoot.liftAlgHom (E i).poly (Algebra.ofId W (AdjoinRoot q_i)) (AdjoinRoot.root q_i) (by
      change Polynomial.eval₂ ((algebraMap k (AdjoinRoot q_i)).comp (algebraMap W k)) (AdjoinRoot.root q_i) (E i).poly = 0; rw [← Polynomial.eval₂_map, hEmap i]; exact AdjoinRoot.eval₂_root q_i)
    let toF := Algebra.TensorProduct.lift (Algebra.ofId k (AdjoinRoot q_i)) fR fun _ _ ↦ Commute.all _ _
    let invF := AdjoinRoot.liftAlgHom q_i (Algebra.ofId k (TensorProduct W k (AdjoinRoot (E i).poly))) (1 ⊗ₜ[W] AdjoinRoot.root (E i).poly) (by
      have hr : Polynomial.aeval (1 ⊗ₜ[W] AdjoinRoot.root (E i).poly : TensorProduct W k (AdjoinRoot (E i).poly)) ((E i).poly.map (algebraMap W k)) = 0 := by
        rw [Polynomial.aeval_map_algebraMap, ← Algebra.TensorProduct.includeRight_apply (AdjoinRoot.root (E i).poly), Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
      simpa [q_i, hEmap i] using hr)
    refine AlgEquiv.ofAlgHom toF invF
      (AdjoinRoot.algHom_ext (by rw [AlgHom.comp_apply, AlgHom.id_apply, AdjoinRoot.liftAlgHom_root]; exact (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul, AdjoinRoot.liftAlgHom_root])))
      (Algebra.TensorProduct.ext (by ext) (AdjoinRoot.algHom_ext (by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.restrictScalars_apply, AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.includeRight_apply]
        exact (congrArg invF ((Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul, AdjoinRoot.liftAlgHom_root]))).trans (AdjoinRoot.liftAlgHom_root _ _ _ _))))
  let : DecidableEq ι := Classical.decEq ι
  let e_alg : (TensorProduct (ZMod p) k A₀) ≃ₐ[k] (∀ i : Fin n, AdjoinRoot (Polynomial.X ^ e' i : Polynomial k)) :=
    (Algebra.TensorProduct.cancelBaseChange ℤ (ZMod p) k k (𝓞 F)).trans <| ((Algebra.TensorProduct.cancelBaseChange ℤ W k k (𝓞 F)).symm.trans <|
      ((Algebra.TensorProduct.congr AlgEquiv.refl eW).trans <| ((Algebra.TensorProduct.piRight W k k _).trans <| ((AlgEquiv.piCongrRight e_fac).trans (AlgEquiv.piCongrLeft k _ σ).symm))))
  have : Module.Finite k (∀ i : Fin n, AdjoinRoot (Polynomial.X ^ e' i : Polynomial k)) := finite_pi_adjoinRoot_pow n e'; obtain ⟨iso, hiso⟩ := exists_iso_dpLocalModel_of_algEquiv e_alg g
  let x₁ : dpLocalModel k (∀ i : Fin n, AdjoinRoot (Polynomial.X ^ e' i : Polynomial k)) (∑ i, e' i) := hsum'.symm ▸ iso.hom x₀
  have hx₁ : x₁ ∉ (dpLocalModelToSpec k _ (∑ i, e' i)).smoothLocus := notMem_smoothLocus_cast hsum'.symm fun hmem ↦ hx₀_not_sm <| by
    have h1 : ((iso.hom ≫ dpLocalModelToSpec k _ g).stalkMap x₀).hom.FormallySmooth := by rw [← Scheme.Hom.mem_smoothLocus, ← Scheme.Hom.preimage_smoothLocus_eq]; exact hmem
    rw [hiso] at h1; exact Scheme.Hom.mem_smoothLocus.mpr h1
  exact ((two_le_coheight_dpLocalModel_pi_adjoinRoot_pow n e' hn_pos x₁ hx₁).trans_eq (coheight_cast hsum'.symm (iso.hom x₀))).trans_eq (coheight_eq_of_isOpenImmersion iso.hom)

end Lib.HilbertModularForms.Geometry.DelignePappas
