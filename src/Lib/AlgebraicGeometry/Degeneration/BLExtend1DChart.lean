module

public import Lib.AlgebraicGeometry.Degeneration.GroupChartFormalLog
public import Lib.General.Geometry.ProjectiveSpace
import Lib.AlgebraicGeometry.Degeneration.FormalGroupChartBase
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

/-! # Algebraic-Chart Perturbation Lemmas for `BLExtend1D` -/
@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial
open scoped CategoryTheory.MonObj CategoryTheory.Obj MonoidalCategory

namespace Lib.AlgebraicGeometry.Degeneration

section Helpers

/-- The `B`-point `Over.mk (Spec.algebraMap K B) ⟶ A` associated to `ψ : Γ(A.left, W') →ₐ[K] B`. -/
def overPtOfAffine {K B : Type} [Field K] [CommRing B] [Algebra K B] (A : Over (Spec (CommRingCat.of K)))
    {W' : A.left.Opens} (hW' : IsAffineOpen W') (ψ : letI := A.hom.sectionsAlgebra W'; Γ(A.left, W') →ₐ[K] B) : Over.mk (Spec.algebraMap K B) ⟶ A := by
  letI := A.hom.sectionsAlgebra W'; refine Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hW'.fromSpec) ?_
  rw [Category.assoc, A.hom.fromSpec_toSpec hW', ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext x; exact ψ.commutes x

private def liftAwayAlg {K R B : Type*} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    (φ : R →ₐ[K] B) (f : R) (hu : IsUnit (φ f)) : Localization.Away f →ₐ[K] B :=
  { IsLocalization.Away.lift f hu with
    commutes' := fun a ↦ by change IsLocalization.Away.lift f hu (algebraMap K (Localization.Away f) a) = algebraMap K B a; rw [IsScalarTower.algebraMap_apply K R (Localization.Away f), IsLocalization.Away.lift_eq]; exact φ.commutes a }
private lemma liftAwayAlg_apply {K R B : Type*} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B] (φ : R →ₐ[K] B) (f : R) (hu : IsUnit (φ f)) (r : R) :
    liftAwayAlg φ f hu (algebraMap R (Localization.Away f) r) = φ r := IsLocalization.Away.lift_eq f hu r
private lemma liftAwayAlg_comp_ring {K R B : Type*} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B] (φ : R →ₐ[K] B) (f : R) (hu : IsUnit (φ f)) :
    (liftAwayAlg φ f hu).toRingHom.comp (algebraMap R (Localization.Away f)) = φ.toRingHom := RingHom.ext fun r ↦ liftAwayAlg_apply φ f hu r

private lemma exists_inv_norm_le_one_of_norm_sub_one_lt {B : Type*} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B]
    {v : B} (hv : ‖v - 1‖ < 1) : ∃ (hu : IsUnit v), ‖((hu.unit⁻¹ : Bˣ) : B)‖ ≤ 1 := by
  let x : B := 1 - v; have hx : ‖x‖ < 1 := by simpa only [x, norm_sub_rev] using hv
  have hpow (n : ℕ) : ‖x ^ n‖ ≤ ‖x‖ ^ n := by cases n with | zero => simp | succ n => exact norm_pow_le' x (Nat.succ_pos n)
  have hsum : Summable (fun n : ℕ ↦ x ^ n) := Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg x) hx) hpow
  have hmul : v * (∑' n : ℕ, x ^ n) = 1 := by
    rw [show v = 1 - x by simp [x], sub_mul, one_mul, ← hsum.tsum_mul_left, show (∑' n : ℕ, x * x ^ n) = ∑' n : ℕ, x ^ (n + 1) from tsum_congr fun n ↦ by rw [pow_succ'],
      sub_eq_iff_eq_add', eq_comm, add_comm]; simpa [pow_zero] using hsum.tsum_eq_zero_add.symm
  have hu : IsUnit v := IsUnit.of_mul_eq_one _ hmul; have h1 : v * ((hu.unit⁻¹ : Bˣ) : B) = 1 := by simpa only [hu.unit_spec] using hu.unit.mul_inv
  exact ⟨hu, hu.mul_left_cancel (h1.trans hmul.symm) ▸ IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun n ↦ (hpow n).trans (pow_le_one₀ (norm_nonneg x) hx.le)⟩

private lemma norm_liftAway_sub_le {K R B : Type*} [NormedField K] [CommRing R] [Algebra K R] [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B]
    [CompleteSpace B] [NormedAlgebra K B] (φ : R →ₐ[K] B) (f : R) (hf : ‖φ f - 1‖ < 1) (hu : IsUnit (φ f)) {x : Localization.Away f} {g : R} {n : ℕ}
    (hx : x * algebraMap R (Localization.Away f) f ^ n = algebraMap R _ g) (c : B) : ‖liftAwayAlg φ f hu x - c‖ ≤ ‖φ g - c * φ f ^ n‖ := by
  obtain ⟨_, hinv⟩ := exists_inv_norm_le_one_of_norm_sub_one_lt hf; let u : Bˣ := hu.unit; have hu_val : (u : B) = φ f := hu.unit_spec
  have hpow : ‖((u⁻¹ : Bˣ) : B) ^ n‖ ≤ 1 := by cases n with | zero => simp | succ n => exact (norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_one₀ (norm_nonneg _) hinv)
  have h1 : liftAwayAlg φ f hu x * (u : B) ^ n = φ g := by have := congrArg (liftAwayAlg φ f hu) hx; simpa only [map_mul, map_pow, liftAwayAlg_apply, hu_val] using this
  rw [show liftAwayAlg φ f hu x - c = (φ g - c * φ f ^ n) * ((u⁻¹ : Bˣ) : B) ^ n by rw [← hu_val, ← h1, ← sub_mul, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hpow)

private lemma mul_div_add_one_le {C Cmax t : ℝ} (hCmax : 0 ≤ Cmax) (hCle : C ≤ Cmax) (ht : 0 ≤ t) : C * (t / (Cmax + 1)) ≤ t :=
  (mul_le_mul_of_nonneg_right hCle (div_nonneg ht (by linarith))).trans <| (show Cmax * (t / (Cmax + 1)) = t * (Cmax / (Cmax + 1)) by ring) ▸ (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) ht).trans_eq (mul_one t)

private lemma exists_aeval_bound {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {σ : Type*} (P : MvPolynomial σ K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [NormedAlgebra K B] (v : σ → B), (∀ i, ‖v i‖ ≤ M) → ‖MvPolynomial.aeval v P‖ ≤ C := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, norm_nonneg _, fun _ _ ↦ by simp⟩
  | add p q hp hq => obtain ⟨Cp, hCp, hbp⟩ := hp; obtain ⟨Cq, hCq, hbq⟩ := hq; exact ⟨max Cp Cq, le_max_of_le_left hCp, fun v hv ↦ by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hbp v hv) (hbq v hv))⟩
  | mul_X p k hp => obtain ⟨Cp, hCp, hbp⟩ := hp; exact ⟨Cp * M, mul_nonneg hCp hM, fun v hv ↦ by rw [map_mul, aeval_X]; exact (norm_mul_le _ _).trans (mul_le_mul (hbp v hv) (hv k) (norm_nonneg _) hCp)⟩

private lemma exists_aeval_sub_bound {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {σ : Type*} (P : MvPolynomial σ K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ L ≥ 0, ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [NormedAlgebra K B] (v₁ v₂ : σ → B),
      (∀ i, ‖v₁ i‖ ≤ M ∧ ‖v₂ i‖ ≤ M) → ∀ (δ : ℝ), 0 ≤ δ → (∀ i, ‖v₁ i - v₂ i‖ ≤ δ) → ‖MvPolynomial.aeval v₁ P - MvPolynomial.aeval v₂ P‖ ≤ L * δ := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨Lp, hLp, hbp⟩ := hp; obtain ⟨Lq, hLq, hbq⟩ := hq; refine ⟨max Lp Lq, le_max_of_le_left hLp, fun v₁ v₂ hv δ hδ hsub ↦ ?_⟩
    rw [show aeval v₁ (p + q) - aeval v₂ (p + q) = (aeval v₁ p - aeval v₂ p) + (aeval v₁ q - aeval v₂ q) by simp; ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hbp v₁ v₂ hv δ hδ hsub).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)) ((hbq v₁ v₂ hv δ hδ hsub).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)))
  | mul_X p k hp =>
    obtain ⟨Lp, hLp, hbp⟩ := hp; obtain ⟨Cp, hCp, hcp⟩ := exists_aeval_bound p hM; refine ⟨max (Lp * M) Cp, le_max_of_le_right hCp, fun v₁ v₂ hv δ hδ hsub ↦ ?_⟩
    rw [show aeval v₁ (p * X k) - aeval v₂ (p * X k) = (aeval v₁ p - aeval v₂ p) * v₁ k + aeval v₂ p * (v₁ k - v₂ k) by simp; ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans ((mul_le_mul (hbp v₁ v₂ hv δ hδ hsub) (hv k).1 (norm_nonneg _) (mul_nonneg hLp hδ)).trans (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)))
      ((norm_mul_le _ _).trans ((mul_le_mul (hcp v₂ fun i ↦ (hv i).2) (hsub k) (norm_nonneg _) hCp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ))))

private lemma chartEval_eq_aeval {K S B : Type*} [CommRing K] [CommRing S] [Algebra K S] [CommRing B] [Algebra K B] {d m : ℕ} (C : StandardSmoothChart K S d m) (ψ : S →ₐ[K] B) (P : MvPolynomial (Fin d ⊕ Fin m) K) :
    ψ (C.evalHom P) = aeval (Sum.elim (fun j ↦ ψ (C.evalHom (.X (.inl j)))) (fun k ↦ ψ (C.evalHom (.X (.inr k))))) P := AlgHom.congr_fun (show ψ.comp C.evalHom = aeval _ from MvPolynomial.algHom_ext fun x ↦ by cases x <;> simp) P

private lemma specMap_lift_pullbackSpecIso₂ {K B : Type} [Field K] [CommRing B] [Algebra K B] (A : Over (Spec (CommRingCat.of K)))
    {W₁ W₂ : A.left.Opens} (hW₁ : IsAffineOpen W₁) (hW₂ : IsAffineOpen W₂) (p : letI := A.hom.sectionsAlgebra W₁; Γ(A.left, W₁) →ₐ[K] B) (q : letI := A.hom.sectionsAlgebra W₂; Γ(A.left, W₂) →ₐ[K] B) :
    letI := A.hom.sectionsAlgebra W₁; letI := A.hom.sectionsAlgebra W₂
    let j₁ : Over.mk (Spec.algebraMap K Γ(A.left, W₁)) ⟶ A := Over.homMk hW₁.fromSpec (A.hom.fromSpec_toSpec hW₁)
    let j₂ : Over.mk (Spec.algebraMap K Γ(A.left, W₂)) ⟶ A := Over.homMk hW₂.fromSpec (A.hom.fromSpec_toSpec hW₂)
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift p q (fun _ _ ↦ Commute.all _ _)).toRingHom) ≫ (pullbackSpecIso K Γ(A.left, W₁) Γ(A.left, W₂)).inv ≫ (j₁ ⊗ₘ j₂).left =
      (CartesianMonoidalCategory.lift (overPtOfAffine A hW₁ p) (overPtOfAffine A hW₂ q)).left := by
  let := A.hom.sectionsAlgebra W₁; let := A.hom.sectionsAlgebra W₂; rw [Over.lift_left]; apply Limits.pullback.hom_ext
  · rw [Category.assoc, Category.assoc, Over.tensorHom_left_fst, Limits.pullback.lift_fst]; change _ ≫ (pullbackSpecIso K _ _).inv ≫ pullback.fst _ _ ≫ hW₁.fromSpec = _
    rw [pullbackSpecIso_inv_fst_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]; congr 3; ext x; exact (Algebra.TensorProduct.lift_tmul p q (fun _ _ ↦ Commute.all _ _) x 1).trans (by simp)
  · rw [Category.assoc, Category.assoc, Over.tensorHom_left_snd, Limits.pullback.lift_snd]; change _ ≫ (pullbackSpecIso K _ _).inv ≫ pullback.snd _ _ ≫ hW₂.fromSpec = _
    rw [pullbackSpecIso_inv_snd_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]; congr 3; ext x; exact (Algebra.TensorProduct.lift_tmul p q (fun _ _ ↦ Commute.all _ _) 1 x).trans (by simp)

private def algHomOfRangeSubsetFromSpec' {K B : Type} [Field K] [CommRing B] [Algebra K B] (A : Over (Spec (CommRingCat.of K))) {W₀ : A.left.Opens} (hW₀ : IsAffineOpen W₀)
    (f : Spec (.of B) ⟶ A.left) (hf_over : f ≫ A.hom = Spec.algebraMap K B) (hf_range : Set.range f ⊆ Set.range hW₀.fromSpec) :
    letI := A.hom.sectionsAlgebra W₀; { φ : Γ(A.left, W₀) →ₐ[K] B // Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hW₀.fromSpec = f } := by
  letI := A.hom.sectionsAlgebra W₀; have hl_fac : IsOpenImmersion.lift hW₀.fromSpec f hf_range ≫ hW₀.fromSpec = f := IsOpenImmersion.lift_fac _ _ _
  have hl_over : IsOpenImmersion.lift hW₀.fromSpec f hf_range ≫ Spec.algebraMap K Γ(A.left, W₀) = Spec.algebraMap K B := by
    change _ ≫ Spec.map (CommRingCat.ofHom (@algebraMap K Γ(A.left, W₀) _ _ (A.hom.sectionsAlgebra W₀))) = _; rw [← A.hom.fromSpec_toSpec hW₀, ← Category.assoc, hl_fac, hf_over]
  exact ⟨Spec.homEquivAlgHom ⟨_, hl_over⟩, by rw [show Spec.map (CommRingCat.ofHom (Spec.homEquivAlgHom ⟨_, hl_over⟩).toRingHom) = _ by rw [← Spec.homEquivAlgHom_symm_apply_val, Equiv.symm_apply_apply], hl_fac]⟩

private lemma exists_basicOpen_le_and_map_eq_one {R T : Type} [CommRing R] [CommRing T] (π : R →+* T) (hπ : Function.Surjective π)
    (U : (Spec (.of R)).Opens) (hU : ∀ y : Spec (.of T), Spec.map (CommRingCat.ofHom π) y ∈ U) : ∃ f : R, PrimeSpectrum.basicOpen f ≤ U ∧ π f = 1 := by
  let J : Ideal R := Ideal.span {a : R | PrimeSpectrum.basicOpen a ≤ U}
  have htop : J ⊔ RingHom.ker π = ⊤ := by
    by_contra hne; obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal _ hne
    have hcomap : (m.map π).comap π = m := by rw [Ideal.comap_map_of_surjective' π hπ, sup_eq_left.mpr (le_sup_right.trans hle)]
    have hmp : (m.map π).IsPrime := (Ideal.map_eq_top_or_isMaximal_of_surjective π hπ hm_max |>.resolve_left fun ht ↦ hm_max.ne_top (by rw [← hcomap, ht, Ideal.comap_top])).isPrime
    have hmem : (⟨m, hm_max.isPrime⟩ : Spec (.of R)) ∈ U := (PrimeSpectrum.ext hcomap.symm : (⟨m, hm_max.isPrime⟩ : PrimeSpectrum R) = Spec.map (CommRingCat.ofHom π) ⟨m.map π, hmp⟩) ▸ hU _
    obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, hma, haU⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hmem U.isOpen; exact hma ((le_sup_left.trans hle) (Ideal.subset_span haU))
  obtain ⟨f, hfJ, r, hrK, hfr⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ J ⊔ RingHom.ker π)
  refine ⟨f, fun 𝔭 h𝔭f ↦ ?_, by rw [← map_one π, ← hfr, map_add, RingHom.mem_ker.mp hrK, add_zero]⟩
  by_contra h𝔭U; exact h𝔭f (Ideal.span_le.mpr (fun a ha ↦ by by_contra ha'; exact h𝔭U (ha ha')) hfJ)

private lemma pderiv_inr_zero_rename_succ {K : Type*} [CommRing K] {g m : ℕ} (q : MvPolynomial (Fin g ⊕ Fin m) K) : pderiv (.inr (0 : Fin (m + 1))) (rename (Sum.map id Fin.succ) q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a => simp | add p q hp hq => simp [hp, hq]
  | mul_X p x hp => have hne : Sum.map id Fin.succ x ≠ (.inr (0 : Fin (m + 1)) : Fin g ⊕ Fin (m + 1)) := by cases x <;> simp [Fin.succ_ne_zero]
                    rw [map_mul, rename_X, pderiv_mul, hp, zero_mul, zero_add]; simp [pderiv_X, hne]

private lemma pderiv_inr_succ_rename_succ {K : Type*} [CommRing K] {g m : ℕ} (j : Fin m) (q : MvPolynomial (Fin g ⊕ Fin m) K) :
    pderiv (.inr j.succ) (rename (Sum.map id Fin.succ) q) = rename (Sum.map id Fin.succ) (pderiv (.inr j) q) := by
  have hinj : Function.Injective (Sum.map (@id (Fin g)) (Fin.succ : Fin m → Fin (m + 1))) := Function.Injective.sumMap Function.injective_id (Fin.succ_injective _)
  induction q using MvPolynomial.induction_on with
  | C a => simp | add p q hp hq => simp [hp, hq]
  | mul_X p x hp => rw [map_mul, rename_X, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, rename_X, hp]
                    have hiff : Sum.map (@id (Fin g)) Fin.succ x = .inr j.succ ↔ x = .inr j := by simpa using hinj.eq_iff (a := x) (b := .inr j)
                    by_cases hx : x = .inr j <;> simp [pderiv_X, hiff, hx]

private def standardSmoothChart_localizationAway {K S S' : Type} [Field K] [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    [Algebra S S'] [IsScalarTower K S S'] {g m : ℕ} (C : StandardSmoothChart K S g m) (b₁ : S) [IsLocalization.Away b₁ S'] : StandardSmoothChart K S' g (m + 1) := by
  let res : S →ₐ[K] S' := IsScalarTower.toAlgHom K S S'; let B₁ := (C.surj b₁).choose; have hB₁ : C.evalHom B₁ = b₁ := (C.surj b₁).choose_spec
  let inc : MvPolynomial (Fin g ⊕ Fin m) K →ₐ[K] MvPolynomial (Fin g ⊕ Fin (m + 1)) K := rename (Sum.map id Fin.succ)
  let P' : Fin (m + 1) → MvPolynomial (Fin g ⊕ Fin (m + 1)) K := Fin.cons (inc B₁ * X (.inr 0) - 1) (fun i ↦ inc (C.P i))
  let u₁ : S'ˣ := (IsLocalization.map_units S' ⟨b₁, Submonoid.mem_powers b₁⟩).unit; have hu₁ : (u₁ : S') = res b₁ := rfl
  let evalHom' : MvPolynomial (Fin g ⊕ Fin (m + 1)) K →ₐ[K] S' := aeval (Sum.elim (fun j ↦ res (C.evalHom (.X (.inl j)))) (Fin.cons ((u₁⁻¹ : S'ˣ) : S') (fun i ↦ res (C.evalHom (.X (.inr i))))))
  have hev_inc : evalHom'.comp inc = res.comp C.evalHom := MvPolynomial.algHom_ext fun x ↦ by cases x <;> simp [evalHom', inc]
  have hev_X0 : evalHom' (X (.inr 0)) = ((u₁⁻¹ : S'ˣ) : S') := by simp [evalHom']
  refine
    { P := P'
      evalHom := evalHom'
      surj := fun y ↦ by
        obtain ⟨n, a, hy⟩ := IsLocalization.Away.surj b₁ y; obtain ⟨Q, rfl⟩ := C.surj a; refine ⟨inc Q * X (.inr 0) ^ n, ?_⟩
        rw [map_mul, map_pow, hev_X0, ← AlgHom.comp_apply, hev_inc, AlgHom.comp_apply]; have hy' : y * (u₁ : S') ^ n = res (C.evalHom Q) := by simpa [hu₁, res] using hy
        rw [← hy', mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
      ker_eq := by
        let I' := Ideal.span (Set.range P'); refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
        · let Q := MvPolynomial (Fin g ⊕ Fin (m + 1)) K ⧸ I'
          have hker_inc : ∀ a ∈ RingHom.ker C.evalHom, ((Ideal.Quotient.mkₐ K I').comp inc) a = 0 := by
            have hle : RingHom.ker C.evalHom ≤ RingHom.ker ((Ideal.Quotient.mkₐ K I').comp inc).toRingHom := by
              change RingHom.ker C.evalHom.toRingHom ≤ _; rw [C.ker_eq]; refine Ideal.span_le.mpr ?_; rintro _ ⟨i, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i.succ, rfl⟩)
            exact fun a ha ↦ RingHom.mem_ker.mp (hle ha)
          let α : S →ₐ[K] Q := (Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K I').comp inc) hker_inc).comp (Ideal.quotientKerAlgEquivOfSurjective C.surj).symm.toAlgHom
          have hα_eval (f : MvPolynomial (Fin g ⊕ Fin m) K) : α (C.evalHom f) = Ideal.Quotient.mk I' (inc f) := by
            dsimp only [α]; rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, show (Ideal.quotientKerAlgEquivOfSurjective C.surj).symm (C.evalHom f) = Ideal.Quotient.mk _ f from (Ideal.quotientKerAlgEquivOfSurjective C.surj).injective (by simp)]; rfl
          have hrel0 : Ideal.Quotient.mk I' (inc B₁ * X (.inr 0) - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, rfl⟩)
          have hα_unit : IsUnit (α b₁) := IsUnit.of_mul_eq_one (Ideal.Quotient.mk I' (X (.inr 0))) <| by rw [← hB₁, hα_eval, ← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I'), ← map_sub]; exact hrel0
          let β : S' →+* Q := IsLocalization.lift (M := Submonoid.powers b₁) (g := α.toRingHom) fun ⟨_, n, hn⟩ ↦ by subst hn; simpa [map_pow] using hα_unit.pow n
          have hβ_res (s : S) : β (res s) = α s := IsLocalization.lift_eq (M := Submonoid.powers b₁) _ s
          have hβ_comp : β.comp evalHom'.toRingHom = Ideal.Quotient.mk I' := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalHom', aeval_C]; rw [← res.commutes, hβ_res, α.commutes]; rfl
            · rintro (j | k)
              · simp [evalHom', hβ_res, hα_eval, inc]
              · refine Fin.cases ?_ (fun i ↦ by simp [evalHom', hβ_res, hα_eval, inc]) k
                apply hα_unit.mul_left_cancel; rw [← hβ_res b₁, ← hu₁, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hev_X0, ← map_mul, Units.mul_inv, map_one, hu₁, hβ_res, ← hB₁, hα_eval, ← map_mul, eq_comm, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I'), ← map_sub]; exact hrel0
          intro f hf; rw [← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.congr_fun hβ_comp f, RingHom.comp_apply]; have hf0 : evalHom' f = 0 := RingHom.mem_ker.mp hf; change β (evalHom' f) = 0; rw [hf0, map_zero]
        · rintro _ ⟨k, rfl⟩; rw [SetLike.mem_coe, RingHom.mem_ker]; simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, P']; refine Fin.cases ?_ (fun i ↦ ?_) k
          · rw [Fin.cons_zero, map_sub, map_mul, ← AlgHom.comp_apply, hev_inc, AlgHom.comp_apply, hB₁, hev_X0, ← hu₁, Units.mul_inv, map_one, sub_self]
          · have hPi : C.evalHom (C.P i) = 0 := show C.evalHom.toRingHom (C.P i) = 0 from by rw [← RingHom.mem_ker, C.ker_eq]; exact Ideal.subset_span ⟨i, rfl⟩
            rw [Fin.cons_succ, ← AlgHom.comp_apply, hev_inc, AlgHom.comp_apply, hPi, map_zero]
      jacDet_isUnit := by
        let M' := Matrix.of fun i j : Fin (m + 1) ↦ pderiv (.inr j) (P' i)
        have hMsub : M'.submatrix Fin.succ Fin.succ = inc.toRingHom.mapMatrix (Matrix.of fun i j : Fin m ↦ pderiv (.inr j) (C.P i)) := by ext i j; simp [M', P', pderiv_inr_succ_rename_succ, inc]
        have hdet : M'.det = inc B₁ * inc (Matrix.of fun i j : Fin m ↦ pderiv (.inr j) (C.P i)).det := by
          rw [Matrix.det_succ_column_zero M', Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hMsub, AlgHom.toRingHom_eq_coe, show M' 0 0 = inc B₁ by simp [M', P', pderiv_inr_zero_rename_succ, inc]]
          rw [Finset.sum_eq_zero (fun i _ ↦ by simp [M', P', pderiv_inr_zero_rename_succ, inc]), add_zero, ← RingHom.map_det]; rfl
        have hev_inc' (q) : evalHom' (inc q) = res (C.evalHom q) := AlgHom.congr_fun hev_inc q; change IsUnit (evalHom' M'.det); rw [hdet, map_mul, hev_inc', hev_inc', hB₁, ← hu₁]; exact u₁.isUnit.mul (C.jacDet_isUnit.map res) }

private lemma expAlg_norm_le_of_eps_eq_zero {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    {g : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A] {W_init : A.left.Opens} {G : GroupChartAtOne g A W_init}
    (D : AnalyticGroupLogData K g A G) (q : Γ(A.left, G.W₀)) (hq : letI := A.hom.sectionsAlgebra G.W₀; G.eps q = 0) :
    ∃ C ≥ 0, ∀ {r_e : ℝ}, 0 < r_e → r_e ≤ D.ε → ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B]
      (h : {t : Fin g → B // ∀ i, ‖t i‖ ≤ D.ε}), (∀ i, ‖h.1 i‖ ≤ r_e) → ‖D.expAlg h q‖ ≤ C * (r_e / D.ε) := by
  let := A.hom.sectionsAlgebra G.W₀; have : Fact (0 < D.ε) := ⟨D.hε⟩; have : ∀ i : Fin g, Fact (0 < (fun _ : Fin g ↦ D.ε) i) := fun _ ↦ ⟨D.hε⟩
  let Tε := MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin g ↦ D.ε)
  let resXε : {t : Fin g → Tε // ∀ i, ‖t i‖ ≤ D.ε} := ⟨fun i ↦ ⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X _ _⟩, fun i ↦ (MvPowerSeries.norm_X i).le⟩
  have hcc0 : MvPowerSeries.constantCoeff ((D.expAlg resXε q : Tε) : MvPowerSeries (Fin g) K) = 0 := by
    let ev0 : Tε →ₐ[K] K := { MvPowerSeries.restrictedEval₂ (RingHom.id K) (0 : Fin g → K) (fun _ ↦ le_rfl) (fun _ ↦ by simpa using D.hε.le) with commutes' := fun a ↦ by dsimp only [Tε]; simp }
    have hcomp := D.expAlg_comp ev0 (fun b ↦ MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ b) resXε
    have harg0 : (⟨fun i ↦ ev0 (resXε.1 i), fun i ↦ (MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ _).trans (resXε.2 i)⟩ : {t : Fin g → K // ∀ i, ‖t i‖ ≤ D.ε}) = ⟨0, fun _ ↦ by simpa using D.hε.le⟩ :=
      Subtype.ext <| funext fun i ↦ by change MvPowerSeries.restrictedEval₂ _ _ _ _ ⟨MvPowerSeries.X i, _⟩ = 0; rw [MvPowerSeries.restrictedEval₂_X]; rfl
    rw [harg0, D.expAlg_zero] at hcomp; have h0 : ev0 (D.expAlg resXε q) = 0 := by have := AlgHom.congr_fun hcomp q; simpa [hq] using this
    have hterm0 : TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin g → K) (D.expAlg resXε q) 0 = MvPowerSeries.constantCoeff ((D.expAlg resXε q : Tε) : MvPowerSeries (Fin g) K) := by rw [TauCeti.Huber.weightedEvalTerm_def]; simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hsingle := hterm0 ▸ hasSum_single (f := TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin g → K) (D.expAlg resXε q)) 0 fun t ht ↦ by obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp ht; rw [TauCeti.Huber.weightedEvalTerm_def, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), mul_zero]
    exact ((MvPowerSeries.hasSum_restrictedEval₂ (RingHom.id K) (0 : Fin g → K) (fun _ ↦ le_rfl) (fun _ ↦ by simpa using D.hε.le) (D.expAlg resXε q)).unique hsingle).symm.trans h0
  refine ⟨‖D.expAlg resXε q‖, norm_nonneg _, fun {r_e} hr0 hr_le {B} _ _ _ _ _ h hh ↦ ?_⟩
  have : Fact (0 < r_e) := ⟨hr0⟩; have : ∀ i : Fin g, Fact (0 < (fun _ : Fin g ↦ r_e) i) := fun _ ↦ ⟨hr0⟩
  let evh : Tε →ₐ[K] B := { MvPowerSeries.restrictedEval₂ (algebraMap K B) h.1 (fun c ↦ by simp) h.2 with commutes' := fun c ↦ by dsimp only [Tε]; simp }
  have hcomp := D.expAlg_comp evh (fun b ↦ MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ b) resXε
  have harg : (⟨fun i ↦ evh (resXε.1 i), fun i ↦ (MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ _).trans (resXε.2 i)⟩ : {t : Fin g → B // ∀ i, ‖t i‖ ≤ D.ε}) = h := Subtype.ext <| funext fun i ↦ by change MvPowerSeries.restrictedEval₂ _ _ _ _ ⟨MvPowerSeries.X i, _⟩ = _; rw [MvPowerSeries.restrictedEval₂_X]
  rw [harg] at hcomp; have heq : D.expAlg h q = MvPowerSeries.restrictedEval₂ (algebraMap K B) h.1 (fun c ↦ by simp) hh ⟨(D.expAlg resXε q : MvPowerSeries (Fin g) K), isRestricted_of_le hr0.le hr_le (D.expAlg resXε q).property⟩ := by
    rw [← AlgHom.congr_fun hcomp q]; dsimp only [AlgHom.comp_apply, evh, Tε]; simp only [AlgHom.coe_mk, MvPowerSeries.restrictedEval₂_apply, TauCeti.Huber.weightedEval_def]
  rw [heq, mul_comm]; exact (MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ _).trans (norm_rescaled_le_of_constantCoeff_zero hr_le (D.expAlg resXε q) hcc0)

end Helpers

section MainTheorems
variable {K κ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [Fintype κ] {g : ℕ} (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A]

/-- **Theorem 1**: Distinguished open `A.left.basicOpen b₁` around `1 ∈ A(K)` inside `G.W₀ ⊓ L.opens j₀` with a `StandardSmoothChart` extending `D.C` and a chart polynomial `P₀`. -/
theorem exists_principal_smoothChart_at_one (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom) {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init) (D : AnalyticGroupLogData K g A G) :
    ∃ (j₀ : κ) (b₁ : Γ(A.left, G.W₀)), (letI := A.hom.sectionsAlgebra G.W₀; G.eps b₁ ≠ 0) ∧ A.left.basicOpen b₁ ≤ L.opens j₀ ∧
      Nonempty (letI := A.hom.sectionsAlgebra (A.left.basicOpen b₁); StandardSmoothChart K Γ(A.left, A.left.basicOpen b₁) g (D.m + 1)) ∧
      ∃ P₀ : MvPolynomial κ K, MvPolynomial.eval (fun k ↦ L.transition j₀ k (.of K) (MonObj.one (X := A)).left) P₀ ≠ 0 ∧
        ∀ (B : Type) [CommRing B] [Algebra K B] (t : Spec (.of B) ⟶ A.left), t ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap K B)) →
          New.LandsIn t (L.opens j₀) → IsUnit (MvPolynomial.aeval (fun k ↦ L.transition j₀ k (.of B) t) P₀) → New.LandsIn t (A.left.basicOpen b₁) := by
  let := A.hom.sectionsAlgebra G.W₀; obtain ⟨j₀, hj₀_lands⟩ := L.exists_landsIn (MonObj.one (X := A)).left; obtain ⟨hLj₀, φ, hφ_surj, -, hφ_eval⟩ := hL.exists_affine_chart j₀
  let ptK : Spec (.of K) := IsLocalRing.closedPoint K; let e0 : A.left := (MonObj.one (X := A)).left ptK; have he0_Lj₀ : e0 ∈ L.opens j₀ := hj₀_lands (TopologicalSpace.Opens.mem_top ptK)
  obtain ⟨b₁, hb₁_le, he0_b₁⟩ := G.W₀_affine.exists_basicOpen_le ⟨e0, he0_Lj₀⟩ G.e0_mem_W₀
  have heps_b₁ : G.eps b₁ ≠ 0 := by
    have hpt : G.W₀_affine.fromSpec (Spec.map (CommRingCat.ofHom G.eps.toRingHom) ptK) = e0 := congrArg (fun f : Spec (.of K) ⟶ A.left ↦ f ptK) G.fromSpec_eps
    have hmem : Spec.map (CommRingCat.ofHom G.eps.toRingHom) ptK ∈ PrimeSpectrum.basicOpen b₁ := by rw [← G.W₀_affine.fromSpec_preimage_basicOpen]; exact show G.W₀_affine.fromSpec _ ∈ A.left.basicOpen b₁ from hpt.symm ▸ he0_b₁
    intro h0; exact (PrimeSpectrum.mem_basicOpen b₁ _).mp hmem (show G.eps b₁ ∈ ptK.asIdeal by rw [h0]; exact Ideal.zero_mem _)
  obtain ⟨b₀, hb₀_le, he0_b₀⟩ := hLj₀.exists_basicOpen_le ⟨e0, he0_b₁⟩ he0_Lj₀; obtain ⟨P₀, rfl⟩ := hφ_surj b₀
  let := A.hom.sectionsAlgebra (A.left.basicOpen b₁); have : IsLocalization.Away b₁ Γ(A.left, A.left.basicOpen b₁) := G.W₀_affine.isLocalization_basicOpen b₁
  have halg : algebraMap Γ(A.left, G.W₀) Γ(A.left, A.left.basicOpen b₁) = (A.hom.resₐ (A.left.basicOpen_le b₁)).toRingHom := (A.hom.resₐ_toRingHom (A.left.basicOpen_le b₁)).symm
  have : IsScalarTower K Γ(A.left, G.W₀) Γ(A.left, A.left.basicOpen b₁) := IsScalarTower.of_algebraMap_eq' (halg ▸ (A.hom.resₐ (A.left.basicOpen_le b₁)).comp_algebraMap.symm)
  have heval_eq : ∀ (B : Type) [CommRing B] [Algebra K B] (t : Spec (.of B) ⟶ A.left), t ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap K B)) →
      New.LandsIn t (L.opens j₀) → New.PointFn.ofSection (φ P₀) (.of B) t = MvPolynomial.aeval (fun k ↦ L.transition j₀ k (.of B) t) P₀ := fun B _ _ t ht_over ht_Lj₀ ↦ by
    rw [hφ_eval ht_Lj₀ P₀, MvPolynomial.aeval_def]; have hpre : Spec.preimage (t ≫ A.hom) = CommRingCat.ofHom (algebraMap K B) := Spec.map_injective (by rw [Spec.map_preimage, ht_over]); rw [congrArg CommRingCat.Hom.hom hpre]; rfl
  refine ⟨j₀, b₁, heps_b₁, hb₁_le, ⟨standardSmoothChart_localizationAway D.C b₁⟩, P₀, ?_, fun B _ _ t ht_over ht_Lj₀ hu ↦ ?_⟩
  · have hmem : Spec.map (New.PointFn.evalSection (MonObj.one (X := A)).left hj₀_lands) ptK ∈ PrimeSpectrum.basicOpen (φ P₀) := by rw [← hLj₀.fromSpec_preimage_basicOpen]; exact show (Spec.map _ ≫ hLj₀.fromSpec) ptK ∈ A.left.basicOpen (φ P₀) by rw [New.PointFn.map_evalSection_fromSpec]; exact he0_b₀
    intro h0; apply (PrimeSpectrum.mem_basicOpen (φ P₀) _).mp hmem; change New.PointFn.evalSection (MonObj.one (X := A)).left hj₀_lands (φ P₀) ∈ ptK.asIdeal
    have he0_over : (MonObj.one (X := A)).left ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap K K)) := by rw [Over.w η[A], Over.tensorUnit_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    rw [← New.PointFn.ofSection_eq hj₀_lands, heval_eq K _ he0_over hj₀_lands, show aeval (fun k ↦ L.transition j₀ k (.of K) (MonObj.one (X := A)).left) P₀ = 0 by rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]; exact h0]; exact Ideal.zero_mem _
  · have hlands : New.LandsIn t (A.left.basicOpen (φ P₀)) := fun p _ ↦ by
      rw [← New.PointFn.map_evalSection_fromSpec hLj₀ ht_Lj₀]; change Spec.map (New.PointFn.evalSection t ht_Lj₀) p ∈ hLj₀.fromSpec ⁻¹ᵁ A.left.basicOpen (φ P₀)
      rw [hLj₀.fromSpec_preimage_basicOpen]; refine (PrimeSpectrum.mem_basicOpen (φ P₀) _).mpr fun hmem ↦ p.isPrime.ne_top <| Ideal.eq_top_of_isUnit_mem _ hmem ?_; rwa [← New.PointFn.ofSection_eq ht_Lj₀, heval_eq B t ht_over ht_Lj₀]
    exact hlands.mono hb₀_le

/-- **Theorem 2**: Multiplying a bounded `W'`-point by small `D.expPt h` stays in `L.opens j₀` and perturbs chart transitions by `≤ ε_tr`. -/
theorem exists_mul_stay_in_chart_of_norm_le (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom) {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init)
    (D : AnalyticGroupLogData K g A G) {d m' : ℕ} {j₀ : κ} {W' : A.left.Opens} (hW' : IsAffineOpen W') (hW'_le : W' ≤ L.opens j₀)
    (C' : letI := A.hom.sectionsAlgebra W'; StandardSmoothChart K Γ(A.left, W') d m') {M ε_tr : ℝ} (hM : 0 ≤ M) (hε_tr : 0 < ε_tr) :
    ∃ r_exp ∈ Set.Ioo (0 : ℝ) D.ε, ∀ (B : Type) [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B]
      (ψ : letI := A.hom.sectionsAlgebra W'; Γ(A.left, W') →ₐ[K] B), (letI := A.hom.sectionsAlgebra W'; ∀ j : Fin d, ‖ψ (C'.evalHom (.X (.inl j)))‖ ≤ M) →
      (letI := A.hom.sectionsAlgebra W'; ∀ k : Fin m', ‖ψ (C'.evalHom (.X (.inr k)))‖ ≤ M) → ∀ (h : {t : Fin g → B // ∀ i, ‖t i‖ ≤ D.ε}), (∀ i, ‖h.1 i‖ ≤ r_exp) →
        let u_ψ := overPtOfAffine A hW' ψ; let u' := u_ψ * D.expPt h; New.LandsIn u'.left (L.opens j₀) ∧ ∀ k : κ, ‖L.transition j₀ k (.of B) u'.left - L.transition j₀ k (.of B) u_ψ.left‖ ≤ ε_tr := by
  let := A.hom.sectionsAlgebra W'; let := A.hom.sectionsAlgebra G.W₀; let S' := Γ(A.left, W'); let R₀ := Γ(A.left, G.W₀)
  let j' : Over.mk (Spec.algebraMap K S') ⟶ A := Over.homMk hW'.fromSpec (A.hom.fromSpec_toSpec hW'); let j₀A : Over.mk (Spec.algebraMap K R₀) ⟶ A := Over.homMk G.W₀_affine.fromSpec (A.hom.fromSpec_toSpec G.W₀_affine)
  let μ_W : Spec (.of (S' ⊗[K] R₀)) ⟶ A.left := (pullbackSpecIso K S' R₀).inv ≫ (j' ⊗ₘ j₀A).left ≫ μ[A].left
  let id_eps : S' ⊗[K] R₀ →ₐ[K] S' := Algebra.TensorProduct.lift (AlgHom.id K S') ((Algebra.ofId K S').comp G.eps) (fun _ _ ↦ Commute.all _ _)
  have hspec_id_eps : Spec.map (CommRingCat.ofHom id_eps.toRingHom) ≫ μ_W = hW'.fromSpec := by
    have hmul1 : overPtOfAffine A hW' (AlgHom.id K S') * overPtOfAffine A G.W₀_affine ((Algebra.ofId K S').comp G.eps) = j' := by
      change overPtOfAffine A hW' (AlgHom.id K S') * G.pointOfAlgHom ((Algebra.ofId K S').comp G.eps) = j'; rw [G.pointOfAlgHom_comp_eps, mul_one]; ext1
      change Spec.map (CommRingCat.ofHom (AlgHom.id K S').toRingHom) ≫ hW'.fromSpec = hW'.fromSpec; rw [show (AlgHom.id K S').toRingHom = RingHom.id _ from rfl, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    have h1 := congrArg (· ≫ μ[A].left) (specMap_lift_pullbackSpecIso₂ A hW' G.W₀_affine (AlgHom.id K S') ((Algebra.ofId K S').comp G.eps))
    rw [← Category.assoc, ← Over.comp_left, ← Hom.mul_def] at h1; simpa only [μ_W, id_eps, S', R₀, j', j₀A, Category.assoc, hmul1, Over.homMk_left] using h1
  obtain ⟨f, hfU, hf1⟩ := exists_basicOpen_le_and_map_eq_one id_eps.toRingHom (fun s ↦ ⟨s ⊗ₜ[K] 1, by simp [id_eps]⟩) (μ_W ⁻¹ᵁ L.opens j₀) fun y ↦ by
    change μ_W (Spec.map (CommRingCat.ofHom id_eps.toRingHom) y) ∈ L.opens j₀; rw [← Scheme.Hom.comp_apply, hspec_id_eps]; exact hW'_le (hW'.range_fromSpec.subset ⟨y, rfl⟩)
  have hf1' : id_eps f = 1 := hf1; let ι_f : Spec (.of (Localization.Away f)) ⟶ A.left := Spec.map (CommRingCat.ofHom (algebraMap (S' ⊗[K] R₀) (Localization.Away f))) ≫ μ_W
  have hι_lands : New.LandsIn ι_f (L.opens j₀) := fun x _ ↦ hfU (by have hx : _ ∈ (Spec.map (CommRingCat.ofHom (algebraMap (S' ⊗[K] R₀) (Localization.Away f)))).opensRange := ⟨x, rfl⟩; rwa [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (S' ⊗[K] R₀)) f] at hx)
  let t_k (k : κ) : Localization.Away f := L.transition j₀ k (.of (Localization.Away f)) ι_f; choose n_k g_k hg_k using fun k : κ ↦ IsLocalization.Away.surj f (t_k k); let s_k (k : κ) : S' := L.transition j₀ k (.of S') hW'.fromSpec
  have h_id_eps_gk (k : κ) : id_eps (g_k k) = s_k k := by
    let id_loc := liftAwayAlg id_eps f (hf1' ▸ isUnit_one)
    have h3 : id_loc (t_k k) = s_k k := by change CommRingCat.ofHom id_loc.toRingHom (L.transition j₀ k (.of (Localization.Away f)) ι_f) = _; rw [← hL.isLinearSystem.isRegularOn_transition j₀ k (CommRingCat.ofHom id_loc.toRingHom) ι_f hι_lands, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, liftAwayAlg_comp_ring, hspec_id_eps]
    have hmul := congrArg id_loc (hg_k k); rw [map_mul, map_pow, h3] at hmul; dsimp only [id_loc] at hmul; simp only [liftAwayAlg_apply, hf1', one_pow, mul_one] at hmul; exact hmul.symm
  have hker_bound (z : S' ⊗[K] R₀) : ∃ C ≥ 0, ∀ {r_e : ℝ} (hr0 : 0 < r_e) (hr_le : r_e ≤ D.ε) {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B]
      (ψ : S' →ₐ[K] B), (∀ j, ‖ψ (C'.evalHom (.X (.inl j)))‖ ≤ M) → (∀ k, ‖ψ (C'.evalHom (.X (.inr k)))‖ ≤ M) →
      ∀ (h : {t : Fin g → B // ∀ i, ‖t i‖ ≤ D.ε}), (∀ i, ‖h.1 i‖ ≤ r_e) → ‖Algebra.TensorProduct.lift ψ (D.expAlg h) (fun _ _ ↦ Commute.all _ _) (z - id_eps z ⊗ₜ[K] 1)‖ ≤ C * (r_e / D.ε) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨Px, rfl⟩ := C'.surj x; obtain ⟨Cx, hCx, hbx⟩ := exists_aeval_bound Px hM; obtain ⟨Cy, hCy, hby⟩ := expAlg_norm_le_of_eps_eq_zero D (y - algebraMap K R₀ (G.eps y)) (by rw [map_sub, G.eps.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self])
      refine ⟨Cx * Cy, mul_nonneg hCx hCy, fun hr0 hr_le B _ _ _ _ _ ψ hψx hψz h hh ↦ ?_⟩
      have hsub : C'.evalHom Px ⊗ₜ[K] y - id_eps (C'.evalHom Px ⊗ₜ[K] y) ⊗ₜ[K] (1 : R₀) = C'.evalHom Px ⊗ₜ[K] (y - algebraMap K R₀ (G.eps y)) := by
        simp only [id_eps, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply, TensorProduct.tmul_sub]; rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, TensorProduct.smul_tmul]
      rw [hsub, Algebra.TensorProduct.lift_tmul]; have hψx' : ‖ψ (C'.evalHom Px)‖ ≤ Cx := by rw [chartEval_eq_aeval]; exact hbx _ fun u ↦ by cases u with | inl j => exact hψx j | inr k => exact hψz k
      exact (norm_mul_le _ _).trans ((mul_le_mul hψx' (hby hr0 hr_le h hh) (norm_nonneg _) hCx).trans_eq (by ring))
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨C₁, hC₁, hb₁⟩ := h₁; obtain ⟨C₂, hC₂, hb₂⟩ := h₂; refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun hr0 hr_le B _ _ _ _ _ ψ hψx hψz h hh ↦ ?_⟩
      rw [show z₁ + z₂ - id_eps (z₁ + z₂) ⊗ₜ[K] (1 : R₀) = (z₁ - id_eps z₁ ⊗ₜ[K] 1) + (z₂ - id_eps z₂ ⊗ₜ[K] 1) by rw [map_add, TensorProduct.add_tmul]; abel, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hb₁ hr0 hr_le ψ hψx hψz h hh).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hr0.le D.hε.le))) ((hb₂ hr0 hr_le ψ hψx hψz h hh).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hr0.le D.hε.le))))
  obtain ⟨Cf, hCf_nn, hCf⟩ := hker_bound (f - 1); let r_k (k : κ) : S' ⊗[K] R₀ := g_k k - (s_k k ⊗ₜ[K] 1) * f ^ n_k k
  have hr_k_ker (k : κ) : id_eps (r_k k) = 0 := by simp only [r_k, map_sub, map_mul, map_pow, h_id_eps_gk, hf1', one_pow, mul_one]; simp [id_eps]
  choose Ck hCk_nn hCk using fun k : κ ↦ hker_bound (r_k k); let Cmax : ℝ := Cf + ∑ k : κ, Ck k; have hCmax_nn : 0 ≤ Cmax := add_nonneg hCf_nn (Finset.sum_nonneg fun k _ ↦ hCk_nn k)
  let r_exp : ℝ := min (D.ε / 2) (D.ε * min (1 / 2) ε_tr / (Cmax + 1)); have hr0 : 0 < r_exp := lt_min (half_pos D.hε) (div_pos (mul_pos D.hε (lt_min (by norm_num) hε_tr)) (by linarith))
  have hr_lt : r_exp < D.ε := (min_le_left _ _).trans_lt (half_lt_self D.hε); have hr_div : r_exp / D.ε ≤ min (1 / 2) ε_tr / (Cmax + 1) := (div_le_iff₀ D.hε).mpr ((min_le_right _ _).trans_eq (by ring))
  refine ⟨r_exp, ⟨hr0, hr_lt⟩, fun B _ _ _ _ _ ψ hψx hψz h hh ↦ ?_⟩; let pq := Algebra.TensorProduct.lift ψ (D.expAlg h) (fun _ _ ↦ Commute.all _ _)
  have hu'_eq : (overPtOfAffine A hW' ψ * D.expPt h).left = Spec.map (CommRingCat.ofHom pq.toRingHom) ≫ μ_W := by
    have h1 := congrArg (· ≫ μ[A].left) (specMap_lift_pullbackSpecIso₂ A hW' G.W₀_affine ψ (D.expAlg h)); rw [← Category.assoc, ← Over.comp_left, ← Hom.mul_def] at h1
    simpa only [μ_W, pq, Category.assoc, AnalyticGroupLogData.expPt, GroupChartAtOne.pointOfAlgHom, overPtOfAffine] using h1.symm
  have hfq_lt : ‖pq f - 1‖ < 1 := by
    have hf0 : id_eps (f - 1) = 0 := by rw [map_sub, map_one, hf1', sub_self]
    rw [show pq f - 1 = pq ((f - 1) - id_eps (f - 1) ⊗ₜ[K] 1) by simp [hf0]]; exact (hCf hr0 hr_lt.le ψ hψx hψz h hh).trans_lt <| (mul_le_mul_of_nonneg_left hr_div hCf_nn).trans_lt <|
      (mul_div_add_one_le hCmax_nn (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ hCk_nn k)) (le_min (by norm_num) hε_tr.le)).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  obtain ⟨hu_f, -⟩ := exists_inv_norm_le_one_of_norm_sub_one_lt hfq_lt; let pq_loc := liftAwayAlg pq f hu_f
  have hu'_fac : Spec.map (CommRingCat.ofHom pq_loc.toRingHom) ≫ ι_f = (overPtOfAffine A hW' ψ * D.expPt h).left := by rw [hu'_eq, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, liftAwayAlg_comp_ring]
  refine ⟨hu'_fac ▸ hι_lands.comp _, fun k ↦ ?_⟩
  have htr_u' : L.transition j₀ k (.of B) (overPtOfAffine A hW' ψ * D.expPt h).left = pq_loc (t_k k) := by rw [← hu'_fac, hL.isLinearSystem.isRegularOn_transition j₀ k (CommRingCat.ofHom pq_loc.toRingHom) ι_f hι_lands]; rfl
  have htr_uψ : L.transition j₀ k (.of B) (overPtOfAffine A hW' ψ).left = ψ (s_k k) := by
    have hW'_lands : New.LandsIn hW'.fromSpec (L.opens j₀) := (New.landsIn_fromSpec hW' (𝟙 _)).mono (by simpa using hW'_le)
    rw [show (overPtOfAffine A hW' ψ).left = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hW'.fromSpec from rfl, hL.isLinearSystem.isRegularOn_transition j₀ k (CommRingCat.ofHom ψ.toRingHom) hW'.fromSpec hW'_lands]; rfl
  rw [htr_u', htr_uψ]; refine (norm_liftAway_sub_le pq f hfq_lt hu_f (hg_k k) (ψ (s_k k))).trans ?_; rw [show pq (g_k k) - ψ (s_k k) * pq f ^ n_k k = pq (r_k k - id_eps (r_k k) ⊗ₜ[K] 1) by simp [r_k, hr_k_ker, pq]]
  exact (hCk k hr0 hr_lt.le ψ hψx hψz h hh).trans <| (mul_le_mul_of_nonneg_left hr_div (hCk_nn k)).trans <| (mul_div_add_one_le hCmax_nn ((Finset.single_le_sum (fun l _ ↦ hCk_nn l) (Finset.mem_univ k)).trans (le_add_of_nonneg_left hCf_nn)) (le_min (by norm_num) hε_tr.le)).trans (min_le_right _ _)

/-- **Theorem 3**: Two sufficiently close bounded `W'`-points have `u₁ * u₂⁻¹` inside `G.W₀` with chart coordinates within `r_in` and `δ_in` of `G.eps`. -/
theorem exists_div_in_groupChart_of_close {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init) (D : AnalyticGroupLogData K g A G)
    {d m' : ℕ} {W' : A.left.Opens} (hW' : IsAffineOpen W') (C' : letI := A.hom.sectionsAlgebra W'; StandardSmoothChart K Γ(A.left, W') d m')
    {M r_in δ_in : ℝ} (hM : 0 ≤ M) (hr_in : 0 < r_in) (hδ_in : 0 < δ_in) :
    ∃ ε_cl > 0, ∀ (B : Type) [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B]
      (ψ₁ ψ₂ : letI := A.hom.sectionsAlgebra W'; Γ(A.left, W') →ₐ[K] B),
      (letI := A.hom.sectionsAlgebra W'; ∀ j : Fin d, ‖ψ₁ (C'.evalHom (.X (.inl j)))‖ ≤ M ∧ ‖ψ₂ (C'.evalHom (.X (.inl j)))‖ ≤ M) →
      (letI := A.hom.sectionsAlgebra W'; ∀ k : Fin m', ‖ψ₁ (C'.evalHom (.X (.inr k)))‖ ≤ M ∧ ‖ψ₂ (C'.evalHom (.X (.inr k)))‖ ≤ M) →
      (letI := A.hom.sectionsAlgebra W'; ∀ j : Fin d, ‖ψ₁ (C'.evalHom (.X (.inl j))) - ψ₂ (C'.evalHom (.X (.inl j)))‖ ≤ ε_cl) →
      (letI := A.hom.sectionsAlgebra W'; ∀ k : Fin m', ‖ψ₁ (C'.evalHom (.X (.inr k))) - ψ₂ (C'.evalHom (.X (.inr k)))‖ ≤ ε_cl) →
        ∃ p : (letI := A.hom.sectionsAlgebra G.W₀; Γ(A.left, G.W₀) →ₐ[K] B), overPtOfAffine A hW' ψ₁ * (overPtOfAffine A hW' ψ₂)⁻¹ = G.pointOfAlgHom p ∧
          (letI := A.hom.sectionsAlgebra G.W₀; ∀ i : Fin g, ‖p (D.C.evalHom (.X (.inl i))) - algebraMap K B (G.eps (D.C.evalHom (.X (.inl i))))‖ ≤ r_in) ∧
          (letI := A.hom.sectionsAlgebra G.W₀; ∀ k : Fin D.m, ‖p (D.C.evalHom (.X (.inr k))) - algebraMap K B (G.eps (D.C.evalHom (.X (.inr k))))‖ ≤ δ_in) := by
  let := A.hom.sectionsAlgebra W'; let := A.hom.sectionsAlgebra G.W₀; let S' := Γ(A.left, W'); let R₀ := Γ(A.left, G.W₀)
  let j' : Over.mk (Spec.algebraMap K S') ⟶ A := Over.homMk hW'.fromSpec (A.hom.fromSpec_toSpec hW'); let divM : A ⊗ A ⟶ A := (𝟙 A ⊗ₘ ι[A]) ≫ μ[A]
  let μ_div : Spec (.of (S' ⊗[K] S')) ⟶ A.left := (pullbackSpecIso K S' S').inv ≫ (j' ⊗ₘ j').left ≫ divM.left
  have hμ_div_eval : ∀ {B : Type} [CommRing B] [Algebra K B] (ψ₁ ψ₂ : S' →ₐ[K] B),
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ ↦ Commute.all _ _)).toRingHom) ≫ μ_div = (overPtOfAffine A hW' ψ₁ * (overPtOfAffine A hW' ψ₂)⁻¹).left := fun ψ₁ ψ₂ ↦ by
    have h1 := congrArg (· ≫ divM.left) (specMap_lift_pullbackSpecIso₂ A hW' hW' ψ₁ ψ₂); rw [← Category.assoc, ← Over.comp_left] at h1
    have h2 : CartesianMonoidalCategory.lift (overPtOfAffine A hW' ψ₁) (overPtOfAffine A hW' ψ₂) ≫ divM = overPtOfAffine A hW' ψ₁ * (overPtOfAffine A hW' ψ₂)⁻¹ := by rw [Hom.mul_def, Hom.inv_def, ← Category.assoc]; congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h2] at h1; simpa only [μ_div, Category.assoc] using h1
  let lm : S' ⊗[K] S' →ₐ[K] S' := Algebra.TensorProduct.lmul' K
  have hspec_lm : Spec.map (CommRingCat.ofHom lm.toRingHom) ≫ μ_div = Spec.algebraMap K S' ≫ (MonObj.one (X := A)).left := by rw [show lm = Algebra.TensorProduct.lift (AlgHom.id K S') (AlgHom.id K S') (fun _ _ ↦ Commute.all _ _) from Algebra.TensorProduct.ext' fun _ _ ↦ by simp [lm], hμ_div_eval, mul_inv_cancel]; rfl
  obtain ⟨f, hfU, hf1⟩ := exists_basicOpen_le_and_map_eq_one lm.toRingHom (fun s ↦ ⟨s ⊗ₜ[K] 1, by simp [lm]⟩) (μ_div ⁻¹ᵁ G.W₀) fun y ↦ by
    change μ_div (Spec.map (CommRingCat.ofHom lm.toRingHom) y) ∈ G.W₀; rw [← Scheme.Hom.comp_apply, hspec_lm, Scheme.Hom.comp_apply, Subsingleton.elim (α := PrimeSpectrum K) (Spec.algebraMap K S' y) (IsLocalRing.closedPoint K)]; exact G.e0_mem_W₀
  have hf1' : lm f = 1 := hf1; let ι_f : Spec (.of (Localization.Away f)) ⟶ A.left := Spec.map (CommRingCat.ofHom (algebraMap (S' ⊗[K] S') (Localization.Away f))) ≫ μ_div
  have hι_over : ι_f ≫ A.hom = Spec.algebraMap K (Localization.Away f) := by
    have hj : ((j' ⊗ₘ j').left ≫ divM.left) ≫ A.hom = pullback.fst (Spec.algebraMap K S') (Spec.algebraMap K S') ≫ Spec.algebraMap K S' := by rw [← Over.comp_left, Over.w ((j' ⊗ₘ j') ≫ divM)]; rfl
    have hμ_over : μ_div ≫ A.hom = Spec.algebraMap K (S' ⊗[K] S') := by rw [show μ_div ≫ A.hom = (pullbackSpecIso K S' S').inv ≫ (((j' ⊗ₘ j').left ≫ divM.left) ≫ A.hom) by simp only [μ_div, Category.assoc], hj]; change (pullbackSpecIso K S' S').inv ≫ pullback.fst _ _ ≫ Spec.map _ = _; rw [pullbackSpecIso_inv_fst_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp only [ι_f, Category.assoc, hμ_over]; unfold Spec.algebraMap; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hι_range : Set.range ι_f ⊆ Set.range G.W₀_affine.fromSpec := by rintro _ ⟨x, rfl⟩; rw [G.W₀_affine.range_fromSpec]; exact hfU (by have hx : _ ∈ (Spec.map (CommRingCat.ofHom (algebraMap (S' ⊗[K] S') (Localization.Away f)))).opensRange := ⟨x, rfl⟩; rwa [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (S' ⊗[K] S')) f] at hx)
  obtain ⟨divAlg, hdivAlg⟩ := algHomOfRangeSubsetFromSpec' A G.W₀_affine ι_f hι_over hι_range; let lm_loc := liftAwayAlg lm f (hf1' ▸ isUnit_one)
  have hlm_divAlg : lm_loc.comp divAlg = (Algebra.ofId K S').comp G.eps := G.pointOfAlgHom_injective <| by
    rw [G.pointOfAlgHom_comp_eps]; ext1; change Spec.map (CommRingCat.ofHom (lm_loc.toRingHom.comp divAlg.toRingHom)) ≫ G.W₀_affine.fromSpec = _
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hdivAlg, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, liftAwayAlg_comp_ring, hspec_lm]; rfl
  have hker_bound (z : S' ⊗[K] S') : ∃ C ≥ 0, ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (ψ₁ ψ₂ : S' →ₐ[K] B),
      (∀ j, ‖ψ₁ (C'.evalHom (.X (.inl j)))‖ ≤ M ∧ ‖ψ₂ (C'.evalHom (.X (.inl j)))‖ ≤ M) → (∀ k, ‖ψ₁ (C'.evalHom (.X (.inr k)))‖ ≤ M ∧ ‖ψ₂ (C'.evalHom (.X (.inr k)))‖ ≤ M) →
      ∀ (ε : ℝ), 0 ≤ ε → (∀ j, ‖ψ₁ (C'.evalHom (.X (.inl j))) - ψ₂ (C'.evalHom (.X (.inl j)))‖ ≤ ε) → (∀ k, ‖ψ₁ (C'.evalHom (.X (.inr k))) - ψ₂ (C'.evalHom (.X (.inr k)))‖ ≤ ε) →
      ‖Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ ↦ Commute.all _ _) (z - lm z ⊗ₜ[K] 1)‖ ≤ C * ε := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨Px, rfl⟩ := C'.surj x; obtain ⟨Py, rfl⟩ := C'.surj y; obtain ⟨Cx, hCx, hbx⟩ := exists_aeval_bound Px hM; obtain ⟨Ly, hLy, hby⟩ := exists_aeval_sub_bound Py hM
      refine ⟨Cx * Ly, mul_nonneg hCx hLy, fun {B} _ _ _ _ _ ψ₁ ψ₂ hM₁ hM₂ ε hε hcl₁ hcl₂ ↦ ?_⟩
      rw [map_sub, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, mul_one, show lm (C'.evalHom Px ⊗ₜ[K] C'.evalHom Py) = C'.evalHom Px * C'.evalHom Py by simp [lm], map_mul, ← mul_sub]
      have hψx : ‖ψ₁ (C'.evalHom Px)‖ ≤ Cx := by rw [chartEval_eq_aeval]; exact hbx _ fun u ↦ by cases u with | inl j => exact (hM₁ j).1 | inr k => exact (hM₂ k).1
      have hψy : ‖ψ₂ (C'.evalHom Py) - ψ₁ (C'.evalHom Py)‖ ≤ Ly * ε := by rw [norm_sub_rev, chartEval_eq_aeval, chartEval_eq_aeval]; exact hby _ _ (fun u ↦ by cases u with | inl j => exact hM₁ j | inr k => exact hM₂ k) ε hε (fun u ↦ by cases u with | inl j => exact hcl₁ j | inr k => exact hcl₂ k)
      exact (norm_mul_le _ _).trans ((mul_le_mul hψx hψy (norm_nonneg _) hCx).trans_eq (by ring))
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨C₁, hC₁, hb₁⟩ := h₁; obtain ⟨C₂, hC₂, hb₂⟩ := h₂; refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun ψ₁ ψ₂ hM₁ hM₂ ε hε hcl₁ hcl₂ ↦ ?_⟩
      rw [show z₁ + z₂ - lm (z₁ + z₂) ⊗ₜ[K] (1 : S') = (z₁ - lm z₁ ⊗ₜ[K] 1) + (z₂ - lm z₂ ⊗ₜ[K] 1) by rw [map_add, TensorProduct.add_tmul]; abel, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hb₁ ψ₁ ψ₂ hM₁ hM₂ ε hε hcl₁ hcl₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)) ((hb₂ ψ₁ ψ₂ hM₁ hM₂ ε hε hcl₁ hcl₂).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)))
  have hgen (s : R₀) : ∃ (N_s : ℕ) (g_s : S' ⊗[K] S') (C_s : ℝ), 0 ≤ C_s ∧ divAlg s * algebraMap (S' ⊗[K] S') (Localization.Away f) f ^ N_s = algebraMap _ _ g_s ∧
      ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (ψ₁ ψ₂ : S' →ₐ[K] B),
        (∀ j, ‖ψ₁ (C'.evalHom (.X (.inl j)))‖ ≤ M ∧ ‖ψ₂ (C'.evalHom (.X (.inl j)))‖ ≤ M) → (∀ k, ‖ψ₁ (C'.evalHom (.X (.inr k)))‖ ≤ M ∧ ‖ψ₂ (C'.evalHom (.X (.inr k)))‖ ≤ M) →
        ∀ (ε : ℝ), 0 ≤ ε → (∀ j, ‖ψ₁ (C'.evalHom (.X (.inl j))) - ψ₂ (C'.evalHom (.X (.inl j)))‖ ≤ ε) → (∀ k, ‖ψ₁ (C'.evalHom (.X (.inr k))) - ψ₂ (C'.evalHom (.X (.inr k)))‖ ≤ ε) →
        ‖Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ ↦ Commute.all _ _) (g_s - algebraMap K _ (G.eps s) * f ^ N_s)‖ ≤ C_s * ε := by
    obtain ⟨N_s, g_s, hg_s⟩ := IsLocalization.Away.surj f (divAlg s)
    have hker_s : lm (g_s - algebraMap K (S' ⊗[K] S') (G.eps s) * f ^ N_s) = 0 := by
      have h1 := congrArg lm_loc hg_s; rw [map_mul, map_pow, show lm_loc (divAlg s) = algebraMap K S' (G.eps s) from AlgHom.congr_fun hlm_divAlg s] at h1
      dsimp only [lm_loc] at h1; simp only [liftAwayAlg_apply, hf1', one_pow, mul_one] at h1; rw [map_sub, map_mul, map_pow, lm.commutes, hf1', one_pow, mul_one, ← h1]; simp
    obtain ⟨C_s, hCs_nn, hCs⟩ := hker_bound (g_s - algebraMap K _ (G.eps s) * f ^ N_s)
    exact ⟨N_s, g_s, C_s, hCs_nn, hg_s, fun ψ₁ ψ₂ hM₁ hM₂ ε hε hcl₁ hcl₂ ↦ by rw [show g_s - algebraMap K _ (G.eps s) * f ^ N_s = (g_s - algebraMap K _ (G.eps s) * f ^ N_s) - lm (g_s - algebraMap K _ (G.eps s) * f ^ N_s) ⊗ₜ[K] 1 by rw [hker_s, TensorProduct.zero_tmul, sub_zero]]; exact hCs ψ₁ ψ₂ hM₁ hM₂ ε hε hcl₁ hcl₂⟩
  obtain ⟨Cf, hCf_nn, hCf⟩ := hker_bound (f - 1); choose Nx gx Cx hCx_nn hgx_eq hCx using fun i : Fin g ↦ hgen (D.C.evalHom (.X (.inl i))); choose Nz gz Cz hCz_nn hgz_eq hCz using fun k : Fin D.m ↦ hgen (D.C.evalHom (.X (.inr k)))
  let Ctot : ℝ := Cf + (∑ i : Fin g, Cx i) + ∑ k : Fin D.m, Cz k; have hSx : 0 ≤ ∑ i : Fin g, Cx i := Finset.sum_nonneg fun i _ ↦ hCx_nn i; have hSz : 0 ≤ ∑ k : Fin D.m, Cz k := Finset.sum_nonneg fun k _ ↦ hCz_nn k
  have hCtot_nn : 0 ≤ Ctot := add_nonneg (add_nonneg hCf_nn hSx) hSz; let t0 : ℝ := min (1 / 2) (min r_in δ_in); have ht0_pos : 0 < t0 := lt_min (by norm_num) (lt_min hr_in hδ_in); let ε_cl : ℝ := t0 / (Ctot + 1)
  refine ⟨ε_cl, div_pos ht0_pos (by linarith), fun B _ _ _ _ _ ψ₁ ψ₂ hM₁ hM₂ hcl₁ hcl₂ ↦ ?_⟩; let pq := Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ ↦ Commute.all _ _)
  have hfq_lt : ‖pq f - 1‖ < 1 := by
    have hf0 : lm (f - 1) = 0 := by rw [map_sub, map_one, hf1', sub_self]
    rw [show pq f - 1 = pq ((f - 1) - lm (f - 1) ⊗ₜ[K] 1) by simp [hf0]]
    exact (hCf ψ₁ ψ₂ hM₁ hM₂ ε_cl (div_pos ht0_pos (by linarith)).le hcl₁ hcl₂).trans_lt <| (mul_div_add_one_le hCtot_nn (by dsimp only [Ctot]; linarith) ht0_pos.le).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  obtain ⟨hu_f, -⟩ := exists_inv_norm_le_one_of_norm_sub_one_lt hfq_lt; let pq_loc := liftAwayAlg pq f hu_f
  have hcoord (s : R₀) (Ns : ℕ) (gs : S' ⊗[K] S') (Cs : ℝ) (hgs : divAlg s * algebraMap (S' ⊗[K] S') (Localization.Away f) f ^ Ns = algebraMap _ _ gs)
      (hbd : ‖pq (gs - algebraMap K _ (G.eps s) * f ^ Ns)‖ ≤ Cs * ε_cl) (hCs_le : Cs ≤ Ctot) : ‖pq_loc (divAlg s) - algebraMap K B (G.eps s)‖ ≤ t0 := by
    refine (norm_liftAway_sub_le pq f hfq_lt hu_f hgs _).trans ?_; rw [show pq gs - algebraMap K B (G.eps s) * pq f ^ Ns = pq (gs - algebraMap K _ (G.eps s) * f ^ Ns) by rw [map_sub, map_mul, map_pow, pq.commutes]]; exact hbd.trans (mul_div_add_one_le hCtot_nn hCs_le ht0_pos.le)
  refine ⟨pq_loc.comp divAlg, ?_,
    fun i ↦ (hcoord _ (Nx i) (gx i) (Cx i) (hgx_eq i) (hCx i ψ₁ ψ₂ hM₁ hM₂ ε_cl (div_pos ht0_pos (by linarith)).le hcl₁ hcl₂) (by dsimp only [Ctot]; linarith [Finset.single_le_sum (fun l _ ↦ hCx_nn l) (Finset.mem_univ i)])).trans ((min_le_right _ _).trans (min_le_left _ _)),
    fun k ↦ (hcoord _ (Nz k) (gz k) (Cz k) (hgz_eq k) (hCz k ψ₁ ψ₂ hM₁ hM₂ ε_cl (div_pos ht0_pos (by linarith)).le hcl₁ hcl₂) (by dsimp only [Ctot]; linarith [Finset.single_le_sum (fun l _ ↦ hCz_nn l) (Finset.mem_univ k)])).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  ext1; rw [← hμ_div_eval ψ₁ ψ₂]; change Spec.map (CommRingCat.ofHom pq.toRingHom) ≫ μ_div = Spec.map (CommRingCat.ofHom (pq_loc.toRingHom.comp divAlg.toRingHom)) ≫ G.W₀_affine.fromSpec
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hdivAlg]; dsimp only [ι_f]; rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, liftAwayAlg_comp_ring]

end MainTheorems
end Lib.AlgebraicGeometry.Degeneration
