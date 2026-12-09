module
public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Serre
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
/-!
# Untruncated Euler Characteristic and Hilbert Polynomials on Projective Space
Defines `eulerChar` on qcqs `K`-schemes and proves Hilbert polynomial existence on `ℙ^N_K`.
-/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory BraidedCategory Topology TopologicalSpace Order TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
namespace Lib.AlgebraicGeometry.AbelianVariety
/-! ### 1. Untruncated Euler characteristic -/
section EulerChar
variable (K : Type) [Field K] (X : Scheme.{0}) [X.Over (Spec (.of K))] [CompactSpace X] [QuasiSeparatedSpace X]
/-- Untruncated Euler characteristic `χ(X, M)` of a sheaf of modules on a qcqs `K`-scheme. -/
def eulerChar (M : X.Modules) : ℤ := Scheme.Modules.eulerCharBelow K X M (Classical.choose (Scheme.Modules.exists_subsingleton_cohomology X))
variable {K X}
omit [CompactSpace X] [QuasiSeparatedSpace X] in
private lemma eulerCharBelow_eq_of_subsingleton {M : X.Modules} {a b : ℕ} (hab : a ≤ b) (h : ∀ q, a ≤ q → q < b → Subsingleton (Scheme.Modules.Cohomology M q)) :
    Scheme.Modules.eulerCharBelow K X M a = Scheme.Modules.eulerCharBelow K X M b := by
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | _
    · rfl
    · have := h b (by omega) (Nat.lt_succ_self b); rw [Scheme.Modules.eulerCharBelow_succ, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, add_zero]; exact ih (by omega) fun q hqa hqb ↦ h q hqa (hqb.trans (Nat.lt_succ_self b))
variable (K X)
/-- `eulerChar K X M` agrees with `eulerCharBelow K X M n` above any vanishing bound `n`. -/
theorem eulerChar_eq_eulerCharBelow_of_ge (M : X.Modules) [M.IsQuasicoherent] {n : ℕ} (hn : ∀ q ≥ n, Subsingleton (Scheme.Modules.Cohomology M q)) :
    eulerChar K X M = Scheme.Modules.eulerCharBelow K X M n :=
  let N₀ := Classical.choose (Scheme.Modules.exists_subsingleton_cohomology X)
  (eulerCharBelow_eq_of_subsingleton (le_max_right n N₀) fun q hq _ ↦ Classical.choose_spec (Scheme.Modules.exists_subsingleton_cohomology X) M q hq).trans (eulerCharBelow_eq_of_subsingleton (le_max_left n N₀) fun q hq _ ↦ hn q hq).symm
/-- Additivity of `eulerChar` on short exact sequences of quasi-coherent sheaves. -/
theorem eulerChar_eq_add {S : ShortComplex X.Modules} (hS : S.ShortExact) [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    [∀ i, FiniteDimensional K (Scheme.Modules.Cohomology S.X₁ i)] [∀ i, FiniteDimensional K (Scheme.Modules.Cohomology S.X₂ i)] :
    eulerChar K X S.X₂ = eulerChar K X S.X₁ + eulerChar K X S.X₃ :=
  Scheme.Modules.eulerCharBelow_eq_add K hS _ (fun _ _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) ((Classical.choose_spec (Scheme.Modules.exists_subsingleton_cohomology X) S.X₁) _ le_rfl)
/-- `eulerChar` is invariant under isomorphism of sheaves of modules. -/
theorem eulerChar_iso {M M' : X.Modules} (e : M ≅ M') : eulerChar K X M = eulerChar K X M' := Scheme.Modules.eulerCharBelow_congr K e _
/-- `eulerChar` is preserved by pushforward along an affine morphism over `Spec K`. -/
theorem eulerChar_pushforward_of_isAffineHom {Y : Scheme.{0}} [Y.Over (Spec (.of K))] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (f : X ⟶ Y) [f.IsOver (Spec (.of K))] [IsAffineHom f] (M : X.Modules) [M.IsQuasicoherent] : eulerChar K Y ((Scheme.Modules.pushforward f).obj M) = eulerChar K X M := by
  let N := max (Classical.choose (Scheme.Modules.exists_subsingleton_cohomology X)) (Classical.choose (Scheme.Modules.exists_subsingleton_cohomology Y))
  rw [eulerChar_eq_eulerCharBelow_of_ge K Y _ fun q hq ↦ Classical.choose_spec (Scheme.Modules.exists_subsingleton_cohomology Y) _ q (le_trans (le_max_right _ _) hq),
    eulerChar_eq_eulerCharBelow_of_ge K X M fun q hq ↦ Classical.choose_spec (Scheme.Modules.exists_subsingleton_cohomology X) M q (le_trans (le_max_left _ _) hq)]
  exact Scheme.Hom.eulerCharBelow_pushforward_of_isAffineHom f K M N
end EulerChar

/-! ### 2. Polynomial discrete antidifferentiation and degree comparison -/
section PolynomialLemmas
open Polynomial
private lemma const_of_sub_eq_zero (f : ℤ → ℚ) (hf : ∀ n : ℤ, f n - f (n - 1) = 0) (n : ℤ) : f n = f 0 := by
  induction n using Int.induction_on with | zero => rfl | succ m hm => have := hf ((m : ℤ) + 1); simp only [add_sub_cancel_right] at this; linarith | pred m hm => have := hf (-(m : ℤ)); linarith
private lemma X_pow_sub_X_sub_one_pow (k : ℕ) : (X ^ (k + 1) - (X - C 1 : Polynomial ℚ) ^ (k + 1)).natDegree = k ∧ (X ^ (k + 1) - (X - C 1 : Polynomial ℚ) ^ (k + 1)).leadingCoeff = (k + 1 : ℚ) := by
  have hsub : (X ^ (k + 1) - (X - C 1 : Polynomial ℚ) ^ (k + 1)) = ∑ i ∈ Finset.range (k + 1), X ^ i * (X - C 1 : Polynomial ℚ) ^ (k - i) := (by have h := (Commute.all (X : Polynomial ℚ) (X - C 1)).geom_sum₂_mul (k + 1); rw [C_1, sub_sub_cancel, mul_one] at h; exact h.symm)
  have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) : (X ^ i * (X - C 1 : Polynomial ℚ) ^ (k - i)).natDegree = k ∧ (X ^ i * (X - C 1 : Polynomial ℚ) ^ (k - i)).coeff k = 1 := by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); have hm : ((X - C 1 : Polynomial ℚ) ^ (k - i)).Monic := (monic_X_sub_C 1).pow _
    have hd : (X ^ i * (X - C 1 : Polynomial ℚ) ^ (k - i)).natDegree = k := (by rw [natDegree_mul (monic_X_pow i).ne_zero hm.ne_zero, natDegree_X_pow, (monic_X_sub_C (1 : ℚ)).natDegree_pow, natDegree_X_sub_C, mul_one]; omega)
    have hl := ((monic_X_pow i).mul hm).leadingCoeff; rw [leadingCoeff, hd] at hl; exact ⟨hd, hl⟩
  rw [hsub]; have hdeg := natDegree_sum_le_of_forall_le (Finset.range (k + 1)) _ fun i hi ↦ (hterm i hi).1.le
  have hcoeff : (∑ i ∈ Finset.range (k + 1), X ^ i * (X - C 1 : Polynomial ℚ) ^ (k - i)).coeff k = (k + 1 : ℚ) := (by change (lcoeff ℚ k) _ = _; rw [map_sum]; simp_rw [lcoeff_apply]; rw [Finset.sum_congr rfl fun i hi ↦ (hterm i hi).2]; simp)
  have hdeg_eq := le_antisymm hdeg (le_natDegree_of_ne_zero (by rw [hcoeff]; positivity)); exact ⟨hdeg_eq, by rw [leadingCoeff, hdeg_eq, hcoeff]⟩
private lemma exists_poly_of_sub_eq (f : ℤ → ℚ) (R : Polynomial ℚ) (hf : ∀ n : ℤ, f n - f (n - 1) = R.eval (n : ℚ)) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ R.natDegree + 1 ∧ (R ≠ 0 → P.natDegree = R.natDegree + 1 ∧ P.leadingCoeff = R.leadingCoeff / (R.natDegree + 1 : ℚ)) ∧ ∀ n : ℤ, f n = P.eval (n : ℚ) := by
  induction hn : R.natDegree using Nat.strong_induction_on generalizing R f with
  | ind k ih =>
    rcases eq_or_ne R 0 with rfl | hR; · exact ⟨C (f 0), by simp, fun h ↦ absurd rfl h, fun n ↦ by simp [const_of_sub_eq_zero f (fun m ↦ by simpa using hf m) n]⟩
    let c : ℚ := R.leadingCoeff / (k + 1 : ℚ); have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hR) (by positivity); let P₁ : Polynomial ℚ := C c * X ^ (k + 1)
    have hP₁ : P₁.natDegree = k + 1 := (by simp [P₁, hc]); obtain ⟨hd_sub, hl_sub⟩ := X_pow_sub_X_sub_one_pow k
    have hc_sub : (P₁ - P₁.comp (X - C 1)).natDegree = k ∧ (P₁ - P₁.comp (X - C 1)).leadingCoeff = R.leadingCoeff := by
      rw [show P₁ - P₁.comp (X - C 1) = C c * (X ^ (k + 1) - (X - C 1 : Polynomial ℚ) ^ (k + 1)) by simp [P₁, mul_sub], natDegree_C_mul hc, hd_sub, leadingCoeff_mul, leadingCoeff_C, hl_sub]; exact ⟨rfl, by dsimp [c]; field_simp⟩
    let R' := R - (P₁ - P₁.comp (X - C 1)); let f' : ℤ → ℚ := fun n ↦ f n - P₁.eval (n : ℚ); have hf' (n : ℤ) : f' n - f' (n - 1) = R'.eval (n : ℚ) := (by have := hf n; simp only [f', R', eval_sub, eval_comp, eval_X, eval_C]; push_cast; linarith)
    rcases eq_or_ne R' 0 with h0 | hne
    · have hC : (C (f' 0)).degree < P₁.degree := degree_lt_degree (by simp [hP₁])
      refine ⟨P₁ + C (f' 0), (natDegree_add_le _ _).trans (by simp [hP₁]), fun _ ↦ ⟨(natDegree_add_eq_left_of_degree_lt hC).trans hP₁, by rw [leadingCoeff_add_of_degree_lt' hC]; simp [P₁, c]⟩, fun n ↦ by simp only [eval_add, eval_C, ← const_of_sub_eq_zero f' (fun m ↦ by simpa [h0] using hf' m) n, f']; ring⟩
    have hlt : R'.natDegree < k := Nat.lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le hn.le hc_sub.1.le)) fun heq ↦ by
      have hck : R'.coeff k = 0 := (by rw [coeff_sub, ← hn, coeff_natDegree, hn, ← hc_sub.1, coeff_natDegree, hc_sub.2, sub_self]); rw [← heq, coeff_natDegree] at hck; exact leadingCoeff_ne_zero.mpr hne hck
    obtain ⟨P₂, hP₂deg, _, hP₂⟩ := ih R'.natDegree hlt f' R' hf' rfl; have hlt_deg : P₂.degree < P₁.degree := degree_lt_degree (by rw [hP₁]; omega)
    exact ⟨P₁ + P₂, (natDegree_add_le _ _).trans (max_le hP₁.le (by omega)), fun _ ↦ ⟨(natDegree_add_eq_left_of_degree_lt hlt_deg).trans hP₁, by rw [leadingCoeff_add_of_degree_lt' hlt_deg]; simp [P₁, c]⟩, fun n ↦ by simp only [eval_add, ← hP₂ n, f']; ring⟩
private lemma natDegree_eq_and_pos_leadingCoeff_of_le_eval {P Q : Polynomial ℚ} {g : ℕ} (hP : P.natDegree ≤ g) (hQ : Q.natDegree = g) (hQpos : 0 < Q.leadingCoeff)
    (hle : ∃ m₀ : ℤ, ∀ n ≥ m₀, Q.eval (n : ℚ) ≤ P.eval (n : ℚ)) : P.natDegree = g ∧ 0 < P.leadingCoeff := by
  have hcoeff : Q.coeff g ≤ P.coeff g := by
    by_contra! hlt; let D := Q - P; have hDc : D.coeff g = Q.coeff g - P.coeff g := coeff_sub _ _ _
    have hDd : D.natDegree = g := le_antisymm ((natDegree_sub_le _ _).trans (max_le hQ.le hP)) (le_natDegree_of_ne_zero (by rw [hDc]; linarith)); have hDl : 0 < D.leadingCoeff := (by rw [leadingCoeff, hDd, hDc]; linarith)
    obtain ⟨m₀, hm₀⟩ := hle; let d := D.natDegree; let M := ∑ i ∈ Finset.range d, |D.coeff i|; let n : ℤ := max (max 1 m₀) (⌈M / D.leadingCoeff⌉ + 1); have hn1 : (1 : ℚ) ≤ n := (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _))
    have hn2 : M < D.leadingCoeff * n := (div_lt_iff₀ hDl).mp (lt_of_lt_of_le (show M / D.leadingCoeff < ((⌈M / D.leadingCoeff⌉ + 1 : ℤ) : ℚ) by rw [Int.cast_add, Int.cast_one]; exact lt_of_le_of_lt (Int.le_ceil _) (lt_add_one _)) (by exact_mod_cast le_max_right (max 1 m₀) _)) |>.trans_eq (mul_comm _ _)
    have hval : 0 < D.eval (n : ℚ) := by
      rw [eval_eq_sum_range, Finset.sum_range_succ]; rcases eq_or_ne d 0 with hd0 | hd0; · simpa [d, hd0] using (by simpa [leadingCoeff, d, hd0] using hDl : 0 < D.coeff 0)
      have hbd : |∑ i ∈ Finset.range d, D.coeff i * (n : ℚ) ^ i| ≤ M * (n : ℚ) ^ (d - 1) := (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi ↦ (by rw [abs_mul, abs_of_nonneg (pow_nonneg (le_trans (by positivity) hn1) _)]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))) (abs_nonneg _))).trans_eq (Finset.sum_mul _ _ _).symm)
      have hpos : M * (n : ℚ) ^ (d - 1) < D.coeff d * (n : ℚ) ^ d := (by rw [show D.coeff d * (n : ℚ) ^ d = (D.leadingCoeff * n) * (n : ℚ) ^ (d - 1) by rw [← coeff_natDegree, mul_assoc, ← pow_succ']; congr 2; omega]; exact mul_lt_mul_of_pos_right hn2 (pow_pos (by linarith) _))
      linarith [neg_le_abs (∑ i ∈ Finset.range d, D.coeff i * (n : ℚ) ^ i)]
    have := hm₀ n (le_trans (le_max_right _ _) (le_max_left _ _)); simp only [D, eval_sub] at hval; linarith
  have hPc : 0 < P.coeff g := lt_of_lt_of_le (by rw [← hQ]; exact hQpos) hcoeff; have hPd : P.natDegree = g := le_antisymm hP (le_natDegree_of_ne_zero hPc.ne'); exact ⟨hPd, by rw [leadingCoeff, hPd]; exact hPc⟩
end PolynomialLemmas
/-! ### 3. Linear forms and hyperplane section exact sequences on `ℙ^N_K` -/
section ProjectiveSpace
private abbrev Vec (N : ℕ) (K : Type) := Fin (N + 1) → K
private abbrev 𝒜_of (K : Type) [Field K] (N : ℕ) := homogeneousSubmodule K (Vec N K)
private abbrev ProjSym (K : Type) [Field K] (N : ℕ) : Scheme.{0} := Proj (𝒜_of K N)
private abbrev stdι {K : Type} [Field K] {N : ℕ} (v : Vec N K) := _root_.SymmetricAlgebra.ι K (Vec N K) v
private lemma iSup_std_basicOpen (K : Type) [Field K] (N : ℕ) : ⨆ j : Fin (N + 1), Proj.basicOpen (𝒜_of K N) (stdι (Pi.single j 1)) = ⊤ :=
  iSup_basicOpen_ι_eq_top K (Vec N K) (fun j ↦ Pi.single j 1) (by rw [← (Pi.basisFun K (Fin (N + 1))).span_eq]; congr 1; ext j; simp [Pi.basisFun_apply])
private lemma exists_mem_std_basicOpen {K : Type} [Field K] {N : ℕ} (x : ProjSym K N) : ∃ j : Fin (N + 1), x ∈ Proj.basicOpen (𝒜_of K N) (stdι (Pi.single j 1)) :=
  TopologicalSpace.Opens.mem_iSup.mp (by rw [iSup_std_basicOpen K N]; trivial)
private lemma nonvanishing_std {K : Type} [Field K] {N : ℕ} (v : Vec N K) :
    (Proj.twistingSheaf (𝒜_of K N) 1).nonvanishingLocus (Proj.toTwistingSheaf (𝒜_of K N) Nat.cast_one ⊤ ⟨stdι v, ι_mem_homogeneousSubmodule K _ _⟩) = Proj.basicOpen (𝒜_of K N) (stdι v) :=
  Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (_root_.SymmetricAlgebra.ι K _) (ι_mem_homogeneousSubmodule K _) (iSup_basicOpen_ι_eq_top K _ id (by simp)) 1 ⟨stdι v, ι_mem_homogeneousSubmodule K _ _⟩
private lemma exists_notMem_of_finite_subspace {K V ι : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V] (s : Finset ι) (W : ι → Submodule K V) (hW : ∀ i ∈ s, W i ≠ ⊤) : ∃ v : V, ∀ i ∈ s, v ∉ W i := by
  classical
  induction s using Finset.induction_on with | empty => exact ⟨0, by simp⟩ | insert a s _ ih =>
    obtain ⟨v, hv⟩ := ih fun i hi ↦ hW i (Finset.mem_insert_of_mem hi); by_cases hva : v ∉ W a; · exact ⟨v, fun i hi ↦ (Finset.mem_insert.mp hi).elim (· ▸ hva) (hv i)⟩
    rw [not_not] at hva; obtain ⟨u, hu⟩ : ∃ u : V, u ∉ W a := (by by_contra! hall; exact hW a (Finset.mem_insert_self a s) (eq_top_iff.mpr fun x _ ↦ hall x))
    have hbad (i : ι) (hi : i ∈ s) : ∃ c₀ : K, ∀ c : K, c • v + u ∈ W i → c = c₀ :=
      if hex : ∃ c₀ : K, c₀ • v + u ∈ W i then let ⟨c₀, hc₀⟩ := hex; ⟨c₀, fun c hc ↦ by_contra fun hne ↦ by have h1 : (c - c₀) • v ∈ W i := (by simpa [sub_smul, add_sub_add_right_eq_sub] using (W i).sub_mem hc hc₀); exact hv i hi (by simpa [sub_ne_zero.mpr hne] using (W i).smul_mem (c - c₀)⁻¹ h1)⟩
      else ⟨0, fun c hc ↦ absurd hc (by push Not at hex; exact hex c)⟩
    choose c₀ hc₀ using fun i : s ↦ hbad i.val i.property; obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image c₀)
    refine ⟨c • v + u, fun i hi ↦ (Finset.mem_insert.mp hi).elim ?_ fun hi hmem ↦ hc (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, (hc₀ ⟨i, hi⟩ c hmem).symm⟩)⟩; rintro rfl hmem; exact hu (by simpa using (W i).sub_mem hmem ((W i).smul_mem c hva))
private lemma isIso_app_of_restrict {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N) {U : X.Opens} [IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ)] {V : X.Opens} (hVU : V ≤ U) : IsIso (φ.app V) :=
  have hV : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := (by rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hVU])
  have : IsIso ((M.restrictAppIso U.ι (U.ι ⁻¹ᵁ V)).hom ≫ φ.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ V))) := (by rw [← Scheme.Modules.restrictFunctor_map_app_restrictAppIso_hom U.ι φ (U.ι ⁻¹ᵁ V)]; infer_instance)
  hV ▸ IsIso.of_isIso_comp_left (M.restrictAppIso U.ι (U.ι ⁻¹ᵁ V)).hom _
private lemma subsingleton_stalk_of_restrict_iso {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N) {U : X.Opens} [IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ)] {x : X} (hx : x ∈ U) (hN : Subsingleton (N.presheaf.stalk x)) : Subsingleton (M.presheaf.stalk x) :=
  subsingleton_of_forall_eq 0 fun g ↦ by
    obtain ⟨W₁, hxW₁, m₁, rfl⟩ := M.presheaf.exists_germ_eq g; let W := W₁ ⊓ U; have hxW : x ∈ W := ⟨hxW₁, hx⟩; let m := M.presheaf.map (homOfLE (inf_le_left : W ≤ W₁)).op m₁
    rw [← M.presheaf.germ_res_apply (homOfLE inf_le_left) x hxW m₁]; obtain ⟨V, hxV, j₁, j₂, hj⟩ := N.presheaf.germ_eq x hxW hxW (φ.app W m) 0 ((Subsingleton.elim _ _).trans (map_zero _).symm)
    rw [Subsingleton.elim j₂ j₁, map_zero] at hj; have : IsIso (φ.app V) := isIso_app_of_restrict φ (j₁.le.trans inf_le_right); rw [← M.presheaf.germ_res_apply j₁ x hxV m, (ConcreteCategory.bijective_of_isIso (φ.app V)).1 (((φ.mapPresheaf.naturality_apply j₁.op m).trans hj).trans (map_zero _).symm), map_zero]
private lemma subsingleton_stalk_kernel_of_restrict_isIso {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N) {U : X.Opens} [IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ)] {x : X} (hx : x ∈ U) : Subsingleton ((kernel φ).presheaf.stalk x) :=
  subsingleton_of_forall_eq 0 fun g ↦ by
    obtain ⟨W₁, hxW₁, k₁, rfl⟩ := (kernel φ).presheaf.exists_germ_eq g; let W := W₁ ⊓ U; have hxW : x ∈ W := ⟨hxW₁, hx⟩; let k := (kernel φ).presheaf.map (homOfLE (inf_le_left : W ≤ W₁)).op k₁
    rw [← (kernel φ).presheaf.germ_res_apply (homOfLE inf_le_left) x hxW k₁]; have : IsIso (φ.app W) := isIso_app_of_restrict φ inf_le_right
    have hk0 : (kernel.ι φ).app W k = 0 := (ConcreteCategory.bijective_of_isIso (φ.app W)).1 (by rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, kernel.condition]; exact (map_zero _).symm)
    exact (congrArg ((kernel φ).presheaf.germ W x hxW) (((ModuleCat.mono_iff_injective ((Scheme.Modules.sectionsFunctor W).map (kernel.ι φ))).mp inferInstance) (hk0.trans (map_zero _).symm))).trans (map_zero _)
private lemma subsingleton_stalk_cokernel_of_restrict_isIso {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N) {U : X.Opens} [IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ)] {x : X} (hx : x ∈ U) : Subsingleton ((cokernel φ).presheaf.stalk x) :=
  Scheme.Modules.Hom.subsingleton_stalk_cokernel_of_surjective_app φ hx fun _ hVU ↦ haveI := isIso_app_of_restrict φ hVU; (ConcreteCategory.bijective_of_isIso (φ.app _)).2
private lemma isZero_of_forall_subsingleton_stalk {X : Scheme.{0}} (M : X.Modules) (hM : ∀ x : X, Subsingleton (M.presheaf.stalk x)) : IsZero M :=
  (IsZero.iff_id_eq_zero M).mpr (Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ TopCat.Presheaf.section_ext (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) U s 0 fun x _ ↦ let _ := hM x; Subsingleton.elim _ _)
private lemma subsingleton_stalk_kernel_of_subsingleton {X : Scheme.{0}} {K' M : X.Modules} (ι : K' ⟶ M) [Mono ι] {x : X} (hM : Subsingleton (M.presheaf.stalk x)) : Subsingleton (K'.presheaf.stalk x) :=
  subsingleton_of_forall_eq 0 fun g ↦ by
    obtain ⟨W, hxW, s, rfl⟩ := K'.presheaf.exists_germ_eq g; obtain ⟨V, hxV, j₁, j₂, hj⟩ := M.presheaf.germ_eq x hxW hxW (ι.app W s) 0 ((Subsingleton.elim _ _).trans (map_zero _).symm)
    rw [Subsingleton.elim j₂ j₁, map_zero] at hj; have hinj : Function.Injective (ι.app V) := (ModuleCat.mono_iff_injective ((Scheme.Modules.sectionsFunctor V).map ι)).mp inferInstance
    rw [← K'.presheaf.germ_res_apply j₁ x hxV s, hinj (((ι.mapPresheaf.naturality_apply j₁.op s).trans hj).trans (map_zero _).symm), map_zero]
private lemma subsingleton_stalk_cokernel_of_subsingleton {X : Scheme.{0}} {N Q' : X.Modules} (π : N ⟶ Q') [Epi π] {x : X} (_hN : Subsingleton (N.presheaf.stalk x)) : Subsingleton (Q'.presheaf.stalk x) :=
  ⟨fun a b ↦ by obtain ⟨a', rfl⟩ := Scheme.Modules.Hom.stalkₗ_surjective_of_epi π x a; obtain ⟨b', rfl⟩ := Scheme.Modules.Hom.stalkₗ_surjective_of_epi π x b; rw [Subsingleton.elim a' b']⟩
private lemma subsingleton_stalk_pushforward_of_notMem_range {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i] {y : Y} (hy : y ∉ Set.range i.base) : Subsingleton (((Scheme.Modules.pushforward i).obj (𝟙_ X.Modules)).presheaf.stalk y) :=
  subsingleton_of_forall_eq 0 fun g ↦ by
    let V' : Y.Opens := ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩; obtain ⟨W₁, hyW₁, m₁, rfl⟩ := ((Scheme.Modules.pushforward i).obj (𝟙_ X.Modules)).presheaf.exists_germ_eq g
    rw [← ((Scheme.Modules.pushforward i).obj (𝟙_ X.Modules)).presheaf.germ_res_apply (homOfLE (inf_le_left : W₁ ⊓ V' ≤ W₁)) y ⟨hyW₁, hy⟩ m₁]
    have hm0 : ((Scheme.Modules.pushforward i).obj (𝟙_ X.Modules)).presheaf.map (homOfLE (inf_le_left : W₁ ⊓ V' ≤ W₁)).op m₁ = 0 := Scheme.Modules.section_ext_of_isEmpty (M := 𝟙_ X.Modules) (hU := ⟨fun ⟨w, hw⟩ ↦ hw.2 ⟨w, rfl⟩⟩) _ 0; rw [hm0, map_zero]
section TwistMul
private def twistMulUnitHom {K : Type} [Field K] {N : ℕ} (s : Γ(Proj.twistingSheaf (𝒜_of K N) 1, ⊤)) : Proj.twistingSheaf (𝒜_of K N) (-1) ⟶ 𝟙_ (ProjSym K N).Modules :=
  (ρ_ _).inv ≫ (Proj.twistingSheaf _ (-1) ◁ ((Proj.twistingSheaf _ 1).unitHomEquivTop.symm s)) ≫
    (Proj.twistingSheaf.tensorObjIso (_root_.SymmetricAlgebra.ι K (Vec N K)) (ι_mem_homogeneousSubmodule K _) (iSup_basicOpen_ι_eq_top K _ id (by simp)) (-1) 1).hom ≫
    (eqToIso (congrArg (Proj.twistingSheaf _) (neg_add_cancel 1)) ≪≫ (Proj.unitIsoTwistingSheafZero (𝒜_of K N)).symm).hom
private def twistMulHom {K : Type} [Field K] {N : ℕ} (F : (ProjSym K N).Modules) (s : Γ(Proj.twistingSheaf (𝒜_of K N) 1, ⊤)) : F ⊗ Proj.twistingSheaf (𝒜_of K N) (-1) ⟶ F := (F ◁ twistMulUnitHom s) ≫ (ρ_ F).hom
private lemma isIso_restrictFunctor_twistMulHom {K : Type} [Field K] {N : ℕ} (F : (ProjSym K N).Modules) (v : Vec N K) :
    IsIso ((Scheme.Modules.restrictFunctor (Proj.basicOpen (𝒜_of K N) (stdι v)).ι).map (twistMulHom F (Proj.toTwistingSheaf (𝒜_of K N) Nat.cast_one ⊤ ⟨stdι v, ι_mem_homogeneousSubmodule K _ _⟩))) := by
  let s := Proj.toTwistingSheaf (𝒜_of K N) Nat.cast_one ⊤ ⟨stdι v, ι_mem_homogeneousSubmodule K _ _⟩; let U := Proj.basicOpen (𝒜_of K N) (stdι v); let R := Scheme.Modules.restrictFunctor U.ι
  let σ : 𝟙_ (ProjSym K N).Modules ⟶ Proj.twistingSheaf (𝒜_of K N) 1 := (Proj.twistingSheaf (𝒜_of K N) 1).unitHomEquivTop.symm s
  have hσ_iso : IsIso (R.map σ) := Scheme.Modules.isIso_restrictFunctor_map_of_isIso_app σ U fun W hWU ↦ by
    rw [ConcreteCategory.isIso_iff_bijective]; have hbij := (Scheme.Modules.le_nonvanishingLocus_iff s (homOfLE le_top : U ⟶ ⊤)).mp (nonvanishing_std (K := K) v).ge W (homOfLE hWU)
    rw [show homOfLE hWU ≫ homOfLE le_top = W.leTop from Subsingleton.elim _ _] at hbij; exact (funext fun r ↦ (Proj.twistingSheaf (𝒜_of K N) 1).unitHomEquivTop_symm_val_app s W r : ⇑(σ.app W) = _) ▸ hbij
  have hwhisk {A B C : (ProjSym K N).Modules} (g : B ⟶ C) [IsIso (R.map g)] : IsIso (R.map (A ◁ g)) := by
    have hnat := Functor.LaxMonoidal.μ_natural R (𝟙 A) g; simp only [CategoryTheory.Functor.map_id, id_tensorHom] at hnat
    have : IsIso (Functor.LaxMonoidal.μ R A B ≫ R.map (A ◁ g)) := (by rw [← hnat]; infer_instance); exact IsIso.of_isIso_comp_left (Functor.LaxMonoidal.μ R A B) (R.map (A ◁ g))
  have hμ : IsIso (R.map (twistMulUnitHom s)) := by dsimp [twistMulUnitHom]; rw [R.map_comp, R.map_comp, R.map_comp]; have : IsIso (R.map (Proj.twistingSheaf (𝒜_of K N) (-1) ◁ σ)) := hwhisk σ; infer_instance
  dsimp [twistMulHom]; rw [R.map_comp]; have : IsIso (R.map (F ◁ twistMulUnitHom s)) := hwhisk (twistMulUnitHom s); infer_instance
private lemma subsingleton_stalk_tensor_twistingSheaf_neg_one {K : Type} [Field K] {N : ℕ} (F : (ProjSym K N).Modules) {x : ProjSym K N} (hx : Subsingleton (F.presheaf.stalk x)) : Subsingleton ((F ⊗ Proj.twistingSheaf (𝒜_of K N) (-1)).presheaf.stalk x) := by
  obtain ⟨i, hxi⟩ := exists_mem_std_basicOpen x; have := isIso_restrictFunctor_twistMulHom F (Pi.single i 1); exact subsingleton_stalk_of_restrict_iso (twistMulHom F (Proj.toTwistingSheaf (𝒜_of K N) Nat.cast_one ⊤ ⟨stdι (Pi.single i 1), ι_mem_homogeneousSubmodule K _ _⟩)) hxi hx
private def twistNegOneTensorIso {K : Type} [Field K] {N : ℕ} (F : (ProjSym K N).Modules) (n : ℤ) : (F ⊗ Proj.twistingSheaf (𝒜_of K N) (-1)) ⊗ Proj.twistingSheaf (𝒜_of K N) n ≅ F ⊗ Proj.twistingSheaf (𝒜_of K N) (n - 1) :=
  (α_ _ _ _) ≪≫ whiskerLeftIso F ((Proj.twistingSheaf.tensorObjIso (_root_.SymmetricAlgebra.ι K (Vec N K)) (ι_mem_homogeneousSubmodule K _) (iSup_basicOpen_ι_eq_top K _ id (by simp)) (-1) n) ≪≫ eqToIso (congrArg (Proj.twistingSheaf _) (by ring)))
private lemma isIso_twistMulHom_of_support_subset {K : Type} [Field K] {N : ℕ} (F : (ProjSym K N).Modules) (v : Vec N K) (hSU : {x : ProjSym K N | Nontrivial (F.presheaf.stalk x)} ⊆ Proj.basicOpen (𝒜_of K N) (stdι v)) :
    IsIso (twistMulHom F (Proj.toTwistingSheaf (𝒜_of K N) Nat.cast_one ⊤ ⟨stdι v, ι_mem_homogeneousSubmodule K _ v⟩)) := by
  let φ := twistMulHom F (Proj.toTwistingSheaf (𝒜_of K N) Nat.cast_one ⊤ ⟨stdι v, ι_mem_homogeneousSubmodule K _ v⟩); have := isIso_restrictFunctor_twistMulHom F v
  have hK : IsZero (kernel φ) := isZero_of_forall_subsingleton_stalk _ fun x ↦ by by_cases hxU : x ∈ Proj.basicOpen (𝒜_of K N) (stdι v); exact subsingleton_stalk_kernel_of_restrict_isIso φ hxU; exact subsingleton_stalk_kernel_of_subsingleton (kernel.ι φ) (subsingleton_stalk_tensor_twistingSheaf_neg_one F (not_nontrivial_iff_subsingleton.mp fun hxS ↦ hxU (hSU hxS)))
  have hQ : IsZero (cokernel φ) := isZero_of_forall_subsingleton_stalk _ fun x ↦ by by_cases hxU : x ∈ Proj.basicOpen (𝒜_of K N) (stdι v); exact subsingleton_stalk_cokernel_of_restrict_isIso φ hxU; exact subsingleton_stalk_cokernel_of_subsingleton (cokernel.π φ) (not_nontrivial_iff_subsingleton.mp fun hxS ↦ hxU (hSU hxS))
  have : Mono φ := Abelian.mono_of_kernel_ι_eq_zero φ (hK.eq_of_src _ _); have : Epi φ := Abelian.epi_of_cokernel_π_eq_zero φ (hQ.eq_of_tgt _ _); exact isIso_of_mono_of_epi φ
private lemma eulerChar_twist_const_of_isIso {K : Type} [Field K] {N : ℕ} (F : (ProjSym K N).Modules) {s : Γ(Proj.twistingSheaf (𝒜_of K N) 1, ⊤)} (_ : IsIso (twistMulHom F s)) (n : ℤ) :
    eulerChar K (ProjSym K N) (F ⊗ Proj.twistingSheaf (𝒜_of K N) n) = eulerChar K (ProjSym K N) (F ⊗ Proj.twistingSheaf (𝒜_of K N) 0) := by
  have hstep (m : ℤ) : eulerChar K (ProjSym K N) (F ⊗ Proj.twistingSheaf (𝒜_of K N) m) = eulerChar K (ProjSym K N) (F ⊗ Proj.twistingSheaf (𝒜_of K N) (m - 1)) :=
    (eulerChar_iso K _ (whiskerRightIso (asIso (twistMulHom F s)) (Proj.twistingSheaf (𝒜_of K N) m))).symm.trans (eulerChar_iso K _ (twistNegOneTensorIso F m))
  induction n using Int.induction_on with | zero => rfl | succ k ih => rw [hstep ((k : ℤ) + 1), add_sub_cancel_right, ih] | pred k ih => rw [← hstep (-(k : ℤ)), ih]
end TwistMul
/-! ### 4. Hilbert polynomial of coherent sheaves on `ℙ^N_K` -/
private lemma eulerChar_twist_shortExact {K : Type} [Field K] {N : ℕ} (n : ℤ) {A B C : (ProjSym K N).Modules} {f : A ⟶ B} {g : B ⟶ C} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).ShortExact) [A.IsQuasicoherent] [B.IsQuasicoherent] [C.IsQuasicoherent] [A.IsFiniteType] [B.IsFiniteType] :
    eulerChar K (ProjSym K N) (B ⊗ Proj.twistingSheaf (𝒜_of K N) n) = eulerChar K (ProjSym K N) (A ⊗ Proj.twistingSheaf (𝒜_of K N) n) + eulerChar K (ProjSym K N) (C ⊗ Proj.twistingSheaf (𝒜_of K N) n) := by
  let T := Proj.twistingSheaf (𝒜_of K N) n; have hqc (G : (ProjSym K N).Modules) [G.IsQuasicoherent] : (T ⊗ G).IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj _ _ G
  have hft (G : (ProjSym K N).Modules) [G.IsFiniteType] : (T ⊗ G).IsFiniteType := Scheme.Modules.isFiniteType_tensorObj _ G; have hfin (G : (ProjSym K N).Modules) [G.IsQuasicoherent] [G.IsFiniteType] (q : ℕ) : FiniteDimensional K (Scheme.Modules.Cohomology G q) := _root_.AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProjectiveOver K G q
  have hadd := @eulerChar_eq_add K _ (ProjSym K N) _ _ _ _ (_root_.AlgebraicGeometry.Scheme.Modules.shortExact_map_tensorLeft T hS) (hqc A) (hqc B) (hqc C) (fun q ↦ @hfin _ (hqc A) (hft A) q) (fun q ↦ @hfin _ (hqc B) (hft B) q)
  have hbr (G : (ProjSym K N).Modules) : eulerChar K (ProjSym K N) (T ⊗ G) = eulerChar K (ProjSym K N) (G ⊗ T) := eulerChar_iso K _ (β_ _ _); exact (hbr B).symm.trans (hadd.trans (congrArg₂ (· + ·) (hbr A) (hbr C)))
private lemma topologicalKrullDim_cut_le {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsClosed S) (U : Opens X)
    (hcomp : ∀ Z : IrreducibleCloseds ↥S, (Z : Set ↥S) ⊆ (Subtype.val ⁻¹' (U : Set X))ᶜ → ∃ C : IrreducibleCloseds ↥S, Z < C) {k : ℕ} (hk : topologicalKrullDim ↥S ≤ ((k + 1 : ℕ) : WithBot ℕ∞)) : topologicalKrullDim ↥(S ∩ (U : Set X)ᶜ) ≤ (k : WithBot ℕ∞) := by
  rw [topologicalKrullDim, Order.krullDim, iSup_le_iff]; intro p; let S' := S ∩ (U : Set X)ᶜ; have hS'closed : IsClosed S' := hS.inter U.isOpen.isClosed_compl; let inc : ↥S' → ↥S := Set.inclusion Set.inter_subset_left
  let lift (Z : IrreducibleCloseds ↥S') : IrreducibleCloseds ↥S := ⟨inc '' Z, Z.isIrreducible.image inc (continuous_subtypeVal.subtype_mk _).continuousOn, by rw [show inc '' (Z : Set ↥S') = Subtype.val ⁻¹' (Subtype.val '' (Z : Set ↥S')) by ext ⟨y, _⟩; simp [inc]]; exact (hS'closed.isClosedMap_subtypeVal _ Z.isClosed).preimage continuous_subtypeVal⟩
  have hlift_mono : StrictMono lift := fun Z₁ Z₂ hlt ↦ lt_of_le_not_ge (Set.image_mono hlt.le) fun hle ↦ hlt.not_ge ((Set.image_subset_image_iff (Set.inclusion_injective Set.inter_subset_left)).mp hle)
  obtain ⟨C₀, hlt⟩ := hcomp (lift p.last) fun z hz ↦ (by obtain ⟨w, _, rfl⟩ := hz; exact w.2.2); rw [topologicalKrullDim, Order.krullDim, iSup_le_iff] at hk
  have hlen : ((p.map lift hlift_mono).snoc C₀ (by simpa using hlt)).length ≤ k + 1 := (by exact_mod_cast hk _); rw [RelSeries.snoc_length] at hlen; change p.length + 1 ≤ k + 1 at hlen; exact Nat.cast_le.mpr (by omega)
private lemma exists_linearForm_cut_closed {K : Type} [Field K] [Infinite K] (N : ℕ) (S : Set (ProjSym K N)) (hS : IsClosed S) :
    ∃ v : Vec N K, let U := Proj.basicOpen (𝒜_of K N) (stdι v); (topologicalKrullDim ↥S ≤ (0 : WithBot ℕ∞) → S ⊆ U) ∧ ∀ {k : ℕ}, topologicalKrullDim ↥S ≤ ((k + 1 : ℕ) : WithBot ℕ∞) → topologicalKrullDim ↥(S ∩ (U : Set _)ᶜ) ≤ (k : WithBot ℕ∞) := by
  classical
  have : NoetherianSpace (ProjSym K N) := inferInstance; have hfin : (irreducibleComponents ↥S).Finite := NoetherianSpace.finite_irreducibleComponents
  let η (C : Set ↥S) (hC : C ∈ irreducibleComponents ↥S) : ProjSym K N := (hC.1.image Subtype.val continuous_subtypeVal.continuousOn).genericPoint
  have hη_gen {C : Set ↥S} (hC : C ∈ irreducibleComponents ↥S) : IsGenericPoint (η C hC) (Subtype.val '' C) := (hC.1.image Subtype.val continuous_subtypeVal.continuousOn).isGenericPoint_genericPoint (hS.isClosedMap_subtypeVal _ (isClosed_of_mem_irreducibleComponents C hC))
  have hη_mem {C : Set ↥S} (hC : C ∈ irreducibleComponents ↥S) : η C hC ∈ S := by obtain ⟨y, _, hy⟩ := (hη_gen hC).mem; exact hy ▸ y.2
  let W : ProjSym K N → Submodule K (Vec N K) := fun x ↦ Submodule.comap (_root_.SymmetricAlgebra.ι K (Vec N K) : Vec N K →ₗ[K] _) (x.asHomogeneousIdeal.toIdeal.restrictScalars K)
  let T : Finset (ProjSym K N) := hfin.toFinset.attach.image fun C ↦ η C.1 (hfin.mem_toFinset.mp C.2)
  obtain ⟨v, hv⟩ := exists_notMem_of_finite_subspace T W fun x _ htop ↦ by obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (by rw [iSup_basicOpen_ι_eq_top K _ (Pi.basisFun K (Fin (N + 1))) (Pi.basisFun K _).span_eq]; trivial : x ∈ _); exact hi (by rw [htop]; trivial : Pi.basisFun K (Fin (N + 1)) i ∈ W x)
  let U := Proj.basicOpen (𝒜_of K N) (stdι v); have hηU {C : Set ↥S} (hC : C ∈ irreducibleComponents ↥S) : η C hC ∈ U := hv _ (Finset.mem_image.mpr ⟨⟨C, hfin.mem_toFinset.mpr hC⟩, Finset.mem_attach _ _, rfl⟩)
  refine ⟨v, fun h0 x hxS ↦ ?_, fun {k} hk ↦ topologicalKrullDim_cut_le hS U (fun Z hZ ↦ ?_) hk⟩
  · let C := irreducibleComponent (⟨x, hxS⟩ : ↥S); have hC : C ∈ irreducibleComponents ↥S := irreducibleComponent_mem_irreducibleComponents _
    have hsp : (⟨η C hC, hη_mem hC⟩ : ↥S) ⤳ ⟨x, hxS⟩ := (hS.isClosedEmbedding_subtypeVal).specializes_iff.mp (specializes_iff_mem_closure.mpr ((hη_gen hC).symm ▸ ⟨⟨x, hxS⟩, mem_irreducibleComponent, rfl⟩))
    by_cases hne : η C hC = x; · rw [← hne]; exact hηU hC
    let c₁ : IrreducibleCloseds ↥S := ⟨closure {⟨x, hxS⟩}, isIrreducible_singleton.closure, isClosed_closure⟩; let c₂ : IrreducibleCloseds ↥S := ⟨closure {⟨η C hC, hη_mem hC⟩}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hlt : c₁ < c₂ := lt_of_le_not_ge (closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hsp)) isClosed_closure) fun hle ↦ hne (congrArg Subtype.val (hsp.antisymm (specializes_iff_mem_closure.mpr (hle (subset_closure (rfl : _ ∈ _))))).eq)
    rw [topologicalKrullDim, Order.krullDim, iSup_le_iff] at h0; have h1' : ((RelSeries.singleton _ c₁).snoc c₂ hlt : LTSeries (IrreducibleCloseds ↥S)).length ≤ 0 := (by exact_mod_cast h0 _); change 1 ≤ 0 at h1'; omega
  · obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible (Z : Set ↥S) Z.isIrreducible; refine ⟨⟨C, hC.1, isClosed_of_mem_irreducibleComponents C hC⟩, lt_of_le_of_ne hsub fun heq ↦ ?_⟩
    obtain ⟨y, hyC, hy⟩ := (hη_gen hC).mem; exact hZ (show (⟨η C hC, hη_mem hC⟩ : ↥S) ∈ (Z : Set ↥S) from heq ▸ (Subtype.ext hy : y = ⟨η C hC, hη_mem hC⟩) ▸ hyC) (hηU hC)
/-- Every coherent sheaf `F` on `ℙ^N_K` supported in dimension `≤ d` has a Hilbert polynomial of degree `≤ d` computing `χ(ℙ^N_K, F(n))` for all `n : ℤ`. -/
theorem exists_hilbertPoly_of_dim_support_le (K : Type) [Field K] [Infinite K] (N d : ℕ) (F : (Proj (homogeneousSubmodule K (Fin (N + 1) → K))).Modules)
    [SheafOfModules.IsQuasicoherent F] [SheafOfModules.IsFiniteType F] (hdim : topologicalKrullDim {x : Proj (homogeneousSubmodule K (Fin (N + 1) → K)) | Nontrivial (F.presheaf.stalk x)} ≤ (d : WithBot ℕ∞)) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧ ∀ n : ℤ, (eulerChar K _ (F ⊗ Proj.twistingSheaf _ n) : ℚ) = P.eval (n : ℚ) := by
  classical
  let P_N := ProjSym K N; let 𝒜 := 𝒜_of K N
  induction d generalizing F with
  | zero =>
    let S : Set P_N := {x | Nontrivial (F.presheaf.stalk x)}; obtain ⟨v, hv, _⟩ := exists_linearForm_cut_closed N S (Scheme.Modules.isClosed_setOf_nontrivial_stalk F fun U ↦ F.finite_sections_of_isAffineOpen U.val U.property)
    exact ⟨Polynomial.C (eulerChar K P_N (F ⊗ Proj.twistingSheaf 𝒜 0) : ℚ), by simp, fun n ↦ by simpa [P_N, 𝒜] using congrArg (Int.cast (R := ℚ)) (eulerChar_twist_const_of_isIso F (isIso_twistMulHom_of_support_subset F v (hv hdim)) n)⟩
  | succ k ih =>
    let S : Set P_N := {x | Nontrivial (F.presheaf.stalk x)}; obtain ⟨v, _, hk⟩ := exists_linearForm_cut_closed N S (Scheme.Modules.isClosed_setOf_nontrivial_stalk F fun U ↦ F.finite_sections_of_isAffineOpen U.val U.property)
    let U := Proj.basicOpen 𝒜 (stdι v); have hdimS' := hk hdim; let φ := twistMulHom F (Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤ ⟨stdι v, ι_mem_homogeneousSubmodule K _ v⟩)
    have := isIso_restrictFunctor_twistMulHom F v; have : (kernel φ).IsFinitePresentation := Scheme.Modules.isFinitePresentation_kernel φ; have : (kernel φ).IsQuasicoherent := Scheme.Modules.isQuasicoherent_of_isFinitePresentation _; have : (kernel φ).IsFiniteType := Scheme.Modules.isFiniteType_of_isFinitePresentation _
    have hK_supp : {x : P_N | Nontrivial ((kernel φ).presheaf.stalk x)} ⊆ S ∩ (U : Set _)ᶜ := fun x hx ↦ ⟨by_contra fun hxS ↦ not_nontrivial_iff_subsingleton.mpr (subsingleton_stalk_kernel_of_subsingleton (kernel.ι φ) (subsingleton_stalk_tensor_twistingSheaf_neg_one F (not_nontrivial_iff_subsingleton.mp hxS))) hx, fun hxU ↦ not_nontrivial_iff_subsingleton.mpr (subsingleton_stalk_kernel_of_restrict_isIso φ hxU) hx⟩
    have hQ_supp : {x : P_N | Nontrivial ((cokernel φ).presheaf.stalk x)} ⊆ S ∩ (U : Set _)ᶜ := fun x hx ↦ ⟨by_contra fun hxS ↦ not_nontrivial_iff_subsingleton.mpr (subsingleton_stalk_cokernel_of_subsingleton (cokernel.π φ) (not_nontrivial_iff_subsingleton.mp hxS)) hx, fun hxU ↦ not_nontrivial_iff_subsingleton.mpr (subsingleton_stalk_cokernel_of_restrict_isIso φ hxU) hx⟩
    obtain ⟨PK, hPKdeg, hPK⟩ := ih (kernel φ) ((IsEmbedding.inclusion hK_supp).isInducing.topologicalKrullDim_le.trans hdimS'); obtain ⟨PQ, hPQdeg, hPQ⟩ := ih (cokernel φ) ((IsEmbedding.inclusion hQ_supp).isInducing.topologicalKrullDim_le.trans hdimS')
    have hdiff (n : ℤ) : ((eulerChar K P_N (F ⊗ Proj.twistingSheaf 𝒜 n) : ℚ) - (eulerChar K P_N (F ⊗ Proj.twistingSheaf 𝒜 (n - 1)) : ℚ)) = (PQ - PK).eval (n : ℚ) := by
      have : (F ⊗ Proj.twistingSheaf 𝒜 (-1)).IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj P_N F _; have : (F ⊗ Proj.twistingSheaf 𝒜 (-1)).IsFiniteType := Scheme.Modules.isFiniteType_tensorObj F _; have := Scheme.Modules.isQuasicoherent_image φ; have := Scheme.Modules.isFiniteType_image φ
      have hS₁ : (ShortComplex.mk (kernel.ι φ) (Limits.factorThruImage φ) ((cancel_mono (Limits.image.ι φ)).mp (by simp))).ShortExact := (ShortComplex.kernelSequence_exact φ).shortExact_factorThruImage
      have h1 := eulerChar_twist_shortExact n hS₁; have h2 := eulerChar_twist_shortExact n (ShortComplex.shortExact_image_ι_cokernel_π φ); rw [eulerChar_iso K P_N (twistNegOneTensorIso F n)] at h1; rw [Polynomial.eval_sub, ← hPQ n, ← hPK n]; exact_mod_cast (by linarith : _ = _)
    obtain ⟨P, hPdeg, _, hP⟩ := exists_poly_of_sub_eq (fun n ↦ (eulerChar K P_N (F ⊗ Proj.twistingSheaf 𝒜 n) : ℚ)) (PQ - PK) hdiff; exact ⟨P, hPdeg.trans (Nat.succ_le_succ ((Polynomial.natDegree_sub_le _ _).trans (max_le hPQdeg hPKdeg))), hP⟩
end ProjectiveSpace
/-! ### 5. Exact degree and positive leading coefficient for integral subschemes -/
section Integral
private lemma topologicalKrullDim_eq_range {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) : topologicalKrullDim X = topologicalKrullDim (Set.range f) := by
  have h := hf.topologicalKrullDim_preimage Set.univ; rw [Set.preimage_univ, Set.univ_inter] at h; exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq.symm.trans h
private lemma eulerChar_pullback_twistingSheaf {K : Type} [Field K] {N : ℕ} {X : Scheme.{0}} [X.Over (Spec (.of K))] [CompactSpace X] [QuasiSeparatedSpace X]
    (i : X ⟶ ProjSym K N) [i.IsOver (Spec (.of K))] [IsClosedImmersion i] (n : ℤ) :
    eulerChar K X ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf (𝒜_of K N) n)) = eulerChar K (ProjSym K N) ((Scheme.Modules.pushforward i).obj (𝟙_ X.Modules) ⊗ Proj.twistingSheaf (𝒜_of K N) n) := by
  let L := Proj.twistingSheaf (𝒜_of K N) n; let L' := (InvertibleSheaf.toFiniteLocallyFree (ProjSym K N)).obj ⟨L, inferInstance⟩
  exact (eulerChar_pushforward_of_isAffineHom K X i _).symm.trans (eulerChar_iso K _ (β_ _ L ≪≫ (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso i L').app (𝟙_ X.Modules) ≪≫ (Scheme.Modules.pushforward i).mapIso ((ρ_ _) ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i L'))).symm)
private lemma mono_twistMulHom_of_isIntegral {K : Type} [Field K] {N : ℕ} {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (i : X ⟶ ProjSym K N) (j₀ : Fin (N + 1)) (hiη : i.base (genericPoint X) ∈ Proj.basicOpen (𝒜_of K N) (stdι (Pi.single j₀ 1))) :
    Mono (twistMulHom ((Scheme.Modules.pushforward i).obj (𝟙_ X.Modules)) (Proj.toTwistingSheaf (𝒜_of K N) Nat.cast_one ⊤ ⟨stdι (Pi.single j₀ 1), ι_mem_homogeneousSubmodule K _ _⟩)) := by
  let P_N := ProjSym K N; let 𝒜 := 𝒜_of K N; let F := (Scheme.Modules.pushforward i).obj (𝟙_ X.Modules); let U (j : Fin (N + 1)) := Proj.basicOpen 𝒜 (stdι (Pi.single j 1))
  let s (j : Fin (N + 1)) := Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤ ⟨stdι (Pi.single j 1), ι_mem_homogeneousSubmodule K _ _⟩; let φ := twistMulHom F (s j₀)
  refine (SheafOfModules.forget _).mono_of_mono_map (_root_.PresheafOfModules.mono_of_injective fun W ↦ ?_); induction W with | op W =>
  change Function.Injective (φ.app W); rw [injective_iff_map_eq_zero]; intro m hm
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨(F ⊗ Proj.twistingSheaf 𝒜 (-1)).presheaf, (F ⊗ Proj.twistingSheaf 𝒜 (-1)).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat P_N) (fun j ↦ W ⊓ U j) W (fun _ ↦ homOfLE inf_le_left) (fun x hx ↦ by obtain ⟨j, hj⟩ := exists_mem_std_basicOpen x; exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hx, hj⟩) m 0 fun j ↦ ?_
  rw [map_zero]; let φj := twistMulHom F (s j); have := isIso_restrictFunctor_twistMulHom F (Pi.single j 1); have : IsIso (φj.app (W ⊓ U j)) := isIso_app_of_restrict φj inf_le_right
  by_cases hmem : i.base (genericPoint X) ∈ W ⊓ U j
  · have := isIso_restrictFunctor_twistMulHom F (Pi.single j₀ 1); have : IsIso (φ.app (W ⊓ U j₀)) := isIso_app_of_restrict φ inf_le_right
    have hm0 : (F ⊗ Proj.twistingSheaf 𝒜 (-1)).presheaf.map (homOfLE (inf_le_left : W ⊓ U j₀ ≤ W)).op m = 0 := (ConcreteCategory.bijective_of_isIso (φ.app (W ⊓ U j₀))).1 (by rw [map_zero]; have hnat0 := φ.mapPresheaf.naturality_apply (homOfLE (inf_le_left : W ⊓ U j₀ ≤ W)).op m; erw [hnat0, hm, map_zero])
    let W' := (W ⊓ U j₀) ⊓ (W ⊓ U j)
    have hm' : (F ⊗ Proj.twistingSheaf 𝒜 (-1)).presheaf.map (homOfLE (inf_le_right : W' ≤ W ⊓ U j)).op ((F ⊗ Proj.twistingSheaf 𝒜 (-1)).presheaf.map (homOfLE (inf_le_left : W ⊓ U j ≤ W)).op m) = 0 := by rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Subsingleton.elim (homOfLE (inf_le_right : W' ≤ W ⊓ U j) ≫ homOfLE inf_le_left) (homOfLE (inf_le_left : W' ≤ W ⊓ U j₀) ≫ homOfLE inf_le_left), op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hm0, map_zero]
    have hnat : F.presheaf.map (homOfLE (inf_le_right : W' ≤ W ⊓ U j)).op (φj.app (W ⊓ U j) ((F ⊗ Proj.twistingSheaf 𝒜 (-1)).presheaf.map (homOfLE (inf_le_left : W ⊓ U j ≤ W)).op m)) = 0 := by erw [← φj.mapPresheaf.naturality_apply, hm', map_zero]
    exact (ConcreteCategory.bijective_of_isIso (φj.app (W ⊓ U j))).1 (((@map_injective_of_isIntegral X _ (i ⁻¹ᵁ W') (i ⁻¹ᵁ (W ⊓ U j)) (homOfLE fun x (hx : i.base x ∈ (W ⊓ U j₀) ⊓ (W ⊓ U j)) ↦ hx.2) ⟨⟨genericPoint X, ⟨⟨hmem.1, hiη⟩, hmem⟩⟩⟩) (hnat.trans (map_zero _).symm)).trans (map_zero _).symm)
  · have hFsub (x : Γ(F, W ⊓ U j)) : x = 0 := Scheme.Modules.section_ext_of_isEmpty (M := 𝟙_ X.Modules) (hU := ⟨fun ⟨y, hy⟩ ↦ hmem (((genericPoint_specializes y).map i.base.hom.continuous).mem_open (W ⊓ U j).isOpen hy)⟩) x 0; exact (ConcreteCategory.bijective_of_isIso (φj.app (W ⊓ U j))).1 ((hFsub _).trans (hFsub _).symm)
private def pushforwardUnitIsoOfIsIso {X Z : Scheme.{0}} (e : X ≅ Z) : (Scheme.Modules.pushforward e.hom).obj (𝟙_ X.Modules) ≅ 𝟙_ Z.Modules := by
  let M := (Scheme.Modules.pushforward e.hom).obj (𝟙_ X.Modules); let oneM : Γ(M, ⊤) := (1 : Γ(X, e.hom ⁻¹ᵁ ⊤)); let u : 𝟙_ Z.Modules ⟶ M := M.unitHomEquivTop.symm oneM
  have hbi (V : Z.Opens) : IsIso (u.app V) := (ConcreteCategory.isIso_iff_bijective _).mpr <| (show ⇑(u.app V) = ⇑(e.hom.app V) from funext fun r ↦ (M.unitHomEquivTop_symm_val_app oneM V r).trans (by have hone : M.presheaf.map (Opens.leTop V).op oneM = (1 : Γ(X, e.hom ⁻¹ᵁ V)) := (by change X.presheaf.map _ (1 : Γ(X, e.hom ⁻¹ᵁ ⊤)) = _; exact map_one _); rw [hone]; exact mul_one (e.hom.app V r))) ▸ ConcreteCategory.bijective_of_isIso (e.hom.app V)
  have := Scheme.Modules.isIso_restrictFunctor_map_of_isIso_app u ⊤ fun V _ ↦ hbi V
  have : Mono u := Abelian.mono_of_kernel_ι_eq_zero u ((isZero_of_forall_subsingleton_stalk _ fun _ ↦ subsingleton_stalk_kernel_of_restrict_isIso u (U := ⊤) trivial).eq_of_src _ _)
  have : Epi u := Abelian.epi_of_cokernel_π_eq_zero u ((isZero_of_forall_subsingleton_stalk _ fun _ ↦ subsingleton_stalk_cokernel_of_restrict_isIso u (U := ⊤) trivial).eq_of_tgt _ _)
  have : IsIso u := isIso_of_mono_of_epi u; exact (asIso u).symm
private lemma app_rightUnitor_inv_whiskerLeft_unitHom {X : Scheme.{0}} {M N : X.Modules} (s : Γ(N, ⊤)) (V : X.Opens) (m : Γ(M, V)) :
    ((ρ_ M).inv ≫ (M ◁ (N.unitHomEquivTop.symm s))).app V m = Scheme.Modules.tmulRight M (N.presheaf.map V.leTop.op s) m := by
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.rightUnitor_inv_app_eq_tmulRight]; refine (@Scheme.Modules.whiskerLeft_app_tmulRight X M (𝟙_ X.Modules) N (N.unitHomEquivTop.symm s) V (1 : Γ(X, V)) m).trans ?_
  congr 2; exact (Scheme.Modules.unitHomEquivTop_symm_val_app (M := N) s V (1 : Γ(X, V))).trans (one_smul _ _)
private lemma app_whiskerLeft_rightUnitor_tmulRight {X : Scheme.{0}} {M L : X.Modules} (u : L ⟶ 𝟙_ X.Modules) (V : X.Opens) (e : Γ(L, V)) (t : Γ(M, V)) :
    ((M ◁ u) ≫ (ρ_ M).hom).app V (Scheme.Modules.tmulRight M e t) = (show Γ(X, V) from u.app V e) • t := by
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, @Scheme.Modules.whiskerLeft_app_tmulRight X M L (𝟙_ X.Modules) u V e t]; exact Scheme.Modules.rightUnitor_hom_app_tmulRight M _ t
private lemma twistMulHom_pushforward_subscheme_eq_zero {K : Type} [Field K] {N : ℕ} (z : ProjSym K N) (j₀ : Fin (N + 1)) (hz_not : z ∉ Proj.basicOpen (𝒜_of K N) (stdι (Pi.single j₀ 1))) :
    twistMulHom (Scheme.IdealSheafData.vanishingIdeal ⟨closure {z}, isClosed_closure⟩).pushforwardSubscheme (Proj.toTwistingSheaf (𝒜_of K N) Nat.cast_one ⊤ ⟨stdι (Pi.single j₀ 1), ι_mem_homogeneousSubmodule K _ _⟩) = 0 := by
  let P_N := ProjSym K N; let 𝒜 := 𝒜_of K N; let I_Z := Scheme.IdealSheafData.vanishingIdeal ⟨closure {z}, isClosed_closure⟩; have : AlgebraicGeometry.IsIntegral I_Z.subscheme := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure_singleton z
  let G := I_Z.pushforwardSubscheme; let s (j : Fin (N + 1)) := Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤ ⟨stdι (Pi.single j 1), ι_mem_homogeneousSubmodule K _ _⟩; let U (j : Fin (N + 1)) := Proj.basicOpen 𝒜 (stdι (Pi.single j 1))
  refine Scheme.Modules.hom_ext _ _ fun V₀ ↦ ConcreteCategory.hom_ext _ _ fun m ↦ TopCat.Presheaf.section_ext (⟨G.presheaf, G.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat P_N) V₀ _ 0 fun x hxV₀ ↦ ?_
  obtain ⟨jx, hjx⟩ := exists_mem_std_basicOpen x; obtain ⟨_, ⟨Ax, hAx_aff, rfl⟩, hxAx, hAx_sub⟩ := P_N.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ ((V₀ ⊓ U jx : P_N.Opens) : Set P_N) from ⟨hxV₀, hjx⟩) (V₀ ⊓ U jx).isOpen
  obtain ⟨e', hxe'⟩ := Scheme.Modules.exists_mem_nonvanishingLocus_of_isAffineOpen (Proj.twistingSheaf 𝒜 (-1)) (hAx_aff : IsAffineOpen Ax) hxAx
  let Vx : P_N.Opens := Ax ⊓ (Proj.twistingSheaf 𝒜 (-1)).nonvanishingLocus e'; have hxVx : x ∈ Vx := ⟨hxAx, hxe'⟩; have hVx_sub : Vx ≤ V₀ := inf_le_left.trans (hAx_sub.trans inf_le_left); have hVx_Uj : Vx ≤ U jx := inf_le_left.trans (hAx_sub.trans inf_le_right)
  let e'_res := (Proj.twistingSheaf 𝒜 (-1)).presheaf.map (homOfLE (inf_le_left : Vx ≤ Ax)).op e'; have hVx_basis : Vx ≤ (Proj.twistingSheaf 𝒜 (-1)).nonvanishingLocus e'_res := (by dsimp only [e'_res]; rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl inf_le_right)
  obtain ⟨t, ht⟩ := (Scheme.Modules.bijective_tmulRight G e'_res ((Scheme.Modules.le_nonvanishingLocus_iff e'_res (𝟙 Vx)).mp hVx_basis)).2 ((G ⊗ Proj.twistingSheaf 𝒜 (-1)).presheaf.map (homOfLE hVx_sub).op m)
  rw [map_zero, ← G.presheaf.germ_res_apply (homOfLE hVx_sub) x hxVx]; have hnat_sec := (twistMulHom G (s j₀)).mapPresheaf.naturality_apply (homOfLE hVx_sub).op m
  have hVx_val : (twistMulHom G (s j₀)).app Vx ((G ⊗ Proj.twistingSheaf 𝒜 (-1)).presheaf.map (homOfLE hVx_sub).op m) = 0 := by
    rw [← ht]; change ((G ◁ twistMulUnitHom (s j₀)) ≫ (ρ_ G).hom).app Vx (G.tmulRight e'_res t) = 0; rw [app_whiskerLeft_rightUnitor_tmulRight]
    have hUx (j : Fin (N + 1)) : (Proj.twistingSheaf 𝒜 1).nonvanishingLocus (s j) = U j := nonvanishing_std (K := K) (Pi.single j 1)
    obtain ⟨gx : Γ(P_N, Vx), hgx⟩ := ((Scheme.Modules.le_nonvanishingLocus_iff (s jx) (homOfLE le_top : U jx ⟶ ⊤)).mp (hUx jx).ge Vx (homOfLE hVx_Uj)).2 ((Proj.twistingSheaf 𝒜 1).presheaf.map Vx.leTop.op (s j₀))
    rw [show homOfLE hVx_Uj ≫ (homOfLE le_top : U jx ⟶ ⊤) = Vx.leTop from Subsingleton.elim _ _] at hgx; dsimp only at hgx
    have hbgx : P_N.basicOpen gx = Vx ⊓ U j₀ := by rw [← hUx j₀]; exact Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus Vx.leTop (s j₀) (by rw [Scheme.Modules.nonvanishingLocus_map, hUx jx]; exact le_inf le_rfl hVx_Uj) (hgx.trans (by congr 2))
    have hgx_zero : I_Z.subschemeι.app Vx gx = 0 := AlgebraicGeometry.eq_zero_of_basicOpen_eq_bot _ (eq_bot_iff.mpr fun y hy ↦ by rw [← Scheme.Hom.preimage_basicOpen, hbgx] at hy; exact hz_not (((by rw [← Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton z]; exact (genericPoint_specializes y).map I_Z.subschemeι.base.hom.continuous : z ⤳ _)).mem_open (U j₀).isOpen hy.2))
    let M₁ : P_N.Modules := Proj.twistingSheaf 𝒜 (-1); let L₁ : P_N.Modules := Proj.twistingSheaf 𝒜 1
    let e1 : M₁ ⊗ L₁ ⟶ 𝟙_ P_N.Modules := (Proj.twistingSheaf.tensorObjIso (_root_.SymmetricAlgebra.ι K (Vec N K)) (ι_mem_homogeneousSubmodule K _) (iSup_basicOpen_ι_eq_top K _ id (by simp)) (-1) 1).hom ≫ (eqToIso (congrArg (Proj.twistingSheaf _) (neg_add_cancel 1)) ≪≫ (Proj.unitIsoTwistingSheafZero 𝒜).symm).hom
    let c₀ : Γ(P_N, Vx) := (twistMulUnitHom (s j₀)).app Vx e'_res; let c : Γ(P_N, Vx) := (twistMulUnitHom (s jx)).app Vx e'_res
    have hsmul : M₁.tmulRight (L₁.presheaf.map Vx.leTop.op (s j₀)) e'_res = gx • M₁.tmulRight (L₁.presheaf.map Vx.leTop.op (s jx)) e'_res := by rw [← hgx]; exact Scheme.Modules.tmulRight_smul M₁ gx _ e'_res
    have hu_eq : c₀ = gx * c := by
      change Scheme.Modules.Hom.app e1 Vx (((ρ_ M₁).inv ≫ (M₁ ◁ L₁.unitHomEquivTop.symm (s j₀))).app Vx e'_res) = gx • Scheme.Modules.Hom.app e1 Vx (((ρ_ M₁).inv ≫ (M₁ ◁ L₁.unitHomEquivTop.symm (s jx))).app Vx e'_res)
      rw [app_rightUnitor_inv_whiskerLeft_unitHom, app_rightUnitor_inv_whiskerLeft_unitHom, hsmul, Scheme.Modules.Hom.app_smul]
    let ct : Γ(I_Z.subscheme, I_Z.subschemeι ⁻¹ᵁ Vx) := c • t; change c₀ • t = 0; rw [hu_eq, mul_smul]; change (I_Z.subschemeι.app Vx gx) * ct = 0; rw [hgx_zero, zero_mul]
  exact (congrArg (G.presheaf.germ Vx x hxVx) (hnat_sec.symm.trans hVx_val)).trans (map_zero _)
/-- For an integral closed subscheme `i : X ⟶ ℙ^N_K` of dimension `g` over an infinite field `K`, there is a Hilbert polynomial `P : Polynomial ℚ` of exact degree `g` and positive leading coefficient computing `χ(X, i^* 𝒪(n))` for all `n : ℤ`. -/
theorem exists_hilbertPoly_integral (K : Type) [Field K] [Infinite K] (N g : ℕ) (X : Scheme.{0}) [X.Over (Spec (.of K))] [CompactSpace X] [QuasiSeparatedSpace X]
    (i : X ⟶ Proj (homogeneousSubmodule K (Fin (N + 1) → K))) [i.IsOver (Spec (.of K))] [IsClosedImmersion i] [AlgebraicGeometry.IsIntegral X] (hdim : topologicalKrullDim X = (g : WithBot ℕ∞)) :
    ∃ P : Polynomial ℚ, P.natDegree = g ∧ 0 < P.leadingCoeff ∧ ∀ n : ℤ, (eulerChar K X ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf _ n)) : ℚ) = P.eval (n : ℚ) := by
  classical
  let P_N := ProjSym K N; let 𝒜 := 𝒜_of K N; let s (j : Fin (N + 1)) := Proj.toTwistingSheaf 𝒜 Nat.cast_one ⊤ ⟨stdι (Pi.single j 1), ι_mem_homogeneousSubmodule K _ _⟩; let U (j : Fin (N + 1)) := Proj.basicOpen 𝒜 (stdι (Pi.single j 1))
  induction g generalizing X with
  | zero =>
    have hsub : Subsingleton X := ⟨fun x y ↦ by
      have hgen (w : X) : w = genericPoint X := by_contra fun hne ↦ by
        let c₁ : IrreducibleCloseds X := ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩; let c₂ : IrreducibleCloseds X := ⟨closure {genericPoint X}, isIrreducible_singleton.closure, isClosed_closure⟩
        have hsp := genericPoint_specializes w; have hlt : c₁ < c₂ := lt_of_le_not_ge (closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hsp)) isClosed_closure) fun hle ↦ hne (hsp.antisymm (specializes_iff_mem_closure.mpr (hle (subset_closure (rfl : _ ∈ _))))).eq.symm
        have h0 : topologicalKrullDim X ≤ 0 := hdim.le; rw [topologicalKrullDim, Order.krullDim, iSup_le_iff] at h0; have hle' : ((RelSeries.singleton _ c₁).snoc c₂ hlt : LTSeries (IrreducibleCloseds X)).length ≤ 0 := (by exact_mod_cast h0 _); change 1 ≤ 0 at hle'; omega
      exact (hgen x).trans (hgen y).symm⟩
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X); obtain ⟨j₀, hj₀⟩ := exists_mem_std_basicOpen (i.base x₀); have : IsAffine X := @IsAffine.of_isIso _ _ X.topIso.inv _ ((eq_top_iff.mpr fun x _ ↦ Subsingleton.elim x x₀ ▸ hj₀ : i ⁻¹ᵁ U j₀ = ⊤) ▸ (Proj.isAffineOpen_basicOpen 𝒜 _ (ι_mem_homogeneousSubmodule K _ _) Nat.zero_lt_one).preimage i)
    let F := (Scheme.Modules.pushforward i).obj (𝟙_ X.Modules); have hIso := isIso_twistMulHom_of_support_subset F (Pi.single j₀ 1) fun y hy ↦ by_contra fun hyU ↦ (not_nontrivial_iff_subsingleton.mpr (subsingleton_stalk_pushforward_of_notMem_range i fun ⟨x, hx⟩ ↦ hyU (hx ▸ Subsingleton.elim x x₀ ▸ hj₀))) hy
    have hpos : 0 < eulerChar K X (𝟙_ X.Modules) := by
      rw [← eulerChar_pushforward_of_isAffineHom K X i (𝟙_ X.Modules), eulerChar_eq_eulerCharBelow_of_ge K P_N (n := 1) _ fun q hq ↦ by obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0); exact (Equiv.subsingleton_congr (cohomologyPushforwardIso i (𝟙_ X.Modules) (q' + 1)).addCommGroupIsoToAddEquiv.toEquiv).mpr (Scheme.Modules.subsingleton_cohomology_succ_of_isAffine _ q'), Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_zero, zero_add, pow_zero, one_mul]
      have : Nontrivial Γ(𝟙_ X.Modules, ⊤) := inferInstanceAs (Nontrivial Γ(X, ⊤)); have : Nontrivial (Scheme.Modules.Cohomology F 0) := (Equiv.nontrivial_congr ((cohomologyPushforwardIso i (𝟙_ X.Modules) 0).addCommGroupIsoToAddEquiv.toEquiv.trans (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyZeroEquiv (𝟙_ X.Modules)).toEquiv)).mpr inferInstance
      have : F.IsQuasicoherent := inferInstance; have : F.IsFiniteType := inferInstance; have : Module.Finite K (Scheme.Modules.Cohomology F 0) := _root_.AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProjectiveOver K F 0; exact_mod_cast (Module.finrank_pos (R := K) (M := Scheme.Modules.Cohomology F 0))
    exact ⟨Polynomial.C (eulerChar K X (𝟙_ X.Modules) : ℚ), by simp, by rw [Polynomial.leadingCoeff_C]; exact_mod_cast hpos, fun n ↦ by simp only [Polynomial.eval_C]; exact congrArg (Int.cast (R := ℚ)) ((eulerChar_pullback_twistingSheaf i n).trans ((eulerChar_twist_const_of_isIso F hIso n).trans ((eulerChar_iso K P_N (whiskerLeftIso F (Proj.unitIsoTwistingSheafZero 𝒜).symm ≪≫ ρ_ F)).trans (eulerChar_pushforward_of_isAffineHom K X i (𝟙_ X.Modules)))))⟩
  | succ k ih =>
    obtain ⟨j₀, hj₀⟩ := exists_mem_std_basicOpen (i.base (genericPoint X)); let F := (Scheme.Modules.pushforward i).obj (𝟙_ X.Modules); let φ := twistMulHom F (s j₀); have : Mono φ := mono_twistMulHom_of_isIntegral i j₀ hj₀
    have hpre_ne : i ⁻¹ᵁ U j₀ ≠ ⊤ := fun htop ↦ by
      have : IsAffine X := @IsAffine.of_isIso _ _ X.topIso.inv _ (htop ▸ (Proj.isAffineOpen_basicOpen 𝒜 _ (ι_mem_homogeneousSubmodule K _ _) Nat.zero_lt_one).preimage i); have : UniversallyClosed (X ↘ Spec (.of K)) := (by rw [← (inferInstance : i.IsOver (Spec (.of K))).comp_over]; infer_instance)
      let _ : Field Γ(X, ⊤) := (AlgebraicGeometry.isField_of_universallyClosed K (X ↘ Spec (.of K))).toField; have : Subsingleton (Spec Γ(X, ⊤)) := inferInstanceAs (Subsingleton (PrimeSpectrum Γ(X, ⊤)))
      have : Subsingleton X := ⟨fun x₁ x₂ ↦ (congrArg (fun f : X ⟶ X ↦ f.base x₁) X.isoSpec.hom_inv_id).symm.trans ((congrArg X.isoSpec.inv.base (Subsingleton.elim (X.isoSpec.hom.base x₁) (X.isoSpec.hom.base x₂))).trans (congrArg (fun f : X ⟶ X ↦ f.base x₂) X.isoSpec.hom_inv_id))⟩
      have : Subsingleton (IrreducibleCloseds X) := ⟨fun a b ↦ IrreducibleCloseds.ext (Set.ext fun y ↦ ⟨fun _ ↦ Subsingleton.elim b.isIrreducible.nonempty.some y ▸ b.isIrreducible.nonempty.some_mem, fun _ ↦ Subsingleton.elim a.isIrreducible.nonempty.some y ▸ a.isIrreducible.nonempty.some_mem⟩)⟩
      have h0 : topologicalKrullDim X ≤ (0 : WithBot ℕ∞) := Order.krullDim_nonpos_of_subsingleton; rw [hdim] at h0; have h0' : k + 1 ≤ 0 := (by exact_mod_cast h0); omega
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, x₀ ∉ i ⁻¹ᵁ U j₀ := by by_contra! hall; exact hpre_ne (eq_top_iff.mpr fun x _ ↦ hall x)
    obtain ⟨j₁, hj₁⟩ := exists_mem_std_basicOpen (i.base x₀); let W : X.Opens := i ⁻¹ᵁ U j₁; have hU₁ : (Proj.twistingSheaf 𝒜 1).nonvanishingLocus (s j₁) = U j₁ := nonvanishing_std (K := K) (Pi.single j₁ 1)
    obtain ⟨g₀, hg₀⟩ := ((Scheme.Modules.le_nonvanishingLocus_iff (s j₁) (homOfLE le_top : U j₁ ⟶ ⊤)).mp hU₁.ge (U j₁) (𝟙 _)).2 ((Proj.twistingSheaf 𝒜 1).presheaf.map (U j₁).leTop.op (s j₀))
    have hbg₀ : P_N.basicOpen g₀ = U j₁ ⊓ U j₀ := by dsimp only [U]; rw [← nonvanishing_std (K := K) (Pi.single j₀ 1)]; exact Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus (U j₁).leTop (s j₀) (by rw [Scheme.Modules.nonvanishingLocus_map, hU₁]; exact le_inf le_rfl (by simp [U])) (hg₀.trans (by congr 2))
    let f' : Γ(W.toScheme, ⊤) := W.toScheme.presheaf.map (eqToHom (by simp)).op (W.ι.app W (i.app (U j₁) g₀))
    have hbf' : W.toScheme.basicOpen f' = W.ι ⁻¹ᵁ (W ⊓ i ⁻¹ᵁ U j₀) := by dsimp only [f']; rw [Scheme.basicOpen_res, top_inf_eq, ← Scheme.Hom.preimage_basicOpen, ← Scheme.Hom.preimage_basicOpen, hbg₀]; rfl
    have hf'_ne : f' ≠ 0 := fun hf0 ↦ by have hηW : (⟨genericPoint X, (genericPoint_specializes x₀).mem_open W.isOpen hj₁⟩ : W.toScheme) ∈ W.toScheme.basicOpen f' := (by rw [hbf']; exact ⟨(genericPoint_specializes x₀).mem_open W.isOpen hj₁, hj₀⟩); rw [hf0, Scheme.basicOpen_zero] at hηW; exact Set.notMem_empty _ hηW
    have hx₀_zero : (⟨x₀, hj₁⟩ : W.toScheme) ∈ W.toScheme.zeroLocus {f'} := by rw [Scheme.zeroLocus_singleton]; intro hmem; have hmem' : (⟨x₀, hj₁⟩ : W.toScheme) ∈ W.toScheme.basicOpen f' := hmem; rw [hbf'] at hmem'; exact hx₀ hmem'.2
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian i; have : IsLocallyNoetherian W.toScheme := LocallyOfFiniteType.isLocallyNoetherian W.ι; have : Nonempty W.toScheme := ⟨⟨x₀, hj₁⟩⟩; have : AlgebraicGeometry.IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
    obtain ⟨z', hz'max, _⟩ := Scheme.exists_maximal_mem_zeroLocus_specializes hx₀_zero; have hz'coht := Scheme.coheight_eq_one_of_maximal_mem_zeroLocus hf'_ne hz'max; let z : X := z'.1
    have hz_not : z ∉ i ⁻¹ᵁ U j₀ := fun hmem ↦ (by have hz0 := hz'max.prop; rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff, SetLike.mem_coe, hbf'] at hz0; exact hz0 ⟨z'.2, hmem⟩)
    let Z_cl : Closeds P_N := ⟨closure {i.base z}, isClosed_closure⟩; let I_Z := Scheme.IdealSheafData.vanishingIdeal Z_cl; have : AlgebraicGeometry.IsIntegral I_Z.subscheme := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure_singleton (i.base z)
    have hIZ_dim : topologicalKrullDim I_Z.subscheme = (k : WithBot ℕ∞) := by
      have : LocallyOfFiniteType (X ↘ Spec (.of K)) := (by rw [← (inferInstance : i.IsOver (Spec (.of K))).comp_over]; infer_instance)
      have himg_cl : i.base '' closure {z} = closure {i.base z} := subset_antisymm (Set.image_subset_iff.mpr (closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_preimage.mpr (subset_closure rfl))) (isClosed_closure.preimage i.base.hom.continuous))) (closure_minimal (Set.singleton_subset_iff.mpr ⟨z, subset_closure rfl, rfl⟩) (i.isClosedEmbedding.isClosedMap _ isClosed_closure))
      have hdim12 : topologicalKrullDim I_Z.subscheme = topologicalKrullDim (closure {z}) := by
        rw [topologicalKrullDim_eq_range I_Z.subschemeι.isClosedEmbedding.toIsEmbedding, Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal, show (Z_cl : Set P_N) = Set.range (i.base ∘ Subtype.val : closure {z} → P_N) by rw [Set.range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq, himg_cl]; rfl]
        exact (topologicalKrullDim_eq_range (i.isClosedEmbedding.toIsEmbedding.comp IsEmbedding.subtypeVal)).symm
      have hco : Order.coheight z = 1 := (coheight_eq_of_isOpenImmersion W.ι (x := z')).trans hz'coht; have hsum := coheight_add_height_eq_topologicalKrullDim K z; rw [hco, hdim] at hsum
      have hne : Order.height z ≠ ⊤ := fun ht ↦ (WithTop.coe_lt_top (k + 1)).ne' (WithBot.coe_inj.mp ((by simp : (1 : WithBot ℕ∞) + ↑(⊤ : ℕ∞) = ↑(⊤ : ℕ∞)).symm.trans (ht ▸ hsum)))
      rw [← ENat.natCast_toNat hne] at hsum; have h1 : 1 + (Order.height z).toNat = k + 1 := (by exact_mod_cast hsum); have hht_eq : Order.height z = (k : ℕ∞) := (by rw [← ENat.natCast_toNat hne, show (Order.height z).toNat = k by omega]); exact hdim12.trans (by rw [← height_eq_topologicalKrullDim_closure_singleton, hht_eq]; rfl)
    have hle_ker : i.ker ≤ I_Z := (by dsimp only [I_Z]; rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]; exact closure_minimal (Set.singleton_subset_iff.mpr (by change i.base z ∈ (i.ker.support : Set P_N); rw [Scheme.Hom.support_ker]; exact subset_closure ⟨z, rfl⟩)) i.ker.support.isClosed)
    let eX : X ≅ i.ker.subscheme := ⟨IsClosedImmersion.lift i.ker.subschemeι i (by rw [i.ker.ker_subschemeι]), IsClosedImmersion.lift i i.ker.subschemeι (by rw [i.ker.ker_subschemeι]), (cancel_mono i).mp (by simp [Category.assoc]), (cancel_mono i.ker.subschemeι).mp (by simp [Category.assoc])⟩
    let eF : F ≅ i.ker.pushforwardSubscheme := (Scheme.Modules.pushforwardCongr (IsClosedImmersion.lift_fac i.ker.subschemeι i _).symm).app (𝟙_ X.Modules) ≪≫ (Scheme.Modules.pushforwardComp eX.hom i.ker.subschemeι).symm.app (𝟙_ X.Modules) ≪≫ (Scheme.Modules.pushforward i.ker.subschemeι).mapIso (pushforwardUnitIsoOfIsIso eX)
    let π₀ := eF.hom ≫ Scheme.IdealSheafData.pushforwardSubschemeMap hle_ker; have : Epi π₀ := epi_comp _ _; have hzero : φ ≫ π₀ = 0 := by rw [(by change (F ◁ twistMulUnitHom (s j₀)) ≫ (ρ_ F).hom ≫ π₀ = _; rw [← MonoidalCategory.rightUnitor_naturality, ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc]; rfl : φ ≫ π₀ = (π₀ ▷ Proj.twistingSheaf 𝒜 (-1)) ≫ twistMulHom I_Z.pushforwardSubscheme (s j₀)), twistMulHom_pushforward_subscheme_eq_zero (i.base z) j₀ hz_not, comp_zero]
    let πQ : cokernel φ ⟶ I_Z.pushforwardSubscheme := cokernel.desc φ π₀ hzero; have : Epi πQ := epi_of_epi_fac (cokernel.π_desc φ π₀ hzero); let J := kernel πQ
    have hQ_supp : {x : P_N | Nontrivial ((cokernel φ).presheaf.stalk x)} ⊆ Set.range i.base ∩ (U j₀ : Set _)ᶜ := fun x hx ↦ ⟨by_contra fun hnot ↦ not_nontrivial_iff_subsingleton.mpr (subsingleton_stalk_cokernel_of_subsingleton (cokernel.π φ) (subsingleton_stalk_pushforward_of_notMem_range i hnot)) hx, fun hxU ↦ (have := isIso_restrictFunctor_twistMulHom F (Pi.single j₀ 1); not_nontrivial_iff_subsingleton.mpr (subsingleton_stalk_cokernel_of_restrict_isIso φ hxU)) hx⟩
    have hsub_dim : topologicalKrullDim ↥(Set.range i.base ∩ (U j₀ : Set _)ᶜ) ≤ (k : WithBot ℕ∞) := topologicalKrullDim_cut_le i.isClosedEmbedding.isClosed_range (U j₀) (fun Z hZ ↦ ⟨⟨Set.univ, (Set.range_eq_univ.mpr (Set.rangeFactorization_surjective (f := i.base))) ▸ (Set.image_univ (f := Set.rangeFactorization i.base)) ▸ ((IrreducibleSpace.isIrreducible_univ X).image _ (i.base.hom.continuous.subtype_mk _).continuousOn), isClosed_univ⟩, lt_of_le_of_ne (Set.subset_univ _) fun heq ↦ hZ (by rw [heq]; trivial : (⟨i.base (genericPoint X), genericPoint X, rfl⟩ : ↥(Set.range i.base)) ∈ _) hj₀⟩) (by rw [← topologicalKrullDim_eq_range i.isClosedEmbedding.toIsEmbedding, hdim])
    have : F.IsQuasicoherent := inferInstance; have : F.IsFiniteType := inferInstance; have : (cokernel φ).IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel φ; have : (cokernel φ).IsFiniteType := Scheme.Modules.isFiniteType_cokernel φ; have : I_Z.pushforwardSubscheme.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward _ I_Z.subschemeι; have : I_Z.pushforwardSubscheme.IsFinitePresentation := Scheme.Modules.isFinitePresentation_pushforward_of_isFinite I_Z.subschemeι _; have : I_Z.pushforwardSubscheme.IsFiniteType := inferInstance; have : J.IsFinitePresentation := Scheme.Modules.isFinitePresentation_kernel πQ; have : J.IsQuasicoherent := Scheme.Modules.isQuasicoherent_of_isFinitePresentation _; have : J.IsFiniteType := Scheme.Modules.isFiniteType_of_isFinitePresentation _
    have hQ_dim := (IsEmbedding.inclusion hQ_supp).isInducing.topologicalKrullDim_le.trans hsub_dim; have hJ_dim := (IsEmbedding.inclusion (fun x hx ↦ by_contra fun hxQ ↦ by rw [Set.mem_ofPred_eq] at hx hxQ; exact (not_nontrivial_iff_subsingleton.mpr (subsingleton_stalk_kernel_of_subsingleton (kernel.ι πQ) (not_nontrivial_iff_subsingleton.mp hxQ))) hx : {x : P_N | Nontrivial (J.presheaf.stalk x)} ⊆ _)).isInducing.topologicalKrullDim_le.trans hQ_dim
    have : IsLocallyNoetherian I_Z.subscheme := LocallyOfFiniteType.isLocallyNoetherian I_Z.subschemeι; have : CompactSpace I_Z.subscheme := I_Z.subschemeι.isClosedEmbedding.compactSpace; have : AlgebraicGeometry.IsNoetherian I_Z.subscheme := ⟨⟩; have : TopologicalSpace.NoetherianSpace I_Z.subscheme := IsNoetherian.noetherianSpace
    obtain ⟨PQ, hPQdeg, hPQ⟩ := exists_hilbertPoly_of_dim_support_le K N k (cokernel φ) hQ_dim; obtain ⟨PJ, hPJdeg, hPJ⟩ := exists_hilbertPoly_of_dim_support_le K N k J hJ_dim; obtain ⟨PZ, hPZdeg, hPZpos, hPZ⟩ := ih I_Z.subscheme I_Z.subschemeι hIZ_dim
    have hPQ_eq (n : ℤ) : PQ.eval (n : ℚ) = PJ.eval (n : ℚ) + PZ.eval (n : ℚ) := (by have hadd := eulerChar_twist_shortExact n (TauCeti.kernelSequence_shortExact πQ); rw [← hPQ n, ← hPJ n, ← hPZ n, eulerChar_pullback_twistingSheaf I_Z.subschemeι n]; exact_mod_cast hadd)
    obtain ⟨m₀, hm₀⟩ := exists_subsingleton_cohomology_tensor_twistingSheaf J; obtain ⟨hPQdeg_eq, hPQpos⟩ := natDegree_eq_and_pos_leadingCoeff_of_le_eval hPQdeg hPZdeg hPZpos ⟨m₀, fun n hn ↦ by rw [hPQ_eq n, le_add_iff_nonneg_left, ← hPJ n, eulerChar_eq_eulerCharBelow_of_ge K P_N _ (fun q hq ↦ hm₀ n hn q hq), Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_zero]; simp⟩
    have hdiff (n : ℤ) : ((eulerChar K X ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 n)) : ℚ) - (eulerChar K X ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 (n - 1))) : ℚ)) = PQ.eval (n : ℚ) := (by have hadd := eulerChar_twist_shortExact n (TauCeti.cokernelSequence_shortExact φ); rw [eulerChar_iso K P_N (twistNegOneTensorIso F n)] at hadd; rw [eulerChar_pullback_twistingSheaf i n, eulerChar_pullback_twistingSheaf i (n - 1), ← hPQ n]; exact_mod_cast (by linarith : _ = _))
    obtain ⟨P, _, hPdeglead, hP⟩ := exists_poly_of_sub_eq (fun n ↦ (eulerChar K X ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 n)) : ℚ)) PQ hdiff; obtain ⟨hPdeg, hPlead⟩ := hPdeglead fun h0 ↦ by rw [h0, Polynomial.leadingCoeff_zero] at hPQpos; exact lt_irrefl _ hPQpos
    exact ⟨P, hPdeg.trans (congrArg (· + 1) hPQdeg_eq), by rw [hPlead]; positivity, hP⟩
end Integral
end Lib.AlgebraicGeometry.AbelianVariety
