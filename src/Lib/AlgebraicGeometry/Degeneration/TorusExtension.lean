module

public import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeRank
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeDiscrete
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic

/-!
# Local Compactness, Uniformizer Extension, and Galois Descent for Tate Tori

Develops:
1. `properSpace_of_moduleFinite_spectralNorm` and `exists_uniformizer_of_finite_ext`:
   properness and uniformizer existence for finite extensions of complete local DVFs.
2. `existsUnique_extend_from_polyannulus_of_uniformizer` and `extend_from_polyannulus_functorial`:
   unique extension and functoriality from `torusPolyannulus` using a uniformizer with
   `(1 + δ)⁻¹ ≤ ‖π‖ < 1`.
3. `spectralNorm_algEquiv_eq` and `ker_eq_map_of_isGalois`: Galois invariance of the spectral
   norm and descent of Tate period lattices across finite Galois extensions.
4. `exists_galois_splitting_ext_for_periods`: existence of a finite Galois splitting extension
   adjoining `M`-th roots of period basis coordinates and all `M`-th roots of unity.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open IsLocalRing Metric Polynomial

section FiniteExtensionNorm

/-- A finite field extension `F` of `DVRFrac V E` (with `V` complete and finite residue field),
equipped with `spectralNorm.normedField`, is a proper metric space. -/
theorem properSpace_of_moduleFinite_spectralNorm {V E F : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V]
    [Field E] [Algebra V E] [IsFractionRing V E] [Finite (ResidueField V)]
    [Field F] [Algebra (DVRFrac V E) F] [Module.Finite (DVRFrac V E) F] :
    let : NormedField F := spectralNorm.normedField (DVRFrac V E) F
    ProperSpace F := by
  let : NormedField F := spectralNorm.normedField (DVRFrac V E) F
  let : NormedAlgebra (DVRFrac V E) F := spectralNorm.normedAlgebra (DVRFrac V E) F
  exact FiniteDimensional.proper (DVRFrac V E) F

/-- Every finite field extension `F / DVRFrac V E` (equipped with `spectralNorm.normedField`)
has a uniformizer `π : Fˣ` generating the value group `‖Fˣ‖ = ⟨‖π‖⟩`. -/
theorem exists_uniformizer_of_finite_ext {V E F : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V]
    [Field E] [Algebra V E] [IsFractionRing V E]
    [Field F] [Algebra (DVRFrac V E) F] [Module.Finite (DVRFrac V E) F] :
    let : NormedField F := spectralNorm.normedField (DVRFrac V E) F
    ∃ π : Fˣ, 0 < ‖(π : F)‖ ∧ ‖(π : F)‖ < 1 ∧
      (∀ x : Fˣ, ∃ k : ℤ, ‖(x : F)‖ = ‖(π : F)‖ ^ k) ∧
      (∀ y : Fˣ, ‖(y : F)‖ < 1 → ‖(y : F)‖ ≤ ‖(π : F)‖) := by
  classical
  let K := DVRFrac V E
  let : NormedField F := spectralNorm.normedField K F
  let : NormedAlgebra K F := spectralNorm.normedAlgebra K F
  let S : Set ℝ := {t : ℝ | (1 / 2 : ℝ) ≤ t ∧ t < 1 ∧ ∃ x : Fˣ, ‖(x : F)‖ = t}
  have hS_ne : S.Nonempty := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
    have hπ0 : ‖algebraMap K F (algebraMap V K ϖ)‖ = (1 / 2 : ℝ) := by rw [norm_algebraMap', norm_uniformizer_eq hϖ]
    exact ⟨1 / 2, le_rfl, by norm_num, Units.mk0 _ (norm_ne_zero_iff.mp (by rw [hπ0]; norm_num)), by simpa using hπ0⟩
  have hS_fin : S.Finite := by
    refine (finite_spectralNorm_range_of_finrank_le (Module.finrank K F)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)).subset ?_
    rintro t ⟨ht_lo, ht_lt, x, rfl⟩
    exact ⟨ht_lo, ht_lt.le, exists_norm_pow_eq_half_zpow_of_finrank_le le_rfl x.ne_zero⟩
  obtain ⟨ht_lo, ht_lt, π, hπ_eq⟩ :=
    hS_fin.mem_toFinset.mp (hS_fin.toFinset.max'_mem ⟨hS_ne.some, hS_fin.mem_toFinset.mpr hS_ne.some_mem⟩)
  let r : ℝ := ‖(π : F)‖
  have hr_pos : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ht_lo.trans_eq hπ_eq.symm)
  have hr_lt1 : r < 1 := lt_of_eq_of_lt hπ_eq ht_lt
  have hval : ∀ x : Fˣ, ∃ k : ℤ, ‖(x : F)‖ = r ^ k := fun x ↦ by
    let k : ℤ := Int.floor (Real.log ‖(x : F)‖ / Real.log r)
    have hlog_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt1
    have hx_pos : 0 < ‖(x : F)‖ := norm_pos_iff.mpr x.ne_zero
    have hlo_log : ((k : ℝ) + 1) * Real.log r < Real.log ‖(x : F)‖ :=
      (mul_lt_mul_of_neg_right (Int.lt_floor_add_one _) hlog_neg).trans_eq (div_mul_cancel₀ _ hlog_neg.ne)
    have hhi_log : Real.log ‖(x : F)‖ ≤ (k : ℝ) * Real.log r := by
      rw [← div_mul_cancel₀ (Real.log ‖(x : F)‖) hlog_neg.ne]
      exact mul_le_mul_of_nonpos_right (Int.floor_le _) hlog_neg.le
    have hrk_pos : 0 < r ^ k := zpow_pos hr_pos k
    have hlo : r ^ (k + 1) < ‖(x : F)‖ := by
      rw [← Real.exp_log hx_pos, ← Real.rpow_intCast r (k + 1), Real.rpow_def_of_pos hr_pos]
      exact Real.exp_lt_exp.mpr (by push_cast; linarith)
    have hhi : ‖(x : F)‖ ≤ r ^ k := by
      rw [← Real.exp_log hx_pos, ← Real.rpow_intCast r k, Real.rpow_def_of_pos hr_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    let q : Fˣ := x * π ^ (-k)
    have hq_norm : ‖(q : F)‖ = ‖(x : F)‖ * (r ^ k)⁻¹ := by
      simp [q, Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow, zpow_neg, r]
    have hq_gt : r < ‖(q : F)‖ := by
      rw [hq_norm, lt_mul_inv_iff₀ hrk_pos, ← zpow_one_add₀ hr_pos.ne', add_comm 1 k]; exact hlo
    have hq_le : ‖(q : F)‖ ≤ 1 := by rw [hq_norm, mul_inv_le_iff₀ hrk_pos, one_mul]; exact hhi
    have hq_eq1 : ‖(q : F)‖ = 1 := by
      by_contra hne
      have hq_mem : ‖(q : F)‖ ∈ S :=
        ⟨(hπ_eq.symm ▸ ht_lo).trans hq_gt.le, lt_of_le_of_ne hq_le hne, q, rfl⟩
      linarith [hS_fin.toFinset.le_max' ‖(q : F)‖ (hS_fin.mem_toFinset.mpr hq_mem), hπ_eq]
    rw [hq_norm] at hq_eq1
    exact ⟨k, (mul_inv_eq_one₀ hrk_pos.ne').mp hq_eq1⟩
  refine ⟨π, hr_pos, hr_lt1, hval, fun y hy ↦ ?_⟩
  obtain ⟨k, hk⟩ := hval y
  have hk_pos : 1 ≤ k := by
    by_contra! hk0
    have h1 : 1 ≤ r ^ k := by rw [← zpow_zero r]; exact zpow_le_zpow_right_of_le_one₀ hr_pos hr_lt1.le (by omega)
    linarith [hy, hk]
  rw [hk]; conv_rhs => rw [← zpow_one ‖(π : F)‖]
  exact zpow_le_zpow_right_of_le_one₀ hr_pos hr_lt1.le hk_pos

end FiniteExtensionNorm

section UniformizerPolyannulusExtension

private lemma unitTorus_sub_polyannulus {K : Type*} [NormedField K] {g : ℕ} {δ : ℝ} (hδ0 : 0 < δ) :
    unitTorusPoints K g ⊆ torusPolyannulus K g δ := fun _ hx i ↦ ⟨by linarith [hx i], by linarith [hx i]⟩

private lemma basis_unit_mem_polyannulus {K : Type*} [NormedField K] {g : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {π : Kˣ} (hπ_lo : (1 + δ)⁻¹ ≤ ‖(π : K)‖) (hπ_hi : ‖(π : K)‖ < 1)
    (i : Fin g) :
    Function.update (1 : Fin g → Kˣ) i π ∈ torusPolyannulus K g δ ∧
      (Function.update (1 : Fin g → Kˣ) i π)⁻¹ ∈ torusPolyannulus K g δ := by
  have h1m : 1 - δ ≤ (1 + δ)⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ (by linarith)]; nlinarith [mul_self_nonneg δ]
  have hπ_pos : 0 < ‖(π : K)‖ := norm_pos_iff.mpr π.ne_zero
  have hinv_hi : ‖(π⁻¹ : Kˣ).val‖ ≤ 1 + δ := by
    rw [Units.val_inv_eq_inv_val, norm_inv, inv_le_comm₀ hπ_pos (by linarith)]; exact hπ_lo
  have hinv_lo : 1 - δ ≤ ‖(π⁻¹ : Kˣ).val‖ := by
    rw [Units.val_inv_eq_inv_val, norm_inv]; linarith [(one_le_inv₀ hπ_pos).mpr hπ_hi.le]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hj : j = i
    · rw [hj, Function.update_self]; exact ⟨h1m.trans hπ_lo, hπ_hi.le.trans (by linarith)⟩
    · simp only [Function.update_of_ne hj, Pi.one_apply, Units.val_one, norm_one]; exact ⟨by linarith, by linarith⟩
  · by_cases hj : j = i
    · rw [hj, Pi.inv_apply, Function.update_self]; exact ⟨hinv_lo, hinv_hi⟩
    · simp only [Pi.inv_apply, Function.update_of_ne hj, Pi.one_apply, inv_one, Units.val_one, norm_one]
      exact ⟨by linarith, by linarith⟩

/-- A local homomorphism on `torusPolyannulus K g δ` extends uniquely to `(Fin g → Kˣ) →* A`
whenever `K` has a uniformizer `π` with `(1 + δ)⁻¹ ≤ ‖π‖ < 1`. -/
theorem existsUnique_extend_from_polyannulus_of_uniformizer {K A : Type*} [NormedField K]
    [CommGroup A] {g : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {π : Kˣ} (hπ_lo : (1 + δ)⁻¹ ≤ ‖(π : K)‖) (hπ_hi : ‖(π : K)‖ < 1)
    (hπ_val : ∀ x : Kˣ, ∃ k : ℤ, ‖(x : K)‖ = ‖(π : K)‖ ^ k)
    (u_loc : torusPolyannulus K g δ → A)
    (h_mul : ∀ x y (hx : x ∈ torusPolyannulus K g δ) (hy : y ∈ torusPolyannulus K g δ)
      (hxy : x * y ∈ torusPolyannulus K g δ),
      u_loc ⟨x * y, hxy⟩ = u_loc ⟨x, hx⟩ * u_loc ⟨y, hy⟩) :
    ∃! u : (Fin g → Kˣ) →* A, ∀ x (hx : x ∈ torusPolyannulus K g δ), u x = u_loc ⟨x, hx⟩ := by
  classical
  let e : Fin g → Fin g → Kˣ := fun i ↦ Function.update 1 i π
  have he_mem : ∀ i, e i ∈ torusPolyannulus K g δ := fun i ↦ (basis_unit_mem_polyannulus hδ0 hδ1 hπ_lo hπ_hi i).1
  have he_inv_mem : ∀ i, (e i)⁻¹ ∈ torusPolyannulus K g δ := fun i ↦ (basis_unit_mem_polyannulus hδ0 hδ1 hπ_lo hπ_hi i).2
  have h1_mem : (1 : Fin g → Kˣ) ∈ torusPolyannulus K g δ := unitTorus_sub_polyannulus hδ0 (unitTorusSubgroup K g).one_mem
  have h_one : u_loc ⟨1, h1_mem⟩ = 1 := by simpa using (h_mul 1 1 h1_mem h1_mem (by simpa using h1_mem)).symm
  have h_inv_e : ∀ i, u_loc ⟨(e i)⁻¹, he_inv_mem i⟩ = (u_loc ⟨e i, he_mem i⟩)⁻¹ := fun i ↦ by
    have hm := h_mul (e i) (e i)⁻¹ (he_mem i) (he_inv_mem i) (by simpa using h1_mem)
    rw [show (⟨e i * (e i)⁻¹, _⟩ : torusPolyannulus K g δ) = ⟨1, h1_mem⟩ from Subtype.ext (mul_inv_cancel _), h_one] at hm
    exact eq_inv_of_mul_eq_one_right hm.symm
  have hπ_pos : 0 < ‖(π : K)‖ := norm_pos_iff.mpr π.ne_zero
  let k : (Fin g → Kˣ) → Fin g → ℤ := fun x i ↦ Classical.choose (hπ_val (x i))
  have hk_spec : ∀ x i, ‖(x i : K)‖ = ‖(π : K)‖ ^ (k x i) := fun x i ↦ Classical.choose_spec (hπ_val (x i))
  have hk_one : k 1 = 0 := funext fun i ↦ (zpow_right_strictAnti₀ hπ_pos hπ_hi).injective <| by simp [← hk_spec 1 i]
  have hk_mul : ∀ x y, k (x * y) = k x + k y := fun x y ↦ funext fun i ↦
    (zpow_right_strictAnti₀ hπ_pos hπ_hi).injective <| by
      rw [Pi.add_apply, zpow_add₀ hπ_pos.ne', ← hk_spec x i, ← hk_spec y i, ← hk_spec (x * y) i]; simp
  have hprod_coord : ∀ (s : Finset (Fin g)) (f : Fin g → ℤ) (j : Fin g),
      (∏ i ∈ s, e i ^ f i) j = if j ∈ s then π ^ f j else 1 := fun s f j ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      simp only [Finset.prod_insert has, Pi.mul_apply, ih, Finset.mem_insert]
      by_cases hj : j = a <;> simp [hj, has, e]
  let w : (Fin g → Kˣ) → Fin g → Kˣ := fun x ↦ x * (∏ i : Fin g, e i ^ k x i)⁻¹
  have hw_mem : ∀ x, w x ∈ unitTorusPoints K g := fun x j ↦ by
    simp only [w, Pi.mul_apply, Pi.inv_apply, hprod_coord Finset.univ (k x) j, Finset.mem_univ, ↓reduceIte,
      Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, norm_mul, norm_inv, norm_zpow, hk_spec x j]
    exact mul_inv_cancel₀ (zpow_pos hπ_pos _).ne'
  have hw_mul : ∀ x y, w (x * y) = w x * w y := fun x y ↦ by
    simp only [w, hk_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, mul_inv]; ac_rfl
  have hw_one : w 1 = 1 := by simp [w, hk_one]
  let u : (Fin g → Kˣ) →* A :=
    { toFun := fun x ↦ (∏ i : Fin g, u_loc ⟨e i, he_mem i⟩ ^ k x i) * u_loc ⟨w x, unitTorus_sub_polyannulus hδ0 (hw_mem x)⟩
      map_one' := by
        simp only [hk_one, Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_mul]; simpa [hw_one] using h_one
      map_mul' := fun x y ↦ by
        simp only [hk_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
        have hwxy : w x * w y ∈ unitTorusPoints K g := hw_mul x y ▸ hw_mem (x * y)
        have hm := h_mul (w x) (w y) (unitTorus_sub_polyannulus hδ0 (hw_mem x))
          (unitTorus_sub_polyannulus hδ0 (hw_mem y)) (unitTorus_sub_polyannulus hδ0 hwxy)
        have hsub : (⟨w (x * y), unitTorus_sub_polyannulus hδ0 (hw_mem (x * y))⟩ : torusPolyannulus K g δ) =
            ⟨w x * w y, unitTorus_sub_polyannulus hδ0 hwxy⟩ := Subtype.ext (hw_mul x y)
        rw [← hsub] at hm; rw [hm]; ac_rfl }
  have h_pow_nat : ∀ (v : Fin g → Kˣ) (hv : v ∈ torusPolyannulus K g δ) (i : Fin g)
      (hcoord : ∀ j ≠ i, v j = 1)
      (hstep : ∀ m : ℕ, v ^ (m + 1) ∈ torusPolyannulus K g δ → ‖(v i : K)‖ ^ m ∈ Set.Icc (1 - δ) (1 + δ))
      (n : ℕ) (hn : v ^ n ∈ torusPolyannulus K g δ), u_loc ⟨v ^ n, hn⟩ = u_loc ⟨v, hv⟩ ^ n := by
    intro v hv i hcoord hstep n
    induction n with
    | zero => intro _; simpa using h_one
    | succ m ih =>
      intro hm1
      have hm : v ^ m ∈ torusPolyannulus K g δ := fun j ↦ by
        by_cases hj : j = i
        · rw [hj]; simpa [Units.val_pow_eq_pow_val, norm_pow] using hstep m hm1
        · simp only [Pi.pow_apply, hcoord j hj, one_pow, Units.val_one, norm_one]; exact ⟨by linarith, by linarith⟩
      rw [show (⟨v ^ (m + 1), hm1⟩ : torusPolyannulus K g δ) = ⟨v ^ m * v, by simpa [pow_succ] using hm1⟩ from
        Subtype.ext (pow_succ _ _), h_mul (v ^ m) v hm hv, ih hm, pow_succ]
  have h_pow_z : ∀ (i : Fin g) (z : ℤ) (hz : e i ^ z ∈ torusPolyannulus K g δ),
      u_loc ⟨e i ^ z, hz⟩ = u_loc ⟨e i, he_mem i⟩ ^ z := fun i z hz ↦ by
    cases z with
    | ofNat n =>
      exact (h_pow_nat (e i) (he_mem i) i (fun j hj ↦ Function.update_of_ne hj _ _)
        (fun m hm1 ↦ by
          have h1 := (hm1 i).1
          simp only [e, Pi.pow_apply, Function.update_self, Units.val_pow_eq_pow_val, norm_pow] at h1 ⊢
          exact ⟨h1.trans (pow_le_pow_of_le_one hπ_pos.le hπ_hi.le (Nat.le_succ m)),
            (pow_le_one₀ hπ_pos.le hπ_hi.le).trans (by linarith)⟩) n (by simpa using hz)).trans (by simp)
    | negSucc n =>
      have hz' : (e i)⁻¹ ^ (n + 1) ∈ torusPolyannulus K g δ := by rw [zpow_negSucc] at hz; rwa [inv_pow]
      have hsub : (⟨e i ^ Int.negSucc n, hz⟩ : torusPolyannulus K g δ) = ⟨(e i)⁻¹ ^ (n + 1), hz'⟩ :=
        Subtype.ext ((zpow_negSucc _ _).trans (inv_pow _ _).symm)
      have hinv_ge : 1 ≤ ‖(π⁻¹ : Kˣ).val‖ := by
        rw [Units.val_inv_eq_inv_val, norm_inv]; exact (one_le_inv₀ hπ_pos).mpr hπ_hi.le
      rw [hsub, h_pow_nat (e i)⁻¹ (he_inv_mem i) i (fun j hj ↦ by simp [e, Function.update_of_ne hj])
        (fun m hm1 ↦ by
          have h2 := (hm1 i).2
          simp only [e, Pi.pow_apply, Pi.inv_apply, Function.update_self, Units.val_pow_eq_pow_val, norm_pow] at h2 ⊢
          exact ⟨(by linarith : 1 - δ ≤ 1).trans (one_le_pow₀ hinv_ge),
            (pow_le_pow_right₀ hinv_ge (Nat.le_succ m)).trans h2⟩) (n + 1) hz', h_inv_e i, zpow_negSucc, inv_pow]
  refine ⟨u, fun x hx ↦ ?_, fun u' hu' ↦ DFunLike.ext u' u fun x ↦ ?_⟩
  · have hz_mem : ∀ i, e i ^ k x i ∈ torusPolyannulus K g δ := fun i j ↦ by
      by_cases hj : j = i
      · rw [hj]; simpa [Pi.pow_apply, Function.update_self, Units.val_zpow_eq_zpow_val, norm_zpow,
          ← hk_spec x i, e] using hx i
      · simp only [Pi.pow_apply, Function.update_of_ne hj, Pi.one_apply, one_zpow, Units.val_one, norm_one, e]
        exact ⟨by linarith, by linarith⟩
    have hpart : ∀ s : Finset (Fin g), (∏ i ∈ s, e i ^ k x i) * w x ∈ torusPolyannulus K g δ := fun s j ↦ by
      rw [Pi.mul_apply, hprod_coord s (k x) j]
      split_ifs with hj
      · have hxj : π ^ k x j * w x j = x j := by
          simp only [w, Pi.mul_apply, Pi.inv_apply, hprod_coord Finset.univ (k x) j, Finset.mem_univ, ↓reduceIte]
          rw [mul_left_comm, mul_inv_cancel, mul_one]
        rw [hxj]; exact hx j
      · rw [one_mul]; exact unitTorus_sub_polyannulus hδ0 (hw_mem x) j
    have hfin : ∀ s : Finset (Fin g), u_loc ⟨(∏ i ∈ s, e i ^ k x i) * w x, hpart s⟩ =
        (∏ i ∈ s, u_loc ⟨e i ^ k x i, hz_mem i⟩) * u_loc ⟨w x, unitTorus_sub_polyannulus hδ0 (hw_mem x)⟩ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        have hstep : (∏ i ∈ insert a s, e i ^ k x i) * w x = e a ^ k x a * ((∏ i ∈ s, e i ^ k x i) * w x) := by
          rw [Finset.prod_insert has, mul_assoc]
        rw [show (⟨(∏ i ∈ insert a s, e i ^ k x i) * w x, hpart (insert a s)⟩ : torusPolyannulus K g δ) =
            ⟨e a ^ k x a * ((∏ i ∈ s, e i ^ k x i) * w x), hstep ▸ hpart (insert a s)⟩ from Subtype.ext hstep,
          h_mul _ _ (hz_mem a) (hpart s), ih, Finset.prod_insert has, mul_assoc]
    dsimp only [u, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [show (⟨x, hx⟩ : torusPolyannulus K g δ) = ⟨(∏ i : Fin g, e i ^ k x i) * w x, hpart Finset.univ⟩ from
      Subtype.ext (by simp [w]), hfin Finset.univ]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ (h_pow_z i (k x i) (hz_mem i)).symm
  · calc u' x = u' ((∏ i : Fin g, e i ^ k x i) * w x) := by simp [w]
      _ = (∏ i : Fin g, u' (e i) ^ k x i) * u' (w x) := by simp [map_mul, map_prod, map_zpow]
      _ = u x := by
          dsimp only [u, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [hu' (w x) (unitTorus_sub_polyannulus hδ0 (hw_mem x))]
          congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [hu' (e i) (he_mem i)]

/-- Functoriality of extensions from `torusPolyannulus` across an isometric field homomorphism. -/
theorem extend_from_polyannulus_functorial {K₁ K₂ A₁ A₂ : Type*} [NormedField K₁] [NormedField K₂]
    [CommGroup A₁] [CommGroup A₂] {g : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {π₁ : K₁ˣ} (hπ_lo : (1 + δ)⁻¹ ≤ ‖(π₁ : K₁)‖) (hπ_hi : ‖(π₁ : K₁)‖ < 1)
    (hπ_val : ∀ x : K₁ˣ, ∃ k : ℤ, ‖(x : K₁)‖ = ‖(π₁ : K₁)‖ ^ k)
    (ι : K₁ →+* K₂) (hι : ∀ x : K₁, ‖ι x‖ = ‖x‖) (f : A₁ →* A₂)
    (u_loc₁ : torusPolyannulus K₁ g δ → A₁) (u_loc₂ : torusPolyannulus K₂ g δ → A₂)
    (u₁ : (Fin g → K₁ˣ) →* A₁) (u₂ : (Fin g → K₂ˣ) →* A₂)
    (hu₁ : ∀ x (hx : x ∈ torusPolyannulus K₁ g δ), u₁ x = u_loc₁ ⟨x, hx⟩)
    (hu₂ : ∀ x (hx : x ∈ torusPolyannulus K₂ g δ), u₂ x = u_loc₂ ⟨x, hx⟩)
    (hloc : ∀ x (hx : x ∈ torusPolyannulus K₁ g δ),
      f (u_loc₁ ⟨x, hx⟩) = u_loc₂ ⟨torusMap ι g x, fun i ↦ by simpa [torusMap, hι] using hx i⟩) :
    ∀ x : Fin g → K₁ˣ, f (u₁ x) = u₂ (torusMap ι g x) := by
  have hmul : ∀ x y (hx : x ∈ torusPolyannulus K₁ g δ) (hy : y ∈ torusPolyannulus K₁ g δ)
      (hxy : x * y ∈ torusPolyannulus K₁ g δ),
      f (u_loc₁ ⟨x * y, hxy⟩) = f (u_loc₁ ⟨x, hx⟩) * f (u_loc₁ ⟨y, hy⟩) := fun x y hx hy hxy ↦ by
    rw [← hu₁ _ hxy, ← hu₁ _ hx, ← hu₁ _ hy, map_mul, map_mul]
  obtain ⟨_, _, huniq⟩ := existsUnique_extend_from_polyannulus_of_uniformizer hδ0 hδ1 hπ_lo hπ_hi hπ_val
    (fun x ↦ f (u_loc₁ x)) hmul
  have h1 : f.comp u₁ = u₂.comp (torusMap ι g) := by
    rw [huniq (f.comp u₁) fun x hx ↦ by simp [hu₁ x hx],
      huniq (u₂.comp (torusMap ι g)) fun x hx ↦ by
        simp only [MonoidHom.comp_apply]
        rw [hu₂ _ (fun i ↦ by simpa [torusMap, hι] using hx i), ← hloc x hx]]
  exact DFunLike.congr_fun h1

end UniformizerPolyannulusExtension

section GaloisDescent

/-- Any `K`-automorphism of a finite extension `L / K` preserves `spectralNorm`. -/
theorem spectralNorm_algEquiv_eq {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Field L] [Algebra K L] [Module.Finite K L] (σ : L ≃ₐ[K] L) (x : L) :
    let : NormedField L := spectralNorm.normedField K L
    ‖σ x‖ = ‖x‖ := by
  let : NormedField L := spectralNorm.normedField K L
  let : NormedAlgebra K L := spectralNorm.normedAlgebra K L
  by_cases hx : x = 0
  · simp [hx]
  have halg : IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic x
  have halgσ : IsAlgebraic K (σ x) := Algebra.IsAlgebraic.isAlgebraic (σ x)
  have hdeg : (minpoly K x).natDegree = (minpoly K (σ x)).natDegree := by rw [minpoly.algEquiv_eq σ x]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (minpoly.natDegree_pos halg.isIntegral).ne').mp
  conv_lhs => rw [hdeg]
  rw [NormedAlgebra.norm_pow_natDegree_minpoly_eq_norm_coeff_zero K halgσ,
    NormedAlgebra.norm_pow_natDegree_minpoly_eq_norm_coeff_zero K halg, minpoly.algEquiv_eq σ x]

/-- Descent of a Tate period kernel across a finite Galois extension `F₁ / E₁`. -/
theorem ker_eq_map_of_isGalois {E₁ F₁ A₁ A₂ : Type*} [NontriviallyNormedField E₁]
    [IsUltrametricDist E₁] [CompleteSpace E₁] [Field F₁] [Algebra E₁ F₁] [IsGalois E₁ F₁]
    [Module.Finite E₁ F₁] [CommGroup A₁] [CommGroup A₂] {g : ℕ}
    (u₁ : (Fin g → E₁ˣ) →* A₁) (u₂ : (Fin g → F₁ˣ) →* A₂) (f : A₁ →* A₂) (hf_inj : Function.Injective f)
    (h_comm : ∀ x : Fin g → E₁ˣ, f (u₁ x) = u₂ (torusMap (algebraMap E₁ F₁) g x))
    (h_gal : ∀ (σ : F₁ ≃ₐ[E₁] F₁) (y : Fin g → F₁ˣ), y ∈ u₂.ker → torusMap σ.toRingHom g y ∈ u₂.ker)
    (h_unit : let : NormedField F₁ := spectralNorm.normedField E₁ F₁
      ∀ w ∈ unitTorusSubgroup F₁ g, w ∈ u₂.ker → w = 1) :
    u₂.ker = u₁.ker.map (torusMap (algebraMap E₁ F₁) g) := by
  let : NormedField F₁ := spectralNorm.normedField E₁ F₁
  refine le_antisymm (fun y hy ↦ ?_) (by rintro _ ⟨x, hx, rfl⟩; rw [MonoidHom.mem_ker, ← h_comm x, hx, map_one])
  have hy_fix : ∀ (σ : F₁ ≃ₐ[E₁] F₁) (i : Fin g), σ (y i : F₁) = (y i : F₁) := fun σ i ↦ by
    have hmem_ker : torusMap σ.toRingHom g y * y⁻¹ ∈ u₂.ker := u₂.ker.mul_mem (h_gal σ y hy) (u₂.ker.inv_mem hy)
    have hmem_unit : torusMap σ.toRingHom g y * y⁻¹ ∈ unitTorusSubgroup F₁ g := fun j ↦ by
      dsimp only [torusMap, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map]
      change ‖σ (y j : F₁) * (y j : F₁)⁻¹‖ = 1
      rw [norm_mul, norm_inv, spectralNorm_algEquiv_eq, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (y j).ne_zero)]
    have h1 := congrFun (h_unit _ hmem_unit hmem_ker) i
    have h2 : Units.map σ.toRingHom.toMonoidHom (y i) * (y i)⁻¹ = 1 := h1
    simpa [torusMap] using congr_arg Units.val (mul_inv_eq_one.mp h2)
  choose x_val hx_val using fun i ↦ (IsGalois.mem_range_algebraMap_iff_fixed (y i : F₁)).mpr fun σ ↦ hy_fix σ i
  have hx0 : ∀ i, x_val i ≠ 0 := fun i h0 ↦ (y i).ne_zero (by rw [← hx_val i, h0, map_zero])
  let x : Fin g → E₁ˣ := fun i ↦ Units.mk0 (x_val i) (hx0 i)
  have hxy : torusMap (algebraMap E₁ F₁) g x = y := funext fun i ↦ Units.ext (by simp [torusMap, x, hx_val i])
  refine ⟨x, ?_, hxy⟩
  change x ∈ u₁.ker; rw [MonoidHom.mem_ker]
  exact hf_inj (by rw [h_comm x, hxy, hy, map_one])

/-- Given `CharZero E₁`, `b : Fin g → Fin g → E₁ˣ`, and `0 < M`, there exists a finite Galois
extension `F₁ / E₁` adjoining `M`-th roots of all `b j i` and containing all `M`-th roots of unity. -/
theorem exists_galois_splitting_ext_for_periods (E₁ : Type) [Field E₁] [CharZero E₁]
    {g : ℕ} (b : Fin g → Fin g → E₁ˣ) {M : ℕ} (hM : 0 < M) :
    ∃ (F₁ : Type) (_ : Field F₁) (_ : Algebra E₁ F₁) (_ : Module.Finite E₁ F₁) (_ : IsGalois E₁ F₁),
      (∀ j i, ∃ r : F₁ˣ, r ^ M = Units.map (algebraMap E₁ F₁).toMonoidHom (b j i)) ∧
      (∃ ζ : F₁, IsPrimitiveRoot ζ M) ∧ Nat.card {ζ : F₁ˣ // ζ ^ M = 1} = M := by
  classical
  let pM : Polynomial E₁ := X ^ M - 1
  let pb : Polynomial E₁ := ∏ j : Fin g, ∏ i : Fin g, (X ^ M - C (b j i : E₁))
  let f : Polynomial E₁ := pM * pb
  have hf0 : f ≠ 0 := mul_ne_zero (monic_X_pow_sub_C (1 : E₁) hM.ne').ne_zero
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (monic_X_pow_sub_C _ hM.ne').ne_zero)
  let F₁ : Type := f.SplittingField
  have hf_split : (f.map (algebraMap E₁ F₁)).Splits := SplittingField.splits f
  have hf_map0 : f.map (algebraMap E₁ F₁) ≠ 0 := map_ne_zero hf0
  have hpM_split : (X ^ M - 1 : F₁[X]).Splits := by
    simpa [pM] using hf_split.of_dvd hf_map0 (Polynomial.map_dvd _ (dvd_mul_right pM pb))
  have : Normal E₁ F₁ := Normal.of_isSplittingField f
  refine ⟨F₁, inferInstance, inferInstance, inferInstance, {}, fun j i ↦ ?_, ?_, ?_⟩
  · have hdvd : X ^ M - C (b j i : E₁) ∣ f := ((Finset.dvd_prod_of_mem (fun i ↦ X ^ M - C (b j i : E₁))
      (Finset.mem_univ i)).trans (Finset.dvd_prod_of_mem (fun j ↦ ∏ i : Fin g, (X ^ M - C (b j i : E₁)))
      (Finset.mem_univ j))).trans (dvd_mul_left pb pM)
    have hdeg : ((X ^ M - C (b j i : E₁)).map (algebraMap E₁ F₁)).degree ≠ 0 := by
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, degree_X_pow_sub_C hM]; exact Nat.cast_ne_zero.mpr hM.ne'
    obtain ⟨r, hr⟩ := Splits.exists_eval_eq_zero (hf_split.of_dvd hf_map0 (Polynomial.map_dvd _ hdvd)) hdeg
    rw [eval_map, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at hr
    have hr0 : r ≠ 0 := fun h0 ↦ (b j i).ne_zero
      ((algebraMap E₁ F₁).injective (by simpa [h0, zero_pow hM.ne'] using hr.symm))
    exact ⟨Units.mk0 r hr0, Units.ext (by simpa using hr)⟩
  · obtain ⟨ζ, hζ⟩ := Splits.exists_eval_eq_zero
      (hpM_split.of_dvd (monic_X_pow_sub_C (1 : F₁) hM.ne').ne_zero (cyclotomic.dvd_X_pow_sub_one M F₁))
      (degree_cyclotomic_pos M F₁ hM).ne'
    exact ⟨ζ, (isRoot_cyclotomic_iff_charZero hM).mp hζ⟩
  · let q : Polynomial F₁ := X ^ M - 1
    have hsep : q.Separable := separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hM.ne') one_ne_zero
    have hcard : Fintype.card (q.rootSet F₁) = M := by
      rw [card_rootSet_eq_natDegree hsep (by simpa [q] using hpM_split)]; unfold q; rw [← C_1, natDegree_X_pow_sub_C]
    let e : {ζ : F₁ˣ // ζ ^ M = 1} ≃ q.rootSet F₁ :=
      { toFun := fun ⟨ζ, hζ⟩ ↦ ⟨(ζ : F₁), (mem_rootSet_of_ne hsep.ne_zero).mpr (by simp [q, ← Units.val_pow_eq_pow_val, hζ])⟩
        invFun := fun ⟨r, hr⟩ ↦ by
          have hrm : r ^ M = 1 := by simpa [q, sub_eq_zero] using (mem_rootSet_of_ne hsep.ne_zero).mp hr
          have hr0 : r ≠ 0 := fun h0 ↦ by simp [h0, zero_pow hM.ne'] at hrm
          exact ⟨Units.mk0 r hr0, Units.ext (by simpa [Units.val_pow_eq_pow_val] using hrm)⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Units.ext rfl)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, hcard]

end GaloisDescent

end Lib.AlgebraicGeometry.Degeneration
