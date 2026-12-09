module

public import Lib.HilbertGalois.Rational.KernelTransportDefs
public import Lib.HilbertGalois.Rational.ShiftedKernelDefs
import Lib.General.NumberTheory.CoefficientRings
import Lib.HilbertGalois.Rational.KernelGammaCoords
import Lib.HilbertGalois.Rational.KernelLiftProps
import Lib.HilbertGalois.Rational.RealQuadDifferent
import Lib.HilbertGalois.Rational.RealQuadOddNarrowClass
import Lib.HilbertModularForms.Analytic.Components
import Lib.HilbertModularForms.Analytic.PolarizationData
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal

/-!
# Strong-approximation matrices `γ_c`, integral coordinates, and `Γ_c(𝔫')`-invariance

* `squareClassPolarization_t_one`: `P'.t 1 = 1`.
* `squareClassMatrix_spec`: `γ_c ∈ SL₂(K_d)` satisfies `g_c = γ_c · g_1 · scalar(x_c) · u_c` with
  `u_c ∈ principalLevel 𝔫'`.
* `exists_squareClassMatrix_inv_coords`: extracts integral coordinates `(p₁, q₁, r₁, s₁) ∈ 𝔟' × 𝔟 × 𝔟' × 𝔟`
  for `γ_c⁻¹` with `p₁ ≡ B`, `s₁ ≡ 1 (mod 𝔫')`.
* `conj_squareClassMatrix_mem_Gamma` & `kernelLiftComponents_gamma_inv`: `Γ_c(𝔫')`-invariance of
  `kernelLiftComponents`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

private abbrev RQd (d : ℕ) := realQuadField d
private abbrev AFQ (d : ℕ) := 𝔸ᶠ[𝓞 (realQuadField d), realQuadField d]
private abbrev FIQ (d : ℕ) := FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)

/-- `squareClassPolarization` satisfies `t 1 = 1`. -/
theorem squareClassPolarization_t_one (d : ℕ) (𝔫' : (Ideal (𝓞 (realQuadField d)))⁰)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c) :
    (squareClassPolarization d 𝔫' hsurj).t 1 = 1 := by
  simp [squareClassPolarization, squareClassIdeal]

private def scSwapSL {R : Type*} [CommRing R] : GL (Fin 2) R :=
  ⟨!![0, -1; 1, 0], !![0, 1; -1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private def scLowerLeftGL {R : Type*} [CommRing R] (x : R) : GL (Fin 2) R :=
  scSwapSL * Matrix.GeneralLinearGroup.upperRightHom (-x) * scSwapSL⁻¹

private theorem coe_scLowerLeftGL {R : Type*} [CommRing R] (x : R) :
    (scLowerLeftGL x : Matrix (Fin 2) (Fin 2) R) = !![1, 0; x, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scLowerLeftGL, scSwapSL, Matrix.mul_apply, Fin.sum_univ_two]

private theorem diagGL_inv_eq_unipotents {R : Type*} [CommRing R] (a : Rˣ) :
    TauCeti.diagGL ![a, a⁻¹] = Matrix.GeneralLinearGroup.upperRightHom (a : R) *
      scLowerLeftGL (-((a⁻¹ : Rˣ) : R)) * Matrix.GeneralLinearGroup.upperRightHom ((a : R) - 1) *
      scLowerLeftGL 1 * Matrix.GeneralLinearGroup.upperRightHom (-1) := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [coe_scLowerLeftGL, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [mul_sub, mul_one, Units.inv_mul]; ring
  · ring

private theorem sc_inv_mem_closure {G : Type*} [Group G] [TopologicalSpace G] (hinv : Continuous (fun x : G ↦ x⁻¹))
    (H : Subgroup G) {x : G} (hx : x ∈ closure (H : Set G)) : x⁻¹ ∈ closure (H : Set G) :=
  (isClosed_closure.preimage hinv).closure_subset_iff.2 (fun _ hy ↦ subset_closure (H.inv_mem hy)) hx

private theorem sc_mul_mem_closure {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (H : Subgroup G) {x y : G} (hx : x ∈ closure (H : Set G)) (hy : y ∈ closure (H : Set G)) :
    x * y ∈ closure (H : Set G) :=
  (isClosed_closure.preimage (continuous_id.mul continuous_const)).closure_subset_iff.2 (fun _ ha ↦
    (isClosed_closure.preimage (continuous_const.mul continuous_id)).closure_subset_iff.2 (fun _ hb ↦ subset_closure (H.mul_mem ha hb)) hy) hx

private theorem exists_sl2_approx_diag {F : Type*} [Field F] [NumberField F] {M : Ideal (𝓞 F)} (hM : M ≠ ⊥)
    (a : 𝔸ᶠ[𝓞 F, F]ˣ) : ∃ γ : GL (Fin 2) F, γ.det = 1 ∧ ∃ u ∈ principalLevel F (Fin 2) M, diagGL a a⁻¹ = diagEmb γ * u := by
  let H : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := (MonoidHom.ker (Matrix.GeneralLinearGroup.det : GL (Fin 2) F →* Fˣ)).map diagEmb
  let S : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := closure (H : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
  have hinv {x} (hx : x ∈ S) : x⁻¹ ∈ S := sc_inv_mem_closure (Units.continuous_iff.2 ⟨Units.continuous_coe_inv, Units.continuous_val⟩) H hx
  have hmul {x y} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := sc_mul_mem_closure H hx hy
  have hupper (x : 𝔸ᶠ[𝓞 F, F]) : Matrix.GeneralLinearGroup.upperRightHom x ∈ S := by
    have hcont : Continuous (fun r : 𝔸ᶠ[𝓞 F, F] ↦ (Matrix.GeneralLinearGroup.upperRightHom r : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
      refine Units.continuous_iff.2 ⟨continuous_matrix fun i j ↦ ?_, continuous_matrix fun i j ↦ ?_⟩ <;>
        fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom_apply] <;>
        first | exact continuous_id | exact continuous_neg | exact continuous_const
    refine (denseRange_algebraMap (𝓞 F) F).induction_on x (isClosed_closure.preimage hcont) fun q ↦
      subset_closure ⟨Matrix.GeneralLinearGroup.upperRightHom q,
        Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]),
        by apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [diagEmb]⟩
  have hswap : (scSwapSL : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) ∈ S := by
    have hs : diagEmb (scSwapSL (R := F)) = scSwapSL := by
      apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [diagEmb, scSwapSL]
    rw [← hs]; exact subset_closure ⟨scSwapSL, Units.ext (by simp [scSwapSL, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]), rfl⟩
  have hlower (x : 𝔸ᶠ[𝓞 F, F]) : scLowerLeftGL x ∈ S := hmul (hmul hswap (hupper (-x))) (hinv hswap)
  let g := diagGL a a⁻¹
  have hg_mem : g ∈ S := by
    change TauCeti.diagGL ![a, a⁻¹] ∈ S; rw [diagGL_inv_eq_unipotents]
    exact hmul (hmul (hmul (hmul (hupper _) (hlower _)) (hupper _)) (hlower _)) (hupper _)
  have hU_open : IsOpen ((fun x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ g⁻¹ * x) ⁻¹' (principalLevel F (Fin 2) M : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) :=
    (isOpen_principalLevel F (Fin 2) hM).preimage (continuous_const.mul continuous_id)
  obtain ⟨x, hxU, γ, hγ, rfl⟩ := mem_closure_iff.1 hg_mem _ hU_open (by rw [Set.mem_preimage, inv_mul_cancel]; exact one_mem _)
  exact ⟨γ, hγ, (g⁻¹ * diagEmb γ)⁻¹, inv_mem hxU, by rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]⟩

/-- Specification of `squareClassMatrix`: `det γ_c = 1`, `γ_c ∈ GL₂⁺(K_d)`, and
`g_c = diagEmb γ_c * g_1 * scalarGL x_c * u` for some `u ∈ principalLevel 𝔫'`. -/
theorem squareClassMatrix_spec (d : ℕ) (𝔫' : (Ideal (𝓞 (realQuadField d)))⁰)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) :
    (squareClassMatrix d 𝔫' hsurj c).det = 1 ∧
      squareClassMatrix d 𝔫' hsurj c ∈ GL2Plus (realQuadField d) ∧
      ∃ u ∈ principalLevel (realQuadField d) (Fin 2) 𝔫'.1,
        componentRep (squareClassPolarization d 𝔫' hsurj) c =
          diagEmb (squareClassMatrix d 𝔫' hsurj c) *
            componentRep (squareClassPolarization d 𝔫' hsurj) 1 *
            scalarGL (squareClassIdele d 𝔫' hsurj c) * u := by
  let P' := squareClassPolarization d 𝔫' hsurj; let x := squareClassIdele d 𝔫' hsurj c
  have hdet_one : ∀ {γ : GL (Fin 2) (RQd d)}, γ.det = 1 → γ ∈ GL2Plus (RQd d) := fun h ↦ by
    rw [mem_GL2Plus_iff, h, Units.val_one]; exact NumberField.isTotallyPositive_one
  by_cases hc : c = 1
  · subst hc; exact ⟨by simp [squareClassMatrix], hdet_one (by simp [squareClassMatrix]), 1,
      one_mem _, by simp [squareClassMatrix, squareClassIdele]⟩
  · have hex : ∃ γ : GL (Fin 2) (RQd d), γ.det = 1 ∧ ∃ u ∈ principalLevel (RQd d) (Fin 2) 𝔫'.1,
        componentRep P' c = diagEmb γ * componentRep P' 1 * scalarGL x * u := by
      have h𝔫' : 𝔫'.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫'.2
      obtain ⟨M, hM, hconj⟩ := exists_map_conj_principalLevel_le (RQd d) (componentRep P' 1 * scalarGL x) h𝔫'
      obtain ⟨γ, hγ_det, u₁, hu₁, hdiag⟩ := exists_sl2_approx_diag hM x
      have hx1 : squareClassIdele d 𝔫' hsurj 1 = 1 := by simp [squareClassIdele]
      have hrep_c : componentRep P' c = diagGL x x⁻¹ * (componentRep P' 1 * scalarGL x) := by
        apply Units.ext; apply Matrix.ext; intro i j
        (fin_cases i <;> fin_cases j <;> simp [componentRep, P', squareClassPolarization, hx1,
          diagGL, scalarGL, x, Matrix.mul_apply, Fin.sum_univ_two]); ring
      refine ⟨γ, hγ_det, (componentRep P' 1 * scalarGL x)⁻¹ * u₁ * (componentRep P' 1 * scalarGL x),
        hconj ⟨u₁, hu₁, rfl⟩, by rw [hrep_c, hdiag]; simp [mul_assoc]⟩
    have hspec := Classical.epsilon_spec hex
    have hγ_eq : squareClassMatrix d 𝔫' hsurj c = Classical.epsilon fun γ : GL (Fin 2) (RQd d) ↦
        γ.det = 1 ∧ ∃ u ∈ principalLevel (RQd d) (Fin 2) 𝔫'.1,
          componentRep P' c = diagEmb γ * componentRep P' 1 * scalarGL x * u := by
      unfold squareClassMatrix; simp [hc]; rfl
    rw [hγ_eq]; exact ⟨hspec.1, hdet_one hspec.1, hspec.2⟩

private theorem squareClassIdele_apply_eq_one {d : ℕ} (𝔫' : (Ideal (𝓞 (realQuadField d)))⁰)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) {v : HeightOneSpectrum (𝓞 (realQuadField d))}
    (hv : v.asIdeal ∣ 𝔫'.1) : ((squareClassIdele d 𝔫' hsurj c : (AFQ d)ˣ) : AFQ d) v = 1 := by
  unfold squareClassIdele; split_ifs with hc
  · simp
  · exact primeToIdele_apply_eq_one 𝔫' _ hv

private theorem mem_finiteAdelicIdeal_of_integral_of_dvd_eq_zero {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {N : (Ideal R)⁰} {y : 𝔸ᶠ[R, K]} (hy : y ∈ integralAdeles R K)
    (hzero : ∀ v : HeightOneSpectrum R, v.asIdeal ∣ N.1 → y v = 0) :
    y ∈ finiteAdelicIdeal (FractionalIdeal.mk0 K N) := by
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 K N)
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]; intro v; by_cases hv : v.asIdeal ∣ N.1
  · simp [hzero v hv, zero_mem]
  · have hord : adicOrd t v = 0 := by
      rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0,
        FractionalIdeal.count_coeIdeal_eq_zero_iff (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero N.2)]
      exact hv
    exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers R K v).mpr
      (adicOrd_eq_zero_iff.mp (by simp [hord])).le) (mem_integralAdeles.mp hy v)

private theorem span_mul_middle_eq {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (I : FractionalIdeal R⁰ K) {a b c : K}
    (h : a * (b * c) = 1) :
    FractionalIdeal.spanSingleton R⁰ a *
      (FractionalIdeal.spanSingleton R⁰ b * I * FractionalIdeal.spanSingleton R⁰ c) = I := by
  calc _ = (FractionalIdeal.spanSingleton R⁰ a * (FractionalIdeal.spanSingleton R⁰ b * FractionalIdeal.spanSingleton R⁰ c)) * I := by ring
    _ = 1 * I := by rw [← map_mul, ← map_mul, h, map_one]
    _ = I := one_mul I

/-- Explicit integral coordinates `(p₁, q₁, r₁, s₁) ∈ 𝔟' × 𝔟 × 𝔟' × 𝔟` for `γ_c⁻¹` with
`p₁ ≡ B (mod 𝔫')`, `s₁ ≡ 1 (mod 𝔫')`. -/
theorem exists_squareClassMatrix_inv_coords {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) :
    let 𝔫' := liftLevel d (dLevel d 𝔫)
    let 𝔟 := squareClassIdeal d 𝔫' hsurj c
    let B := Ideal.absNorm 𝔟.1
    let N := Ideal.absNorm 𝔫.1
    let γ := squareClassMatrix d 𝔫' hsurj c
    ∃ p₁ q₁ r₁ s₁ : 𝓞 (realQuadField d),
      p₁ ∈ (conjIdeal d 𝔟).1 ∧ q₁ ∈ 𝔟.1 ∧ r₁ ∈ (conjIdeal d 𝔟).1 ∧ s₁ ∈ 𝔟.1 ∧
      p₁ - (B : 𝓞 (realQuadField d)) ∈ 𝔫'.1 ∧ s₁ - 1 ∈ 𝔫'.1 ∧
      ((γ⁻¹ : GL (Fin 2) (realQuadField d)) : Matrix (Fin 2) (Fin 2) (realQuadField d)) 0 0 =
        (p₁ : realQuadField d) / (B : realQuadField d) ∧
      ((γ⁻¹ : GL (Fin 2) (realQuadField d)) : Matrix (Fin 2) (Fin 2) (realQuadField d)) 0 1 =
        (N : realQuadField d) * realQuadSqrtMem d * (q₁ : realQuadField d) ∧
      ((γ⁻¹ : GL (Fin 2) (realQuadField d)) : Matrix (Fin 2) (Fin 2) (realQuadField d)) 1 0 =
        (N : realQuadField d) * (d : realQuadField d) * realQuadSqrtMem d *
          (r₁ : realQuadField d) / (B : realQuadField d) ∧
      ((γ⁻¹ : GL (Fin 2) (realQuadField d)) : Matrix (Fin 2) (Fin 2) (realQuadField d)) 1 1 =
        (s₁ : realQuadField d) := by
  intro 𝔫' 𝔟 B N γ; have hd : d.Prime := Fact.out
  let P' := squareClassPolarization d 𝔫' hsurj; let x := squareClassIdele d 𝔫' hsurj c; let ϖ₁ := P'.ϖ 1
  obtain ⟨_, _, u, hu, hrep⟩ := squareClassMatrix_spec d 𝔫' hsurj c
  have h𝔫'0 : 𝔫'.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫'.2
  have hB0 : (B : RQd d) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟)
  have hN0 : (N : RQd d) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_ne_zero_of_mem 𝔫)
  have hdK0 : (d : RQd d) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne_zero
  have hsq : (realQuadSqrtMem d) ^ 2 = (d : RQd d) := Subtype.ext (realQuadSqrt_sq d)
  have hsqrt_ne : realQuadSqrtMem d ≠ 0 := fun h0 ↦ hd.ne_zero (Nat.cast_injective (R := RQd d) (by simpa [h0] using hsq.symm))
  have hx1 : squareClassIdele d 𝔫' hsurj 1 = 1 := by simp [squareClassIdele]
  have hinv_eq : diagEmb γ⁻¹ = componentRep P' 1 * scalarGL x * u * (componentRep P' c)⁻¹ := by
    rw [map_inv]; exact inv_eq_of_mul_eq_one_right (by simp only [← mul_assoc]; rw [← hrep, mul_inv_cancel])
  have hcomp_c_inv : ((componentRep P' c)⁻¹ : GL (Fin 2) (AFQ d)) = diagGL (ϖ₁⁻¹ * x⁻¹ ^ 2) 1 := by
    apply inv_eq_of_mul_eq_one_right; apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [componentRep, P', ϖ₁, squareClassPolarization, hx1, diagGL, x, Matrix.mul_apply, Fin.sum_univ_two]
    let w₁ := idealIdele (TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FIQ d)ˣ))
    rw [show (w₁ : AFQ d) * (x : AFQ d) ^ 2 * ((w₁⁻¹ : (AFQ d)ˣ) * (x⁻¹ : (AFQ d)ˣ) ^ 2) =
      ((w₁ : AFQ d) * (w₁⁻¹ : (AFQ d)ˣ)) * ((x : AFQ d) * (x⁻¹ : (AFQ d)ˣ)) ^ 2 by ring]; simp
  have had_ij (i j : Fin 2) : algebraMap (RQd d) (AFQ d) (((γ⁻¹ : GL (Fin 2) (RQd d)) : Matrix (Fin 2) (Fin 2) (RQd d)) i j) =
      ((componentRep P' 1 * scalarGL x * u * diagGL (ϖ₁⁻¹ * x⁻¹ ^ 2) 1 : GL (Fin 2) (AFQ d)) : Matrix (Fin 2) (Fin 2) (AFQ d)) i j := by
    rw [← hcomp_c_inv, ← hinv_eq]; rfl
  have hγ00_ad : algebraMap (RQd d) (AFQ d) (((γ⁻¹ : GL (Fin 2) (RQd d)) : Matrix (Fin 2) (Fin 2) (RQd d)) 0 0) = ((x⁻¹ : (AFQ d)ˣ) : AFQ d) * (u : Matrix (Fin 2) (Fin 2) (AFQ d)) 0 0 := by
    have h := had_ij 0 0; simp [componentRep, scalarGL, diagGL, Matrix.mul_apply, Fin.sum_univ_two] at h
    simpa [Matrix.coe_units_inv] using h.trans (by rw [show (P'.ϖ 1 : AFQ d) * (x : AFQ d) * (u : Matrix (Fin 2) (Fin 2) (AFQ d)) 0 0 * ((P'.ϖ 1)⁻¹ * x⁻¹ ^ 2) = ((P'.ϖ 1 : AFQ d) * ((P'.ϖ 1)⁻¹ : (AFQ d)ˣ)) * ((x : AFQ d) * (x⁻¹ : (AFQ d)ˣ)) * (x⁻¹ : (AFQ d)ˣ) * (u : Matrix (Fin 2) (Fin 2) (AFQ d)) 0 0 by ring]; simp)
  have hγ01_ad : algebraMap (RQd d) (AFQ d) (((γ⁻¹ : GL (Fin 2) (RQd d)) : Matrix (Fin 2) (Fin 2) (RQd d)) 0 1) = (ϖ₁ : AFQ d) * (x : AFQ d) * (u : Matrix (Fin 2) (Fin 2) (AFQ d)) 0 1 := by
    simpa [componentRep, ϖ₁, scalarGL, diagGL, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc] using had_ij 0 1
  have hγ10_ad : algebraMap (RQd d) (AFQ d) (((γ⁻¹ : GL (Fin 2) (RQd d)) : Matrix (Fin 2) (Fin 2) (RQd d)) 1 0) = ((ϖ₁⁻¹ : (AFQ d)ˣ) : AFQ d) * ((x⁻¹ : (AFQ d)ˣ) : AFQ d) * (u : Matrix (Fin 2) (Fin 2) (AFQ d)) 1 0 := by
    have h := had_ij 1 0; simp [componentRep, scalarGL, diagGL, Matrix.mul_apply, Fin.sum_univ_two] at h
    simpa [Matrix.coe_units_inv] using h.trans (by rw [show (x : AFQ d) * (u : Matrix (Fin 2) (Fin 2) (AFQ d)) 1 0 * ((P'.ϖ 1)⁻¹ * x⁻¹ ^ 2) = ((x : AFQ d) * (x⁻¹ : (AFQ d)ˣ)) * ((P'.ϖ 1)⁻¹ : (AFQ d)ˣ) * (x⁻¹ : (AFQ d)ˣ) * (u : Matrix (Fin 2) (Fin 2) (AFQ d)) 1 0 by ring]; simp [ϖ₁])
  have hγ11_ad : algebraMap (RQd d) (AFQ d) (((γ⁻¹ : GL (Fin 2) (RQd d)) : Matrix (Fin 2) (Fin 2) (RQd d)) 1 1) = (x : AFQ d) * (u : Matrix (Fin 2) (Fin 2) (AFQ d)) 1 1 := by
    simpa [componentRep, ϖ₁, scalarGL, diagGL, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc] using had_ij 1 1
  obtain ⟨hu_int, _, hu_cong⟩ := mem_principalLevel_iff.mp hu
  have hu_diag (i : Fin 2) : (u : Matrix (Fin 2) (Fin 2) (AFQ d)) i i - 1 ∈ finiteAdelicIdeal (FractionalIdeal.mk0 (RQd d) 𝔫') := by
    have h := coe_mem_finiteAdelicIdeal_of_mem_completedIdeal h𝔫'0 (by simpa using hu_cong i i)
    simpa [Subalgebra.coe_sub, OneMemClass.coe_one] using h
  have hx_ideal : toFractionalIdeal x = FractionalIdeal.mk0 (RQd d) 𝔟 := toFractionalIdeal_squareClassIdele d 𝔫' hsurj c
  have hx_int : (x : AFQ d) ∈ integralAdeles (𝓞 (RQd d)) (RQd d) := by
    rw [← toFractionalIdeal_le_one_iff, hx_ideal]; exact FractionalIdeal.coeIdeal_le_one
  let uB : (RQd d)ˣ := Units.mk0 (B : RQd d) hB0
  let x_conj : (AFQ d)ˣ := unitEmbedding (𝓞 (RQd d)) (RQd d) uB * x⁻¹
  have hunitB : ((unitEmbedding (𝓞 (RQd d)) (RQd d) uB : (AFQ d)ˣ) : AFQ d) = algebraMap (RQd d) (AFQ d) (B : RQd d) := by
    ext v; rw [unitEmbedding_apply, FiniteAdeleRing.algebraMap_apply]; rfl
  have hx_conj_ideal : toFractionalIdeal x_conj = FractionalIdeal.mk0 (RQd d) (conjIdeal d 𝔟) := by
    rw [map_mul, toFractionalIdeal_unitEmbedding, map_inv, hx_ideal]; apply Units.ext
    have hmul : (𝔟.1 : FIQ d) * ((conjIdeal d 𝔟).1 : FIQ d) = (toPrincipalIdeal (𝓞 (RQd d)) (RQd d) uB : FIQ d) := by
      rw [← FractionalIdeal.coeIdeal_mul, mul_conjIdeal_eq_span_absNorm hd8 𝔟, coe_toPrincipalIdeal, FractionalIdeal.coeIdeal_span_singleton]; rfl
    change (toPrincipalIdeal (𝓞 (RQd d)) (RQd d) uB : FIQ d) * ((FractionalIdeal.mk0 (RQd d) 𝔟)⁻¹ : (FIQ d)ˣ) = _
    rw [← hmul, mul_assoc, mul_left_comm (𝔟.1 : FIQ d), show (𝔟.1 : FIQ d) * ((FractionalIdeal.mk0 (RQd d) 𝔟)⁻¹ : (FIQ d)ˣ) = 1 from by
      change (FractionalIdeal.mk0 (RQd d) 𝔟 : FIQ d) * _ = 1; rw [← Units.val_mul, mul_inv_cancel, Units.val_one], mul_one, FractionalIdeal.coe_mk0]
  have hx_conj_int : (x_conj : AFQ d) ∈ integralAdeles (𝓞 (RQd d)) (RQd d) := by
    rw [← toFractionalIdeal_le_one_iff, hx_conj_ideal]; exact FractionalIdeal.coeIdeal_le_one
  have hϖ₁_ideal : (toFractionalIdeal ϖ₁ : FIQ d) = FractionalIdeal.spanSingleton (𝓞 (RQd d))⁰ (realQuadSqrtMem d)⁻¹ := by
    change (toFractionalIdeal (idealIdele (TauCeti.HilbertModular.polarizationCoordinateIdeal 1) * (squareClassIdele d 𝔫' hsurj 1) ^ 2) : FIQ d) = _
    rw [hx1, one_pow, mul_one, toFractionalIdeal_idealIdele, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, Units.val_one, inv_one, one_mul, realQuad_dual_one_eq hd hd8]
  have h𝔫'_ideal : (FractionalIdeal.mk0 (RQd d) 𝔫' : FIQ d) = FractionalIdeal.spanSingleton (𝓞 (RQd d))⁰ ((N : RQd d) * (d : RQd d)) := by
    have hd_span : Ideal.absNorm (Ideal.span {(d : 𝓞 ℚ)}) = d := by
      rw [Ideal.absNorm_span_singleton, show Algebra.norm ℤ (d : 𝓞 ℚ) = (d : ℤ) from by
        exact_mod_cast (by rw [Algebra.coe_norm_int]; simp : (Algebra.norm ℤ (d : 𝓞 ℚ) : ℚ) = d), Int.natAbs_natCast]
    have hdLevel_norm : Ideal.absNorm (dLevel d 𝔫).1 = N * d := by simp [dLevel, hd.ne_zero, map_mul, hd_span, N]
    rw [FractionalIdeal.coe_mk0, liftLevel_eq_span_absNorm, hdLevel_norm, FractionalIdeal.coeIdeal_span_singleton]; push_cast; rfl
  have hs_mem : (((γ⁻¹ : GL (Fin 2) (RQd d)) : Matrix (Fin 2) (Fin 2) (RQd d)) 1 1) ∈ (𝔟.1 : FIQ d) := by
    rw [← FractionalIdeal.coe_mk0 (K := RQd d) 𝔟, ← algebraMap_mem_finiteAdelicIdeal_iff, hγ11_ad]
    simpa [Algebra.smul_def, mul_comm] using (finiteAdelicIdeal (FractionalIdeal.mk0 (RQd d) 𝔟)).smul_mem ⟨_, hu_int 1 1⟩ (hx_ideal ▸ coe_mem_finiteAdelicIdeal x)
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := (FractionalIdeal.mem_coeIdeal _).mp hs_mem
  have hs₁_cong : s₁ - 1 ∈ 𝔫'.1 := by
    rw [← algebraMap_mem_finiteAdelicIdeal_mk0_iff (K := RQd d) h𝔫'0, map_sub, map_one, IsScalarTower.algebraMap_apply (𝓞 (RQd d)) (RQd d), hs₁_eq, hγ11_ad,
      show (x : AFQ d) * (u : Matrix (Fin 2) (Fin 2) (AFQ d)) 1 1 - 1 = (x : AFQ d) * ((u : Matrix (Fin 2) (Fin 2) (AFQ d)) 1 1 - 1) + ((x : AFQ d) - 1) by ring]
    exact add_mem (by simpa [Algebra.smul_def] using (finiteAdelicIdeal (FractionalIdeal.mk0 (RQd d) 𝔫')).smul_mem ⟨_, hx_int⟩ (hu_diag 1))
      (mem_finiteAdelicIdeal_of_integral_of_dvd_eq_zero (sub_mem hx_int (one_mem _)) fun v hv ↦ by rw [FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply, squareClassIdele_apply_eq_one 𝔫' hsurj c (by simpa using hv), sub_self])
  have hp_mem : (B : RQd d) * (((γ⁻¹ : GL (Fin 2) (RQd d)) : Matrix (Fin 2) (Fin 2) (RQd d)) 0 0) ∈ ((conjIdeal d 𝔟).1 : FIQ d) := by
    rw [← FractionalIdeal.coe_mk0 (K := RQd d) (conjIdeal d 𝔟), ← algebraMap_mem_finiteAdelicIdeal_iff, map_mul, hγ00_ad, ← hunitB,
      show ((unitEmbedding _ _ uB : (AFQ d)ˣ) : AFQ d) * (((x⁻¹ : (AFQ d)ˣ) : AFQ d) * (u : Matrix (Fin 2) (Fin 2) (AFQ d)) 0 0) = (u : Matrix (Fin 2) (Fin 2) (AFQ d)) 0 0 * (x_conj : AFQ d) by simp [x_conj]; ring]
    simpa [Algebra.smul_def] using (finiteAdelicIdeal (FractionalIdeal.mk0 (RQd d) (conjIdeal d 𝔟))).smul_mem ⟨_, hu_int 0 0⟩ (hx_conj_ideal ▸ coe_mem_finiteAdelicIdeal x_conj)
  obtain ⟨p₁, hp₁_mem, hp₁_eq⟩ := (FractionalIdeal.mem_coeIdeal _).mp hp_mem
  have hp₁_cong : p₁ - (B : 𝓞 (RQd d)) ∈ 𝔫'.1 := by
    rw [← algebraMap_mem_finiteAdelicIdeal_mk0_iff (K := RQd d) h𝔫'0, map_sub, map_natCast,
      IsScalarTower.algebraMap_apply (𝓞 (RQd d)) (RQd d), hp₁_eq, map_mul, hγ00_ad, ← hunitB,
      ← map_natCast (algebraMap (𝓞 (RQd d)) (AFQ d)) B,
      show ((unitEmbedding _ _ uB : (AFQ d)ˣ) : AFQ d) * (((x⁻¹ : (AFQ d)ˣ) : AFQ d) * (u : Matrix (Fin 2) (Fin 2) (AFQ d)) 0 0) - algebraMap (𝓞 (RQd d)) _ (B : 𝓞 (RQd d)) =
        (x_conj : AFQ d) * ((u : Matrix (Fin 2) (Fin 2) (AFQ d)) 0 0 - 1) + ((x_conj : AFQ d) - algebraMap (𝓞 (RQd d)) _ (B : 𝓞 (RQd d))) by simp [x_conj, mul_assoc]; ring]
    refine add_mem (by simpa [Algebra.smul_def] using (finiteAdelicIdeal (FractionalIdeal.mk0 (RQd d) 𝔫')).smul_mem ⟨_, hx_conj_int⟩ (hu_diag 0))
      (mem_finiteAdelicIdeal_of_integral_of_dvd_eq_zero (sub_mem hx_conj_int ((integralAdeles (𝓞 (RQd d)) (RQd d)).algebraMap_mem _)) fun v hv ↦ ?_)
    have hxv_inv : ((x⁻¹ : (AFQ d)ˣ) : AFQ d) v = 1 := by
      have hmul := congrArg (fun a : AFQ d ↦ a v) (Units.mul_inv x)
      rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.one_apply,
        squareClassIdele_apply_eq_one 𝔫' hsurj c (by simpa using hv), one_mul] at hmul
      exact hmul
    rw [FiniteAdeleRing.sub_apply, Units.val_mul, FiniteAdeleRing.mul_apply, hunitB, hxv_inv, mul_one,
      IsScalarTower.algebraMap_apply (𝓞 (RQd d)) (RQd d)]
    simp only [map_natCast, sub_self]
  have hq_mem' : ((N : RQd d) * realQuadSqrtMem d)⁻¹ * (((γ⁻¹ : GL (Fin 2) (RQd d)) : Matrix (Fin 2) (Fin 2) (RQd d)) 0 1) ∈ (𝔟.1 : FIQ d) := by
    have had : algebraMap (RQd d) (AFQ d) (((γ⁻¹ : GL (Fin 2) (RQd d)) : Matrix (Fin 2) (Fin 2) (RQd d)) 0 1) ∈ finiteAdelicIdeal (toFractionalIdeal ϖ₁ * FractionalIdeal.mk0 (RQd d) 𝔟 * FractionalIdeal.mk0 (RQd d) 𝔫') := by
      rw [hγ01_ad]; exact mul_mem_finiteAdelicIdeal (mul_mem_finiteAdelicIdeal (coe_mem_finiteAdelicIdeal ϖ₁) (hx_ideal ▸ coe_mem_finiteAdelicIdeal x)) (coe_mem_finiteAdelicIdeal_of_mem_completedIdeal h𝔫'0 (by simpa using hu_cong 0 1))
    have hmul := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ ((N : RQd d) * realQuadSqrtMem d)⁻¹) ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mp had)
    simp only [Units.val_mul, hϖ₁_ideal, h𝔫'_ideal, FractionalIdeal.coe_mk0] at hmul
    rwa [span_mul_middle_eq (𝔟.1 : FIQ d) (by rw [← hsq]; field_simp [hN0, hsqrt_ne])] at hmul
  obtain ⟨q₁, hq₁_mem, hq₁_eq⟩ := (FractionalIdeal.mem_coeIdeal _).mp hq_mem'
  have hr_mem' : ((N : RQd d) * (d : RQd d) * realQuadSqrtMem d)⁻¹ * ((B : RQd d) * (((γ⁻¹ : GL (Fin 2) (RQd d)) : Matrix (Fin 2) (Fin 2) (RQd d)) 1 0)) ∈ ((conjIdeal d 𝔟).1 : FIQ d) := by
    have had : algebraMap (RQd d) (AFQ d) ((B : RQd d) * (((γ⁻¹ : GL (Fin 2) (RQd d)) : Matrix (Fin 2) (Fin 2) (RQd d)) 1 0)) ∈ finiteAdelicIdeal (FractionalIdeal.mk0 (RQd d) (conjIdeal d 𝔟) * (toFractionalIdeal ϖ₁)⁻¹ * FractionalIdeal.mk0 (RQd d) 𝔫') := by
      rw [map_mul, hγ10_ad, ← hunitB, show ((unitEmbedding _ _ uB : (AFQ d)ˣ) : AFQ d) * (((ϖ₁⁻¹ : (AFQ d)ˣ) : AFQ d) * ((x⁻¹ : (AFQ d)ˣ) : AFQ d) * (u : Matrix (Fin 2) (Fin 2) (AFQ d)) 1 0) = (x_conj : AFQ d) * ((ϖ₁⁻¹ : (AFQ d)ˣ) : AFQ d) * (u : Matrix (Fin 2) (Fin 2) (AFQ d)) 1 0 by simp [x_conj]; ring]
      exact mul_mem_finiteAdelicIdeal (mul_mem_finiteAdelicIdeal (hx_conj_ideal ▸ coe_mem_finiteAdelicIdeal x_conj) (by rw [← map_inv]; exact coe_mem_finiteAdelicIdeal ϖ₁⁻¹)) (coe_mem_finiteAdelicIdeal_of_mem_completedIdeal h𝔫'0 (by simpa using hu_cong 1 0))
    have hmul := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ ((N : RQd d) * (d : RQd d) * realQuadSqrtMem d)⁻¹) ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mp had)
    have hϖ₁_inv : ((toFractionalIdeal ϖ₁)⁻¹ : (FIQ d)ˣ).val = FractionalIdeal.spanSingleton (𝓞 (RQd d))⁰ (realQuadSqrtMem d) := by rw [Units.val_inv_eq_inv_val, hϖ₁_ideal, FractionalIdeal.spanSingleton_inv, inv_inv]
    simp only [Units.val_mul, hϖ₁_inv, h𝔫'_ideal, FractionalIdeal.coe_mk0] at hmul
    rwa [mul_comm ((conjIdeal d 𝔟).1 : FIQ d), span_mul_middle_eq ((conjIdeal d 𝔟).1 : FIQ d) (by field_simp [hN0, hdK0, hsqrt_ne])] at hmul
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := (FractionalIdeal.mem_coeIdeal _).mp hr_mem'
  refine ⟨p₁, q₁, r₁, s₁, hp₁_mem, hq₁_mem, hr₁_mem, hs₁_mem, hp₁_cong, hs₁_cong, ?_, ?_, ?_, hs₁_eq.symm⟩
  · rw [eq_div_iff hB0]; change _ = (algebraMap (𝓞 (RQd d)) (RQd d)) p₁; rw [hp₁_eq, mul_comm]
  · change _ = ((N : RQd d) * realQuadSqrtMem d) * (algebraMap (𝓞 (RQd d)) (RQd d)) q₁
    rw [hq₁_eq, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hN0 hsqrt_ne), one_mul]
  · rw [eq_div_iff hB0]; change _ = ((N : RQd d) * (d : RQd d) * realQuadSqrtMem d) * (algebraMap (𝓞 (RQd d)) (RQd d)) r₁
    rw [hr₁_eq, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero hN0 hdK0) hsqrt_ne), one_mul, mul_comm]

/-- Conjugation by `γ_c` sends `Γ_c(𝔫')` into `Γ_1(𝔫')`. -/
theorem conj_squareClassMatrix_mem_Gamma (d : ℕ) (𝔫' : (Ideal (𝓞 (realQuadField d)))⁰)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d))
    {δ : GL (Fin 2) (realQuadField d)}
    (hδ : δ ∈ Gamma (squareClassPolarization d 𝔫' hsurj) 𝔫' c) :
    (squareClassMatrix d 𝔫' hsurj c)⁻¹ * δ * squareClassMatrix d 𝔫' hsurj c ∈
      Gamma (squareClassPolarization d 𝔫' hsurj) 𝔫' 1 := by
  let P' := squareClassPolarization d 𝔫' hsurj; let γ := squareClassMatrix d 𝔫' hsurj c; let x := squareClassIdele d 𝔫' hsurj c
  obtain ⟨_, hγ_GL, u, hu, hrep⟩ := squareClassMatrix_spec d 𝔫' hsurj c
  have hγ_inv_GL : γ⁻¹ ∈ GL2Plus (RQd d) := inv_mem hγ_GL
  have hδ_GL : δ ∈ GL2Plus (RQd d) := (Subgroup.mem_inf.mp hδ).1
  obtain ⟨k, hk, hk_eq⟩ := (Subgroup.mem_inf.mp hδ).2
  have huK1 : u ∈ K1 𝔫' := principalLevel_le_level1 (RQd d) 𝔫'.1 hu
  refine ⟨mul_mem (mul_mem hγ_inv_GL hδ_GL) hγ_GL, ⟨u * k * u⁻¹, mul_mem (mul_mem huK1 hk) (inv_mem huK1), ?_⟩⟩
  have hcomm : ∀ m : GL (Fin 2) (AFQ d), scalarGL x * m = m * scalarGL x := fun m ↦ by
    apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hrep' : componentRep P' c = diagEmb γ * componentRep P' 1 * scalarGL x * u := hrep
  have hdiag_γ : diagEmb γ = componentRep P' c * u⁻¹ * (scalarGL x)⁻¹ * (componentRep P' 1)⁻¹ := by rw [hrep']; simp [mul_assoc]
  have hdiag_γ_inv : (diagEmb γ)⁻¹ = componentRep P' 1 * scalarGL x * u * (componentRep P' c)⁻¹ := by rw [hdiag_γ]; simp [mul_assoc]
  have hk_conj : diagEmb δ = componentRep P' c * k * (componentRep P' c)⁻¹ := hk_eq.symm
  change componentRep P' 1 * (u * k * u⁻¹) * (componentRep P' 1)⁻¹ = diagEmb (γ⁻¹ * δ * γ)
  rw [map_mul, map_mul, map_inv, hdiag_γ_inv, hk_conj, hdiag_γ]
  calc componentRep P' 1 * (u * k * u⁻¹) * (componentRep P' 1)⁻¹
      = componentRep P' 1 * (scalarGL x * (u * k * u⁻¹) * (scalarGL x)⁻¹) * (componentRep P' 1)⁻¹ := by
        rw [hcomm (u * k * u⁻¹), mul_assoc _ (scalarGL x), mul_inv_cancel, mul_one]
    _ = _ := by simp [mul_assoc]

/-- Weight-`k` `Γ_c(𝔫')`-invariance of every classical component `kernelLiftComponents ... c`. -/
theorem kernelLiftComponents_gamma_inv {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (g : AdelicFn ℚ) (c : NarrowClassGroup (realQuadField d))
    {δ : GL (Fin 2) (realQuadField d)}
    (hδ : δ ∈ Gamma (squareClassPolarization d (liftLevel d (dLevel d 𝔫)) hsurj)
      (liftLevel d (dLevel d 𝔫)) c) :
    slash (k : ℤ) δ (kernelLiftComponents d k 𝔫 ψ hsurj g c) =
      kernelLiftComponents d k 𝔫 ψ hsurj g c := by
  let 𝔫' := liftLevel d (dLevel d 𝔫); let P' := squareClassPolarization d 𝔫' hsurj
  let γ := squareClassMatrix d 𝔫' hsurj c; let γ₁ := γ⁻¹ * δ * γ
  have hγ_GL : γ ∈ GL2Plus (RQd d) := (squareClassMatrix_spec d 𝔫' hsurj c).2.1
  have hδ_GL : δ ∈ GL2Plus (RQd d) := hδ.1
  have hγ₁ : γ₁ ∈ Gamma P' 𝔫' 1 := conj_squareClassMatrix_mem_Gamma d 𝔫' hsurj c hδ
  have hγ₁_GL : γ₁ ∈ GL2Plus (RQd d) := hγ₁.1
  have ht1 : P'.t 1 = 1 := squareClassPolarization_t_one d 𝔫' hsurj
  obtain ⟨_, _, _, _, h11_int, h11_sub, _⟩ := (mem_Gamma_iff P' 𝔫' 1).mp hγ₁
  obtain ⟨δ₁, hδ₁⟩ := (FractionalIdeal.mem_one_iff _).mp h11_int
  obtain ⟨r, hr, hdr⟩ := (FractionalIdeal.mem_coeIdeal _).mp h11_sub
  have hδ₁_sub : δ₁ - 1 ∈ 𝔫'.1 := by
    rwa [show δ₁ - 1 = r from IsFractionRing.injective (𝓞 (RQd d)) (RQd d) (by simpa [hδ₁] using hdr.symm)]
  have hδ₁_N : δ₁ - 1 ∈ (liftLevel d 𝔫).1 := Ideal.dvd_iff_le.mp (liftLevel_dvd_liftLevel_dLevel d 𝔫) hδ₁_sub
  rw [liftLevel_eq_span_absNorm, Ideal.mem_span_singleton] at hδ₁_N
  obtain ⟨m, hm⟩ := hδ₁_N
  let N := Ideal.absNorm 𝔫.1
  have hδ₁_eq : δ₁ = 1 + (N : 𝓞 (RQd d)) * m := by linear_combination hm
  let B := Module.Free.chooseBasis ℤ (𝓞 (RQd d))
  have hmat : (Int.castRingHom (ZMod N)).mapMatrix (Algebra.leftMulMatrix B δ₁) =
      (Int.castRingHom (ZMod N)).mapMatrix (Algebra.leftMulMatrix B 1) := by
    ext i j; simp only [hδ₁_eq, map_add, map_mul, map_natCast, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.natCast_apply]; simp [ZMod.natCast_self]
  have hnorm_mod : ((realQuadNorm d δ₁ : ℤ) : ZMod N) = 1 := by
    have hnorm1 : realQuadNorm d 1 = 1 := map_one (Algebra.norm ℤ)
    rw [← Int.cast_one (R := ZMod N), ← hnorm1]; simp only [realQuadNorm, Algebra.norm_eq_matrix_det B]
    change (Int.castRingHom (ZMod N)) (Algebra.leftMulMatrix B δ₁).det = (Int.castRingHom (ZMod N)) (Algebra.leftMulMatrix B 1).det
    rw [RingHom.map_det, RingHom.map_det, hmat]
  have hslash_γ₁ : slash (k : ℤ) γ₁ (kernelLiftFun d k 𝔫 ψ g) = kernelLiftFun d k 𝔫 ψ g := by
    ext z; rw [kernelLiftFun_slash_gamma0 hd8 hk3 𝔫 ψ P' ht1 (Gamma_le_Gamma0 P' 𝔫' 1 hγ₁) δ₁ hδ₁.symm g z, hnorm_mod, map_one, one_mul]
  have hslash_eq : slash (k : ℤ) δ (slash (k : ℤ) γ⁻¹ (kernelLiftFun d k 𝔫 ψ g)) = slash (k : ℤ) γ⁻¹ (kernelLiftFun d k 𝔫 ψ g) := by
    rw [← slash_mul (k : ℤ) (inv_mem hγ_GL) hδ_GL, show γ⁻¹ * δ = γ₁ * γ⁻¹ by simp [γ₁, mul_assoc], slash_mul (k : ℤ) hγ₁_GL (inv_mem hγ_GL), hslash_γ₁]
  change slash (k : ℤ) δ (charOnIdeal (liftNebentypus d 𝔫 ψ) (squareClassIdeal d 𝔫' hsurj c).1 • slash (k : ℤ) γ⁻¹ (kernelLiftFun d k 𝔫 ψ g)) =
    charOnIdeal (liftNebentypus d 𝔫 ψ) (squareClassIdeal d 𝔫' hsurj c).1 • slash (k : ℤ) γ⁻¹ (kernelLiftFun d k 𝔫 ψ g)
  rw [← slashLinear_apply, (slashLinear (k : ℤ) δ).map_smul, slashLinear_apply, hslash_eq]

end Lib.HilbertGalois.Rational
