module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNormAux
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNormAux2
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Global twisted-norm realization (`exists_twistedNorm_of_isLocalTwistedNorm`)

For totally real `F ⊆ New.Ω`, prime `d ≡ 1 mod 8` with `F₀ = quadExtField F d` totally real of
degree `2`, and totally imaginary elliptic `δ ∈ GL₂(F)`:
* `exists_twistedNorm_of_isLocalTwistedNorm`: if `IsLocalTwistedNormAt F d w hwσ δ` holds at all
  inert and ramified places `w` (`comap σ w = w`), then `∃ γ ∈ GL₂(F₀)` with
  `quadTwistedNormGL2 F d γ = map (algebraMap F F₀) δ` (via `New.hasse_norm` on `K(√d)/K`).
* `twistedCentralizer_eq_base`: if `quadTwistedNormGL2 F d γ = map (algebraMap F F₀) δ`, then
  `g * γ * (quadSigmaGL2 F d g)⁻¹ = γ ↔ ∃ t ∈ elemCentralizer δ, g = map (algebraMap F F₀) t`.
-/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms Polynomial
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

private lemma mat_centralizer_span {k : Type*} [Field k] {M : Matrix (Fin 2) (Fin 2) k}
    (hM : ¬ (M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1))
    {A : Matrix (Fin 2) (Fin 2) k} (hAM : A * M = M * A) :
    ∃ a b : k, A = a • (1 : Matrix (Fin 2) (Fin 2) k) + b • M := by
  obtain ⟨Q, hQ, hMQ⟩ := exists_conj_companion M hM
  let Q' : GL (Fin 2) k := Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ
  let C : Matrix (Fin 2) (Fin 2) k := !![0, -M.det; 1, M.trace]
  have hC : Q'⁻¹.1 * M * Q'.1 = C := by
    calc Q'⁻¹.1 * M * Q'.1 = Q'⁻¹.1 * (M * Q'.1) := mul_assoc _ _ _
      _ = Q'⁻¹.1 * (Q'.1 * C) := by rw [show Q'.1 = Q from rfl, hMQ]
      _ = (Q'⁻¹ * Q').1 * C := (mul_assoc _ _ _).symm
      _ = C := by simp
  have hQQ : Q'.1 * Q'⁻¹.1 = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  let B := Q'⁻¹.1 * A * Q'.1
  have hBC : B * C = C * B := by
    calc B * C = (Q'⁻¹.1 * A * Q'.1) * (Q'⁻¹.1 * M * Q'.1) := by rw [hC]
      _ = Q'⁻¹.1 * A * (Q'.1 * Q'⁻¹.1) * M * Q'.1 := by simp only [mul_assoc]
      _ = Q'⁻¹.1 * (A * M) * Q'.1 := by rw [hQQ]; simp only [mul_one, mul_assoc]
      _ = Q'⁻¹.1 * (M * A) * Q'.1 := by rw [hAM]
      _ = Q'⁻¹.1 * M * (Q'.1 * Q'⁻¹.1) * A * Q'.1 := by rw [hQQ]; simp only [mul_one, mul_assoc]
      _ = C * B := by rw [← hC]; simp only [B, mul_assoc]
  have h10 : B 1 0 * (-M.det) = B 0 1 := by
    have hc := congrFun (congrFun hBC 0) 0
    simp [C, Matrix.mul_apply, Fin.sum_univ_two] at hc
    rw [hc]; ring
  have h11 : B 1 1 = B 0 0 + B 1 0 * M.trace := by
    have hc := congrFun (congrFun hBC 1) 0
    simp [C, Matrix.mul_apply, Fin.sum_univ_two] at hc
    rw [hc]; ring
  have hB_eq : B = B 0 0 • 1 + B 1 0 • C := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, h10, h11]
  refine ⟨B 0 0, B 1 0, ?_⟩
  calc A = (Q'.1 * Q'⁻¹.1) * A * (Q'.1 * Q'⁻¹.1) := by rw [hQQ, one_mul, mul_one]
    _ = Q'.1 * B * Q'⁻¹.1 := by simp only [B, mul_assoc]
    _ = Q'.1 * (B 0 0 • 1 + B 1 0 • C) * Q'⁻¹.1 := by nth_rw 1 [hB_eq]
    _ = B 0 0 • (Q'.1 * Q'⁻¹.1) + B 1 0 • (Q'.1 * C * Q'⁻¹.1) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]
    _ = B 0 0 • 1 + B 1 0 • M := by
        rw [hQQ, ← hC]; congr 2
        calc Q'.1 * (Q'⁻¹.1 * M * Q'.1) * Q'⁻¹.1 = (Q'.1 * Q'⁻¹.1) * M * (Q'.1 * Q'⁻¹.1) := by
              simp only [mul_assoc]
          _ = M := by rw [hQQ, one_mul, mul_one]

private lemma isScalar_false_of_ell {k : Type*} [Field k] {M : Matrix (Fin 2) (Fin 2) k}
    (hreg : M.trace ^ 2 ≠ 4 * M.det) :
    ¬ (M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1) := by
  rintro ⟨h01, h10, h00⟩
  apply hreg
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, h01, h10, h00]; ring

private lemma quadSigmaGL2_eq_self_iff {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (g : GL (Fin 2) (quadExtField F d)) :
    quadSigmaGL2 F d g = g ↔
      ∃ t : GL (Fin 2) F, Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) t = g := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · have hent (i j : Fin 2) : ∃ a : F, algebraMap F (quadExtField F d) a = g.1 i j :=
      exists_algebraMap_eq_of_quadExtGalAut_eq F h2 hσ
        (Matrix.ext_iff.mpr (congrArg Units.val hg) i j)
    choose M hM using hent
    let M' : Matrix (Fin 2) (Fin 2) F := Matrix.of M
    have hdet : M'.det ≠ 0 := fun h0 ↦ g.det.ne_zero (by
      have hm : M'.map (algebraMap F (quadExtField F d)) = g.1 := Matrix.ext hM
      have hd1 : (M'.map (algebraMap F (quadExtField F d))).det = 0 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
      rw [hm] at hd1; simpa [Matrix.GeneralLinearGroup.val_det_apply] using hd1)
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M' hdet, Units.ext (Matrix.ext hM)⟩
  · rintro ⟨t, rfl⟩
    exact Units.ext (Matrix.ext fun i j ↦ (quadExtGalAut F d).commutes (t.1 i j))

/-- For `γ ∈ GL₂(F₀)` with `N_σ(γ) = map δ` (`δ ∈ GL₂(F)` totally imaginary elliptic), the twisted
centralizer `{ g ∈ GL₂(F₀) | g γ σ(g)⁻¹ = γ }` is `map (elemCentralizer δ)`. -/
theorem twistedCentralizer_eq_base [NumberField.IsTotallyReal F] {d : ℕ}
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    (g : GL (Fin 2) (quadExtField F d)) :
    g * γ * (quadSigmaGL2 F d g)⁻¹ = γ ↔
      ∃ t : GL (Fin 2) F, t * δ = δ * t ∧
        Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) t = g := by
  let F₀ := quadExtField F d
  let δ₀ := Matrix.GeneralLinearGroup.map (algebraMap F F₀) δ
  have hreg_δ : (δ.1.trace : F) ^ 2 ≠ 4 * (δ.det : F) := by
    obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
    intro heq
    have h1 := congrArg (realEmb τ) heq
    rw [map_pow, map_mul, map_ofNat] at h1
    linarith [hδ τ]
  have hreg_δ₀ : (δ₀.1.trace : F₀) ^ 2 ≠ 4 * δ₀.1.det := by
    intro heq; apply hreg_δ
    apply (algebraMap F F₀).injective
    have htr : δ₀.1.trace = algebraMap F F₀ δ.1.trace := by
      simp [δ₀, Matrix.trace_fin_two]
    have hdt : δ₀.1.det = algebraMap F F₀ (δ.det : F) := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.map_det]
      rfl
    simpa [htr, hdt, map_pow, map_mul, map_ofNat] using heq
  have hns := isScalar_false_of_ell hreg_δ₀
  refine ⟨fun hg ↦ ?_, fun ⟨t, ht, htg⟩ ↦ ?_⟩
  · have hgδ : g.1 * δ₀.1 = δ₀.1 * g.1 := by
      have h1 : g * δ₀ * g⁻¹ = δ₀ := by
        dsimp only [δ₀]
        rw [← hnorm, ← quadTwistedNormGL2_twistedConj F hσ g γ, hg]
      exact congrArg Units.val (mul_inv_eq_iff_eq_mul.mp h1)
    have hγδ : γ.1 * δ₀.1 = δ₀.1 * γ.1 := by
      have h1 := quadSigmaGL2_twistedNorm F hσ γ
      rw [hnorm] at h1
      have hσδ : quadSigmaGL2 F d δ₀ = δ₀ :=
        (quadSigmaGL2_eq_self_iff F h2 hσ δ₀).mpr ⟨δ, rfl⟩
      rw [hσδ] at h1
      have h2' : γ * δ₀ = δ₀ * γ := by
        calc γ * δ₀ = γ * (γ⁻¹ * δ₀ * γ) := by rw [← h1]
          _ = δ₀ * γ := by group
      exact congrArg Units.val h2'
    obtain ⟨a, b, ha⟩ := mat_centralizer_span hns hgδ
    obtain ⟨c, e, hc⟩ := mat_centralizer_span hns hγδ
    have hcomm : g * γ = γ * g := Units.ext (by
      change g.1 * γ.1 = γ.1 * g.1
      rw [ha, hc]
      simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      rw [mul_comm c a, mul_comm c b, mul_comm e a, mul_comm e b]; abel)
    have hσg : quadSigmaGL2 F d g = g := by
      have h1 : γ * g = γ * quadSigmaGL2 F d g := hcomm.symm.trans (mul_inv_eq_iff_eq_mul.mp hg)
      exact (mul_left_cancel h1).symm
    obtain ⟨t, ht⟩ := (quadSigmaGL2_eq_self_iff F h2 hσ g).mp hσg
    have hm : Matrix.GeneralLinearGroup.map (algebraMap F F₀) (t * δ) =
        Matrix.GeneralLinearGroup.map (algebraMap F F₀) (δ * t) := by
      rw [map_mul, map_mul, ht]; exact Units.ext hgδ
    refine ⟨t, Units.ext (Matrix.ext fun i j ↦
      (algebraMap F F₀).injective (Matrix.ext_iff.mpr (congrArg Units.val hm) i j)), ht⟩
  · subst htg
    have hσt : quadSigmaGL2 F d (Matrix.GeneralLinearGroup.map (algebraMap F F₀) t) =
        Matrix.GeneralLinearGroup.map (algebraMap F F₀) t :=
      (quadSigmaGL2_eq_self_iff F h2 hσ _).mpr ⟨t, rfl⟩
    have hγδ : γ.1 * δ₀.1 = δ₀.1 * γ.1 := by
      have h1 := quadSigmaGL2_twistedNorm F hσ γ
      rw [hnorm] at h1
      have hσδ : quadSigmaGL2 F d δ₀ = δ₀ :=
        (quadSigmaGL2_eq_self_iff F h2 hσ δ₀).mpr ⟨δ, rfl⟩
      rw [hσδ] at h1
      have h2' : γ * δ₀ = δ₀ * γ := by
        calc γ * δ₀ = γ * (γ⁻¹ * δ₀ * γ) := by rw [← h1]
          _ = δ₀ * γ := by group
      exact congrArg Units.val h2'
    obtain ⟨c, e, hc⟩ := mat_centralizer_span hns hγδ
    have ht0 : Matrix.GeneralLinearGroup.map (algebraMap F F₀) t * δ₀ =
        δ₀ * Matrix.GeneralLinearGroup.map (algebraMap F F₀) t := by
      rw [← map_mul, ← map_mul, ht]
    have hcomm : Matrix.GeneralLinearGroup.map (algebraMap F F₀) t * γ =
        γ * Matrix.GeneralLinearGroup.map (algebraMap F F₀) t := Units.ext (by
      change (Matrix.GeneralLinearGroup.map (algebraMap F F₀) t).1 * γ.1 =
        γ.1 * (Matrix.GeneralLinearGroup.map (algebraMap F F₀) t).1
      simp only [hc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        show (Matrix.GeneralLinearGroup.map (algebraMap F F₀) t).1 * δ₀.1 =
          δ₀.1 * (Matrix.GeneralLinearGroup.map (algebraMap F F₀) t).1 from congrArg Units.val ht0])
    rw [hσt, hcomm]; group

/-- **Global twisted-norm realization**: if `δ ∈ GL₂(F)` is totally imaginary elliptic and satisfies
`IsLocalTwistedNormAt F d w hwσ δ` at all inert and ramified places `w` (`comap σ w = w`), then
there exists `γ ∈ GL₂(F₀)` with `quadTwistedNormGL2 F d γ = map (algebraMap F F₀) δ`. -/
theorem exists_twistedNorm_of_isLocalTwistedNorm [NumberField.IsTotallyReal F] {d : ℕ}
    (hd : d.Prime) [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    (hloc : ∀ (w : New.FinPlace (quadExtField F d))
      (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w),
      IsLocalTwistedNormAt F d w hwσ δ) :
    ∃ γ : GL (Fin 2) (quadExtField F d),
      quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ := by
  let F₀ := quadExtField F d
  let T : F := Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F)
  let D : F := (δ.det : F)
  let s_Δ : F := (T ^ 2 - 4 * D) / 4
  obtain ⟨c₀, c₁, e₀, e₁, hc0, hc1⟩ :=
    exists_norm_coeffs_of_isLocalTwistedNorm F hd h2 hσ hδ hloc
  let r₀ := quadExtSqrtMem F d
  let σ := quadExtGalAut F d
  let x : F₀ := algebraMap F F₀ c₀ + algebraMap F F₀ e₀ * r₀
  let y : F₀ := algebraMap F F₀ c₁ + algebraMap F F₀ e₁ * r₀
  let M_F : Matrix (Fin 2) (Fin 2) F := δ.1 - (T / 2) • (1 : Matrix (Fin 2) (Fin 2) F)
  let M : Matrix (Fin 2) (Fin 2) F₀ := M_F.map (algebraMap F F₀)
  let G : Matrix (Fin 2) (Fin 2) F₀ := x • (1 : Matrix (Fin 2) (Fin 2) F₀) + y • M
  have hM_sq : M ^ 2 = algebraMap F F₀ s_Δ • (1 : Matrix (Fin 2) (Fin 2) F₀) := by
    have hF : M_F ^ 2 = s_Δ • (1 : Matrix (Fin 2) (Fin 2) F) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M_F, sq, Matrix.mul_apply, Fin.sum_univ_two, T, D, s_Δ,
          Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
    rw [sq, ← Matrix.map_mul, ← sq, hF]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hr₀_sq : r₀ ^ 2 = algebraMap F F₀ (d : F) := by
    simpa [r₀] using QBCI.quadExtSqrtMem_sq_inert F d
  have hσG : G.map σ.toRingHom =
      (algebraMap F F₀ c₀ - algebraMap F F₀ e₀ * r₀) • (1 : Matrix (Fin 2) (Fin 2) F₀) +
      (algebraMap F F₀ c₁ - algebraMap F F₀ e₁ * r₀) • M := by
    have hσM : M.map σ.toRingHom = M := Matrix.ext fun i j ↦ by
      simp only [M, Matrix.map_apply]
      exact AlgEquiv.commutes σ (M_F i j)
    refine Matrix.ext fun i j ↦ ?_
    have h1 : σ ((1 : Matrix (Fin 2) (Fin 2) F₀) i j) = (1 : Matrix (Fin 2) (Fin 2) F₀) i j := by
      fin_cases i <;> fin_cases j <;> simp
    have hMij : σ (M i j) = M i j := congrFun (congrFun hσM i) j
    simp only [G, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul]
    change σ x * σ ((1 : Matrix (Fin 2) (Fin 2) F₀) i j) + σ y * σ (M i j) = _
    rw [h1, hMij]
    dsimp only [x, y]
    simp only [map_add, map_mul]
    rw [σ.commutes c₀, σ.commutes e₀, σ.commutes c₁, σ.commutes e₁, show σ r₀ = -r₀ from hσ]
    ring
  have hG_mul : G * G.map σ.toRingHom = δ.1.map (algebraMap F F₀) := by
    rw [hσG]
    have hxx : x * (algebraMap F F₀ c₀ - algebraMap F F₀ e₀ * r₀) =
        algebraMap F F₀ (c₀ ^ 2 - (d : F) * e₀ ^ 2) := by
      dsimp only [x]; simp only [map_sub, map_pow, map_mul]
      linear_combination -(algebraMap F F₀ e₀ ^ 2) * hr₀_sq
    have hyy : y * (algebraMap F F₀ c₁ - algebraMap F F₀ e₁ * r₀) =
        algebraMap F F₀ (c₁ ^ 2 - (d : F) * e₁ ^ 2) := by
      dsimp only [y]; simp only [map_sub, map_pow, map_mul]
      linear_combination -(algebraMap F F₀ e₁ ^ 2) * hr₀_sq
    have hxy : x * (algebraMap F F₀ c₁ - algebraMap F F₀ e₁ * r₀) +
        y * (algebraMap F F₀ c₀ - algebraMap F F₀ e₀ * r₀) =
        algebraMap F F₀ (2 * c₀ * c₁ - (d : F) * (2 * e₀ * e₁)) := by
      dsimp only [x, y]; simp only [map_sub, map_mul, map_ofNat]
      linear_combination -(2 * algebraMap F F₀ e₀ * algebraMap F F₀ e₁) * hr₀_sq
    have hxp : (x • (1 : Matrix (Fin 2) (Fin 2) F₀) + y • M) *
        ((algebraMap F F₀ c₀ - algebraMap F F₀ e₀ * r₀) • (1 : Matrix (Fin 2) (Fin 2) F₀) +
          (algebraMap F F₀ c₁ - algebraMap F F₀ e₁ * r₀) • M) =
        (x * (algebraMap F F₀ c₀ - algebraMap F F₀ e₀ * r₀)) • 1 +
          (x * (algebraMap F F₀ c₁ - algebraMap F F₀ e₁ * r₀) +
            y * (algebraMap F F₀ c₀ - algebraMap F F₀ e₀ * r₀)) • M +
          (y * (algebraMap F F₀ c₁ - algebraMap F F₀ e₁ * r₀)) • (M ^ 2) := by
      simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        ← sq, smul_smul, add_smul]
      simp only [mul_comm x, mul_comm y]; abel
    rw [show G = x • (1 : Matrix (Fin 2) (Fin 2) F₀) + y • M from rfl, hxp,
      hM_sq, smul_smul, hxx, hyy, hxy, hc1, map_one, one_smul]
    have hcoeff : algebraMap F F₀ (c₀ ^ 2 - (d : F) * e₀ ^ 2) +
        algebraMap F F₀ (c₁ ^ 2 - (d : F) * e₁ ^ 2) * algebraMap F F₀ s_Δ =
        algebraMap F F₀ (T / 2) := by
      rw [← map_mul, ← map_add]
      refine congrArg (algebraMap F F₀) ?_
      dsimp only [s_Δ, T, D] at hc0 ⊢
      linear_combination hc0
    rw [add_assoc, add_comm M, ← add_assoc, ← add_smul, hcoeff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, M_F, map_sub]
  have hG_det : G.det ≠ 0 := fun h0 ↦ δ.det.ne_zero ((algebraMap F F₀).injective (by
    have hd1 : (G * G.map σ.toRingHom).det = 0 := by rw [Matrix.det_mul, h0, zero_mul]
    rw [hG_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hd1
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using hd1))
  let γ : GL (Fin 2) F₀ := Matrix.GeneralLinearGroup.mkOfDetNeZero G hG_det
  refine ⟨γ, Units.ext ?_⟩
  change G * G.map σ.toRingHom = _
  rw [hG_mul]; rfl

end Lib.HilbertGalois
