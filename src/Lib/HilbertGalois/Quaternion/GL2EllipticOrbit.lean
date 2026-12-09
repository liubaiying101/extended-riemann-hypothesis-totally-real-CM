module

public import Lib.HilbertGalois.Quaternion.EllipticOrbital1D
public import Lib.HilbertGalois.Quaternion.OddDetVanishing
public import Lib.HilbertGalois.Quaternion.QuatEmbeddings
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.TypeStar

/-!
# `GL₂` elliptic orbital definitions, real rotation conjugacy, and finite support

Round-3 skeleton split from `GL2PeterssonTrace.lean`:
* `gl2CenterUnits`, `gl2CenterUnitsIn`, `gl2ProjCentralizer`, `gl2EllDoubleCosetSetoid`,
  `gl2EllStabCard`, `ellAngle`, and `gl2EllOrbitalTerm`.
* `exists_conj_rotGL2_of_isTotallyImaginaryElliptic`: real `GL₂⁺(ℝ)` conjugation of totally
  imaginary elliptic matrices to `√(det_τ γ) · rotGL2 (± ellAngle γ τ)`.
* `finite_support_gl2EllOrbitalTerm`: finiteness of nonvanishing elliptic orbital classes.
-/

@[expose] public section
noncomputable section

open Complex NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Scalar subgroup `Fˣ ≤ GL₂(F)` and its intersection with `K₁(𝔫)`. -/
def gl2CenterUnits (F : Type*) [Field F] : Subgroup (GL (Fin 2) F) :=
  (Matrix.GeneralLinearGroup.scalar (Fin 2)).range

instance instNormal_gl2CenterUnits : (gl2CenterUnits F).Normal where
  conj_mem := by
    rintro _ ⟨a, rfl⟩ g; refine ⟨a, ?_⟩
    have hcomm : g * Matrix.GeneralLinearGroup.scalar (Fin 2) a =
        Matrix.GeneralLinearGroup.scalar (Fin 2) a * g := by
      apply Units.ext; ext i j
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    rw [hcomm, mul_inv_cancel_right]

def gl2CenterUnitsIn (𝔫 : (Ideal (𝓞 F))⁰) : Subgroup (GL (Fin 2) F) :=
  gl2CenterUnits F ⊓ (K1 𝔫).comap diagEmb

instance instNormal_gl2CenterUnitsIn (𝔫 : (Ideal (𝓞 F))⁰) : (gl2CenterUnitsIn 𝔫).Normal where
  conj_mem := by
    rintro _ ⟨⟨a, rfl⟩, hK⟩ g
    have hcomm : g * Matrix.GeneralLinearGroup.scalar (Fin 2) a =
        Matrix.GeneralLinearGroup.scalar (Fin 2) a * g := by
      apply Units.ext; ext i j
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    rw [hcomm, mul_inv_cancel_right]; exact ⟨⟨a, rfl⟩, hK⟩

/-- Projective centralizer `{t ∈ GL₂(F) | t γ t⁻¹ γ⁻¹ ∈ Z_{K₁(𝔫)}}` of `γ` modulo `Z_{K₁(𝔫)}`. -/
def gl2ProjCentralizer (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) F) : Subgroup (GL (Fin 2) F) where
  carrier := {t | t * γ * t⁻¹ * γ⁻¹ ∈ gl2CenterUnitsIn 𝔫}
  one_mem' := by simp
  mul_mem' {t₁ t₂} h₁ h₂ := by
    show (t₁ * t₂) * γ * (t₁ * t₂)⁻¹ * γ⁻¹ ∈ gl2CenterUnitsIn 𝔫
    have heq : (t₁ * t₂) * γ * (t₁ * t₂)⁻¹ * γ⁻¹ =
        (t₁ * (t₂ * γ * t₂⁻¹ * γ⁻¹) * t₁⁻¹) * (t₁ * γ * t₁⁻¹ * γ⁻¹) := by group
    rw [heq]
    exact Subgroup.mul_mem _ ((instNormal_gl2CenterUnitsIn 𝔫).conj_mem _ h₂ t₁) h₁
  inv_mem' {t} ht := by
    show t⁻¹ * γ * t⁻¹⁻¹ * γ⁻¹ ∈ gl2CenterUnitsIn 𝔫
    have heq : t⁻¹ * γ * t⁻¹⁻¹ * γ⁻¹ = (t⁻¹ * (t * γ * t⁻¹ * γ⁻¹) * t⁻¹⁻¹)⁻¹ := by group
    rw [heq]
    exact Subgroup.inv_mem _ ((instNormal_gl2CenterUnitsIn 𝔫).conj_mem _ ht t⁻¹)

/-- Setoid for `T_γ \ GL₂(𝔸_F^f) / K₁(𝔫)` and finite projective stabilizer cardinality. -/
def gl2EllDoubleCosetSetoid (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) F) :
    Setoid (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) where
  r g₁ g₂ := ∃ (t : gl2ProjCentralizer 𝔫 γ) (u : K1 𝔫), g₂ = diagEmb t.1 * g₁ * u.1
  iseqv :=
    ⟨fun g ↦ ⟨1, 1, by simp⟩,
     fun ⟨t, u, h⟩ ↦ ⟨t⁻¹, u⁻¹, by rw [h, Subgroup.coe_inv, map_inv, Subgroup.coe_inv]; group⟩,
     fun ⟨t₁, u₁, h₁⟩ ⟨t₂, u₂, h₂⟩ ↦
       ⟨t₂ * t₁, u₁ * u₂, by rw [h₂, h₁, Subgroup.coe_mul, map_mul, Subgroup.coe_mul]; group⟩⟩

def gl2EllStabCard (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) F) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : ℕ :=
  let S : Subgroup (GL (Fin 2) F) :=
    gl2ProjCentralizer 𝔫 γ ⊓ ((K1 𝔫).map (MulAut.conj g).toMonoidHom).comap diagEmb
  Nat.card (S ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf S)

/-- Elliptic rotation angle `θ_τ = arccos(tr_τ(γ) / (2 √(det_τ γ))) ∈ (0, π)` at real place `τ`. -/
def ellAngle (γ : GL (Fin 2) F) (τ : InfinitePlace F) : ℝ :=
  Real.arccos (realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) /
    (2 * Real.sqrt (realEmb τ (γ.det : F))))

/-- Elliptic orbital contribution of a conjugacy class `c'` in `GL₂(F) / Z_{K₁(𝔫)}`. -/
def gl2EllOrbitalTerm (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ)
    (c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫)) : ℂ :=
  let γ := c'.out.out
  if IsTotallyImaginaryElliptic γ then
    (∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle γ τ) + ellOrbital1D k (-ellAngle γ τ))) *
      ∑' q : Quotient (gl2EllDoubleCosetSetoid 𝔫 γ),
        ((gl2EllStabCard 𝔫 γ q.out : ℂ)⁻¹) * φ (q.out⁻¹ * diagEmb γ * q.out)
  else 0

/-- At each real place `τ`, a totally imaginary elliptic matrix `γ ∈ GL₂(F)` is `GL₂⁺(ℝ)`-conjugate
to `√(det_τ γ) · rotGL2 (± ellAngle γ τ)` with `sin (ellAngle γ τ) ≠ 0`. -/
theorem exists_conj_rotGL2_of_isTotallyImaginaryElliptic {γ : GL (Fin 2) F}
    (hγ : IsTotallyImaginaryElliptic γ) (τ : InfinitePlace F) :
    Real.sin (ellAngle γ τ) ≠ 0 ∧
    ∃ (h : GL (Fin 2) ℝ) (s : ℝ), 0 < (h.det : ℝ) ∧ (s = 1 ∨ s = -1) ∧
      h * toGLReal τ γ * h⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.mk0 (Real.sqrt (realEmb τ (γ.det : F)))
            (Real.sqrt_pos.mpr (by nlinarith [hγ τ])).ne') *
          rotGL2 (s * ellAngle γ τ) := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := (toGLReal τ γ : Matrix (Fin 2) (Fin 2) ℝ)
  set T : ℝ := realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)); set D : ℝ := realEmb τ (γ.det : F)
  have hTD : T ^ 2 < 4 * D := hγ τ; have hD_pos : 0 < D := by nlinarith [sq_nonneg T]
  set r : ℝ := Real.sqrt D; have hr_pos : 0 < r := Real.sqrt_pos.mpr hD_pos; have hr2 : r ^ 2 = D := Real.sq_sqrt hD_pos.le
  set θ : ℝ := ellAngle γ τ; set x : ℝ := T / (2 * r)
  have hx2 : x ^ 2 < 1 := by rw [div_pow, mul_pow, hr2, div_lt_one (by positivity)]; nlinarith
  have hcos : Real.cos θ = x := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin_pos : 0 < Real.sin θ := by rw [show θ = Real.arccos x from rfl, Real.sin_arccos]; exact Real.sqrt_pos.mpr (by linarith)
  have htrM : M 0 0 + M 1 1 = T := by simp [M, toGLReal, T, Matrix.trace_fin_two, map_add]
  have hdetM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = D := by simp [Matrix.det_fin_two, M, toGLReal, D]
  have hc_ne : M 1 0 ≠ 0 := fun hc0 ↦ by
    have hsq : (M 0 0 - M 1 1) ^ 2 = T ^ 2 - 4 * D := by rw [← htrM, ← hdetM, hc0]; ring
    linarith [sq_nonneg (M 0 0 - M 1 1)]
  let s : ℝ := if 0 < M 1 0 then 1 else -1
  have hs_or : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  set ω : ℝ := r * Real.sin θ; have hω_pos : 0 < ω := mul_pos hr_pos hsin_pos
  have hω2 : ω ^ 2 = D - T ^ 2 / 4 := by
    have hsin2 : Real.sin θ ^ 2 = 1 - x ^ 2 := by linear_combination Real.sin_sq_add_cos_sq θ - hcos * (Real.cos θ + x)
    rw [mul_pow, hr2, hsin2]; dsimp [x]; field_simp [hr_pos.ne']; rw [hr2]; ring
  have hcs_pos : 0 < M 1 0 / (s * ω) := by
    rw [div_mul_eq_div_div]; refine div_pos ?_ hω_pos
    dsimp [s]; split_ifs with hc <;> [simpa using hc; exact div_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp hc) hc_ne) (by norm_num)]
  let K_mat : Matrix (Fin 2) (Fin 2) ℝ := !![1, (M 0 0 - T / 2) / (s * ω); 0, M 1 0 / (s * ω)]
  have hK_det : K_mat.det = M 1 0 / (s * ω) := by simp [K_mat, Matrix.det_fin_two]
  let K : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mk'' K_mat (hK_det ▸ isUnit_iff_ne_zero.mpr hcs_pos.ne')
  refine ⟨hsin_pos.ne', K⁻¹, s, by simpa [K, hK_det] using inv_pos.mpr hcs_pos, hs_or, ?_⟩
  rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul]; apply Units.ext; ext i j
  have hs_ne : s ≠ 0 := by rcases hs_or with h | h <;> rw [h] <;> norm_num
  have hcos_s : Real.cos (s * θ) = T / (2 * r) := by rcases hs_or with h | h <;> simp [h, Real.cos_neg, hcos, x]
  have hsin_s : Real.sin (s * θ) = s * ω / r := by
    rw [show Real.sin (s * θ) = s * Real.sin θ from by rcases hs_or with h | h <;> simp [h, Real.sin_neg]]
    dsimp [ω]; field_simp [hr_pos.ne']
  change (M * K_mat) i j =
    (K_mat * (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 r hr_pos.ne') * rotGL2 (s * θ) : GL (Fin 2) ℝ)) i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar, rotGL2,
    Matrix.GeneralLinearGroup.val_mk'', Units.val_mk0, Matrix.mul_apply, Fin.sum_univ_two, K_mat,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hcos_s, hsin_s]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hs_ne, hω_pos.ne', hr_pos.ne']
  · ring
  · have hsω2 : (s * ω) ^ 2 = D - T ^ 2 / 4 := by rw [mul_pow, hs2, one_mul, hω2]
    dsimp only [ω] at hsω2; linear_combination 4 * M 0 0 * htrM - 4 * hdetM + 4 * hsω2
  · linear_combination 2 * htrM

private lemma gl2_conj_companion {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ) :
    ∃ P : GL (Fin 2) F, P⁻¹ * γ * P = Matrix.GeneralLinearGroup.mk''
      !![0, -(γ.det : F); 1, Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)]
      (by simpa [Matrix.det_fin_two] using γ.det.isUnit) := by
  let M : Matrix (Fin 2) (Fin 2) F := (γ : Matrix (Fin 2) (Fin 2) F); let T := Matrix.trace M; let D : F := (γ.det : F)
  have htrM : M 0 0 + M 1 1 = T := by simp [T, Matrix.trace_fin_two]
  have hdetM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = D := by rw [← Matrix.det_fin_two M]; rfl
  have hc_ne : M 1 0 ≠ 0 := fun hc0 ↦ by
    obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hsq : (realEmb τ (M 0 0 - M 1 1)) ^ 2 = (realEmb τ T) ^ 2 - 4 * realEmb τ D := by
      rw [← htrM, ← hdetM, hc0]; simp only [map_sub, map_add, map_mul, mul_zero, sub_zero]; ring
    linarith [hγ τ, sq_nonneg (realEmb τ (M 0 0 - M 1 1))]
  let P_mat : Matrix (Fin 2) (Fin 2) F := !![1, M 0 0; 0, M 1 0]
  refine ⟨Matrix.GeneralLinearGroup.mk'' P_mat
    ((by simp [P_mat, Matrix.det_fin_two] : P_mat.det = M 1 0) ▸ isUnit_iff_ne_zero.mpr hc_ne), ?_⟩
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]; apply Units.ext; ext i j; change (M * P_mat) i j = (P_mat * !![0, -D; 1, T]) i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, P_mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases i <;> fin_cases j <;> simp [M]
  · linear_combination M 0 0 * htrM - hdetM
  · linear_combination M 1 0 * htrM

omit [NumberField F] in
lemma isTotallyImaginaryElliptic_scalar_mul {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ) (a : Fˣ) :
    IsTotallyImaginaryElliptic (Matrix.GeneralLinearGroup.scalar (Fin 2) a * γ) := fun τ ↦ by
  rw [show Matrix.trace ((Matrix.GeneralLinearGroup.scalar (Fin 2) a * γ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      (a : F) * Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) by simp [Matrix.trace_fin_two, mul_add],
    show ((Matrix.GeneralLinearGroup.scalar (Fin 2) a * γ).det : F) = (a : F) ^ 2 * (γ.det : F) by simp [map_mul, sq],
    map_mul, map_mul, map_pow, mul_pow]
  nlinarith [hγ τ, sq_pos_of_ne_zero ((map_ne_zero (realEmb τ)).mpr a.ne_zero)]

omit [IsTotallyReal F] in
lemma scalar_pow_mem_gl2CenterUnitsIn (𝔫 : (Ideal (𝓞 F))⁰) :
    ∃ N : ℕ, 0 < N ∧ ∀ u : (𝓞 F)ˣ,
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ N)) ∈
        gl2CenterUnitsIn 𝔫 := by
  have : Finite (𝓞 F ⧸ 𝔫.1) := Ring.HasFiniteQuotients.finiteQuotient (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
  have : Finite (𝓞 F ⧸ 𝔫.1)ˣ := Finite.of_injective _ Units.val_injective
  let _ : Fintype (𝓞 F ⧸ 𝔫.1)ˣ := Fintype.ofFinite _; let N : ℕ := Fintype.card (𝓞 F ⧸ 𝔫.1)ˣ
  refine ⟨N, Fintype.card_pos, fun u ↦ ⟨⟨_, rfl⟩, ?_⟩⟩
  have hcong : ((u ^ N : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈ 𝔫.1 := by
    have h1 := congrArg (fun x : (𝓞 F ⧸ 𝔫.1)ˣ ↦ (x : 𝓞 F ⧸ 𝔫.1)) (pow_card_eq_one (x := Units.map (Ideal.Quotient.mk 𝔫.1).toMonoidHom u))
    simp only [Units.val_pow_eq_pow_val, Units.coe_map, ← map_pow, Units.val_one] at h1
    exact Ideal.Quotient.eq.mp (by simpa [Units.val_pow_eq_pow_val] using h1)
  let u_ad : 𝔸ᶠ[𝓞 F, F]ˣ := Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ N))
  have hdiag : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ N))) = scalarGL u_ad := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagEmb, scalarGL, u_ad]
  have hc : ∀ x : 𝓞 F, algebraMap F 𝔸ᶠ[𝓞 F, F] (x : F) ∈ integralAdeles (𝓞 F) F := fun x ↦ by
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]; exact mem_integralAdeles.mpr (New.mem_Ô.mp (New.coe_mem_Ô x))
  have hu_mem : (u_ad : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := hc (u ^ N : 𝓞 F)
  have hu_inv : ((u_ad⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F :=
    (show u_ad⁻¹ = Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ N)⁻¹) from by simp [u_ad]) ▸ hc _
  have hsub : (⟨(u_ad : 𝔸ᶠ[𝓞 F, F]), hu_mem⟩ - 1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
    convert algebraMap_mem_completedIdeal (K := F) hcong using 1
    apply Subtype.ext; change (u_ad : 𝔸ᶠ[𝓞 F, F]) - 1 = algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (((u ^ N : (𝓞 F)ˣ) : 𝓞 F) - 1)
    rw [map_sub, map_one, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]; rfl
  change diagEmb _ ∈ K1 𝔫; rw [hdiag]
  exact scalarGL_mem_K1_of_sub_one_mem 𝔫 (mem_integralUnits_iff_val_mem_and_inv_mem.mpr ⟨hu_mem, hu_inv⟩) hsub

private lemma prod_realEmb_unit_eq_one {u : (𝓞 F)ˣ}
    (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) :
    ∏ τ : InfinitePlace F, realEmb τ ((u : 𝓞 F) : F) = 1 := by
  have hpos : ∀ τ, 0 < realEmb τ ((u : 𝓞 F) : F) := fun τ ↦
    (NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp hu)) τ (IsTotallyReal.isReal τ)
  have h2 : |Algebra.norm ℤ (u : 𝓞 F)| = 1 := by rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ)) with h | h <;> simp [h]
  have habs : |(Algebra.norm ℚ ((u : 𝓞 F) : F) : ℝ)| = 1 := by
    rw [← Algebra.coe_norm_int (u : 𝓞 F), Rat.cast_intCast, ← Int.cast_abs, h2, Int.cast_one]
  rwa [← Lib.HilbertModularForms.prod_realEmb_eq_norm, abs_of_pos (Finset.prod_pos fun τ _ ↦ hpos τ)] at habs

lemma exists_balanced_rep (𝔫 : (Ideal (𝓞 F))⁰) :
    ∃ c_bal : ℝ, 0 < c_bal ∧ ∀ γ : GL (Fin 2) F, IsTotallyImaginaryElliptic γ →
      ∃ a : (𝓞 F)ˣ, Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom a) ∈ gl2CenterUnitsIn 𝔫 ∧
        ∀ τ : InfinitePlace F, realEmb τ ((Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.map (algebraMap (𝓞 F) F).toMonoidHom a) * γ).det : F) ≤
          c_bal * (∏ v : InfinitePlace F, realEmb v (γ.det : F)) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) := by
  obtain ⟨N, hN_pos, hN⟩ := scalar_pow_mem_gl2CenterUnitsIn (F := F) 𝔫
  obtain ⟨c, hc_pos, hbal⟩ := exists_totallyPositiveUnit_balance F
  let n : ℕ := Fintype.card (InfinitePlace F); let c' : ℝ := c ^ (2 * N + 1); have hc'_pos : 0 < c' := pow_pos hc_pos _
  refine ⟨(c'⁻¹) ^ (n - 1), pow_pos (inv_pos.mpr hc'_pos) _, fun γ hγ ↦ ?_⟩
  let y : InfinitePlace F → ℝ := fun τ ↦ realEmb τ (γ.det : F)
  have hy_pos : ∀ τ, 0 < y τ := fun τ ↦ by nlinarith [hγ τ, sq_nonneg (realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)))]
  obtain ⟨ε, hε, hε_bal⟩ := hbal y hy_pos
  have hε_pos : ∀ τ, 0 < realEmb τ ((ε : 𝓞 F) : F) := fun τ ↦
    (NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp hε)) τ (IsTotallyReal.isReal τ)
  let y₁ : InfinitePlace F → ℝ := fun τ ↦ (realEmb τ ((ε : 𝓞 F) : F)) ^ (-(1 : ℝ) / (2 * N))
  have hy₁_prod : ∏ τ : InfinitePlace F, y₁ τ = 1 := by
    have hpr : ∀ s : Finset (InfinitePlace F), (∏ τ ∈ s, y₁ τ) = (∏ τ ∈ s, realEmb τ ((ε : 𝓞 F) : F)) ^ (-(1 : ℝ) / (2 * N)) :=
      fun s ↦ Finset.induction_on s (by simp) fun x s hxs ih ↦ by
        rw [Finset.prod_insert hxs, Finset.prod_insert hxs, ih, ← Real.mul_rpow (hε_pos x).le (Finset.prod_nonneg fun τ _ ↦ (hε_pos τ).le)]
    rw [hpr Finset.univ, prod_realEmb_unit_eq_one hε, Real.one_rpow]
  obtain ⟨u, hu, hu_bal⟩ := hbal y₁ (fun τ ↦ Real.rpow_pos_of_pos (hε_pos τ) _)
  refine ⟨u ^ N, hN u, fun τ₀ ↦ ?_⟩
  let aF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ N)
  have hdet_eq : ∀ τ, realEmb τ ((Matrix.GeneralLinearGroup.scalar (Fin 2) aF * γ).det : F) =
      realEmb τ ((u ^ (2 * N) : (𝓞 F)ˣ) : F) * y τ := fun τ ↦ by simp [aF, y, map_mul, map_pow, pow_mul, sq]
  have hlb : ∀ τ, c' * (∏ v, y v) ^ (1 / (n : ℝ)) ≤ realEmb τ ((Matrix.GeneralLinearGroup.scalar (Fin 2) aF * γ).det : F) := fun τ ↦ by
    have h2 := pow_le_pow_left₀ hc_pos.le (by simpa [hy₁_prod] using hu_bal τ) (2 * N)
    rw [mul_pow, show y₁ τ ^ (2 * N) = (realEmb τ ((ε : 𝓞 F) : F))⁻¹ by
      dsimp [y₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hε_pos τ).le,
        show -(1 : ℝ) / (2 * N) * ((2 * N : ℕ) : ℝ) = -1 by push_cast; field_simp [Nat.cast_ne_zero.mpr hN_pos.ne'], Real.rpow_neg_one]] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (hε_pos τ).le
    rw [mul_assoc, inv_mul_cancel₀ (hε_pos τ).ne', mul_one, ← map_pow] at h3
    rw [hdet_eq τ]; exact (show c' * (∏ v, y v) ^ (1 / (n : ℝ)) ≤ c ^ (2 * N) * (realEmb τ ((ε : 𝓞 F) : F) * y τ) from by
      dsimp [c']; rw [pow_succ, mul_assoc]; exact mul_le_mul_of_nonneg_left (hε_bal τ) (pow_nonneg hc_pos.le _)).trans
      (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right h3 (hy_pos τ).le)
  let P : ℝ := ∏ v, y v; have hP_pos : 0 < P := Finset.prod_pos fun v _ ↦ hy_pos v
  let Q : ℝ := P ^ (1 / (n : ℝ)); have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hP_pos _
  have hdiv : realEmb τ₀ ((Matrix.GeneralLinearGroup.scalar (Fin 2) aF * γ).det : F) ≤ P / (c' * Q) ^ (n - 1) := by
    rw [le_div_iff₀ (pow_pos (mul_pos hc'_pos hQ_pos) _)]
    have her := (show (c' * Q) ^ (n - 1) = ∏ _τ ∈ Finset.univ.erase τ₀, (c' * Q) by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ τ₀), Finset.card_univ]).trans_le
      (Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg hc'_pos.le hQ_pos.le) fun τ _ ↦ hlb τ)
    refine (mul_le_mul_of_nonneg_left her (lt_of_lt_of_le (mul_pos hc'_pos hQ_pos) (hlb τ₀)).le).trans_eq ?_
    have hprod : ∏ τ : InfinitePlace F, realEmb τ ((Matrix.GeneralLinearGroup.scalar (Fin 2) aF * γ).det : F) = P := by
      simp_rw [hdet_eq, Finset.prod_mul_distrib, prod_realEmb_unit_eq_one (pow_mem hu (2 * N)), one_mul]; rfl
    rw [← hprod]; exact Finset.mul_prod_erase Finset.univ (fun τ ↦ realEmb τ ((Matrix.GeneralLinearGroup.scalar (Fin 2) aF * γ).det : F)) (Finset.mem_univ τ₀)
  refine hdiv.trans_eq ?_
  have hQn1 : P = Q * Q ^ (n - 1) := by
    rw [← show Q ^ n = P by dsimp [Q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), Real.rpow_one]]
    conv_lhs => rw [show n = 1 + (n - 1) from (Nat.add_sub_cancel' Fintype.card_pos).symm, pow_add, pow_one]
  rw [hQn1, mul_pow, mul_div_mul_right _ _ (pow_ne_zero _ hQ_pos.ne'), div_eq_mul_inv, mul_comm Q, inv_pow]

lemma finite_norm_le_real (B : ℝ) (N₀ : ℕ) (hN₀ : N₀ ≠ 0) :
    Set.Finite {x : F | IsIntegral ℤ ((N₀ : F) * x) ∧ ∀ τ : InfinitePlace F, |realEmb τ x| ≤ B} := by
  refine ((NumberField.Embeddings.finite_of_norm_le F ℂ ((N₀ : ℝ) * B)).preimage
    (mul_right_injective₀ (Nat.cast_ne_zero.mpr hN₀)).injOn).subset fun x hx ↦ ⟨hx.1, fun φ ↦ ?_⟩
  let τ := InfinitePlace.mk φ
  rw [show φ ((N₀ : F) * x) = ((N₀ : ℝ) : ℂ) * (realEmb τ x : ℂ) by
    rw [map_mul, map_natCast, ← InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)]
    change (N₀ : ℂ) * τ.embedding x = _; rw [realEmb, InfinitePlace.embedding_of_isReal_apply, Complex.ofReal_natCast],
    norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg N₀), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hx.2 τ) (Nat.cast_nonneg N₀)

/-- Only finitely many conjugacy classes in `GL₂(F) / Z_{K₁(𝔫)}` have nonzero elliptic orbital term
for any `K₁(𝔫)`-bi-invariant test function `φ`. -/
theorem finite_support_gl2EllOrbitalTerm (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) :
    Set.Finite {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) |
      gl2EllOrbitalTerm k 𝔫 φ c' ≠ 0} := by
  classical
  let S_K : Finset (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) := hφ.2.2.toFinset
  by_cases hSK : S_K.Nonempty
  · obtain ⟨c_bal, hc_bal_pos, hbal⟩ := exists_balanced_rep (F := F) 𝔫
    let E_fin : Finset 𝔸ᶠ[𝓞 F, F] := S_K.biUnion fun q ↦ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ (q.out : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) p.1 p.2
    obtain ⟨N₀, hN₀, hN₀_mem⟩ := New.exists_natCast_smul_mem_of_isCompact F E_fin.finite_toSet.isCompact (New.isOpen_Ô.mem_nhds (zero_mem _))
    let B_D : ℝ := c_bal * (S_K.sup' hSK fun q ↦ (finIdeleNorm q.out.det)⁻¹) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))
    let S_T := (finite_norm_le_real (F := F) (2 * Real.sqrt B_D) N₀ hN₀).toFinset
    let S_D := (finite_norm_le_real (F := F) B_D (N₀ ^ 2) (pow_ne_zero 2 hN₀)).toFinset
    let toConj : F × F → ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) := fun p ↦ if h : p.2 ≠ 0 then
      ConjClasses.mk (QuotientGroup.mk (Matrix.GeneralLinearGroup.mk'' !![0, -p.2; 1, p.1] (by simpa [Matrix.det_fin_two] using isUnit_iff_ne_zero.mpr h))) else 1
    refine ((S_T ×ˢ S_D).image toConj).finite_toSet.subset fun c' hc' ↦ ?_
    let γ : GL (Fin 2) F := c'.out.out
    have hγ_ell : IsTotallyImaginaryElliptic γ := by by_contra h; exact hc' (by simp [gl2EllOrbitalTerm, γ, h])
    obtain ⟨g, hg⟩ : ∃ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], φ (g⁻¹ * diagEmb γ * g) ≠ 0 := by
      by_contra h; push Not at h; exact hc' (by simp [gl2EllOrbitalTerm, γ, hγ_ell, h])
    let x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := g⁻¹ * diagEmb γ * g; let q₀ := QuotientGroup.mk (s := K1 𝔫) x
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) x
    have hq₀ : q₀ ∈ S_K := by rw [Set.Finite.mem_toFinset]; change φ q₀.out ≠ 0; rwa [hk₀, hφ.2.1 k₀ k₀.2]
    have hx_eq : x = q₀.out * (k₀⁻¹ : K1 𝔫).1 := by rw [hk₀, Subgroup.coe_inv]; group
    have hprod_pos : 0 < ∏ v : InfinitePlace F, realEmb v (γ.det : F) :=
      Finset.prod_pos fun v _ ↦ by nlinarith [hγ_ell v, sq_nonneg (realEmb v (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)))]
    have hnorm_prod : ∏ v : InfinitePlace F, realEmb v (γ.det : F) ≤ S_K.sup' hSK fun q ↦ (finIdeleNorm q.out.det)⁻¹ := by
      have hk_norm : finIdeleNorm (k₀⁻¹ : K1 𝔫).1.det = 1 := by
        have hu : (k₀⁻¹ : K1 𝔫).1.det ∈ integralUnits (𝓞 F) F := (det_K1 𝔫) ▸ Subgroup.mem_map_of_mem _ (k₀⁻¹).2
        rw [← ker_toFractionalIdeal (R := 𝓞 F) (K := F), MonoidHom.mem_ker] at hu; rw [finIdeleNorm, hu]; simp
      have hfin_eq : finIdeleNorm (New.principalIdele γ.det) = finIdeleNorm q₀.out.det := by
        have hx_det : x.det = New.principalIdele γ.det := Units.ext <| by
          rw [show x.det = (diagEmb γ).det from by simp [x, mul_comm]]
          exact (RingHom.map_det (algebraMap F 𝔸ᶠ[𝓞 F, F]) (γ : Matrix (Fin 2) (Fin 2) F)).symm
        rw [← hx_det, hx_eq, map_mul, finIdeleNorm_mul, hk_norm, mul_one]
      have hpf := finIdeleNorm_principal_mul_norm γ.det
      rw [Lib.HilbertModularForms.prod_realEmb_eq_norm, show (Algebra.norm ℚ (γ.det : F) : ℝ) = (finIdeleNorm q₀.out.det)⁻¹ from by
        rw [← hfin_eq]; exact eq_inv_of_mul_eq_one_right (by rwa [abs_of_pos (by rwa [← Lib.HilbertModularForms.prod_realEmb_eq_norm])] at hpf)]
      exact Finset.le_sup' (fun q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫 ↦ (finIdeleNorm q.out.det)⁻¹) hq₀
    obtain ⟨a, ha_mem, ha_bal⟩ := hbal γ hγ_ell
    let aF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom a; let γ' : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) aF * γ
    have hγ'_ell : IsTotallyImaginaryElliptic γ' := isTotallyImaginaryElliptic_scalar_mul hγ_ell aF
    have hD_bd : ∀ τ : InfinitePlace F, |realEmb τ (γ'.det : F)| ≤ B_D := fun τ ↦ by
      rw [abs_of_pos (by nlinarith [hγ'_ell τ, sq_nonneg (realEmb τ (Matrix.trace (γ' : Matrix (Fin 2) (Fin 2) F)))])]
      exact (ha_bal τ).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hprod_pos.le hnorm_prod (by positivity)) hc_bal_pos.le)
    have hT_bd : ∀ τ : InfinitePlace F, |realEmb τ (Matrix.trace (γ' : Matrix (Fin 2) (Fin 2) F))| ≤ 2 * Real.sqrt B_D := fun τ ↦ by
      calc _ ≤ Real.sqrt (4 * B_D) := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [hγ'_ell τ, hD_bd τ, le_abs_self (realEmb τ (γ'.det : F))])
        _ = 2 * Real.sqrt B_D := by rw [Real.sqrt_mul (by norm_num) B_D, show Real.sqrt 4 = 2 by norm_num]
    let x' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := g⁻¹ * diagEmb γ' * g
    have hx'_entries : ∀ i j : Fin 2, ((N₀ : 𝔸ᶠ[𝓞 F, F]) • (x' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i j ∈ New.Ô F := by
      let z_a : 𝔸ᶠ[𝓞 F, F]ˣ := Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom aF
      have hsc : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) aF) = scalarGL z_a :=
        Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagEmb, scalarGL, z_a]
      have hcomm : ∀ y : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], y * scalarGL z_a = scalarGL z_a * y := fun y ↦
        Units.ext <| Matrix.ext fun i j ↦ by simp [scalarGL, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
      have hx'_eq : x' = q₀.out * ((k₀⁻¹ : K1 𝔫).1 * scalarGL z_a) := by
        rw [show x' = g⁻¹ * (scalarGL z_a * diagEmb γ) * g by simp [x', γ', map_mul, hsc],
          ← mul_assoc g⁻¹, hcomm g⁻¹, mul_assoc (scalarGL z_a), mul_assoc (scalarGL z_a)]
        change scalarGL z_a * x = _; rw [← hcomm x, hx_eq, mul_assoc]
      have hk_int : ∀ i j : Fin 2, ((k₀⁻¹ : K1 𝔫).1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ New.Ô F := by
        obtain ⟨hk_mem, _⟩ := (mem_level1_iff (K := F) (N := 𝔫.1)).mp (k₀⁻¹).2; exact fun i j ↦ New.mem_Ô.mpr fun v ↦ mem_integralAdeles.mp (hk_mem i j) v
      have hza_int : (z_a : 𝔸ᶠ[𝓞 F, F]) ∈ New.Ô F := by
        change algebraMap F 𝔸ᶠ[𝓞 F, F] ((a : 𝓞 F) : F) ∈ New.Ô F; rw [← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]; exact New.coe_mem_Ô _
      intro i j; rw [Matrix.smul_apply, smul_eq_mul, hx'_eq, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Finset.mul_sum]
      refine sum_mem fun l _ ↦ ?_
      have hq := hN₀_mem _ (Finset.mem_biUnion.mpr ⟨q₀, hq₀, Finset.mem_image.mpr ⟨(i, l), Finset.mem_univ _, rfl⟩⟩)
      rw [smul_eq_mul] at hq; rw [← mul_assoc]; refine mul_mem hq ?_
      rw [Matrix.GeneralLinearGroup.coe_mul, scalarGL, Matrix.GeneralLinearGroup.coe_scalar]
      change ((((k₀⁻¹ : K1 𝔫).1 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * Matrix.diagonal (fun _ : Fin 2 ↦ (z_a : 𝔸ᶠ[𝓞 F, F]))) l j ∈ New.Ô F
      rw [Matrix.mul_diagonal]; exact mul_mem (hk_int l j) hza_int
    have hT_int : IsIntegral ℤ ((N₀ : F) * Matrix.trace (γ' : Matrix (Fin 2) (Fin 2) F)) := by
      have htr_x' : Matrix.trace (x' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = algebraMap F 𝔸ᶠ[𝓞 F, F] (Matrix.trace (γ' : Matrix (Fin 2) (Fin 2) F)) := by
        rw [show Matrix.trace (x' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = Matrix.trace (diagEmb γ' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) by
          simp only [x', Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_inv]; rw [Matrix.trace_mul_comm]; simp]
        simp [diagEmb, Matrix.trace_fin_two]
      rw [← New.algebraMap_mem_Ô, map_mul, map_natCast, ← htr_x', show (N₀ : 𝔸ᶠ[𝓞 F, F]) * Matrix.trace (x' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
        Matrix.trace ((N₀ : 𝔸ᶠ[𝓞 F, F]) • (x' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) by simp [Matrix.trace_fin_two, mul_add], Matrix.trace_fin_two]
      exact add_mem (hx'_entries 0 0) (hx'_entries 1 1)
    have hD_int : IsIntegral ℤ (((N₀ ^ 2 : ℕ) : F) * (γ'.det : F)) := by
      have hdet_x' : (x'.det : 𝔸ᶠ[𝓞 F, F]) = algebraMap F 𝔸ᶠ[𝓞 F, F] (γ'.det : F) := by
        rw [show x'.det = (diagEmb γ').det from by simp [x', mul_comm]]; exact (RingHom.map_det (algebraMap F 𝔸ᶠ[𝓞 F, F]) (γ' : Matrix (Fin 2) (Fin 2) F)).symm
      rw [← New.algebraMap_mem_Ô, map_mul, map_natCast, Nat.cast_pow, ← hdet_x', ← show ((N₀ : 𝔸ᶠ[𝓞 F, F]) • (x' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])).det =
        (N₀ : 𝔸ᶠ[𝓞 F, F]) ^ 2 * (x'.det : 𝔸ᶠ[𝓞 F, F]) by simp [Matrix.det_fin_two], Matrix.det_fin_two]
      exact sub_mem (mul_mem (hx'_entries 0 0) (hx'_entries 1 1)) (mul_mem (hx'_entries 0 1) (hx'_entries 1 0))
    let T := Matrix.trace (γ' : Matrix (Fin 2) (Fin 2) F); let D := (γ'.det : F); obtain ⟨P, hP⟩ := gl2_conj_companion hγ'_ell
    let Q := Matrix.GeneralLinearGroup.mk'' !![0, -D; 1, T] (by simpa [Matrix.det_fin_two] using (show IsUnit D from γ'.det.isUnit))
    have hconj : ConjClasses.mk (QuotientGroup.mk (s := gl2CenterUnitsIn 𝔫) Q) = c' := by
      have hmk : (γ' : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) = c'.out := by change QuotientGroup.mk (Matrix.GeneralLinearGroup.scalar (Fin 2) aF) * QuotientGroup.mk γ = c'.out; rw [(QuotientGroup.eq_one_iff _).mpr ha_mem, one_mul, QuotientGroup.out_eq']
      refine (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨(P : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫), ?_⟩)).trans c'.out_eq'
      rw [← hmk]; change QuotientGroup.mk' _ P * QuotientGroup.mk' _ Q * (QuotientGroup.mk' _ P)⁻¹ = QuotientGroup.mk' _ γ'
      rw [← map_inv, ← map_mul, ← map_mul, show Q = P⁻¹ * γ' * P from (Units.ext rfl).trans hP.symm]; congr 1; group
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(T, D), Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hT_int, hT_bd⟩,
      (Set.Finite.mem_toFinset _).mpr ⟨hD_int, hD_bd⟩⟩, ?_⟩)
    dsimp only [toConj]; split_ifs with h; swap; · exact absurd γ'.det.ne_zero h
    exact (congrArg (ConjClasses.mk ∘ QuotientGroup.mk) (Units.ext rfl)).trans hconj
  · have hzero : ∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], φ g = 0 := fun g ↦ by
      obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) g
      rw [← hφ.2.1 k₀ k₀.2, ← hk₀]; exact not_not.mp (by simpa [S_K, Set.Finite.mem_toFinset] using fun h ↦ hSK ⟨_, h⟩)
    exact (show {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) | gl2EllOrbitalTerm k 𝔫 φ c' ≠ 0} = ∅ by ext c'; simp [gl2EllOrbitalTerm, hzero]).symm ▸ Set.finite_empty

end Lib.HilbertGalois
