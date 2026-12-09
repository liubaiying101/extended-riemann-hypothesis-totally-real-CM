module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP18
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section CentralizerAndFiniteness
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma finite_doubleCoset_of_upperTri_bounds {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (Z : Subgroup (GL (Fin 2) (New.LocField u)))
    (P : GL (Fin 2) (New.LocField u)) (I₁ I₂ : Finset ℤ) (B : ℤ)
    (A : Set (DoubleCoset.Quotient (Z : Set (GL (Fin 2) (New.LocField u)))
      (New.localIntGL (Fin 2) u : Set (GL (Fin 2) (New.LocField u)))))
    (hA : ∀ q ∈ A, ∃ m₁ ∈ I₁, ∃ m₂ ∈ I₂, ∃ x : New.LocField u,
      Valued.v x ≤ WithZero.exp B ∧
      q = DoubleCoset.mk Z (New.localIntGL (Fin 2) u)
        (P * glUpperBot u ((New.uniformizer u) ^ m₁) ((New.uniformizer u) ^ m₂) x)) :
    A.Finite := by
  let K_u := New.localIntGL (Fin 2) u
  let M₁ : ℤ := if h : I₁.Nonempty then I₁.max' h else 0
  let ϖ := New.uniformizer u
  obtain ⟨F₀, hF₀⟩ := finite_locField_quot_LocInt u (M₁ + B)
  let F : Finset (New.LocField u) := F₀.image fun y₀ ↦ (ϖ : New.LocField u) ^ M₁ * y₀
  let G : Finset (DoubleCoset.Quotient (Z : Set (GL (Fin 2) (New.LocField u)))
      (K_u : Set (GL (Fin 2) (New.LocField u)))) :=
    (I₁ ×ˢ I₂ ×ˢ F).image fun t ↦
      DoubleCoset.mk Z K_u (P * glUpperBot u (ϖ ^ t.1) (ϖ ^ t.2.1) t.2.2)
  refine G.finite_toSet.subset fun q hq ↦ ?_
  obtain ⟨m₁, hm₁, m₂, hm₂, x, hx, rfl⟩ := hA q hq
  have hm₁_le : m₁ ≤ M₁ := by
    dsimp only [M₁]
    split_ifs with hne
    · exact I₁.le_max' m₁ hm₁
    · exact absurd ⟨m₁, hm₁⟩ hne
  have hscaled : Valued.v ((ϖ : New.LocField u) ^ (-M₁) * x) ≤ WithZero.exp (M₁ + B) := by
    rw [map_mul, map_zpow₀, New.v_uniformizer u, ← WithZero.exp_zsmul,
      show (-M₁) • (-1 : ℤ) = M₁ by simp]
    calc WithZero.exp M₁ * Valued.v x ≤ WithZero.exp M₁ * WithZero.exp B :=
          mul_le_mul_of_nonneg_left hx zero_le
      _ = WithZero.exp (M₁ + B) := (WithZero.exp_add M₁ B).symm
  obtain ⟨y₀, hy₀, hxy₀⟩ := hF₀ _ hscaled
  let y : New.LocField u := (ϖ : New.LocField u) ^ M₁ * y₀
  let z : New.LocField u := (x - y) * (ϖ : New.LocField u) ^ (-m₁)
  have hz_v : Valued.v z ≤ 1 := by
    have hdiff : x - y = (ϖ : New.LocField u) ^ M₁ * ((ϖ : New.LocField u) ^ (-M₁) * x - y₀) := by
      dsimp only [y]
      rw [mul_sub, ← mul_assoc, ← zpow_add₀ ϖ.ne_zero]; simp
    rw [show z = (x - y) * (ϖ : New.LocField u) ^ (-m₁) from rfl, hdiff, map_mul, map_mul,
      map_zpow₀, map_zpow₀, New.v_uniformizer u, ← WithZero.exp_zsmul, ← WithZero.exp_zsmul]
    calc (WithZero.exp (M₁ • (-1 : ℤ)) * Valued.v ((ϖ : New.LocField u) ^ (-M₁) * x - y₀)) *
          WithZero.exp ((-m₁) • (-1 : ℤ))
        ≤ (WithZero.exp (-M₁) * 1) * WithZero.exp m₁ := by
          gcongr
          · simp
          · simp
      _ = WithZero.exp (m₁ - M₁) := by
          rw [mul_one, ← WithZero.exp_add]; congr 1; omega
      _ ≤ WithZero.exp 0 := WithZero.exp_le_exp.mpr (by omega)
      _ = 1 := by simp
  have hprod : glUpperBot u (ϖ ^ m₁) (ϖ ^ m₂) x =
      glUpperBot u (ϖ ^ m₁) (ϖ ^ m₂) y * glUpperOne u z := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [glUpperBot, glUpperOne, Matrix.mul_apply, Fin.sum_univ_two, z]
    field_simp [ϖ.ne_zero]; ring
  have hmk : DoubleCoset.mk Z K_u (P * glUpperBot u (ϖ ^ m₁) (ϖ ^ m₂) x) =
      DoubleCoset.mk Z K_u (P * glUpperBot u (ϖ ^ m₁) (ϖ ^ m₂) y) := by
    rw [hprod, ← mul_assoc]
    exact DoubleCoset.eq.mpr ⟨1, Z.one_mem, (glUpperOne u z)⁻¹, K_u.inv_mem (glUpperOne_mem u hz_v),
      by group⟩
  rw [hmk]
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(m₁, m₂, y),
    Finset.mem_product.mpr ⟨hm₁, Finset.mem_product.mpr ⟨hm₂,
      Finset.mem_image.mpr ⟨y₀, hy₀, rfl⟩⟩⟩, rfl⟩)

lemma finite_centralizer_doubleCoset_of_reg {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (h2v : Valued.v (2 : New.LocField u) = 1)
    (M : GL (Fin 2) (New.LocField u))
    (hreg : M.1.trace ^ 2 ≠ 4 * M.1.det)
    (S : Set (GL (Fin 2) (New.LocField u))) (hS : IsCompact S) :
    {q : DoubleCoset.Quotient (Subgroup.centralizer {M} : Set _) (New.localIntGL (Fin 2) u : Set _) |
      q.out⁻¹ * M * q.out ∈ S}.Finite := by
  let Z := Subgroup.centralizer {M}
  let K_u := New.localIntGL (Fin 2) u
  let S₀ : Set (GL (Fin 2) (New.LocField u)) := (K_u : Set _) * S * (K_u : Set _)
  have hS₀ : IsCompact S₀ := ((New.isCompact_localIntGL u).mul hS).mul (New.isCompact_localIntGL u)
  obtain ⟨N, hN⟩ := compact_entry_bound u hS₀
  by_cases hsq : IsSquare (M.1.trace ^ 2 - 4 * M.1.det)
  · obtain ⟨s, hs⟩ := hsq
    rw [← sq] at hs
    obtain ⟨P, μ₁, μ₂, hdiff, hP_eq⟩ := exists_diag_of_split M hreg hs
    obtain ⟨k₀, hk₀⟩ := WithZero.ne_zero_iff_exists.mp
      (Valued.v.zero_iff.not.mpr (sub_ne_zero.mpr hdiff))
    let B : ℤ := (N : ℤ) - Multiplicative.toAdd k₀
    refine finite_doubleCoset_of_upperTri_bounds u Z P {0} {0} B _ fun q hq ↦ ?_
    obtain ⟨b, k, hb10, hk_mem, hbk⟩ := exists_upperTri_mul_K u (P⁻¹ * q.out)
    have hb00_ne : b.1 0 0 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
      change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
    have hb11_ne : b.1 1 1 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
      change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
    let D_b := glDiagUnit u (Units.mk0 (b.1 0 0) hb00_ne) (Units.mk0 (b.1 1 1) hb11_ne)
    let x : New.LocField u := b.1 0 1 / b.1 0 0
    have hz_mem : P * D_b * P⁻¹ ∈ Z := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy; rw [Set.mem_singleton_iff] at hy; rw [hy]
      have hcomm : D_b * (P⁻¹ * M * P) = (P⁻¹ * M * P) * D_b := by
        apply Units.ext; refine Matrix.ext fun i j ↦ ?_
        change (D_b.1 * (P⁻¹ * M * P).1) i j = ((P⁻¹ * M * P).1 * D_b.1) i j
        rw [hP_eq]
        fin_cases i <;> fin_cases j <;>
          simp [D_b, glDiagUnit, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      calc M * (P * D_b * P⁻¹) = P * ((P⁻¹ * M * P) * D_b) * P⁻¹ := by group
        _ = P * (D_b * (P⁻¹ * M * P)) * P⁻¹ := by rw [← hcomm]
        _ = (P * D_b * P⁻¹) * M := by group
    have hb_eq : b = D_b * glUpperOne u x := by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [D_b, glDiagUnit, glUpperOne, Matrix.mul_apply, Fin.sum_univ_two, hb10, x]
      field_simp [hb00_ne]
    have hq_rep : q.out = (P * D_b * P⁻¹) * (P * glUpperBot u ((New.uniformizer u) ^ (0 : ℤ))
        ((New.uniformizer u) ^ (0 : ℤ)) x) * k := by
      have h1 : glUpperOne u x =
          glUpperBot u ((New.uniformizer u) ^ (0 : ℤ)) ((New.uniformizer u) ^ (0 : ℤ)) x := by
        apply Units.ext; refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [glUpperOne, glUpperBot]
      calc q.out = P * (b * k) := by rw [← hbk]; group
        _ = P * ((D_b * glUpperOne u x) * k) := by rw [hb_eq]
        _ = (P * D_b * P⁻¹) * (P * glUpperOne u x) * k := by group
        _ = _ := by rw [h1]
    have hmk : q = DoubleCoset.mk Z K_u
        (P * glUpperBot u ((New.uniformizer u) ^ (0 : ℤ)) ((New.uniformizer u) ^ (0 : ℤ)) x) := by
      rw [← DoubleCoset.out_eq' q]
      exact DoubleCoset.eq.mpr ⟨(P * D_b * P⁻¹)⁻¹, Z.inv_mem hz_mem, k⁻¹, K_u.inv_mem hk_mem,
        by rw [hq_rep]; group⟩
    have hconj_mem : (glUpperOne u x)⁻¹ * (P⁻¹ * M * P) * glUpperOne u x ∈ S₀ := by
      have hcomm_z : (P * D_b * P⁻¹)⁻¹ * M * (P * D_b * P⁻¹) = M := by
        have hcz := hz_mem M rfl
        calc (P * D_b * P⁻¹)⁻¹ * M * (P * D_b * P⁻¹)
            = (P * D_b * P⁻¹)⁻¹ * (M * (P * D_b * P⁻¹)) := by rw [mul_assoc]
          _ = (P * D_b * P⁻¹)⁻¹ * ((P * D_b * P⁻¹) * M) := by rw [hcz]
          _ = M := by group
      have heq : (glUpperOne u x)⁻¹ * (P⁻¹ * M * P) * glUpperOne u x =
          k * (q.out⁻¹ * M * q.out) * k⁻¹ := by
        have hq2 : q.out * k⁻¹ = (P * D_b * P⁻¹) * (P * glUpperOne u x) := by
          calc q.out * k⁻¹ = P * (b * k) * k⁻¹ := by rw [← hbk]; group
            _ = P * (D_b * glUpperOne u x) := by rw [hb_eq]; group
            _ = (P * D_b * P⁻¹) * (P * glUpperOne u x) := by group
        calc (glUpperOne u x)⁻¹ * (P⁻¹ * M * P) * glUpperOne u x
            = (P * glUpperOne u x)⁻¹ * ((P * D_b * P⁻¹)⁻¹ * M * (P * D_b * P⁻¹)) *
                (P * glUpperOne u x) := by rw [hcomm_z]; group
          _ = ((P * D_b * P⁻¹) * (P * glUpperOne u x))⁻¹ * M *
                ((P * D_b * P⁻¹) * (P * glUpperOne u x)) := by group
          _ = (q.out * k⁻¹)⁻¹ * M * (q.out * k⁻¹) := by rw [← hq2]
          _ = k * (q.out⁻¹ * M * q.out) * k⁻¹ := by group
      rw [heq]
      exact ⟨k * (q.out⁻¹ * M * q.out), ⟨k, hk_mem, q.out⁻¹ * M * q.out, hq, rfl⟩,
        k⁻¹, K_u.inv_mem hk_mem, rfl⟩
    have h01_entry : ((glUpperOne u x)⁻¹ * (P⁻¹ * M * P) * glUpperOne u x).1 0 1 =
        x * (μ₁ - μ₂) := by
      have hinv : (glUpperOne u x)⁻¹.1 = !![1, -x; 0, 1] := by
        apply Matrix.inv_eq_right_inv
        refine Matrix.ext fun i j ↦ ?_
        change (!![1, x; 0, 1] * !![1, -x; 0, 1]) i j = (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [Units.val_mul, Units.val_mul, hinv, hP_eq]
      simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]; ring
    have hv_prod : Valued.v (x * (μ₁ - μ₂)) ≤ WithZero.exp (N : ℤ) := by
      rw [← h01_entry]; exact (hN _ hconj_mem).1 0 1
    have hx_le : Valued.v x ≤ WithZero.exp B := by
      rw [map_mul, ← hk₀] at hv_prod
      have hle' : Valued.v x * (k₀ : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (N : ℤ) := hv_prod
      calc Valued.v x = (Valued.v x * k₀) * (k₀ : WithZero (Multiplicative ℤ))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ WithZero.coe_ne_zero, mul_one]
        _ ≤ WithZero.exp (N : ℤ) * (k₀ : WithZero (Multiplicative ℤ))⁻¹ :=
            mul_le_mul_of_nonneg_right hle' zero_le
        _ = WithZero.exp B := by
            simp only [WithZero.exp, ← WithZero.coe_inv, ← WithZero.coe_mul, WithZero.coe_inj]
            apply Multiplicative.toAdd.injective
            simp [B]; omega
    exact ⟨0, Finset.mem_singleton_self 0, 0, Finset.mem_singleton_self 0, x, hx_le, hmk⟩
  · obtain ⟨P, hP_eq⟩ := elliptic_normal_form M hsq
    let t : New.LocField u := M.1.trace / 2
    let Δ : New.LocField u := (M.1.trace ^ 2 - 4 * M.1.det) / 4
    have h4_ne : (4 : New.LocField u) ≠ 0 := by norm_num
    have hΔ_ns : ¬ IsSquare Δ := fun ⟨r, hr⟩ ↦ hsq ⟨2 * r, by
      rw [show M.1.trace ^ 2 - 4 * M.1.det = 4 * Δ by dsimp only [Δ]; field_simp [h4_ne], hr]
      ring⟩
    have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
    obtain ⟨kΔ, hkΔ⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hΔ_ne)
    let L₁ : ℤ := Multiplicative.toAdd kΔ - (N : ℤ)
    let U₁ : ℤ := (N : ℤ)
    let I₁ : Finset ℤ := Finset.Icc (-U₁) (-L₁)
    let B : ℤ := 2 * (N : ℤ)
    refine finite_doubleCoset_of_upperTri_bounds u Z P I₁ {0} B _ fun q hq ↦ ?_
    obtain ⟨b, k, hb10, hk_mem, hbk⟩ := exists_upperTri_mul_K u (P⁻¹ * q.out)
    have hb00_ne : b.1 0 0 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
      change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
    have hb11_ne : b.1 1 1 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
      change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
    let y : (New.LocField u)ˣ := Units.mk0 (b.1 0 0 / b.1 1 1) (div_ne_zero hb00_ne hb11_ne)
    let x₀ : New.LocField u := b.1 0 1 / b.1 1 1
    let b₁ : GL (Fin 2) (New.LocField u) := glUpperBot u y 1 x₀
    let s₁ : GL (Fin 2) (New.LocField u) :=
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (b.1 1 1) hb11_ne)
    have hz_mem : s₁ ∈ Z := by
      rw [Subgroup.mem_centralizer_iff]
      intro w hw; rw [Set.mem_singleton_iff] at hw; rw [hw]
      exact (scalar_comm_gl u _ M).symm
    have hb_eq : b = s₁ * b₁ := by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [s₁, b₁, glUpperBot, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply,
          Fin.sum_univ_two, hb10, y, x₀] <;> field_simp [hb11_ne]
    have hconj_mem : b₁⁻¹ * (P⁻¹ * M * P) * b₁ ∈ S₀ := by
      have heq : b₁⁻¹ * (P⁻¹ * M * P) * b₁ = k * (q.out⁻¹ * M * q.out) * k⁻¹ := by
        have hsM : s₁⁻¹ * M * s₁ = M := by
          have hcm := hz_mem M rfl
          calc s₁⁻¹ * M * s₁ = s₁⁻¹ * (M * s₁) := by rw [mul_assoc]
            _ = s₁⁻¹ * (s₁ * M) := by rw [hcm]
            _ = M := by group
        have hq2 : q.out * k⁻¹ = s₁ * (P * b₁) := by
          have hPs : P * s₁ = s₁ * P := (scalar_comm_gl u _ P).symm
          calc q.out * k⁻¹ = P * (b * k) * k⁻¹ := by rw [← hbk]; group
            _ = P * (s₁ * b₁) := by rw [hb_eq]; group
            _ = s₁ * (P * b₁) := by rw [← mul_assoc, hPs, mul_assoc]
        calc b₁⁻¹ * (P⁻¹ * M * P) * b₁
            = (P * b₁)⁻¹ * (s₁⁻¹ * M * s₁) * (P * b₁) := by rw [hsM]; group
          _ = (s₁ * (P * b₁))⁻¹ * M * (s₁ * (P * b₁)) := by group
          _ = (q.out * k⁻¹)⁻¹ * M * (q.out * k⁻¹) := by rw [← hq2]
          _ = k * (q.out⁻¹ * M * q.out) * k⁻¹ := by group
      rw [heq]
      exact ⟨k * (q.out⁻¹ * M * q.out), ⟨k, hk_mem, q.out⁻¹ * M * q.out, hq, rfl⟩,
        k⁻¹, K_u.inv_mem hk_mem, rfl⟩
    have hb1_inv : b₁⁻¹.1 = !![(y⁻¹ : (New.LocField u)ˣ).1, -x₀ * (y⁻¹ : (New.LocField u)ˣ).1; 0, 1] := by
      apply Matrix.inv_eq_right_inv
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val]
      field_simp [y.ne_zero]; ring
    have h10_entry : (b₁⁻¹ * (P⁻¹ * M * P) * b₁).1 1 0 = (y : New.LocField u) := by
      rw [Units.val_mul, Units.val_mul, hb1_inv, hP_eq]
      simp [b₁, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two]
    have h01_entry : (b₁⁻¹ * (P⁻¹ * M * P) * b₁).1 0 1 =
        (y : New.LocField u)⁻¹ * (Δ - x₀ ^ 2) := by
      rw [Units.val_mul, Units.val_mul, hb1_inv, hP_eq]
      simp [b₁, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two, Δ]
      ring
    have hy_le : Valued.v (y : New.LocField u) ≤ WithZero.exp (N : ℤ) := by
      rw [← h10_entry]; exact (hN _ hconj_mem).1 1 0
    have h01_le : Valued.v ((y : New.LocField u)⁻¹ * (Δ - x₀ ^ 2)) ≤ WithZero.exp (N : ℤ) := by
      rw [← h01_entry]; exact (hN _ hconj_mem).1 0 1
    have hge_Δ : Valued.v Δ ≤ Valued.v (Δ - x₀ ^ 2) := by
      rw [Valuation.map_sub_swap]
      exact val_sq_sub_nonsquare_ge u h2v hΔ_ne hΔ_ns x₀
    have hΔ_div_y : Valued.v Δ * (Valued.v (y : New.LocField u))⁻¹ ≤ WithZero.exp (N : ℤ) := by
      calc Valued.v Δ * (Valued.v (y : New.LocField u))⁻¹
          ≤ Valued.v (Δ - x₀ ^ 2) * (Valued.v (y : New.LocField u))⁻¹ :=
            mul_le_mul_of_nonneg_right hge_Δ zero_le
        _ = Valued.v ((y : New.LocField u)⁻¹ * (Δ - x₀ ^ 2)) := by
            rw [map_mul, map_inv₀, mul_comm]
        _ ≤ WithZero.exp (N : ℤ) := h01_le
    have hy_ge : WithZero.exp L₁ ≤ Valued.v (y : New.LocField u) := by
      have hy0 : (0 : WithZero (Multiplicative ℤ)) < Valued.v (y : New.LocField u) :=
        pos_iff_ne_zero.mpr (Valued.v.zero_iff.not.mpr y.ne_zero)
      have hmul := mul_le_mul_of_nonneg_right hΔ_div_y hy0.le
      rw [mul_assoc, inv_mul_cancel₀ hy0.ne', mul_one, ← hkΔ] at hmul
      calc WithZero.exp L₁ = (kΔ : WithZero (Multiplicative ℤ)) * WithZero.exp (-(N : ℤ)) := by
            simp only [WithZero.exp, ← WithZero.coe_mul, WithZero.coe_inj]
            apply Multiplicative.toAdd.injective; simp [L₁]; omega
        _ ≤ (WithZero.exp (N : ℤ) * Valued.v (y : New.LocField u)) * WithZero.exp (-(N : ℤ)) :=
            mul_le_mul_of_nonneg_right hmul zero_le
        _ = Valued.v (y : New.LocField u) := by
            rw [mul_right_comm, ← WithZero.exp_add]; simp
    have hdiff_le : Valued.v (Δ - x₀ ^ 2) ≤ WithZero.exp (2 * (N : ℤ)) := by
      calc Valued.v (Δ - x₀ ^ 2)
          = Valued.v (y : New.LocField u) * Valued.v ((y : New.LocField u)⁻¹ * (Δ - x₀ ^ 2)) := by
            rw [map_mul, map_inv₀, ← mul_assoc, mul_inv_cancel₀ (Valued.v.zero_iff.not.mpr y.ne_zero),
              one_mul]
        _ ≤ WithZero.exp (N : ℤ) * WithZero.exp (N : ℤ) := mul_le_mul' hy_le h01_le
        _ = WithZero.exp (2 * (N : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
    have hΔ_le : Valued.v Δ ≤ WithZero.exp (2 * (N : ℤ)) := hge_Δ.trans hdiff_le
    have hx_sq_le : Valued.v (x₀ ^ 2) ≤ WithZero.exp (2 * (N : ℤ)) := by
      rw [show x₀ ^ 2 = Δ - (Δ - x₀ ^ 2) by ring, sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans (max_le hΔ_le (by rwa [Valuation.map_neg]))
    have hx_le : Valued.v x₀ ≤ WithZero.exp (N : ℤ) := val_sq_le_exp hx_sq_le
    have hx_le_B : Valued.v x₀ ≤ WithZero.exp B :=
      hx_le.trans (WithZero.exp_le_exp.mpr (by dsimp only [B]; omega))
    obtain ⟨m, v_y, hvy, hy_eq⟩ := val_unit_decomp u y
    have hm_mem : m ∈ I₁ := by
      have hv_y_eq : Valued.v (y : New.LocField u) = WithZero.exp (-m) := by
        rw [hy_eq, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀,
          New.v_uniformizer u, hvy, mul_one, ← WithZero.exp_zsmul]
        simp
      rw [hv_y_eq] at hy_le hy_ge
      rw [WithZero.exp_le_exp] at hy_le hy_ge
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hb1_split : b₁ = glUpperBot u ((New.uniformizer u) ^ m) 1 x₀ * glDiagUnit u v_y 1 := by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [b₁, glUpperBot, glDiagUnit, Matrix.mul_apply, Fin.sum_univ_two, hy_eq]
    have hmk : q = DoubleCoset.mk Z K_u
        (P * glUpperBot u ((New.uniformizer u) ^ m) ((New.uniformizer u) ^ (0 : ℤ)) x₀) := by
      have hq_rep : q.out = s₁ * (P * glUpperBot u ((New.uniformizer u) ^ m)
          ((New.uniformizer u) ^ (0 : ℤ)) x₀) * (glDiagUnit u v_y 1 * k) := by
        have hPs : P * s₁ = s₁ * P := (scalar_comm_gl u _ P).symm
        calc q.out = P * (b * k) := by rw [← hbk]; group
          _ = P * (s₁ * (glUpperBot u ((New.uniformizer u) ^ m) 1 x₀ * glDiagUnit u v_y 1) * k) := by
              rw [hb_eq, hb1_split]
          _ = (P * s₁) * (glUpperBot u ((New.uniformizer u) ^ m) ((New.uniformizer u) ^ (0 : ℤ)) x₀ *
              glDiagUnit u v_y 1 * k) := by simp only [zpow_zero]; group
          _ = s₁ * (P * glUpperBot u ((New.uniformizer u) ^ m) ((New.uniformizer u) ^ (0 : ℤ)) x₀) *
              (glDiagUnit u v_y 1 * k) := by rw [hPs]; group
      rw [← DoubleCoset.out_eq' q]
      exact DoubleCoset.eq.mpr ⟨s₁⁻¹, Z.inv_mem hz_mem, (glDiagUnit u v_y 1 * k)⁻¹,
        K_u.inv_mem (K_u.mul_mem (glDiagUnit_mem u hvy (by simp)) hk_mem),
        by rw [hq_rep]; group⟩
    exact ⟨m, hm_mem, 0, Finset.mem_singleton_self 0, x₀, hx_le_B, hmk⟩

end CentralizerAndFiniteness

end Lib.HilbertGalois.QBCR
