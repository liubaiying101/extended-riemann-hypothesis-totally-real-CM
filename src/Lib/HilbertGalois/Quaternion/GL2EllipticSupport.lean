module

public import Lib.HilbertGalois.Quaternion.GL2TruncCover
import Lib.HilbertGalois.Quaternion.GL2EllipticArch
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Finiteness of elliptic `projGamma P 𝔫 c`-orbits supporting a test function `φ`

Round-7 ticket:
* `finite_elliptic_orbits_support`: combine `exists_finite_siegel_cover`, `cuspPeriodIdeal_spec`,
  `exists_balanced_rep`, and `finite_norm_le_real` to bound the number of elliptic
  `projGamma P 𝔫 c`-orbits with `φ (g_c⁻¹ γ g_c) ≠ 0`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
private lemma matrix_mul_mem_Ô {A B : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hA : ∀ i j, A i j ∈ New.Ô F) (hB : ∀ i j, B i j ∈ New.Ô F) :
    ∀ i j, (A * B) i j ∈ New.Ô F := fun i j ↦ by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ ↦ mul_mem (hA i k) (hB k j)

omit [IsTotallyReal F] in
private lemma k1_entries_mem_Ô {𝔫 : (Ideal (𝓞 F))⁰} {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hu : u ∈ K1 𝔫) :
    ∀ i j : Fin 2, (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ New.Ô F := by
  obtain ⟨hu_mem, _⟩ := (mem_level1_iff (K := F) (N := 𝔫.1)).mp hu
  exact fun i j ↦ New.mem_Ô.mpr fun v ↦ mem_integralAdeles.mp (hu_mem i j) v

/-- Only finitely many elliptic `projGamma P 𝔫 c`-orbits have nonzero test-function value. -/
theorem finite_elliptic_orbits_support (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) (c : NarrowClassGroup F) :
    Set.Finite {o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫) |
      IsTotallyImaginaryElliptic o.out.out.1 ∧
        φ ((componentRep P c)⁻¹ * diagEmb o.out.out.1 * componentRep P c) ≠ 0} := by
  classical
  let g := componentRep P c
  let S_K : Finset (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) := hφ.2.2.toFinset
  by_cases hSK : S_K.Nonempty
  · obtain ⟨y₀, R, S, hy₀, hR, hS_pos, hcov⟩ := exists_siegel_fund_cover P 𝔫 c
    obtain ⟨c_bal, hc_bal_pos, hbal⟩ := exists_balanced_rep (F := F) 𝔫
    let matEntries (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Finset 𝔸ᶠ[𝓞 F, F] :=
      Finset.univ.image fun p : Fin 2 × Fin 2 ↦ M p.1 p.2
    let E_fin : Finset 𝔸ᶠ[𝓞 F, F] :=
      (S_K.biUnion fun q ↦ matEntries (q.out : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) ∪
      (S.biUnion fun σ ↦ matEntries ((diagEmb σ * g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) ∪
      (S.biUnion fun σ ↦ matEntries ((g⁻¹ * diagEmb σ⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    obtain ⟨N₀, hN₀, hN₀_mem⟩ := New.exists_natCast_smul_mem_of_isCompact F
      E_fin.finite_toSet.isCompact (New.isOpen_Ô.mem_nhds (zero_mem _))
    let N₃ := N₀ ^ 3; have hN₃ : N₃ ≠ 0 := pow_ne_zero 3 hN₀
    let N₆ := N₀ ^ 6; have hN₆ : N₆ ≠ 0 := pow_ne_zero 6 hN₀
    let B_D : ℝ := c_bal * (S_K.sup' hSK fun q ↦ (finIdeleNorm q.out.det)⁻¹) ^
      (1 / (Fintype.card (InfinitePlace F) : ℝ))
    let B_c : ℝ := Real.sqrt B_D / y₀
    let B_a : ℝ := Real.sqrt B_D + R * B_c
    let S_a := (finite_norm_le_real (F := F) B_a N₃ hN₃).toFinset
    let S_c := (finite_norm_le_real (F := F) B_c N₃ hN₃).toFinset
    let S_D := (finite_norm_le_real (F := F) B_D N₆ hN₆).toFinset
    let toGL (p : F × F × F × F) : GL (Fin 2) F :=
      if h : p.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0 then
        Matrix.GeneralLinearGroup.mk''
          !![p.1, (p.1 * p.2.2.1 - p.2.2.2) / p.2.1; p.2.1, p.2.2.1]
          (by simpa [Matrix.det_fin_two, div_mul_cancel₀ _ h.1] using isUnit_iff_ne_zero.mpr h.2)
      else 1
    let toOrbit (x : GL (Fin 2) F × F × F × F × F) :
        MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫) :=
      let m := x.1⁻¹ * toGL x.2 * x.1
      if hm : m ∈ GL2Plus F then Quotient.mk'' (QuotientGroup.mk (⟨m, hm⟩ : GL2Plus F))
      else Quotient.mk'' 1
    refine ((S ×ˢ S_a ×ˢ S_c ×ˢ S_a ×ˢ S_D).image toOrbit).finite_toSet.subset fun o ho ↦ ?_
    let γ₀ : GL (Fin 2) F := o.out.out.1
    have hγ₀ : IsTotallyImaginaryElliptic γ₀ := ho.1
    have hφ₀ : φ (g⁻¹ * diagEmb γ₀ * g) ≠ 0 := ho.2
    let x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := g⁻¹ * diagEmb γ₀ * g
    let q₀ := QuotientGroup.mk (s := K1 𝔫) x
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) x
    have hq₀ : q₀ ∈ S_K := by
      rw [Set.Finite.mem_toFinset]; change φ q₀.out ≠ 0; rwa [hk₀, hφ.2.1 k₀ k₀.2]
    have hx_eq : x = q₀.out * (k₀⁻¹ : K1 𝔫).1 := by rw [hk₀, Subgroup.coe_inv]; group
    have hprod_pos : 0 < ∏ v : InfinitePlace F, realEmb v (γ₀.det : F) :=
      Finset.prod_pos fun v _ ↦ ell_det_pos hγ₀ v
    have hnorm_prod : ∏ v : InfinitePlace F, realEmb v (γ₀.det : F) ≤
        S_K.sup' hSK fun q ↦ (finIdeleNorm q.out.det)⁻¹ := by
      have hk_norm : finIdeleNorm (k₀⁻¹ : K1 𝔫).1.det = 1 := by
        have hu : (k₀⁻¹ : K1 𝔫).1.det ∈ integralUnits (𝓞 F) F :=
          (det_K1 𝔫) ▸ Subgroup.mem_map_of_mem _ (k₀⁻¹).2
        rw [← ker_toFractionalIdeal (R := 𝓞 F) (K := F), MonoidHom.mem_ker] at hu
        rw [finIdeleNorm, hu]; simp
      have hfin_eq : finIdeleNorm (New.principalIdele γ₀.det) = finIdeleNorm q₀.out.det := by
        have hx_det : x.det = New.principalIdele γ₀.det := Units.ext <| by
          rw [show x.det = (diagEmb γ₀).det from by simp [x, mul_comm]]
          exact (RingHom.map_det (algebraMap F 𝔸ᶠ[𝓞 F, F]) (γ₀ : Matrix (Fin 2) (Fin 2) F)).symm
        rw [← hx_det, hx_eq, map_mul, finIdeleNorm_mul, hk_norm, mul_one]
      have hpf := finIdeleNorm_principal_mul_norm γ₀.det
      rw [Lib.HilbertModularForms.prod_realEmb_eq_norm,
        show (Algebra.norm ℚ (γ₀.det : F) : ℝ) = (finIdeleNorm q₀.out.det)⁻¹ from by
          rw [← hfin_eq]
          exact eq_inv_of_mul_eq_one_right
            (by rwa [abs_of_pos (by rwa [← Lib.HilbertModularForms.prod_realEmb_eq_norm])] at hpf)]
      exact Finset.le_sup' (fun q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫 ↦ (finIdeleNorm q.out.det)⁻¹) hq₀
    obtain ⟨a, ha_mem, ha_bal⟩ := hbal γ₀ hγ₀
    let aF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom a
    let γ' : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) aF * γ₀
    have hγ' : IsTotallyImaginaryElliptic γ' := isTotallyImaginaryElliptic_scalar_mul hγ₀ aF
    have hγ'_pos : γ' ∈ GL2Plus F := isTotallyImaginaryElliptic_mem_GL2Plus hγ'
    obtain ⟨q, σ, hσS, hw_im, hw_re⟩ := hcov (ellFixedPoint γ₀ hγ₀)
    let δ : Gamma P 𝔫 c := q.out
    have hδ_pos : δ.1 ∈ GL2Plus F := ((mem_Gamma_iff P 𝔫 c).mp δ.2).1
    let η : GL (Fin 2) F := σ * (δ.1 * γ' * δ.1⁻¹) * σ⁻¹
    have hη_pos : η ∈ GL2Plus F := by
      have hσ_pos := hS_pos σ hσS
      rw [mem_GL2Plus_iff]; simp only [η, map_mul, map_inv, mul_inv_cancel_comm]
      exact mem_GL2Plus_iff.mp hγ'_pos
    have hη_tr : Matrix.trace (η : Matrix (Fin 2) (Fin 2) F) =
        Matrix.trace (γ' : Matrix (Fin 2) (Fin 2) F) := by
      have h1 : η = (σ * δ.1) * γ' * (σ * δ.1)⁻¹ := by simp only [η, mul_assoc, mul_inv_rev]
      rw [h1, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
        Matrix.trace_mul_comm (((σ * δ.1 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * _),
        ← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
    have hη_det : (η.det : F) = (γ'.det : F) := by
      simp only [η, map_mul, map_inv, mul_inv_cancel_comm]
    have hη : IsTotallyImaginaryElliptic η := fun τ ↦ by
      rw [hη_tr, hη_det]; exact hγ' τ
    have hD_bd : ∀ τ : InfinitePlace F, |realEmb τ (η.det : F)| ≤ B_D := fun τ ↦ by
      rw [abs_of_pos (ell_det_pos hη τ), hη_det]
      exact (ha_bal τ).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hprod_pos.le hnorm_prod (by positivity)) hc_bal_pos.le)
    have hB_D_nn : 0 ≤ B_D := by
      obtain ⟨τ₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
      exact (abs_nonneg _).trans (hD_bd τ₀)
    have hT_bd : ∀ τ : InfinitePlace F,
        |realEmb τ (Matrix.trace (η : Matrix (Fin 2) (Fin 2) F))| ≤ 2 * Real.sqrt B_D := fun τ ↦ by
      calc _ ≤ Real.sqrt (4 * B_D) := Real.le_sqrt_of_sq_le
            (by rw [sq_abs]; linarith [hη τ, hD_bd τ, le_abs_self (realEmb τ (η.det : F))])
        _ = 2 * Real.sqrt B_D := by
            rw [Real.sqrt_mul (by norm_num) B_D, show Real.sqrt 4 = 2 by norm_num]
    have hfix_η : ellFixedPoint η hη = σ • (q • ellFixedPoint γ₀ hγ₀) := by
      symm; refine ellFixedPoint_unique hη ?_
      have hγ'_fix : γ' • ellFixedPoint γ₀ hγ₀ = ellFixedPoint γ₀ hγ₀ := by
        have hcent : Matrix.GeneralLinearGroup.scalar (Fin 2) aF ∈ Subgroup.center (GL (Fin 2) F) :=
          Subgroup.mem_center_iff.mpr fun M ↦ Units.ext (Matrix.ext fun i j ↦ by
            simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm])
        rw [show γ' = Matrix.GeneralLinearGroup.scalar (Fin 2) aF * γ₀ from rfl,
          mul_smul, smul_eq_self_of_mem_center hcent, ellFixedPoint_smul]
      have hq_smul : q • ellFixedPoint γ₀ hγ₀ = δ.1 • ellFixedPoint γ₀ hγ₀ := by
        conv_lhs => rw [← QuotientGroup.out_eq' q]
        rfl
      rw [hq_smul, ← mul_smul, ← mul_smul,
        show η * σ * δ.1 = (σ * δ.1) * γ' by simp only [η]; group,
        mul_smul, hγ'_fix, mul_smul]
    have hc_bd : ∀ τ : InfinitePlace F, |realEmb τ (η.1 1 0)| ≤ B_c := fun τ ↦ by
      have him := hw_im τ
      rw [← hfix_η] at him
      change y₀ ≤ Real.sqrt (4 * (realEmb τ (η.1 0 0) * realEmb τ (η.1 1 1) -
        realEmb τ (η.1 0 1) * realEmb τ (η.1 1 0)) -
        (realEmb τ (η.1 0 0) + realEmb τ (η.1 1 1)) ^ 2) / (2 * |realEmb τ (η.1 1 0)|) at him
      have hdet_m : realEmb τ (η.1 0 0) * realEmb τ (η.1 1 1) -
          realEmb τ (η.1 0 1) * realEmb τ (η.1 1 0) = realEmb τ (η.det : F) := by
        simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      have htr_m : realEmb τ (η.1 0 0) + realEmb τ (η.1 1 1) =
          realEmb τ (Matrix.trace (η : Matrix (Fin 2) (Fin 2) F)) := by
        simp [Matrix.trace_fin_two]
      rw [hdet_m, htr_m] at him
      have hc0 : |realEmb τ (η.1 1 0)| > 0 :=
        abs_pos.mpr (by simpa [toGLReal] using ell_one_zero_ne_zero hη τ)
      have hsq_le : Real.sqrt (4 * realEmb τ (η.det : F) -
          (realEmb τ (Matrix.trace (η : Matrix (Fin 2) (Fin 2) F))) ^ 2) ≤ 2 * Real.sqrt B_D := by
        calc _ ≤ Real.sqrt (4 * B_D) := Real.sqrt_le_sqrt
              (by linarith [hD_bd τ, le_abs_self (realEmb τ (η.det : F)),
                sq_nonneg (realEmb τ (Matrix.trace (η : Matrix (Fin 2) (Fin 2) F)))])
          _ = 2 * Real.sqrt B_D := by
              rw [Real.sqrt_mul (by norm_num) B_D, show Real.sqrt 4 = 2 by norm_num]
      have h1 : y₀ * (2 * |realEmb τ (η.1 1 0)|) ≤ 2 * Real.sqrt B_D :=
        ((le_div_iff₀ (by positivity)).mp him).trans hsq_le
      rw [le_div_iff₀ hy₀]; linarith
    have had_bd : ∀ τ : InfinitePlace F,
        |realEmb τ (η.1 0 0)| ≤ B_a ∧ |realEmb τ (η.1 1 1)| ≤ B_a := fun τ ↦ by
      have hre := hw_re τ
      rw [← hfix_η] at hre
      change |(realEmb τ (η.1 0 0) - realEmb τ (η.1 1 1)) / (2 * realEmb τ (η.1 1 0))| ≤ R at hre
      have hc0 : |realEmb τ (η.1 1 0)| > 0 :=
        abs_pos.mpr (by simpa [toGLReal] using ell_one_zero_ne_zero hη τ)
      rw [abs_div, abs_mul, abs_two, div_le_iff₀ (by positivity)] at hre
      have hdiff : |realEmb τ (η.1 0 0) - realEmb τ (η.1 1 1)| ≤ 2 * R * B_c :=
        hre.trans (by nlinarith [hc_bd τ, hR])
      have hsum : |realEmb τ (η.1 0 0) + realEmb τ (η.1 1 1)| ≤ 2 * Real.sqrt B_D := by
        simpa [Matrix.trace_fin_two] using hT_bd τ
      have ha2 : 2 * |realEmb τ (η.1 0 0)| ≤ 2 * B_a := by
        calc 2 * |realEmb τ (η.1 0 0)| = |2 * realEmb τ (η.1 0 0)| := by
              rw [abs_mul, abs_two]
          _ = |(realEmb τ (η.1 0 0) + realEmb τ (η.1 1 1)) +
              (realEmb τ (η.1 0 0) - realEmb τ (η.1 1 1))| := by ring_nf
          _ ≤ |realEmb τ (η.1 0 0) + realEmb τ (η.1 1 1)| +
              |realEmb τ (η.1 0 0) - realEmb τ (η.1 1 1)| := abs_add_le _ _
          _ ≤ 2 * Real.sqrt B_D + 2 * R * B_c := add_le_add hsum hdiff
          _ = 2 * B_a := by dsimp [B_a]; ring
      have hd2 : 2 * |realEmb τ (η.1 1 1)| ≤ 2 * B_a := by
        calc 2 * |realEmb τ (η.1 1 1)| = |2 * realEmb τ (η.1 1 1)| := by
              rw [abs_mul, abs_two]
          _ = |(realEmb τ (η.1 0 0) + realEmb τ (η.1 1 1)) -
              (realEmb τ (η.1 0 0) - realEmb τ (η.1 1 1))| := by ring_nf
          _ ≤ |realEmb τ (η.1 0 0) + realEmb τ (η.1 1 1)| +
              |realEmb τ (η.1 0 0) - realEmb τ (η.1 1 1)| := abs_sub _ _
          _ ≤ 2 * Real.sqrt B_D + 2 * R * B_c := add_le_add hsum hdiff
          _ = 2 * B_a := by dsimp [B_a]; ring
      exact ⟨by linarith, by linarith⟩
    have hη_int : ∀ i j : Fin 2, IsIntegral ℤ ((N₃ : F) * η.1 i j) := by
      obtain ⟨u, hu, hu_eq⟩ := δ.2.2
      have hδ_diag : diagEmb δ.1 = g * u * g⁻¹ := hu_eq.symm
      have hδ_inv_diag : diagEmb δ.1⁻¹ = g * u⁻¹ * g⁻¹ := by rw [map_inv, hδ_diag]; group
      let z_a : 𝔸ᶠ[𝓞 F, F]ˣ := Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom aF
      have hsc : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) aF) = scalarGL z_a :=
        Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagEmb, scalarGL, z_a]
      have hcomm : ∀ y : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], y * scalarGL z_a = scalarGL z_a * y := fun y ↦
        Units.ext <| Matrix.ext fun i j ↦ by simp [scalarGL, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
      have hγ₀_diag : diagEmb γ₀ = g * (q₀.out * (k₀⁻¹ : K1 𝔫).1) * g⁻¹ := by
        rw [← hx_eq]; simp only [x, mul_assoc, mul_inv_cancel_left]; group
      have hη_diag : diagEmb η =
          (diagEmb σ * g) * (u * q₀.out * (k₀⁻¹ : K1 𝔫).1 * u⁻¹ * scalarGL z_a) *
            (g⁻¹ * diagEmb σ⁻¹) := by
        have h1 : diagEmb η = diagEmb σ * diagEmb δ.1 * (scalarGL z_a * diagEmb γ₀) *
            diagEmb δ.1⁻¹ * diagEmb σ⁻¹ := by
          simp only [η, γ', map_mul, hsc]; group
        have hpull : ∀ a b : GL (Fin 2) 𝔸ᶠ[𝓞 F, F],
            a * (scalarGL z_a * b) = scalarGL z_a * (a * b) := fun a b ↦ by
          rw [← mul_assoc, hcomm a, mul_assoc]
        rw [h1, hδ_diag, hδ_inv_diag, hγ₀_diag]
        have hL_pull : diagEmb σ * (g * u * g⁻¹) * (scalarGL z_a * (g * (q₀.out * (k₀⁻¹ : K1 𝔫).1) * g⁻¹)) *
              (g * u⁻¹ * g⁻¹) * diagEmb σ⁻¹ =
            scalarGL z_a * (diagEmb σ * g * (u * q₀.out * (k₀⁻¹ : K1 𝔫).1 * u⁻¹) * (g⁻¹ * diagEmb σ⁻¹)) := by
          simp only [mul_assoc]
          repeat rw [hpull]
          congr 1; group
        have hR_pull : (diagEmb σ * g) * (u * q₀.out * (k₀⁻¹ : K1 𝔫).1 * u⁻¹ * scalarGL z_a) *
              (g⁻¹ * diagEmb σ⁻¹) =
            scalarGL z_a * (diagEmb σ * g * (u * q₀.out * (k₀⁻¹ : K1 𝔫).1 * u⁻¹) * (g⁻¹ * diagEmb σ⁻¹)) := by
          simp only [mul_assoc]
          repeat rw [hpull]
        exact hL_pull.trans hR_pull.symm
      have hza_int : (z_a : 𝔸ᶠ[𝓞 F, F]) ∈ New.Ô F := by
        change algebraMap F 𝔸ᶠ[𝓞 F, F] ((a : 𝓞 F) : F) ∈ New.Ô F
        rw [← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]; exact New.coe_mem_Ô _
      have hsc_mem : ∀ i j : Fin 2, (scalarGL z_a : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ New.Ô F := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [scalarGL, hza_int, zero_mem]
      have hL : ∀ i j : Fin 2, ((N₀ : 𝔸ᶠ[𝓞 F, F]) •
          ((diagEmb σ * g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i j ∈ New.Ô F :=
        fun i j ↦ hN₀_mem _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨σ, hσS, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩)))
      have hR_mem : ∀ i j : Fin 2, ((N₀ : 𝔸ᶠ[𝓞 F, F]) •
          ((g⁻¹ * diagEmb σ⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i j ∈ New.Ô F :=
        fun i j ↦ hN₀_mem _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨σ, hσS, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩))
      have hQ : ∀ i j : Fin 2, ((N₀ : 𝔸ᶠ[𝓞 F, F]) •
          (q₀.out : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i j ∈ New.Ô F :=
        fun i j ↦ hN₀_mem _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨q₀, hq₀, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩)))
      have hM : ∀ i j : Fin 2,
          ((N₀ : 𝔸ᶠ[𝓞 F, F]) • ((u * q₀.out * (k₀⁻¹ : K1 𝔫).1 * u⁻¹ * scalarGL z_a :
            GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i j ∈ New.Ô F := by
        have heq : (N₀ : 𝔸ᶠ[𝓞 F, F]) • ((u * q₀.out * (k₀⁻¹ : K1 𝔫).1 * u⁻¹ * scalarGL z_a :
            GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
            (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
              ((N₀ : 𝔸ᶠ[𝓞 F, F]) • (q₀.out : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) *
              ((k₀⁻¹ : K1 𝔫).1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
              ((u⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
              (scalarGL z_a : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
          simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [heq]
        exact matrix_mul_mem_Ô (matrix_mul_mem_Ô (matrix_mul_mem_Ô
          (matrix_mul_mem_Ô (k1_entries_mem_Ô hu) hQ) (k1_entries_mem_Ô (k₀⁻¹).2))
          (k1_entries_mem_Ô ((K1 𝔫).inv_mem hu))) hsc_mem
      have htot : ∀ i j : Fin 2, ((N₃ : 𝔸ᶠ[𝓞 F, F]) •
          (diagEmb η : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i j ∈ New.Ô F := by
        have heq : (N₃ : 𝔸ᶠ[𝓞 F, F]) • (diagEmb η : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
            ((N₀ : 𝔸ᶠ[𝓞 F, F]) • ((diagEmb σ * g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
              Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) *
            ((N₀ : 𝔸ᶠ[𝓞 F, F]) • ((u * q₀.out * (k₀⁻¹ : K1 𝔫).1 * u⁻¹ * scalarGL z_a :
              GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) *
            ((N₀ : 𝔸ᶠ[𝓞 F, F]) • ((g⁻¹ * diagEmb σ⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
              Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
          rw [hη_diag]
          simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
          congr 1; push_cast [N₃]; ring
        rw [heq]; exact matrix_mul_mem_Ô (matrix_mul_mem_Ô hL hM) hR_mem
      intro i j
      rw [← New.algebraMap_mem_Ô, map_mul, map_natCast]
      simpa [diagEmb, Matrix.smul_apply, smul_eq_mul] using htot i j
    have hD_int : IsIntegral ℤ ((N₆ : F) * (η.det : F)) := by
      have heq : (N₆ : F) * (η.det : F) =
          ((N₃ : F) * η.1 0 0) * ((N₃ : F) * η.1 1 1) -
          ((N₃ : F) * η.1 0 1) * ((N₃ : F) * η.1 1 0) := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
        push_cast [N₆, N₃]; ring
      rw [heq]
      exact (hη_int 0 0 |>.mul (hη_int 1 1)).sub (hη_int 0 1 |>.mul (hη_int 1 0))
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(σ, η.1 0 0, η.1 1 0, η.1 1 1, (η.det : F)),
        Finset.mem_product.mpr ⟨hσS, Finset.mem_product.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr ⟨hη_int 0 0, fun τ ↦ (had_bd τ).1⟩,
           Finset.mem_product.mpr
             ⟨(Set.Finite.mem_toFinset _).mpr ⟨hη_int 1 0, hc_bd⟩,
              Finset.mem_product.mpr
                ⟨(Set.Finite.mem_toFinset _).mpr ⟨hη_int 1 1, fun τ ↦ (had_bd τ).2⟩,
                 (Set.Finite.mem_toFinset _).mpr ⟨hD_int, hD_bd⟩⟩⟩⟩⟩, ?_⟩)
    have h10_ne : η.1 1 0 ≠ 0 := fun h0 ↦ by
      obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
      exact ell_one_zero_ne_zero hη τ (by simp [toGLReal, h0])
    have htoGL : toGL (η.1 0 0, η.1 1 0, η.1 1 1, (η.det : F)) = η := by
      dsimp only [toGL]; split_ifs with h; swap; · exact absurd ⟨h10_ne, η.det.ne_zero⟩ h
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [Matrix.det_fin_two]
      field_simp [h10_ne]; ring
    have hm_eq : σ⁻¹ * toGL (η.1 0 0, η.1 1 0, η.1 1 1, (η.det : F)) * σ = δ.1 * γ' * δ.1⁻¹ := by
      rw [htoGL]; simp only [η]; group
    have hm_pos : σ⁻¹ * toGL (η.1 0 0, η.1 1 0, η.1 1 1, (η.det : F)) * σ ∈ GL2Plus F := by
      rw [hm_eq, mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]
      exact mem_GL2Plus_iff.mp hγ'_pos
    dsimp only [toOrbit]
    simp only [hm_pos, ↓reduceDIte]
    have hquot_eq : (QuotientGroup.mk (⟨σ⁻¹ * toGL (η.1 0 0, η.1 1 0, η.1 1 1, (η.det : F)) * σ,
        hm_pos⟩ : GL2Plus F) : GL2PlusQuot 𝔫) = q • o.out := by
      have h1 : (QuotientGroup.mk (⟨σ⁻¹ * toGL (η.1 0 0, η.1 1 0, η.1 1 1, (η.det : F)) * σ,
          hm_pos⟩ : GL2Plus F) : GL2PlusQuot 𝔫) =
          QuotientGroup.mk (⟨δ.1 * γ' * δ.1⁻¹, by rw [← hm_eq]; exact hm_pos⟩ : GL2Plus F) := by
        congr 1; exact Subtype.ext hm_eq
      rw [h1]
      have h2 : q • o.out = QuotientGroup.mk (⟨δ.1 * γ₀ * δ.1⁻¹, by
          rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]
          exact mem_GL2Plus_iff.mp o.out.out.2⟩ : GL2Plus F) := by
        conv_lhs => rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' o.out]
        rfl
      rw [h2]; apply QuotientGroup.eq.mpr; apply Subgroup.mem_subgroupOf.mpr
      have hinv : (δ.1 * γ' * δ.1⁻¹)⁻¹ * (δ.1 * γ₀ * δ.1⁻¹) =
          Matrix.GeneralLinearGroup.scalar (Fin 2) aF⁻¹ := by
        have hsc_inv : (Matrix.GeneralLinearGroup.scalar (Fin 2) aF)⁻¹ =
            Matrix.GeneralLinearGroup.scalar (Fin 2) aF⁻¹ := by
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
        have hcomm : ∀ y : GL (Fin 2) F, y * Matrix.GeneralLinearGroup.scalar (Fin 2) aF⁻¹ =
            Matrix.GeneralLinearGroup.scalar (Fin 2) aF⁻¹ * y := fun y ↦ by
          have hc : y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) aF =
              Matrix.GeneralLinearGroup.scalar (Fin 2) aF * y⁻¹ :=
            Units.ext (Matrix.ext fun i j ↦ by
              simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm])
          have hc' := congrArg (·⁻¹) hc.symm
          rw [mul_inv_rev, mul_inv_rev, inv_inv, hsc_inv] at hc'
          exact hc'
        have hpull : ∀ x y : GL (Fin 2) F,
            x * (Matrix.GeneralLinearGroup.scalar (Fin 2) aF⁻¹ * y) =
              Matrix.GeneralLinearGroup.scalar (Fin 2) aF⁻¹ * (x * y) := fun x y ↦ by
          rw [← mul_assoc, hcomm x, mul_assoc]
        calc (δ.1 * (Matrix.GeneralLinearGroup.scalar (Fin 2) aF * γ₀) * δ.1⁻¹)⁻¹ * (δ.1 * γ₀ * δ.1⁻¹)
            = (δ.1 * γ₀⁻¹) * (Matrix.GeneralLinearGroup.scalar (Fin 2) aF⁻¹ *
                (δ.1⁻¹ * (δ.1 * γ₀ * δ.1⁻¹))) := by
              rw [← hsc_inv]; group
          _ = Matrix.GeneralLinearGroup.scalar (Fin 2) aF⁻¹ *
                ((δ.1 * γ₀⁻¹) * (δ.1⁻¹ * (δ.1 * γ₀ * δ.1⁻¹))) := hpull _ _
          _ = Matrix.GeneralLinearGroup.scalar (Fin 2) aF⁻¹ := by
              rw [show (δ.1 * γ₀⁻¹) * (δ.1⁻¹ * (δ.1 * γ₀ * δ.1⁻¹)) = 1 by group, mul_one]
      change (δ.1 * γ' * δ.1⁻¹)⁻¹ * (δ.1 * γ₀ * δ.1⁻¹) ∈ gl2CenterUnitsIn 𝔫
      rw [hinv]
      exact (gl2CenterUnitsIn 𝔫).inv_mem ha_mem
    rw [hquot_eq]
    refine (Quotient.sound (s := MulAction.orbitRel (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)) ?_).trans
      (Quotient.out_eq o)
    exact ⟨q, rfl⟩
  · have hzero : ∀ h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], φ h = 0 := fun h ↦ by
      obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) h
      rw [← hφ.2.1 k₀ k₀.2, ← hk₀]
      exact not_not.mp (by simpa [S_K, Set.Finite.mem_toFinset] using fun h' ↦ hSK ⟨_, h'⟩)
    exact (show {o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫) |
        IsTotallyImaginaryElliptic o.out.out.1 ∧
          φ ((componentRep P c)⁻¹ * diagEmb o.out.out.1 * componentRep P c) ≠ 0} = ∅ by
      ext o; simp [hzero]).symm ▸ Set.finite_empty

end Lib.HilbertGalois
