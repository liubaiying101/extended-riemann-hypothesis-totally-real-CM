module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP21
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP17
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP19
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section RecurrenceAndShift
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma localIwahoriTPow_eq_recC {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (n : ℕ) (g : GL (Fin 2) (New.LocField (w.below F))) :
    localIwahoriTPow F d w hwσ n g =
      ∑ j ∈ Finset.range (n / 2 + 1),
        recC ((w.below F).q : ℂ) n j *
          ((shiftOp (w.below F)
            (localQuadCharVal F d w hwσ (New.uniformizer (w.below F) : New.LocField (w.below F))))^[j]
            (iwahoriPsi F d w hwσ (n - 2 * j))) g := by
  let v := w.below F
  let I_v := localIwahori v
  let U := fun x ↦ localIwahoriU1 F d w hwσ x + localIwahoriU2 F d w hwσ x
  let c₀ : ℂ := localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v)
  obtain ⟨⟨hS1c, hS1s⟩, ⟨hS2c, hS2s⟩⟩ := localIwahoriU_support w hwσ
  let S₁ := DoubleCoset.doubleCoset
    (Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
      (by simp [Matrix.det_diagonal])) (I_v : Set _) (I_v : Set _)
  let S₂ := DoubleCoset.doubleCoset
    (Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)])
      (by simp [Matrix.det_diagonal])) (I_v : Set _) (I_v : Set _)
  have hSgen_c : IsCompact (S₁ ∪ S₂) := hS1c.union hS2c
  have hSgen_s : ∀ x, U x ≠ 0 → x ∈ S₁ ∪ S₂ := fun x hx ↦ by
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    have h1 : localIwahoriU1 F d w hwσ x = 0 := by by_contra hne; exact hnot.1 (hS1s x hne)
    have h2 : localIwahoriU2 F d w hwσ x = 0 := by by_contra hne; exact hnot.2 (hS2s x hne)
    exact hx (by simp [U, h1, h2])
  have hM0 (x : GL (Fin 2) (New.LocField v)) :
      localIwahoriTPow F d w hwσ 0 x = iwahoriPsi F d w hwσ 0 x := by
    have h2_bi := (localIwahoriU2Pow_biEquiv_support hd hd8 hσ w hwσ hram 0).1
    dsimp only [iwahoriPsi]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    exact (localConv_iwahori_unit_left hd hd8 hσ w hwσ hram _ (fun u hu y ↦ (h2_bi u y hu).1) x).symm
  have hB0 (x : GL (Fin 2) (New.LocField v)) :
      localConv v I_v U (iwahoriPsi F d w hwσ 0) x = iwahoriPsi F d w hwσ 1 x := by
    have h := iwahoriPsi_recurrence hd hd8 hσ w hwσ hram 0 x
    simpa [U] using h
  have hB_succ (k : ℕ) (x : GL (Fin 2) (New.LocField v)) :
      localConv v I_v U (iwahoriPsi F d w hwσ (k + 1)) x =
        iwahoriPsi F d w hwσ (k + 2) x + (v.q : ℂ) * shiftOp v c₀ (iwahoriPsi F d w hwσ k) x := by
    have h := iwahoriPsi_recurrence hd hd8 hσ w hwσ hram (k + 1) x
    simpa [U, c₀, Nat.succ_ne_zero] using h
  exact hecke_recurrence_decomp (v.q : ℂ) (localConv v I_v U) (shiftOp v c₀)
    (localIwahoriTPow F d w hwσ) (iwahoriPsi F d w hwσ)
    (fun f₁ f₂ x ↦ localConv_iwahori_add_right v U f₁ f₂ hSgen_c hSgen_s x)
    (fun c f x ↦ localConv_iwahori_smul_right v c U f x)
    (fun f x ↦ localConv_iwahori_shift_right v c₀ U f x)
    (fun f₁ f₂ x ↦ by simp [shiftOp]; ring)
    (fun c f x ↦ by simp [shiftOp]; ring)
    hM0 (fun m x ↦ rfl) hB0 hB_succ n g

lemma exists_norm_of_uniformizer {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    ∃ ϖ_N : (New.LocField (w.below F))ˣ,
      Valued.v (ϖ_N : New.LocField (w.below F)) = WithZero.exp (-1) ∧
      localQuadChar F d w hwσ ϖ_N = 1 ∧
      New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ_N : New.LocField (w.below F)) =
        (New.uniformizer w : New.LocField w) *
          New.locMap (quadExtGalAut F d).toRingHom hwσ (New.uniformizer w : New.LocField w) := by
  let v := w.below F
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι : New.LocField v →+* New.LocField w :=
    New.locMap (algebraMap F (quadExtField F d)) rfl
  let π_w : (New.LocField w)ˣ := New.uniformizer w
  let y : New.LocField w := (π_w : New.LocField w) * σ (π_w : New.LocField w)
  have hy_fix : σ y = y := by
    dsimp only [y]
    rw [map_mul, locMap_gal_sq hσ w hwσ, mul_comm]
  obtain ⟨ϖ₀, hϖ₀⟩ := locMap_fixed_mem_range hd hd8 hσ w hwσ hram hy_fix
  have hσπv : Valued.v (σ (π_w : New.LocField w)) = WithZero.exp (-1) := by
    rw [New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective]
    exact New.v_uniformizer w
  have hϖv : Valued.v ϖ₀ = WithZero.exp (-1) := by
    have hsq : Valued.v ϖ₀ ^ 2 = (WithZero.exp (-1)) ^ 2 := by
      rw [← v_locMap_ram_eq_sq w hram, hϖ₀]
      change Valued.v ((π_w : New.LocField w) * σ (π_w : New.LocField w)) = _
      rw [map_mul, New.v_uniformizer w, hσπv, sq]
    have hϖ0 : Valued.v ϖ₀ ≠ 0 := by
      have hne2 : (WithZero.exp (-1) : WithZero (Multiplicative ℤ)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 WithZero.exp_ne_zero
      exact fun h0 ↦ hne2 (by rw [← hsq, h0, zero_pow two_ne_zero])
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hϖ0
    rw [← hk, WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_inj] at hsq
    have hlog := congrArg Multiplicative.toAdd hsq
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
    have hk' : k = Multiplicative.ofAdd (-1) :=
      Multiplicative.toAdd.injective (by simp; omega)
    rw [← hk, hk']; rfl
  let ϖ_N : (New.LocField v)ˣ :=
    Units.mk0 ϖ₀ (Valued.v.zero_iff.not.mp (by rw [hϖv]; exact WithZero.exp_ne_zero))
  refine ⟨ϖ_N, hϖv, ?_, hϖ₀⟩
  have hnorm : Units.map ι.toMonoidHom ϖ_N = π_w * Units.map σ.toMonoidHom π_w :=
    Units.ext hϖ₀
  simp only [localQuadChar]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨π_w, hnorm⟩ h

lemma matBallFn_left_K {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (k : ℕ) {k₁ g : GL (Fin 2) (New.LocField u)} (hk₁ : k₁ ∈ New.localIntGL (Fin 2) u) :
    matBallFn u k (k₁ * g) = matBallFn u k g := by
  simpa using matBallFn_biinv u k g k₁ 1 hk₁ (New.localIntGL (Fin 2) u).one_mem

lemma shiftOp_spherical_left_K {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (φ : GL (Fin 2) (New.LocField u) → ℂ)
    (hL : ∀ k₁ g, k₁ ∈ New.localIntGL (Fin 2) u → φ (k₁ * g) = φ g)
    (j : ℕ) {k₁ g : GL (Fin 2) (New.LocField u)} (hk₁ : k₁ ∈ New.localIntGL (Fin 2) u) :
    ((shiftOp u 1)^[j] φ) (k₁ * g) = ((shiftOp u 1)^[j] φ) g := by
  induction j generalizing g with
  | zero => exact hL k₁ g hk₁
  | succ j ih =>
    simp only [Function.iterate_succ_apply', shiftOp, one_mul]
    let s_u : GL (Fin 2) (New.LocField u) := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer u)
    have hcomm : s_u⁻¹ * (k₁ * g) = k₁ * (s_u⁻¹ * g) := by
      have h := scalar_comm_gl u (New.uniformizer u) k₁⁻¹
      calc s_u⁻¹ * (k₁ * g) = (s_u⁻¹ * k₁) * g := by group
        _ = (k₁⁻¹ * s_u)⁻¹ * g := by group
        _ = (s_u * k₁⁻¹)⁻¹ * g := by rw [h]
        _ = k₁ * (s_u⁻¹ * g) := by group
    rw [hcomm, ih]

lemma shiftOp_iwahori_left_equiv {d : ℕ} (_hd : 0 < d) (_hd8 : d % 8 = 1)
    (_hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (c : ℂ) (ψ : GL (Fin 2) (New.LocField (w.below F)) → ℂ)
    (hL : ∀ u g, u ∈ localIwahori (w.below F) →
      ψ (u * g) = localQuadCharVal F d w hwσ (u.1 0 0) * ψ g)
    (j : ℕ) {u g : GL (Fin 2) (New.LocField (w.below F))} (hu : u ∈ localIwahori (w.below F)) :
    ((shiftOp (w.below F) c)^[j] ψ) (u * g) =
      localQuadCharVal F d w hwσ (u.1 0 0) * ((shiftOp (w.below F) c)^[j] ψ) g := by
  let v := w.below F
  induction j generalizing g with
  | zero => exact hL u g hu
  | succ j ih =>
    simp only [Function.iterate_succ_apply', shiftOp]
    let s_v : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
    have hcomm : s_v⁻¹ * (u * g) = u * (s_v⁻¹ * g) := by
      have h := scalar_comm_gl v (New.uniformizer v) u⁻¹
      calc s_v⁻¹ * (u * g) = (s_v⁻¹ * u) * g := by group
        _ = (u⁻¹ * s_v)⁻¹ * g := by group
        _ = (s_v * u⁻¹)⁻¹ * g := by rw [h]
        _ = u * (s_v⁻¹ * g) := by group
    rw [hcomm, ih]
    ring

lemma scalar_shift_preserves_reg_norm {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) :
    ∃ ϖ_N : (New.LocField (w.below F))ˣ,
      Valued.v (ϖ_N : New.LocField (w.below F)) = WithZero.exp (-1) ∧
      localQuadChar F d w hwσ ϖ_N = 1 ∧
      New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ_N : New.LocField (w.below F)) =
        (New.uniformizer w : New.LocField w) *
          New.locMap (quadExtGalAut F d).toRingHom hwσ (New.uniformizer w : New.LocField w) ∧
      let s_w : GL (Fin 2) (New.LocField w) := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer w)
      let s_N : GL (Fin 2) (New.LocField (w.below F)) := Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_N
      let γ' := s_w⁻¹ * γ
      let δ' := s_N⁻¹ * δ
      ((δ' : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
        4 * (δ'.det : New.LocField (w.below F))) ∧
      (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ' =
        γ' * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ') := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  obtain ⟨ϖ_N, hϖv, hϖη, hϖeq⟩ := exists_norm_of_uniformizer hd hd8 hσ w hwσ hram
  refine ⟨ϖ_N, hϖv, hϖη, hϖeq, ?_⟩
  let s_w : GL (Fin 2) (New.LocField w) := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer w)
  let s_N : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_N
  let γ' := s_w⁻¹ * γ
  let δ' := s_N⁻¹ * δ
  refine ⟨?_, ?_⟩
  · have hs_inv : s_N⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_N⁻¹ := by
      refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [s_N, Matrix.GeneralLinearGroup.scalar]
    have htr : (δ' : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace =
        (ϖ_N : New.LocField v)⁻¹ * (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace := by
      have hs : ((s_N⁻¹ : GL (Fin 2) (New.LocField v)) : Matrix (Fin 2) (Fin 2) (New.LocField v)) =
          ((ϖ_N : New.LocField v)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v))) := by
        rw [congrArg Units.val hs_inv]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.scalar]
      have hδ' : (δ' : Matrix (Fin 2) (Fin 2) (New.LocField v)) =
          ((s_N⁻¹ : GL (Fin 2) (New.LocField v)) : Matrix (Fin 2) (Fin 2) (New.LocField v)) * δ.1 := by
        dsimp only [δ']; rfl
      rw [hδ', hs, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have hdet : (δ'.det : New.LocField v) = ((ϖ_N : New.LocField v)⁻¹) ^ 2 * (δ.det : New.LocField v) := by
      have hsdet : (s_N.det : New.LocField v) = (ϖ_N : New.LocField v) ^ 2 := by
        change s_N.1.det = _; simp [s_N, Matrix.GeneralLinearGroup.scalar, sq]
      rw [show δ' = s_N⁻¹ * δ from rfl, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
        hsdet, inv_pow]
    intro h0
    rw [htr, hdet, mul_pow] at h0
    have hne : ((ϖ_N : New.LocField v)⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero ϖ_N.ne_zero)
    exact hreg (mul_left_cancel₀ hne (by linear_combination h0))
  · have hs_comm : ∀ x : GL (Fin 2) (New.LocField w), x * s_w⁻¹ = s_w⁻¹ * x := fun x ↦ by
      have h := scalar_comm_gl w (New.uniformizer w) x⁻¹
      calc x * s_w⁻¹ = (s_w * x⁻¹)⁻¹ := by group
        _ = (x⁻¹ * s_w)⁻¹ := by rw [h]
        _ = s_w⁻¹ * x := by group
    have hmap_sN : Matrix.GeneralLinearGroup.map ι s_N =
        s_w * Matrix.GeneralLinearGroup.map σ s_w := by
      refine Units.ext (Matrix.ext fun i j ↦ ?_)
      fin_cases i <;> fin_cases j <;>
        simp [s_N, s_w, Matrix.GeneralLinearGroup.scalar, Matrix.GeneralLinearGroup.map]
      · change ι (ϖ_N : New.LocField v) =
          (New.uniformizer w : New.LocField w) * σ (New.uniformizer w : New.LocField w)
        exact hϖeq
      · change ι (ϖ_N : New.LocField v) =
          (New.uniformizer w : New.LocField w) * σ (New.uniformizer w : New.LocField w)
        exact hϖeq
    let σπ : (New.LocField w)ˣ := Units.map σ.toMonoidHom (New.uniformizer w)
    have hmap_σsw : Matrix.GeneralLinearGroup.map σ s_w = Matrix.GeneralLinearGroup.scalar (Fin 2) σπ := by
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [s_w, σπ, Matrix.GeneralLinearGroup.scalar, Matrix.GeneralLinearGroup.map]
    have hσsw_comm : γ * (Matrix.GeneralLinearGroup.map σ s_w)⁻¹ =
        (Matrix.GeneralLinearGroup.map σ s_w)⁻¹ * γ := by
      rw [hmap_σsw]
      have h := scalar_comm_gl w σπ γ⁻¹
      calc γ * (Matrix.GeneralLinearGroup.scalar (Fin 2) σπ)⁻¹
          = (Matrix.GeneralLinearGroup.scalar (Fin 2) σπ * γ⁻¹)⁻¹ := by group
        _ = (γ⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) σπ)⁻¹ := by rw [h]
        _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) σπ)⁻¹ * γ := by group
    change Matrix.GeneralLinearGroup.map ι (s_N⁻¹ * δ) =
      (s_w⁻¹ * γ) * Matrix.GeneralLinearGroup.map σ (s_w⁻¹ * γ)
    rw [map_mul, map_inv, hmap_sN, mul_inv_rev, hnorm, map_mul, map_inv]
    calc (Matrix.GeneralLinearGroup.map σ s_w)⁻¹ * s_w⁻¹ * (γ * Matrix.GeneralLinearGroup.map σ γ)
        = (s_w⁻¹ * (Matrix.GeneralLinearGroup.map σ s_w)⁻¹) * (γ * Matrix.GeneralLinearGroup.map σ γ) := by
            rw [hs_comm (Matrix.GeneralLinearGroup.map σ s_w)⁻¹]
      _ = s_w⁻¹ * (((Matrix.GeneralLinearGroup.map σ s_w)⁻¹ * γ) * Matrix.GeneralLinearGroup.map σ γ) := by
            simp only [mul_assoc]
      _ = s_w⁻¹ * ((γ * (Matrix.GeneralLinearGroup.map σ s_w)⁻¹) * Matrix.GeneralLinearGroup.map σ γ) := by
            rw [← hσsw_comm]
      _ = (s_w⁻¹ * γ) * ((Matrix.GeneralLinearGroup.map σ s_w)⁻¹ * Matrix.GeneralLinearGroup.map σ γ) := by
            simp only [mul_assoc]

end RecurrenceAndShift

end Lib.HilbertGalois.QBCR
