module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeNonNormRamSplitAux
import Lib.HilbertGalois.Quaternion.QuadBaseChangeNonNormRamSplitAux2
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP15
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP22
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP24Aux1
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP27
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Ramified Split Non-Norm Orbital Vanishing

Proves `local_orbital_ramified_split_nonNorm`: at a tamely ramified place `w` over `v`, if a
regular split element `δ ∈ GL₂(F_v)` has eigenvalues `lam₁ ≠ lam₂` that are both non-norms
(`localQuadCharVal = -1`), then the local orbital integral of
`localKAvg v (localRamBaseSubgroup v) (localRamHeckeTPow F d w hwσ n)` vanishes on `δ`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCNN

private lemma scalar_comm_gl2 {K : Type} [Field K] (a : Kˣ) (g : GL (Fin 2) K) :
    g * Matrix.GeneralLinearGroup.scalar (Fin 2) a =
      Matrix.GeneralLinearGroup.scalar (Fin 2) a * g := by
  ext i j
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

private lemma iter_shiftOp_split_vanishing {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k j : ℕ) :
    ∀ (δ P : GL (Fin 2) (New.LocField (w.below F)))
      (lam₁ lam₂ : New.LocField (w.below F)),
      lam₁ ≠ lam₂ →
      (P⁻¹ * δ * P).1 = Matrix.diagonal ![lam₁, lam₂] →
      localQuadCharVal F d w hwσ lam₁ = -1 →
      localQuadCharVal F d w hwσ lam₂ = -1 →
      let v := w.below F
      let K_v := New.localIntGL (Fin 2) v
      let I_v := localIwahori v
      let Z_δ := Subgroup.centralizer {δ}
      let c_I := localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v)
      2 * (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        ((QBCR.shiftOp v 1)^[j] (QBCR.matBallFn v k)) (q.out⁻¹ * δ * q.out)) +
      (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        ((QBCR.shiftOp v c_I)^[j] (QBCR.iwahoriPsi F d w hwσ k)) (p.out⁻¹ * δ * p.out)) = 0 := by
  induction j with
  | zero =>
    intro δ P lam₁ lam₂ hne hδ h1 h2
    exact base_split_vanishing hd hd8 hσ w hwσ hram k δ P hne hδ h1 h2
  | succ j ih =>
    intro δ P lam₁ lam₂ hne hδ h1 h2 v K_v I_v Z_δ c_I
    obtain ⟨ϖ_N, hϖv, hϖη, -⟩ := QBCR.exists_norm_of_uniformizer hd.pos hd8 hσ w hwσ hram
    let s_N := Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_N
    let δ' := s_N⁻¹ * δ
    let Z_δ' := Subgroup.centralizer {δ'}
    have hZ_eq : Z_δ' = Z_δ := by
      ext g
      have hcomm : g * s_N⁻¹ = s_N⁻¹ * g := by
        rw [show s_N⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_N⁻¹ from (map_inv _ _).symm]
        exact scalar_comm_gl2 ϖ_N⁻¹ g
      simp only [Z_δ, Z_δ', Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      constructor <;> intro h
      · exact mul_left_cancel (by
          calc s_N⁻¹ * (δ * g) = (s_N⁻¹ * δ) * g := by group
            _ = g * (s_N⁻¹ * δ) := h
            _ = (g * s_N⁻¹) * δ := by group
            _ = (s_N⁻¹ * g) * δ := by rw [hcomm]
            _ = s_N⁻¹ * (g * δ) := by group)
      · calc (s_N⁻¹ * δ) * g = s_N⁻¹ * (δ * g) := by group
          _ = s_N⁻¹ * (g * δ) := by rw [h]
          _ = (s_N⁻¹ * g) * δ := by group
          _ = (g * s_N⁻¹) * δ := by rw [← hcomm]
          _ = g * (s_N⁻¹ * δ) := by group
    have hne' : (ϖ_N : New.LocField v)⁻¹ * lam₁ ≠ (ϖ_N : New.LocField v)⁻¹ * lam₂ :=
      fun h ↦ hne (mul_left_cancel₀ (inv_ne_zero ϖ_N.ne_zero) h)
    have hδ' : (P⁻¹ * δ' * P).1 =
        Matrix.diagonal ![(ϖ_N : New.LocField v)⁻¹ * lam₁, (ϖ_N : New.LocField v)⁻¹ * lam₂] := by
      have hcomm : P⁻¹ * s_N⁻¹ = s_N⁻¹ * P⁻¹ := by
        rw [show s_N⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_N⁻¹ from (map_inv _ _).symm]
        exact scalar_comm_gl2 ϖ_N⁻¹ P⁻¹
      have hs_eq : (P⁻¹ * δ' * P).1 = (s_N⁻¹ * (P⁻¹ * δ * P)).1 := by
        dsimp only [δ']; rw [← mul_assoc, hcomm]; simp only [mul_assoc]
      rw [hs_eq, Units.val_mul, show s_N⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_N⁻¹ from
        (map_inv _ _).symm, Matrix.GeneralLinearGroup.coe_scalar, hδ]
      refine Matrix.ext fun i l ↦ ?_
      fin_cases i <;> fin_cases l <;> simp
    have hϖ_inv_val : localQuadCharVal F d w hwσ (ϖ_N : New.LocField v)⁻¹ = 1 := by
      rw [QBCR.localQuadCharVal_inv hd.pos hd8 hσ w hwσ hram]
      simpa [localQuadCharVal, ϖ_N.ne_zero] using hϖη
    have h1' : localQuadCharVal F d w hwσ ((ϖ_N : New.LocField v)⁻¹ * lam₁) = -1 := by
      rw [QBCR.localQuadCharVal_mul hd.pos hd8 hσ w hwσ hram, hϖ_inv_val, one_mul, h1]
    have h2' : localQuadCharVal F d w hwσ ((ϖ_N : New.LocField v)⁻¹ * lam₂) = -1 := by
      rw [QBCR.localQuadCharVal_mul hd.pos hd8 hσ w hwσ hram, hϖ_inv_val, one_mul, h2]
    let u₀ : (New.LocField v)ˣ := ϖ_N * (New.uniformizer v)⁻¹
    have hu₀_v : Valued.v (u₀ : New.LocField v) = 1 := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hϖv, New.v_uniformizer v,
        mul_inv_cancel₀ WithZero.exp_ne_zero]
    have hu₀_η : localQuadChar F d w hwσ u₀ = localQuadChar F d w hwσ (New.uniformizer v) := by
      rw [show u₀ = ϖ_N * (New.uniformizer v)⁻¹ from rfl,
        QBCR.localQuadChar_mul hd.pos hd8 hσ w hwσ hram, hϖη, one_mul,
        QBCR.localQuadChar_inv hd.pos hd8 hσ w hwσ hram]
    let s_u₀ := Matrix.GeneralLinearGroup.scalar (Fin 2) u₀
    have hs_u₀_I : s_u₀ ∈ I_v := (QBCR.mem_localIwahori_iff v s_u₀).mpr
      ⟨(QBCR.mem_localIntGL_iff_det v s_u₀).mpr ⟨fun i l ↦ by
        fin_cases i <;> fin_cases l <;> simp [s_u₀, Matrix.GeneralLinearGroup.coe_scalar, hu₀_v],
        by change Valued.v s_u₀.1.det = 1; simp [s_u₀, Matrix.GeneralLinearGroup.coe_scalar, hu₀_v]⟩,
       by simp [s_u₀, Matrix.GeneralLinearGroup.coe_scalar]⟩
    have hs_u₀_K : s_u₀ ∈ K_v := QBCR.localIwahori_le_localIntGL v hs_u₀_I
    have h_sN_eq : s_N⁻¹ = s_u₀⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ := by
      rw [← map_inv, ← map_inv, ← map_inv, ← map_mul]; congr 1
      apply Units.ext; simp only [Units.val_inv_eq_inv_val, Units.val_mul, u₀]
      field_simp [ϖ_N.ne_zero, (New.uniformizer v).ne_zero]
    have hOK_aux (Z : Subgroup (GL (Fin 2) (New.LocField v))) (hZ : Z_δ = Z) :
        (∑' q : DoubleCoset.Quotient (Z : Set _) (K_v : Set _),
          commensIndex (maxCompactSubgroup Z) (Z ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          ((QBCR.shiftOp v 1)^[j + 1] (QBCR.matBallFn v k)) (q.out⁻¹ * δ * q.out)) =
        ∑' q : DoubleCoset.Quotient (Z_δ' : Set _) (K_v : Set _),
          commensIndex (maxCompactSubgroup Z_δ') (Z_δ' ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          ((QBCR.shiftOp v 1)^[j] (QBCR.matBallFn v k)) (q.out⁻¹ * δ' * q.out) := by
      subst hZ; rw [← hZ_eq]
      refine tsum_congr fun q ↦ ?_
      have hcomm : q.out⁻¹ * s_N⁻¹ = s_N⁻¹ * q.out⁻¹ := by
        rw [show s_N⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_N⁻¹ from (map_inv _ _).symm]
        exact scalar_comm_gl2 ϖ_N⁻¹ q.out⁻¹
      have hsN_conj : q.out⁻¹ * δ' * q.out =
          s_u₀⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ * (q.out⁻¹ * δ * q.out)) := by
        calc q.out⁻¹ * (s_N⁻¹ * δ) * q.out = (q.out⁻¹ * s_N⁻¹) * δ * q.out := by group
          _ = s_N⁻¹ * (q.out⁻¹ * δ * q.out) := by rw [hcomm]; group
          _ = _ := by rw [h_sN_eq, mul_assoc]
      rw [Function.iterate_succ']; dsimp only [Function.comp, QBCR.shiftOp]; rw [one_mul]
      rw [hsN_conj, QBCR.shiftOp_spherical_left_K v (QBCR.matBallFn v k)
        (fun _ _ hk₁ ↦ QBCR.matBallFn_left_K v k hk₁) j (K_v.inv_mem hs_u₀_K)]
    have hOI_aux (Z : Subgroup (GL (Fin 2) (New.LocField v))) (hZ : Z_δ = Z) :
        (∑' p : DoubleCoset.Quotient (Z : Set _) (I_v : Set _),
          commensIndex (maxCompactSubgroup Z) (Z ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
          ((QBCR.shiftOp v c_I)^[j + 1] (QBCR.iwahoriPsi F d w hwσ k)) (p.out⁻¹ * δ * p.out)) =
        ∑' p : DoubleCoset.Quotient (Z_δ' : Set _) (I_v : Set _),
          commensIndex (maxCompactSubgroup Z_δ') (Z_δ' ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
          ((QBCR.shiftOp v c_I)^[j] (QBCR.iwahoriPsi F d w hwσ k)) (p.out⁻¹ * δ' * p.out) := by
      subst hZ; rw [← hZ_eq]
      refine tsum_congr fun p ↦ ?_
      have hcomm : p.out⁻¹ * s_N⁻¹ = s_N⁻¹ * p.out⁻¹ := by
        rw [show s_N⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_N⁻¹ from (map_inv _ _).symm]
        exact scalar_comm_gl2 ϖ_N⁻¹ p.out⁻¹
      have hsN_conj : p.out⁻¹ * δ' * p.out =
          s_u₀⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ * (p.out⁻¹ * δ * p.out)) := by
        calc p.out⁻¹ * (s_N⁻¹ * δ) * p.out = (p.out⁻¹ * s_N⁻¹) * δ * p.out := by group
          _ = s_N⁻¹ * (p.out⁻¹ * δ * p.out) := by rw [hcomm]; group
          _ = _ := by rw [h_sN_eq, mul_assoc]
      have hsu_diag : localQuadCharVal F d w hwσ ((s_u₀⁻¹).1 0 0) = c_I := by
        have hs00 : (s_u₀⁻¹).1 0 0 = (u₀ : New.LocField v)⁻¹ := by
          rw [show s_u₀⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) u₀⁻¹ from (map_inv _ _).symm,
            Matrix.GeneralLinearGroup.coe_scalar]; simp
        rw [hs00, QBCR.localQuadCharVal_inv hd.pos hd8 hσ w hwσ hram]
        dsimp only [c_I]
        simp [localQuadCharVal, u₀.ne_zero, (New.uniformizer v).ne_zero, hu₀_η]
      have hψ_left : ∀ u g, u ∈ I_v → QBCR.iwahoriPsi F d w hwσ k (u * g) =
          localQuadCharVal F d w hwσ (u.1 0 0) * QBCR.iwahoriPsi F d w hwσ k g := fun u g hu ↦
        ((QBCR.iwahoriPsi_biEquiv_support hd.pos hd8 hσ w hwσ hram k).1 u g hu).1
      rw [Function.iterate_succ']; dsimp only [Function.comp, QBCR.shiftOp]
      rw [hsN_conj, QBCR.shiftOp_iwahori_left_equiv hd.pos hd8 hσ w hwσ _ _ hψ_left j
        (I_v.inv_mem hs_u₀_I), hsu_diag]
    rw [hOK_aux Z_δ rfl, hOI_aux Z_δ rfl]
    exact ih δ' P _ _ hne' hδ' h1' h2'

/-- At a tamely ramified place `w` over `v`, if a regular split element `δ ∈ GL₂(F_v)` has
eigenvalues `lam₁ ≠ lam₂` that are both non-norms (`localQuadCharVal = -1`), then the local
orbital integral of `localKAvg v (localRamBaseSubgroup v) (localRamHeckeTPow F d w hwσ n)` vanishes
on `δ`. -/
theorem local_orbital_ramified_split_nonNorm {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (δ P : GL (Fin 2) (New.LocField (w.below F)))
    {lam₁ lam₂ : New.LocField (w.below F)} (hne : lam₁ ≠ lam₂)
    (hδ : (P⁻¹ * δ * P).1 = Matrix.diagonal ![lam₁, lam₂])
    (hlam₁ : localQuadCharVal F d w hwσ lam₁ = -1)
    (hlam₂ : localQuadCharVal F d w hwσ lam₂ = -1) (n : ℕ) :
    let v := w.below F
    let K_v := New.localIntGL (Fin 2) v
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      localKAvg v (localRamBaseSubgroup v) (localRamHeckeTPow F d w hwσ n) (q.out⁻¹ * δ * q.out)) = 0 := by
  intro v K_v Z_δ
  let I_v := localIwahori v
  have h2v : Valued.v (2 : New.LocField v) = 1 := QBCR.v_two_eq_one_of_ram hd8 w hram
  have hreg : δ.1.trace ^ 2 ≠ 4 * (δ.det : New.LocField v) := by
    have htr : δ.1.trace = lam₁ + lam₂ := by
      rw [show δ.1.trace = (P⁻¹ * δ * P).1.trace by
        rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle]; simp, hδ, Matrix.trace_fin_two]
      simp
    have hdet : (δ.det : New.LocField v) = lam₁ * lam₂ := by
      rw [show δ.det = (P⁻¹ * δ * P).det by
        rw [map_mul, map_mul, map_inv, mul_comm _ δ.det, mul_assoc, inv_mul_cancel, mul_one]]
      change (P⁻¹ * δ * P).1.det = _; rw [hδ, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
    rw [htr, hdet]; intro heq; apply hne
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination heq))
  have hlam₁_ne : lam₁ ≠ 0 := fun h0 ↦ by simp [localQuadCharVal, h0] at hlam₁
  have hlam₂_ne : lam₂ ≠ 0 := fun h0 ↦ by simp [localQuadCharVal, h0] at hlam₂
  have hdet_char : localQuadChar F d w hwσ δ.det = 1 := by
    have hdet_eq : δ.det = Units.mk0 lam₁ hlam₁_ne * Units.mk0 lam₂ hlam₂_ne := by
      apply Units.ext
      rw [show δ.det = (P⁻¹ * δ * P).det by
        rw [map_mul, map_mul, map_inv, mul_comm _ δ.det, mul_assoc, inv_mul_cancel, mul_one]]
      change (P⁻¹ * δ * P).1.det = _; rw [hδ, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
    rw [hdet_eq, QBCR.localQuadChar_mul hd.pos hd8 hσ w hwσ hram]
    have hc1 : localQuadChar F d w hwσ (Units.mk0 lam₁ hlam₁_ne) = -1 := by
      simpa [localQuadCharVal, hlam₁_ne] using hlam₁
    have hc2 : localQuadChar F d w hwσ (Units.mk0 lam₂ hlam₂_ne) = -1 := by
      simpa [localQuadCharVal, hlam₂_ne] using hlam₂
    rw [hc1, hc2]; norm_num
  have hfin_δ : ∀ S : Set (GL (Fin 2) (New.LocField v)), IsCompact S →
      {q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _) | q.out⁻¹ * δ * q.out ∈ S}.Finite :=
    fun S hS ↦ QBCR.finite_centralizer_doubleCoset_of_reg v h2v δ hreg S hS
  have hfin_I : ∀ S : Set (GL (Fin 2) (New.LocField v)), IsCompact S →
      {p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _) | p.out⁻¹ * δ * p.out ∈ S}.Finite :=
    QBCR.finite_iwahori_doubleCoset_of_intGL v δ hfin_δ
  rw [orbital_localKAvg_ramBase_of_char hd.pos hd8 hσ w hwσ hram δ hdet_char hfin_δ n]
  let c_I := localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v)
  have hSv_j (j : ℕ) : ∃ S', IsCompact S' ∧
      ∀ g, ((QBCR.shiftOp v 1)^[j] (QBCR.matBallFn v (n - 2 * j))) g ≠ 0 → g ∈ S' := by
    obtain ⟨S₀, hS0c, hS0s⟩ := QBCR.matBallFn_compact_support v (n - 2 * j)
    exact QBCR.shiftOp_iter_compact_support v 1 j _ hS0c hS0s
  have hSI_j (j : ℕ) : ∃ S', IsCompact S' ∧
      ∀ g, ((QBCR.shiftOp v c_I)^[j] (QBCR.iwahoriPsi F d w hwσ (n - 2 * j))) g ≠ 0 → g ∈ S' := by
    obtain ⟨-, S₀, hS0c, hS0s⟩ := QBCR.iwahoriPsi_biEquiv_support hd.pos hd8 hσ w hwσ hram (n - 2 * j)
    exact QBCR.shiftOp_iter_compact_support v c_I j _ hS0c hS0s
  choose Sv_j hSv_jc hSv_js using hSv_j
  choose SI_j hSI_jc hSI_js using hSI_j
  let fv := (hfin_δ (⋃ j ∈ Finset.range (n / 2 + 1), Sv_j j)
    (Finset.finite_toSet _ |>.isCompact_biUnion fun j _ ↦ hSv_jc j)).toFinset
  let fI := (hfin_I (⋃ j ∈ Finset.range (n / 2 + 1), SI_j j)
    (Finset.finite_toSet _ |>.isCompact_biUnion fun j _ ↦ hSI_jc j)).toFinset
  have hzv (j : ℕ) (hj : j ∈ Finset.range (n / 2 + 1)) (q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _))
      (hq : q ∉ fv) :
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        ((QBCR.shiftOp v 1)^[j] (QBCR.matBallFn v (n - 2 * j))) (q.out⁻¹ * δ * q.out) = 0 := by
    have h0 : ((QBCR.shiftOp v 1)^[j] (QBCR.matBallFn v (n - 2 * j))) (q.out⁻¹ * δ * q.out) = 0 := by
      by_contra hne0; exact hq ((Set.Finite.mem_toFinset _).mpr (Set.mem_biUnion hj (hSv_js j _ hne0)))
    simp [h0]
  have hzI (j : ℕ) (hj : j ∈ Finset.range (n / 2 + 1)) (p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _))
      (hp : p ∉ fI) :
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        ((QBCR.shiftOp v c_I)^[j] (QBCR.iwahoriPsi F d w hwσ (n - 2 * j))) (p.out⁻¹ * δ * p.out) = 0 := by
    have h0 : ((QBCR.shiftOp v c_I)^[j] (QBCR.iwahoriPsi F d w hwσ (n - 2 * j))) (p.out⁻¹ * δ * p.out) = 0 := by
      by_contra hne0; exact hp ((Set.Finite.mem_toFinset _).mpr (Set.mem_biUnion hj (hSI_js j _ hne0)))
    simp [h0]
  have hOK_eq :
      (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        localConvPow v K_v (localSphericalHeckeT v) n (q.out⁻¹ * δ * q.out)) =
      ∑ j ∈ Finset.range (n / 2 + 1), QBCR.recC (v.q : ℂ) n j *
        (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
          commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          ((QBCR.shiftOp v 1)^[j] (QBCR.matBallFn v (n - 2 * j))) (q.out⁻¹ * δ * q.out)) := by
    calc _ = ∑ q ∈ fv, commensIndex (maxCompactSubgroup Z_δ)
          (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          localConvPow v K_v (localSphericalHeckeT v) n (q.out⁻¹ * δ * q.out) :=
          tsum_eq_sum fun q hq ↦ by
            rw [QBCR.localConvPow_eq_recC v n, Finset.mul_sum]
            exact Finset.sum_eq_zero fun j hj ↦ by rw [mul_left_comm, hzv j hj q hq, mul_zero]
      _ = ∑ q ∈ fv, ∑ j ∈ Finset.range (n / 2 + 1),
          commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          (QBCR.recC (v.q : ℂ) n j *
            ((QBCR.shiftOp v 1)^[j] (QBCR.matBallFn v (n - 2 * j))) (q.out⁻¹ * δ * q.out)) :=
          Finset.sum_congr rfl fun q _ ↦ by rw [QBCR.localConvPow_eq_recC v n, Finset.mul_sum]
      _ = ∑ j ∈ Finset.range (n / 2 + 1), QBCR.recC (v.q : ℂ) n j *
          ∑ q ∈ fv, commensIndex (maxCompactSubgroup Z_δ)
            (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
            ((QBCR.shiftOp v 1)^[j] (QBCR.matBallFn v (n - 2 * j))) (q.out⁻¹ * δ * q.out) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = _ := Finset.sum_congr rfl fun j hj ↦ by rw [tsum_eq_sum (s := fv) (hzv j hj)]
  have hOI_eq :
      (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        QBCR.localIwahoriTPow F d w hwσ n (p.out⁻¹ * δ * p.out)) =
      ∑ j ∈ Finset.range (n / 2 + 1), QBCR.recC (v.q : ℂ) n j *
        (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
          commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
          ((QBCR.shiftOp v c_I)^[j] (QBCR.iwahoriPsi F d w hwσ (n - 2 * j))) (p.out⁻¹ * δ * p.out)) := by
    calc _ = ∑ p ∈ fI, commensIndex (maxCompactSubgroup Z_δ)
          (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
          QBCR.localIwahoriTPow F d w hwσ n (p.out⁻¹ * δ * p.out) :=
          tsum_eq_sum fun p hp ↦ by
            rw [QBCR.localIwahoriTPow_eq_recC hd.pos hd8 hσ w hwσ hram n, Finset.mul_sum]
            exact Finset.sum_eq_zero fun j hj ↦ by rw [mul_left_comm, hzI j hj p hp, mul_zero]
      _ = ∑ p ∈ fI, ∑ j ∈ Finset.range (n / 2 + 1),
          commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
          (QBCR.recC (v.q : ℂ) n j *
            ((QBCR.shiftOp v c_I)^[j] (QBCR.iwahoriPsi F d w hwσ (n - 2 * j))) (p.out⁻¹ * δ * p.out)) :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [QBCR.localIwahoriTPow_eq_recC hd.pos hd8 hσ w hwσ hram n, Finset.mul_sum]
      _ = ∑ j ∈ Finset.range (n / 2 + 1), QBCR.recC (v.q : ℂ) n j *
          ∑ p ∈ fI, commensIndex (maxCompactSubgroup Z_δ)
            (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
            ((QBCR.shiftOp v c_I)^[j] (QBCR.iwahoriPsi F d w hwσ (n - 2 * j))) (p.out⁻¹ * δ * p.out) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
      _ = _ := Finset.sum_congr rfl fun j hj ↦ by rw [tsum_eq_sum (s := fI) (hzI j hj)]
  rw [hOK_eq, hOI_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hstep := iter_shiftOp_split_vanishing hd hd8 hσ w hwσ hram (n - 2 * j) j δ P lam₁ lam₂
    hne hδ hlam₁ hlam₂
  dsimp only at hstep
  linear_combination QBCR.recC (v.q : ℂ) n j * hstep

end Lib.HilbertGalois.QBCNN
