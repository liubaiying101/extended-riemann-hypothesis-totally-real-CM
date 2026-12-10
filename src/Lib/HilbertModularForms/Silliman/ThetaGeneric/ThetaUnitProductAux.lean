module

public import Lib.HilbertModularForms.Analytic.Components
public import Lib.HilbertModularForms.Analytic.PolarizationData
public import Lib.HilbertModularForms.Silliman.Theta.ThetaUnitGroup
public import Lib.HilbertModularForms.Silliman.Theta.ThetaUnitProduct
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.AdelicUnimodularLattice
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaSeriesBasic
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaSeriesTransform
import Lib.HilbertModularForms.Silliman.ThetaGeneric.WeilFiniteStabilizer
import Mathlib.Tactic.Lemma

/-!
# Auxiliary `U⁺ / U²` Weight and Twisted Theta Series for `ThetaLatticeData`

Defines `thetaWeight D`, `thetaComponent D P cl`, and `thetaTwist D P cl ε`, and proves
`thetaTwist_eq_of_mk_eq` and `thetaTwist_slash_gamma`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (TestFn UPlusQuot card_UPlusQuot_eq_two_pow
  toFUnit cosetRep mk_cosetRep toFUnit_totallyPositive diag_toFUnit_mem_GL2Plus norm_toFUnit
  diagGLF_toFUnit_mul diagEmbSL)

section Weight

variable {F : Type} [Field F] [NumberField F]

/-- Base weight `k₀ = m * |U⁺ / U²|` of the symmetrized `ThetaLatticeData` theta product. -/
def thetaWeight {m p : ℕ} (_ : ThetaLatticeData m p F) : ℤ :=
  (m : ℤ) * (Nat.card (UPlusQuot F) : ℤ)

theorem thetaWeight_eq_mul_two_pow {m p : ℕ} (D : ThetaLatticeData m p F) :
    ∃ r : ℕ, thetaWeight D = (m : ℤ) * 2 ^ r := by
  obtain ⟨r, hr⟩ := card_UPlusQuot_eq_two_pow F
  exact ⟨r, by rw [thetaWeight, hr]; push_cast; rfl⟩

theorem even_thetaWeight {m p : ℕ} (D : ThetaLatticeData m p F) : Even (thetaWeight D) := by
  obtain ⟨r, hr⟩ := D.hm_even
  refine ⟨(r : ℤ) * (Nat.card (UPlusQuot F) : ℤ), ?_⟩
  rw [thetaWeight, hr]; push_cast; ring

end Weight

section ThetaTwist

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Unscaled theta series `Θ_{L_{t_cl}}(z)` for polarization component `cl`. -/
def thetaComponent {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) : HilbertHalfSpace F → ℂ :=
  thetaAdelic D ((L_adelic D (P.t cl) : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1)

/-- Unit-twisted theta series `θ_cl_ε(z) = Θ_{L_{t_cl}} ∣_m diag(ε, 1) (z)`. -/
def thetaTwist {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) (ε : NumberField.totallyPositiveIntegerUnits (K := F)) :
    HilbertHalfSpace F → ℂ :=
  slash (m : ℤ) (diagGLF (toFUnit ε) 1) (thetaComponent D P cl)

lemma thetaTwist_apply {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) (ε : NumberField.totallyPositiveIntegerUnits (K := F))
    (z : HilbertHalfSpace F) :
    thetaTwist D P cl ε z = thetaComponent D P cl (diagGLF (toFUnit ε) 1 • z) := by
  have hdet : (diagGLF (toFUnit ε) 1).det = toFUnit ε := Units.ext <| by simp [diagGLF]
  have hnorm : detNormFactor (m : ℤ) (diagGLF (toFUnit ε) 1) = 1 := by
    simp [detNormFactor, hdet, norm_toFUnit]
  have hdenom (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w (diagGLF (toFUnit ε) 1)) (z w) = 1 := by
    simp [UpperHalfPlane.denom, toGLReal, diagGLF, TauCeti.diagGL_apply]
  simp [thetaTwist, slash, automorphyFactor, hnorm, hdenom]

lemma thetaComponent_diag_sq {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) (η : (𝓞 F)ˣ) (w : HilbertHalfSpace F) :
    thetaComponent D P cl
        (diagGLF (toFUnit ⟨η ^ 2, NumberField.sq_mem_totallyPositiveIntegerUnits η⟩) 1 • w) =
      thetaComponent D P cl w := by
  let ηF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom η
  let e : (Fin (m + m) → F) ≃ (Fin (m + m) → F) :=
    { toFun := fun x ↦ ((ηF⁻¹ : Fˣ) : F) • x
      invFun := fun x ↦ (ηF : F) • x
      left_inv := fun x ↦ by simp [smul_smul]
      right_inv := fun x ↦ by simp [smul_smul] }
  have hsm (v : InfinitePlace F) :
      (((diagGLF (toFUnit ⟨η ^ 2, NumberField.sq_mem_totallyPositiveIntegerUnits η⟩) 1 • w) v : ℂ)) =
        ((realEmb v (ηF : F) : ℂ) ^ 2) * (w v : ℂ) := by
    rw [Lib.HilbertModularForms.smul_apply, UpperHalfPlane.coe_smul_of_det_pos]
    · rw [UpperHalfPlane.num, UpperHalfPlane.denom]
      change (↑((toGLReal v _).1 0 0) * (w v : ℂ) + ↑((toGLReal v _).1 0 1)) /
        (↑((toGLReal v _).1 1 0) * (w v : ℂ) + ↑((toGLReal v _).1 1 1)) = _
      simp [toGLReal, diagGLF, toFUnit, ηF, sq]
    · change 0 < ((realEmb v).mapMatrix _).det
      rw [← RingHom.map_det]
      simpa [diagGLF, toFUnit, ηF] using
        sq_pos_of_ne_zero (R := ℝ) ((map_ne_zero (realEmb v)).mpr ηF.ne_zero)
  rw [thetaComponent, thetaAdelic, thetaAdelic, ← e.tsum_eq]
  refine tsum_congr fun y ↦ ?_
  have heF : eF (Q_mat D.G (e y))
      (diagGLF (toFUnit ⟨η ^ 2, NumberField.sq_mem_totallyPositiveIntegerUnits η⟩) 1 • w) =
      eF (Q_mat D.G y) w := by
    simp only [eF, hsm]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hq : Q_mat D.G (((ηF⁻¹ : Fˣ) : F) • y) = (ηF : F)⁻¹ ^ 2 * Q_mat D.G y := by
      simpa using Q_mat_smul D.G ((ηF⁻¹ : Fˣ) : F) y
    simp only [e, Equiv.coe_fn_mk]
    rw [hq, map_mul, map_pow, map_inv₀, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
    have hne : (realEmb v (ηF : F) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb v)).mpr ηF.ne_zero)
    field_simp [hne]
  have hmem : diagVec (e y) ∈ L_adelic D (P.t cl) ↔ diagVec y ∈ L_adelic D (P.t cl) := by
    have hsm_ad : diagVec (e y) =
        ((algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) ((η⁻¹ : (𝓞 F)ˣ) : 𝓞 F) :
          integralAdeles (𝓞 F) F)) • diagVec y := by
      ext i
      simp only [e, Equiv.coe_fn_mk, diagVec, Pi.smul_apply, smul_eq_mul, map_mul]
      have hcoe : ((ηF⁻¹ : Fˣ) : F) = (algebraMap (𝓞 F) F) ((η⁻¹ : (𝓞 F)ˣ) : 𝓞 F) := rfl
      rw [hcoe, ← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
      rfl
    have hsm_back : diagVec y =
        ((algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (η : 𝓞 F) :
          integralAdeles (𝓞 F) F)) • diagVec (e y) := by
      rw [hsm_ad, smul_smul, ← map_mul, Units.mul_inv, map_one, one_smul]
    exact ⟨fun h ↦ hsm_back ▸ (L_adelic D (P.t cl)).smul_mem _ h,
      fun h ↦ hsm_ad ▸ (L_adelic D (P.t cl)).smul_mem _ h⟩
  change eF (Q_mat D.G (e y)) _ * (L_adelic D (P.t cl) : Set _).indicator 1 (diagVec (e y)) =
    eF (Q_mat D.G y) w * (L_adelic D (P.t cl) : Set _).indicator 1 (diagVec y)
  rw [heF, Set.indicator_apply, Set.indicator_apply]
  simp only [SetLike.mem_coe, Pi.one_apply, hmem]

lemma thetaTwist_mul_sq {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) (ε : NumberField.totallyPositiveIntegerUnits (K := F))
    (η : (𝓞 F)ˣ) :
    thetaTwist D P cl (ε * ⟨η ^ 2, NumberField.sq_mem_totallyPositiveIntegerUnits η⟩) =
      thetaTwist D P cl ε := by
  ext z
  rw [thetaTwist_apply, thetaTwist_apply, mul_comm ε _, diagGLF_toFUnit_mul, mul_smul]
  exact thetaComponent_diag_sq D P cl η (diagGLF (toFUnit ε) 1 • z)

lemma thetaTwist_eq_of_mk_eq {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) {ε₁ ε₂ : NumberField.totallyPositiveIntegerUnits (K := F)}
    (h : (QuotientGroup.mk ε₁ : UPlusQuot F) = QuotientGroup.mk ε₂) :
    thetaTwist D P cl ε₁ = thetaTwist D P cl ε₂ := by
  rw [QuotientGroup.eq] at h
  obtain ⟨η, hη⟩ := h
  have hε₂ : ε₂ = ε₁ * ⟨η ^ 2, NumberField.sq_mem_totallyPositiveIntegerUnits η⟩ := by
    apply Subtype.ext
    have h1 : (ε₁.1)⁻¹ * ε₂.1 = η ^ 2 := by simpa using hη.symm
    have h2 := congrArg (ε₁.1 * ·) h1
    simpa [mul_assoc] using h2
  rw [hε₂, thetaTwist_mul_sq]

omit [NumberField.IsTotallyReal F] in
lemma sl_mem_GL2Plus' (s : Matrix.SpecialLinearGroup (Fin 2) F) :
    (s : GL (Fin 2) F) ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff]
  have hdet : ((s : GL (Fin 2) F).det : F) = 1 := by change s.1.det = 1; exact s.2
  rw [hdet]; exact NumberField.isTotallyPositive_one

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma diagGLF_one_inv (x : Fˣ) :
    ((diagGLF x 1)⁻¹).1 = !![(x⁻¹ : Fˣ).val, 0; 0, 1] := by
  have h : (diagGLF x 1)⁻¹ = diagGLF x⁻¹ 1 := by
    apply inv_eq_of_mul_eq_one_right; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGLF]
  rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGLF]

lemma thetaTwist_slash_gamma {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 1 cl)
    {u₀ : NumberField.totallyPositiveIntegerUnits (K := F)} (hu₀ : toFUnit u₀ = γ.det)
    (ε : NumberField.totallyPositiveIntegerUnits (K := F)) :
    slash (m : ℤ) γ (thetaTwist D P cl ε) = thetaTwist D P cl (ε * u₀) := by
  obtain ⟨hγGL, h00, h01, h10, h11, _, _⟩ := (mem_Gamma_iff P 1 cl).mp hγ
  let uF : Fˣ := toFUnit u₀
  let d : GL (Fin 2) F := diagGLF uF 1
  let sGL : GL (Fin 2) F := d⁻¹ * γ
  have hs_det : sGL.1.det = 1 := by
    have h1 : sGL.det = 1 := by
      simp [sGL, d, diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two, hu₀.symm, uF]
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val h1
  let s : Matrix.SpecialLinearGroup (Fin 2) F := ⟨sGL.1, hs_det⟩
  have hsGL_eq : (s : GL (Fin 2) F) = sGL := Units.ext rfl
  let εu := ε * u₀
  let Dgl : GL (Fin 2) F := diagGLF (toFUnit εu) 1
  have hD_mem : Dgl ∈ GL2Plus F := diag_toFUnit_mem_GL2Plus εu
  let s'GL : GL (Fin 2) F := Dgl * (s : GL (Fin 2) F) * Dgl⁻¹
  have hs'_det : s'GL.1.det = 1 := by
    have h1 : s'GL.det = 1 := by simp [s'GL, hsGL_eq, sGL, d, diagGLF, hu₀.symm, uF]
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val h1
  let s' : Matrix.SpecialLinearGroup (Fin 2) F := ⟨s'GL.1, hs'_det⟩
  have hs'GL_eq : (s' : GL (Fin 2) F) = s'GL := Units.ext rfl
  have hs'_mem : (s' : GL (Fin 2) F) ∈ GL2Plus F := sl_mem_GL2Plus' s'
  have hstab : weilFinite D (diagEmbSL s')
      ((L_adelic D (P.t cl) : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1) =
      (L_adelic D (P.t cl) : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1 := by
    let εF : F := (toFUnit εu : F)
    let εFinv : F := ((toFUnit εu)⁻¹ : Fˣ)
    have hε_int : εF ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_one_iff]; exact ⟨εu.1, rfl⟩
    have hεinv_int : εFinv ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_one_iff]; exact ⟨((εu.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F), rfl⟩
    have huinv_int : ((uF⁻¹ : Fˣ) : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_one_iff]; exact ⟨((u₀.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F), rfl⟩
    have hε_mul : εF * εFinv = 1 := Units.mul_inv (toFUnit εu)
    have hD_val : Dgl.1 = !![εF, 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Dgl, diagGLF, εF]
    have hD_inv : (Dgl⁻¹).1 = !![εFinv, 0; 0, 1] := diagGLF_one_inv (toFUnit εu)
    have hd_inv : (d⁻¹).1 = !![(uF⁻¹ : Fˣ).val, 0; 0, 1] := diagGLF_one_inv uF
    have hmat_s : ∀ i j : Fin 2, s.1 i j = (d⁻¹).1 i 0 * γ.1 0 j + (d⁻¹).1 i 1 * γ.1 1 j :=
      fun i j ↦ by simp [s, sGL, Matrix.mul_apply, Fin.sum_univ_two]
    have hs'_entry : ∀ i j : Fin 2, s'.1 i j =
        ∑ k : Fin 2, (∑ l : Fin 2, Dgl.1 i l * s.1 l k) * (Dgl⁻¹).1 k j := fun i j ↦ by
      change (Dgl * (s : GL (Fin 2) F) * Dgl⁻¹).1 i j = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hs00 : s'.1 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have heq : s'.1 0 0 = (uF⁻¹ : Fˣ).val * γ.1 0 0 := by
        rw [hs'_entry 0 0, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [hD_val, hD_inv, hmat_s, hd_inv, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, add_zero, zero_mul, one_mul, zero_add]
        calc εF * ((uF⁻¹ : Fˣ).val * γ.1 0 0) * εFinv
            = (εF * εFinv) * ((uF⁻¹ : Fˣ).val * γ.1 0 0) := by ring
          _ = (uF⁻¹ : Fˣ).val * γ.1 0 0 := by rw [hε_mul, one_mul]
      rw [heq]; simpa using FractionalIdeal.mul_mem_mul huinv_int h00
    have hs01 : s'.1 0 1 ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
      have heq : s'.1 0 1 = εF * ((uF⁻¹ : Fˣ).val * γ.1 0 1) := by
        rw [hs'_entry 0 1, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [hD_val, hD_inv, hmat_s, hd_inv]
      rw [heq]
      have h1 : (uF⁻¹ : Fˣ).val * γ.1 0 1 ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
        simpa using FractionalIdeal.mul_mem_mul huinv_int h01
      simpa using FractionalIdeal.mul_mem_mul hε_int h1
    have hs10 : s'.1 1 0 ∈ ((periodIdeal P cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
      have heq : s'.1 1 0 = εFinv * γ.1 1 0 := by
        rw [hs'_entry 1 0, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [hD_val, hD_inv, hmat_s, hd_inv, mul_comm]
      rw [heq]
      have h10' : γ.1 1 0 ∈ ((periodIdeal P cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
        have hm := mul_le_mul_right (FractionalIdeal.coeIdeal_le_one (I := (1 : (Ideal (𝓞 F))⁰).1))
          ((periodIdeal P cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) h10
        simpa using hm
      simpa using FractionalIdeal.mul_mem_mul hεinv_int h10'
    have hs11 : s'.1 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have heq : s'.1 1 1 = γ.1 1 1 := by
        rw [hs'_entry 1 1, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [hD_val, hD_inv, hmat_s, hd_inv]
      rw [heq]; exact h11
    refine weilFinite_stabilize_L_adelic D (P.t cl) (diagEmbSL s') ?_ ?_ ?_ ?_
    · simpa [diagEmbSL, algebraMap_mem_integralAdeles_iff, FractionalIdeal.mem_one_iff] using hs00
    · simpa [diagEmbSL, algebraMap_mem_finiteAdelicIdeal_iff, periodIdeal,
        TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, mul_comm] using hs01
    · simpa [diagEmbSL, algebraMap_mem_finiteAdelicIdeal_iff, periodIdeal,
        TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, mul_comm] using hs10
    · simpa [diagEmbSL, algebraMap_mem_integralAdeles_iff, FractionalIdeal.mem_one_iff] using hs11
  have hrel : diagGLF (toFUnit ε) 1 * γ = (s' : GL (Fin 2) F) * Dgl := by
    rw [hs'GL_eq]; simp [s'GL, hsGL_eq, sGL, Dgl, d, uF, εu, diagGLF_toFUnit_mul, mul_assoc]
  rw [thetaTwist, ← slash_mul (m : ℤ) (diag_toFUnit_mem_GL2Plus ε) hγGL, hrel,
    slash_mul (m : ℤ) hs'_mem hD_mem, thetaComponent,
    slash_m_thetaAdelic D (L_adelic_indicator_mem_TestFn D (P.t cl)) s', hstab]
  rfl

end ThetaTwist

end Lib.HilbertModularForms.Silliman.ThetaGeneric
