module

public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section CentralizerAndFiniteness
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

def twistedCentralizer {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField w)) : Subgroup (GL (Fin 2) (New.LocField w)) where
  carrier := {g | g * γ * (Matrix.GeneralLinearGroup.map
      (New.locMap (quadExtGalAut F d).toRingHom hwσ) g)⁻¹ = γ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    change (a * b) * γ * (σ_loc (a * b))⁻¹ = γ
    calc (a * b) * γ * (σ_loc (a * b))⁻¹ = a * (b * γ * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by
          rw [map_mul, mul_inv_rev]; group
      _ = a * γ * (σ_loc a)⁻¹ := by rw [hb]
      _ = γ := ha
  inv_mem' {a} ha := by
    let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    change a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = γ
    calc a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = a⁻¹ * (a * γ * (σ_loc a)⁻¹) * σ_loc a := by rw [map_inv, inv_inv, ha]
      _ = γ := by group

lemma gl_map_gal_sq {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (g : GL (Fin 2) (New.LocField w)) :
    Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
      (Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) g) = g := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  change New.locMap (quadExtGalAut F d).toRingHom hwσ
    (New.locMap (quadExtGalAut F d).toRingHom hwσ (g.1 i j)) = g.1 i j
  exact locMap_gal_sq hσ w hwσ (g.1 i j)

lemma gl_map_gal_comp_incl {d : ℕ}
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (h : GL (Fin 2) (New.LocField (w.below F))) :
    Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
      (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) h) =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) h := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  change New.locMap (quadExtGalAut F d).toRingHom hwσ
    (New.locMap (algebraMap F (quadExtField F d)) rfl (h.1 i j)) =
    New.locMap (algebraMap F (quadExtField F d)) rfl (h.1 i j)
  exact locMap_gal_comp_incl w hwσ (h.1 i j)

lemma γ_mul_incl_eq {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) :
    γ * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ * γ := by
  let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
  let ι_loc : GL (Fin 2) (New.LocField (w.below F)) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
  have hrev : ι_loc δ = σ_loc γ * γ := by
    have h1 := congrArg σ_loc hnorm
    rw [map_mul, gl_map_gal_comp_incl w hwσ δ, gl_map_gal_sq hσ w hwσ γ] at h1
    exact h1
  calc γ * ι_loc δ = γ * (σ_loc γ * γ) := by rw [hrev]
    _ = (γ * σ_loc γ) * γ := by group
    _ = ι_loc δ * γ := by rw [← hnorm]

lemma mat_reg_linear_indep {K : Type*} [Field K] [CharZero K]
    {M : Matrix (Fin 2) (Fin 2) K} (hreg : M.trace ^ 2 ≠ 4 * M.det)
    {a b : K} (h : a • (1 : Matrix (Fin 2) (Fin 2) K) + b • M = 0) :
    a = 0 ∧ b = 0 := by
  have h00 : a + b * M 0 0 = 0 := by simpa using congrFun (congrFun h 0) 0
  have h01 : b * M 0 1 = 0 := by simpa using congrFun (congrFun h 0) 1
  have h10 : b * M 1 0 = 0 := by simpa using congrFun (congrFun h 1) 0
  have h11 : a + b * M 1 1 = 0 := by simpa using congrFun (congrFun h 1) 1
  have hb0 : b = 0 := by
    by_contra hb
    have hm01 : M 0 1 = 0 := (mul_eq_zero.mp h01).resolve_left hb
    have hm10 : M 1 0 = 0 := (mul_eq_zero.mp h10).resolve_left hb
    have hm00 : M 0 0 = M 1 1 := by
      have hd : b * (M 0 0 - M 1 1) = 0 := by linear_combination h00 - h11
      exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hb)
    apply hreg
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, hm01, hm10, hm00]
    ring
  rw [hb0, zero_mul, add_zero] at h00
  exact ⟨h00, hb0⟩

lemma mat_comm_reg {K : Type*} [Field K] [CharZero K]
    {M : Matrix (Fin 2) (Fin 2) K} (hreg : M.trace ^ 2 ≠ 4 * M.det)
    {A : Matrix (Fin 2) (Fin 2) K} (hcomm : A * M = M * A) :
    ∃ a b : K, A = a • (1 : Matrix (Fin 2) (Fin 2) K) + b • M := by
  have hcheck : ∀ {a b : K} (B : Matrix (Fin 2) (Fin 2) K),
      B = A - (a • 1 + b • M) → B * M = M * B := fun {a b} B hB ↦ by
    rw [hB, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcomm]
  by_cases h10 : M 1 0 ≠ 0
  · let b : K := A 1 0 / M 1 0
    let a : K := A 0 0 - b * M 0 0
    let B : Matrix (Fin 2) (Fin 2) K := A - (a • 1 + b • M)
    have hBc := hcheck B rfl
    have hb00 : B 0 0 = 0 := by simp [B, a]
    have hb10 : B 1 0 = 0 := by simp [B, b, h10]
    have h00_eq := congrFun (congrFun hBc 0) 0
    have h10_eq := congrFun (congrFun hBc 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hb00, hb10, zero_mul, mul_zero,
      zero_add, add_zero] at h00_eq h10_eq
    have hb01 : B 0 1 = 0 := (mul_eq_zero.mp h00_eq).resolve_right h10
    have hb11 : B 1 1 = 0 := (mul_eq_zero.mp h10_eq).resolve_right h10
    refine ⟨a, b, sub_eq_zero.mp (Matrix.ext fun i j ↦ ?_)⟩
    fin_cases i <;> fin_cases j
    · exact hb00
    · exact hb01
    · exact hb10
    · exact hb11
  · by_cases h01 : M 0 1 ≠ 0
    · let b : K := A 0 1 / M 0 1
      let a : K := A 0 0 - b * M 0 0
      let B : Matrix (Fin 2) (Fin 2) K := A - (a • 1 + b • M)
      have hBc := hcheck B rfl
      have hb00 : B 0 0 = 0 := by simp [B, a]
      have hb01 : B 0 1 = 0 := by simp [B, b, h01]
      have h00_eq := congrFun (congrFun hBc 0) 0
      have h01_eq := congrFun (congrFun hBc 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hb00, hb01, zero_mul, mul_zero,
        zero_add, add_zero] at h00_eq h01_eq
      have hb10 : B 1 0 = 0 := (mul_eq_zero.mp h00_eq.symm).resolve_left h01
      have hb11 : B 1 1 = 0 := (mul_eq_zero.mp h01_eq.symm).resolve_left h01
      refine ⟨a, b, sub_eq_zero.mp (Matrix.ext fun i j ↦ ?_)⟩
      fin_cases i <;> fin_cases j
      · exact hb00
      · exact hb01
      · exact hb10
      · exact hb11
    · push Not at h10 h01
      have hdiff : M 0 0 - M 1 1 ≠ 0 := fun hd ↦ hreg (by
        have hm : M 0 0 = M 1 1 := sub_eq_zero.mp hd
        rw [Matrix.trace_fin_two, Matrix.det_fin_two, h10, h01, hm]; ring)
      let b : K := (A 0 0 - A 1 1) / (M 0 0 - M 1 1)
      let a : K := A 0 0 - b * M 0 0
      let B : Matrix (Fin 2) (Fin 2) K := A - (a • 1 + b • M)
      have hBc := hcheck B rfl
      have hb00 : B 0 0 = 0 := by simp [B, a]
      have hb11 : B 1 1 = 0 := by
        simp only [B, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one, a, b]
        field_simp [hdiff]; ring
      have h01_eq := congrFun (congrFun hBc 0) 1
      have h10_eq := congrFun (congrFun hBc 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hb00, hb11, h10, h01, mul_zero,
        zero_add, add_zero] at h01_eq h10_eq
      have hb01 : B 0 1 = 0 := by
        have hm : B 0 1 * (M 0 0 - M 1 1) = 0 := by linear_combination -h01_eq
        exact (mul_eq_zero.mp hm).resolve_right hdiff
      have hb10 : B 1 0 = 0 := by
        have hm : B 1 0 * (M 0 0 - M 1 1) = 0 := by linear_combination h10_eq
        exact (mul_eq_zero.mp hm).resolve_right hdiff
      refine ⟨a, b, sub_eq_zero.mp (Matrix.ext fun i j ↦ ?_)⟩
      fin_cases i <;> fin_cases j
      · exact hb00
      · exact hb01
      · exact hb10
      · exact hb11

lemma mat_comm_comm {K : Type*} [Field K] [CharZero K]
    {M : Matrix (Fin 2) (Fin 2) K} (hreg : M.trace ^ 2 ≠ 4 * M.det)
    {A B : Matrix (Fin 2) (Fin 2) K} (hA : A * M = M * A) (hB : B * M = M * B) :
    A * B = B * A := by
  obtain ⟨a₁, b₁, rfl⟩ := mat_comm_reg hreg hA
  obtain ⟨a₂, b₂, rfl⟩ := mat_comm_reg hreg hB
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma Z_γ_eq_map_Z_δ {d : ℕ} (hd : 0 < d)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (hd8 : d % 8 = 1)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) :
    twistedCentralizer w hwσ γ =
      (Subgroup.centralizer {δ}).map
        (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)) := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map σ
  have hreg_w : ((ι_loc δ : Matrix (Fin 2) (Fin 2) (New.LocField w))).trace ^ 2 ≠
      4 * ((ι_loc δ).det : New.LocField w) := by
    have htr : ((ι_loc δ : Matrix (Fin 2) (Fin 2) (New.LocField w))).trace =
        ι (δ.1.trace) := by
      simp [ι_loc, Matrix.trace_fin_two, map_add]
    have hdet : ((ι_loc δ).det : New.LocField w) = ι (δ.det : New.LocField v) := by
      simp [ι_loc, Matrix.det_fin_two, map_sub, map_mul]
    rw [htr, hdet, ← map_pow, ← map_ofNat ι 4, ← map_mul]
    intro h0
    exact hreg (ι.injective h0)
  have hγ_comm := γ_mul_incl_eq hσ w hwσ γ δ hnorm
  ext g
  constructor
  · intro hg
    change g * γ * (σ_loc g)⁻¹ = γ at hg
    have hgγ : g * γ = γ * σ_loc g := by
      calc g * γ = (g * γ * (σ_loc g)⁻¹) * σ_loc g := by group
        _ = γ * σ_loc g := by rw [hg]
    have hrev : ι_loc δ = σ_loc γ * γ := by
      have h1 := congrArg σ_loc hnorm
      rw [map_mul, gl_map_gal_comp_incl w hwσ δ, gl_map_gal_sq hσ w hwσ γ] at h1
      exact h1
    have hσg_comm : σ_loc g * σ_loc γ = σ_loc γ * g := by
      have h1 := congrArg σ_loc hgγ
      rw [map_mul, map_mul, gl_map_gal_sq hσ w hwσ g] at h1
      exact h1
    have hg_δ : g * ι_loc δ = ι_loc δ * g := by
      calc g * ι_loc δ = g * (γ * σ_loc γ) := by rw [← hnorm]
        _ = (g * γ) * σ_loc γ := by group
        _ = (γ * σ_loc g) * σ_loc γ := by rw [hgγ]
        _ = γ * (σ_loc g * σ_loc γ) := by group
        _ = γ * (σ_loc γ * g) := by rw [hσg_comm]
        _ = (γ * σ_loc γ) * g := by group
        _ = ι_loc δ * g := by rw [← hnorm]
    have hg_mat : g.1 * (ι_loc δ).1 = (ι_loc δ).1 * g.1 := congrArg Units.val hg_δ
    obtain ⟨a, b, hab⟩ := mat_comm_reg hreg_w hg_mat
    have hγ_g : g * γ = γ * g := by
      apply Units.ext
      change g.1 * γ.1 = γ.1 * g.1
      rw [hab]
      have hγ_mat : γ.1 * (ι_loc δ).1 = (ι_loc δ).1 * γ.1 := congrArg Units.val hγ_comm
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hγ_mat]
    have hσg : σ_loc g = g := by
      have h1 : γ * σ_loc g = γ * g := hgγ.symm.trans hγ_g
      exact mul_left_cancel h1
    have hσg_mat : (σ_loc g).1 = g.1 := congrArg Units.val hσg
    have hlin : (σ a - a) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) +
        (σ b - b) • (ι_loc δ).1 = 0 := by
      have h1 : (σ_loc g).1 = σ a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + σ b • (ι_loc δ).1 := by
        have hσδ : (σ_loc (ι_loc δ)).1 = (ι_loc δ).1 :=
          congrArg Units.val (gl_map_gal_comp_incl w hwσ δ)
        refine Matrix.ext fun i j ↦ ?_
        have hmat := congrFun (congrFun hab i) j
        have hδ_fix : σ ((ι_loc δ).1 i j) = (ι_loc δ).1 i j := congrFun (congrFun hσδ i) j
        change σ (g.1 i j) = (σ a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + σ b • (ι_loc δ).1) i j
        rw [hmat]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          map_add, map_mul, hδ_fix]
        by_cases hi : i = j <;> simp [hi]
      rw [hσg_mat, hab] at h1
      calc (σ a - a) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + (σ b - b) • (ι_loc δ).1
          = (σ a • 1 + σ b • (ι_loc δ).1) - (a • 1 + b • (ι_loc δ).1) := by
              simp [sub_smul]; abel
        _ = 0 := by rw [← h1, sub_self]
    obtain ⟨ha_fix, hb_fix⟩ := mat_reg_linear_indep hreg_w hlin
    obtain ⟨a₀, ha₀⟩ := locMap_fixed_mem_range hd hd8 hσ w hwσ hram (sub_eq_zero.mp ha_fix)
    obtain ⟨b₀, hb₀⟩ := locMap_fixed_mem_range hd hd8 hσ w hwσ hram (sub_eq_zero.mp hb_fix)
    let M₀ : Matrix (Fin 2) (Fin 2) (New.LocField v) := a₀ • 1 + b₀ • δ.1
    have hmap_M₀ : M₀.map ι = g.1 := by
      rw [hab]
      refine Matrix.ext fun i j ↦ ?_
      change ι (M₀ i j) = (a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + b • (ι_loc δ).1) i j
      have hha : ι a₀ = a := ha₀
      have hhb : ι b₀ = b := hb₀
      fin_cases i <;> fin_cases j <;>
        simp [M₀, hha, hhb, ι_loc, Matrix.GeneralLinearGroup.map]
    have hdet_ne : M₀.det ≠ 0 := fun h0 ↦ g.det.ne_zero (by
      have hd_eq : g.1.det = ι M₀.det := by
        rw [← hmap_M₀]
        exact (RingHom.map_det ι M₀).symm
      change g.1.det = 0
      rw [hd_eq, h0, map_zero])
    let h₀ : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.mk'' M₀ (isUnit_iff_ne_zero.mpr hdet_ne)
    refine ⟨h₀, ?_, Units.ext hmap_M₀⟩
    refine Subgroup.mem_centralizer_iff.mpr fun x hx ↦ ?_
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    refine Units.ext (Matrix.ext fun i j ↦ ι.injective ?_)
    have hprod := congrFun (congrFun hg_mat.symm i) j
    change (ι_loc (δ * h₀)).1 i j = (ι_loc (h₀ * δ)).1 i j
    rw [map_mul, map_mul, show ι_loc h₀ = g from Units.ext hmap_M₀]
    exact hprod
  · rintro ⟨h, hh, rfl⟩
    change ι_loc h * γ * (σ_loc (ι_loc h))⁻¹ = γ
    rw [gl_map_gal_comp_incl w hwσ h]
    have hh_comm : h * δ = δ * h := (hh δ rfl).symm
    have hιh_comm : (ι_loc h).1 * (ι_loc δ).1 = (ι_loc δ).1 * (ι_loc h).1 := by
      have h1 := congrArg ι_loc hh_comm
      rw [map_mul, map_mul] at h1
      exact congrArg Units.val h1
    have hγ_comm' : γ.1 * (ι_loc δ).1 = (ι_loc δ).1 * γ.1 := congrArg Units.val hγ_comm
    have hcomm : ι_loc h * γ = γ * ι_loc h :=
      Units.ext (mat_comm_comm hreg_w hιh_comm hγ_comm')
    calc ι_loc h * γ * (ι_loc h)⁻¹ = γ * ι_loc h * (ι_loc h)⁻¹ := by rw [hcomm]
      _ = γ := by group

lemma val_sq_sub_nonsquare_ge {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (h2v : Valued.v (2 : New.LocField u) = 1) {Δ : New.LocField u}
    (hΔ_ne : Δ ≠ 0) (hns : ¬ IsSquare Δ) (y : New.LocField u) :
    Valued.v Δ ≤ Valued.v (y ^ 2 - Δ) := by
  by_contra! hlt
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_sub, Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt
  have hy2_eq : Valued.v (y ^ 2) = Valued.v Δ := by
    have hne : Valued.v Δ ≠ Valued.v (y ^ 2 - Δ) := hlt.ne'
    rw [show y ^ 2 = Δ + (y ^ 2 - Δ) by ring, Valued.v.map_add_of_distinct_val hne]
    exact max_eq_left hlt.le
  have hy2_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy_ne
  have h1v : Valued.v ((y ^ 2 / y ^ 2 : New.LocField u)) = 1 := by simp [hy2_ne]
  have hx_eq : Valued.v ((1 : New.LocField u)) = 1 := Valuation.map_one _
  have hdiff : Valued.v ((1 : New.LocField u) ^ 2 - Δ / y ^ 2) < Valued.v (4 : New.LocField u) := by
    have h4 : (4 : New.LocField u) = 2 ^ 2 := by norm_num
    rw [h4, map_pow, h2v, one_pow, one_pow, show (1 : New.LocField u) - Δ / y ^ 2 =
        (y ^ 2 - Δ) / y ^ 2 by field_simp [hy2_ne], map_div₀, hy2_eq]
    rw [div_eq_mul_inv, ← mul_inv_cancel₀ (Valued.v.zero_iff.not.mpr hΔ_ne)]
    exact mul_lt_mul_of_pos_right hlt (pos_iff_ne_zero.mpr (inv_ne_zero (Valued.v.zero_iff.not.mpr hΔ_ne)))
  obtain ⟨r, hr, -⟩ := hensel_sq_locField u hx_eq hdiff
  exact hns ⟨r * y, by
    calc Δ = (Δ / y ^ 2) * y ^ 2 := by field_simp [hy2_ne]
      _ = r ^ 2 * y ^ 2 := by rw [hr]
      _ = (r * y) * (r * y) := by ring⟩

end CentralizerAndFiniteness

end Lib.HilbertGalois.QBCR
