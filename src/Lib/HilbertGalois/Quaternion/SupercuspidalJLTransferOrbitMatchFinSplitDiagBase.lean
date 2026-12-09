module

public import Lib.Adelic.Adeles.Basic
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchConj
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Explicit diagonalization equivalence for a split centralizer in `GL₂(F_{v₀})`

Provides `glDiag` and `split_torus_diag_data`, giving the continuous isomorphism
`T_loc ≃* Kˣ × Kˣ` for split `γ ∈ GL₂(F_{v₀})`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain NumberField Matrix
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

/-- Diagonal `2×2` matrix in `GL₂(K)`. -/
def sjlGlDiag {K : Type*} [Field K] (u₁ u₂ : Kˣ) : GL (Fin 2) K where
  val := Matrix.diagonal ![u₁.1, u₂.1]
  inv := Matrix.diagonal ![u₁⁻¹.1, u₂⁻¹.1]
  val_inv := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  inv_val := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

/-- Diagonalization data for `T_loc = Z_{γ}` when `γ` has distinct eigenvalues `r₁ ≠ r₂`. -/
theorem split_torus_diag_data (v₀ : New.FinPlace F)
    {γ : GL (Fin 2) (New.LocField v₀)} {r₁ r₂ : New.LocField v₀} (hr12 : r₁ ≠ r₂)
    (htr : Matrix.trace γ.val = r₁ + r₂) (hnrd : (γ.det : New.LocField v₀) = r₁ * r₂) :
    let K := New.LocField v₀
    let T_loc := Subgroup.centralizer ({γ} : Set (GL (Fin 2) K))
    ∃ (diagHom : T_loc →* Kˣ × Kˣ) (diagInv : Kˣ × Kˣ → T_loc),
      Function.Injective diagHom ∧
      (∀ p, diagHom (diagInv p) = p) ∧
      (∀ x, diagInv (diagHom x) = x) ∧
      Continuous diagInv ∧
      (∀ (x : T_loc) {a b : K},
        x.1.val = a • (1 : Matrix (Fin 2) (Fin 2) K) + b • γ.val →
        ((diagHom x).1 : K) = a + b * r₁ ∧ ((diagHom x).2 : K) = a + b * r₂) := by
  intro K T_loc
  have hnc_γ : ¬ ∃ c : K, γ.val = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rintro ⟨c, hc⟩
    have htr' : 2 * c = r₁ + r₂ := by rw [← htr, hc]; simp [Matrix.trace, two_mul]
    have hdet' : c ^ 2 = r₁ * r₂ := by
      rw [← hnrd, Matrix.GeneralLinearGroup.val_det_apply, hc]; simp [sq]
    have h0 : (r₁ - r₂) ^ 2 = 0 := by
      calc (r₁ - r₂) ^ 2 = (r₁ + r₂) ^ 2 - 4 * (r₁ * r₂) := by ring
        _ = (2 * c) ^ 2 - 4 * c ^ 2 := by rw [← htr', ← hdet']
        _ = 0 := by ring
    exact hr12 (sub_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hch : γ.val * γ.val - (r₁ + r₂) • γ.val + (r₁ * r₂) • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
    rw [← htr, ← hnrd, Matrix.GeneralLinearGroup.val_det_apply, mat_sq_eq]; abel
  have hfac : (γ.val - r₁ • (1 : Matrix (Fin 2) (Fin 2) K)) *
      (γ.val - r₂ • (1 : Matrix (Fin 2) (Fin 2) K)) = 0 := by
    calc (γ.val - r₁ • 1) * (γ.val - r₂ • 1)
        = γ.val * γ.val - (r₁ + r₂) • γ.val + (r₁ * r₂) • 1 := by
          rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
            smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, add_smul]; abel
      _ = 0 := hch
  have hfac' : (γ.val - r₂ • (1 : Matrix (Fin 2) (Fin 2) K)) *
      (γ.val - r₁ • (1 : Matrix (Fin 2) (Fin 2) K)) = 0 := by
    calc (γ.val - r₂ • 1) * (γ.val - r₁ • 1)
        = γ.val * γ.val - (r₁ + r₂) • γ.val + (r₁ * r₂) • 1 := by
          rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
            smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, add_smul, mul_comm r₂ r₁]; abel
      _ = 0 := hch
  have hcol1 : ∃ j₁ : Fin 2, (fun i ↦ (γ.val - r₂ • 1) i j₁) ≠ 0 := by
    by_contra! h0; refine hnc_γ ⟨r₂, Matrix.ext fun i j ↦ ?_⟩
    simpa [sub_eq_zero] using congrFun (h0 j) i
  have hcol2 : ∃ j₂ : Fin 2, (fun i ↦ (γ.val - r₁ • 1) i j₂) ≠ 0 := by
    by_contra! h0; refine hnc_γ ⟨r₁, Matrix.ext fun i j ↦ ?_⟩
    simpa [sub_eq_zero] using congrFun (h0 j) i
  obtain ⟨j₁, hv₁_ne⟩ := hcol1; obtain ⟨j₂, hv₂_ne⟩ := hcol2
  let v₁ : Fin 2 → K := fun i ↦ (γ.val - r₂ • 1) i j₁
  let v₂ : Fin 2 → K := fun i ↦ (γ.val - r₁ • 1) i j₂
  have hv₁_eig : γ.val *ᵥ v₁ = r₁ • v₁ := by
    funext i
    have hmul : (γ.val - r₁ • (1 : Matrix (Fin 2) (Fin 2) K)) *ᵥ v₁ = 0 := by
      funext r
      rw [Matrix.mulVec, dotProduct]
      have h := congrFun (congrFun hfac r) j₁
      rwa [Matrix.mul_apply] at h
    have hsub := congrFun hmul i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, Pi.zero_apply, sub_eq_zero] at hsub
    exact hsub
  have hv₂_eig : γ.val *ᵥ v₂ = r₂ • v₂ := by
    funext i
    have hmul : (γ.val - r₂ • (1 : Matrix (Fin 2) (Fin 2) K)) *ᵥ v₂ = 0 := by
      funext r
      rw [Matrix.mulVec, dotProduct]
      have h := congrFun (congrFun hfac' r) j₂
      rwa [Matrix.mul_apply] at h
    have hsub := congrFun hmul i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, Pi.zero_apply, sub_eq_zero] at hsub
    exact hsub
  let P : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if j = 0 then v₁ i else v₂ i
  have hP_det : P.det ≠ 0 := by
    intro h0
    have hd : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 = 0 := by simpa [P, Matrix.det_fin_two] using h0
    have hlin : v₂ 0 • v₁ - v₁ 0 • v₂ = 0 := by
      funext i; fin_cases i
      · simp [smul_eq_mul]; ring
      · simp [smul_eq_mul]; linear_combination -hd
    have hlin2 : v₂ 1 • v₁ - v₁ 1 • v₂ = 0 := by
      funext i; fin_cases i
      · simp [smul_eq_mul]; linear_combination hd
      · simp [smul_eq_mul]; ring
    have hdep : ∃ α : K, v₁ = α • v₂ := by
      by_cases h20 : v₂ 0 = 0
      · have h21 : v₂ 1 ≠ 0 := fun h21 ↦ hv₂_ne (funext fun i ↦ by fin_cases i <;> assumption)
        refine ⟨v₁ 1 / v₂ 1, funext fun i ↦ ?_⟩
        have hi := congrFun hlin2 i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul, sub_eq_zero] at hi
        simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h21]; linear_combination hi
      · refine ⟨v₁ 0 / v₂ 0, funext fun i ↦ ?_⟩
        have hi := congrFun hlin i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul, sub_eq_zero] at hi
        simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h20]; linear_combination hi
    obtain ⟨α, hα⟩ := hdep
    have heig : r₁ • v₁ = r₂ • v₁ := by
      calc r₁ • v₁ = γ.val *ᵥ v₁ := hv₁_eig.symm
        _ = γ.val *ᵥ (α • v₂) := by rw [hα]
        _ = α • (γ.val *ᵥ v₂) := Matrix.mulVec_smul _ _ _
        _ = α • (r₂ • v₂) := by rw [hv₂_eig]
        _ = r₂ • (α • v₂) := smul_comm α r₂ v₂
        _ = r₂ • v₁ := by rw [← hα]
    exact hv₁_ne (funext fun i ↦ by
      have hi := congrFun heig i; simp only [Pi.smul_apply, smul_eq_mul] at hi
      have hz : (r₁ - r₂) * v₁ i = 0 := by linear_combination hi
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hr12))
  let P_GL : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero P hP_det
  have hP_val (M : Matrix (Fin 2) (Fin 2) K) (c₁ c₂ : K)
      (h1 : M *ᵥ v₁ = c₁ • v₁) (h2 : M *ᵥ v₂ = c₂ • v₂) :
      M * P = P * Matrix.diagonal ![c₁, c₂] := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases j
    · have hi := congrFun h1 i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two] at hi
      simp [Matrix.mul_apply, Fin.sum_univ_two, P]
      rw [mul_comm (v₁ i) c₁]; exact hi
    · have hi := congrFun h2 i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two] at hi
      simp [Matrix.mul_apply, Fin.sum_univ_two, P]
      rw [mul_comm (v₂ i) c₂]; exact hi
  have hP_eig (x : T_loc) : ∃ (a b : K) (u₁ u₂ : Kˣ),
      x.1.val = a • 1 + b • γ.val ∧ u₁.1 = a + b * r₁ ∧ u₂.1 = a + b * r₂ ∧
      P_GL⁻¹ * x.1 * P_GL = sjlGlDiag u₁ u₂ := by
    obtain ⟨a, b, hab⟩ := mat_comm_eq_lin_comb hnc_γ
      (congrArg Units.val (Subgroup.mem_centralizer_iff.mp x.2 γ rfl).symm)
    have h1 : x.1.val *ᵥ v₁ = (a + b * r₁) • v₁ := by
      rw [hab, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hv₁_eig, smul_smul, ← add_smul]
    have h2 : x.1.val *ᵥ v₂ = (a + b * r₂) • v₂ := by
      rw [hab, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hv₂_eig, smul_smul, ← add_smul]
    have hmat : (P_GL⁻¹ * x.1 * P_GL).val = Matrix.diagonal ![a + b * r₁, a + b * r₂] := by
      have h_mul : P * (P_GL⁻¹ * x.1 * P_GL).val = x.1.val * P := by
        change P_GL.val * (P_GL⁻¹ * x.1 * P_GL).val = x.1.val * P_GL.val
        rw [← Units.val_mul, ← Units.val_mul, mul_assoc, mul_inv_cancel_left]
      have h_eq := h_mul.trans (hP_val x.1.val _ _ h1 h2)
      calc (P_GL⁻¹ * x.1 * P_GL).val
          = P_GL⁻¹.val * (P_GL.val * (P_GL⁻¹ * x.1 * P_GL).val) := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        _ = P_GL⁻¹.val * (P * Matrix.diagonal ![a + b * r₁, a + b * r₂]) := by rw [← h_eq]; rfl
        _ = Matrix.diagonal ![a + b * r₁, a + b * r₂] := by
            rw [← mul_assoc, show P_GL⁻¹.val * P = 1 from by
              change P_GL⁻¹.val * P_GL.val = 1; rw [← Units.val_mul, inv_mul_cancel, Units.val_one], one_mul]
    have hdet_ne : (a + b * r₁) * (a + b * r₂) ≠ 0 := by
      have h0 : ((P_GL⁻¹ * x.1 * P_GL).det : K) = (a + b * r₁) * (a + b * r₂) := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, hmat, Matrix.det_fin_two]; simp
      rw [← h0]; exact Units.ne_zero _
    exact ⟨a, b, Units.mk0 _ (left_ne_zero_of_mul hdet_ne),
      Units.mk0 _ (right_ne_zero_of_mul hdet_ne), hab, rfl, rfl, Units.ext hmat⟩
  have hγ_diag : ∃ γ₁ γ₂ : Kˣ, P_GL⁻¹ * γ * P_GL = sjlGlDiag γ₁ γ₂ := by
    have hdet_ne : r₁ * r₂ ≠ 0 := by rw [← hnrd]; exact Units.ne_zero _
    refine ⟨Units.mk0 r₁ (left_ne_zero_of_mul hdet_ne),
      Units.mk0 r₂ (right_ne_zero_of_mul hdet_ne), Units.ext ?_⟩
    have h_eq := hP_val γ.val r₁ r₂ hv₁_eig hv₂_eig
    calc (P_GL⁻¹ * γ * P_GL).val = P_GL⁻¹.val * (γ.val * P) := by simp only [Units.val_mul, mul_assoc]; rfl
      _ = P_GL⁻¹.val * (P * Matrix.diagonal ![r₁, r₂]) := by rw [h_eq]
      _ = Matrix.diagonal ![r₁, r₂] := by
          rw [← mul_assoc, show P_GL⁻¹.val * P = 1 from by
            change P_GL⁻¹.val * P_GL.val = 1; rw [← Units.val_mul, inv_mul_cancel, Units.val_one], one_mul]
  obtain ⟨γ₁, γ₂, hγ_d⟩ := hγ_diag
  let diagHom : T_loc →* Kˣ × Kˣ :=
    { toFun x := ((hP_eig x).choose_spec.choose_spec.choose,
        (hP_eig x).choose_spec.choose_spec.choose_spec.choose)
      map_one' := by
        have hx1 := (hP_eig 1).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
        have h1 : sjlGlDiag ((hP_eig 1).choose_spec.choose_spec.choose)
            ((hP_eig 1).choose_spec.choose_spec.choose_spec.choose) = 1 := by rw [← hx1]; simp
        exact Prod.ext
          (Units.ext (by simpa [sjlGlDiag] using congrArg (fun M : GL (Fin 2) K ↦ M.val 0 0) h1))
          (Units.ext (by simpa [sjlGlDiag] using congrArg (fun M : GL (Fin 2) K ↦ M.val 1 1) h1))
      map_mul' x y := by
        have hx := (hP_eig x).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
        have hy := (hP_eig y).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
        have hxy := (hP_eig (x * y)).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
        have hmul : sjlGlDiag ((hP_eig (x * y)).choose_spec.choose_spec.choose)
              ((hP_eig (x * y)).choose_spec.choose_spec.choose_spec.choose) =
            sjlGlDiag ((hP_eig x).choose_spec.choose_spec.choose * (hP_eig y).choose_spec.choose_spec.choose)
              ((hP_eig x).choose_spec.choose_spec.choose_spec.choose *
                (hP_eig y).choose_spec.choose_spec.choose_spec.choose) := by
          calc sjlGlDiag ((hP_eig (x * y)).choose_spec.choose_spec.choose)
                ((hP_eig (x * y)).choose_spec.choose_spec.choose_spec.choose)
              = P_GL⁻¹ * (x * y).1 * P_GL := hxy.symm
            _ = (P_GL⁻¹ * x.1 * P_GL) * (P_GL⁻¹ * y.1 * P_GL) := by
                simp only [Subgroup.coe_mul]; group
            _ = sjlGlDiag ((hP_eig x).choose_spec.choose_spec.choose)
                  ((hP_eig x).choose_spec.choose_spec.choose_spec.choose) *
                sjlGlDiag ((hP_eig y).choose_spec.choose_spec.choose)
                  ((hP_eig y).choose_spec.choose_spec.choose_spec.choose) := congrArg₂ (· * ·) hx hy
            _ = sjlGlDiag _ _ :=
                Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sjlGlDiag])
        exact Prod.ext
          (Units.ext (by simpa [sjlGlDiag] using congrArg (fun M : GL (Fin 2) K ↦ M.val 0 0) hmul))
          (Units.ext (by simpa [sjlGlDiag] using congrArg (fun M : GL (Fin 2) K ↦ M.val 1 1) hmul)) }
  have hdiag_inj : Function.Injective diagHom := fun x y hxy ↦ by
    have hx := (hP_eig x).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
    have hy := (hP_eig y).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
    have hu : (hP_eig x).choose_spec.choose_spec.choose = (hP_eig y).choose_spec.choose_spec.choose :=
      congrArg Prod.fst hxy
    have hv : (hP_eig x).choose_spec.choose_spec.choose_spec.choose =
        (hP_eig y).choose_spec.choose_spec.choose_spec.choose := congrArg Prod.snd hxy
    have hconj_eq : P_GL⁻¹ * x.1 * P_GL = P_GL⁻¹ * y.1 * P_GL :=
      hx.trans ((congrArg₂ sjlGlDiag hu hv).trans hy.symm)
    exact Subtype.ext <| calc x.1 = P_GL * (P_GL⁻¹ * x.1 * P_GL) * P_GL⁻¹ := by group
      _ = P_GL * (P_GL⁻¹ * y.1 * P_GL) * P_GL⁻¹ := by rw [hconj_eq]
      _ = y.1 := by group
  let diagInv : Kˣ × Kˣ → T_loc := fun p ↦ ⟨P_GL * sjlGlDiag p.1 p.2 * P_GL⁻¹,
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]
      have hcomm : sjlGlDiag p.1 p.2 * sjlGlDiag γ₁ γ₂ = sjlGlDiag γ₁ γ₂ * sjlGlDiag p.1 p.2 :=
        Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sjlGlDiag, mul_comm])
      calc γ * (P_GL * sjlGlDiag p.1 p.2 * P_GL⁻¹)
          = P_GL * (sjlGlDiag γ₁ γ₂ * sjlGlDiag p.1 p.2) * P_GL⁻¹ := by rw [← hγ_d]; group
        _ = (P_GL * sjlGlDiag p.1 p.2 * P_GL⁻¹) * γ := by rw [← hcomm, ← hγ_d]; group⟩
  have hdiag_inv_l (p : Kˣ × Kˣ) : diagHom (diagInv p) = p := by
    have hx := (hP_eig (diagInv p)).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
    have h1 : sjlGlDiag (diagHom (diagInv p)).1 (diagHom (diagInv p)).2 = sjlGlDiag p.1 p.2 :=
      hx.symm.trans (by change P_GL⁻¹ * (P_GL * sjlGlDiag p.1 p.2 * P_GL⁻¹) * P_GL = _; group)
    exact Prod.ext
      (Units.ext (by simpa [sjlGlDiag] using congrArg (fun M : GL (Fin 2) K ↦ M.val 0 0) h1))
      (Units.ext (by simpa [sjlGlDiag] using congrArg (fun M : GL (Fin 2) K ↦ M.val 1 1) h1))
  have hdiag_inv_r (x : T_loc) : diagInv (diagHom x) = x := hdiag_inj (hdiag_inv_l (diagHom x))
  have hdiagInv_cont : Continuous diagInv := by
    refine Continuous.subtype_mk ?_ _
    have hgl_cont : Continuous (fun p : Kˣ × Kˣ ↦ sjlGlDiag p.1 p.2) := by
      rw [Units.continuous_iff]
      refine ⟨continuous_matrix fun i j ↦ ?_, continuous_matrix fun i j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;>
          first | exact continuous_const | exact (Units.continuous_val.comp continuous_fst) |
            exact (Units.continuous_val.comp continuous_snd)
      · fin_cases i <;> fin_cases j <;>
          first | exact continuous_const |
            exact (Units.continuous_val.comp (continuous_inv.comp continuous_fst)) |
            exact (Units.continuous_val.comp (continuous_inv.comp continuous_snd))
    exact (continuous_const.mul hgl_cont).mul continuous_const
  refine ⟨diagHom, diagInv, hdiag_inj, hdiag_inv_l, hdiag_inv_r, hdiagInv_cont, fun x {a b} hab ↦ ?_⟩
  let a' := (hP_eig x).choose; let b' := (hP_eig x).choose_spec.choose
  obtain ⟨hab', hu1, hu2, _⟩ := (hP_eig x).choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨ha, hb⟩ := mat_lin_comb_unique hnc_γ (hab'.symm.trans hab)
  subst ha hb; exact ⟨hu1, hu2⟩

end Lib.HilbertGalois.SJL
