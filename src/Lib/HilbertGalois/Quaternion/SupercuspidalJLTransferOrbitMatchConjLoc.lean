module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchConj
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Local centralizer topological `MulEquiv` between `GL₂(F_{v₀})` and `D_{v₀, v₀}ˣ`

Provides:
- `localCentralizerIso`: `Subgroup.centralizer {γ} ≃* Subgroup.centralizer {δ}`,
- `localCentralizerIso_apply_lin`,
- `isHomeomorph_localCentralizerIso`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

/-- Canonical `MulEquiv` between local centralizers `Z_γ ≤ GL₂(F_{v₀})` and `Z_{δ} ≤ D_{v₀, v₀}ˣ`. -/
def localCentralizerIso {D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {γ : GL (Fin 2) (New.LocField v₀)} {δ : (D_v₀.atFinPlace v₀)ˣ}
    (hnc_γ : ¬ ∃ c : New.LocField v₀, γ.val = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)))
    (hnc_δ : δ.val.imI ≠ 0 ∨ δ.val.imJ ≠ 0 ∨ δ.val.imK ≠ 0)
    (htr : Matrix.trace γ.val = quatTrd δ.val) (hnrd : (γ.det : New.LocField v₀) = quatNrd δ.val) :
    Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))) ≃*
      Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ) := by
  have ha : algebraMap F (New.LocField v₀) D_v₀.a ≠ 0 := (map_ne_zero _).mpr D_v₀.ha
  have hb : algebraMap F (New.LocField v₀) D_v₀.b ≠ 0 := (map_ne_zero _).mpr D_v₀.hb
  have hmul_m (a₁ b₁ a₂ b₂ : New.LocField v₀) :
      (a₁ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) + b₁ • γ.val) * (a₂ • 1 + b₂ • γ.val) =
        (a₁ * a₂ - b₁ * b₂ * (γ.det : New.LocField v₀)) • 1 +
        (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * Matrix.trace γ.val) • γ.val := by
    have hsq : γ.val * γ.val = Matrix.trace γ.val • γ.val - (γ.det : New.LocField v₀) • 1 := mat_sq_eq γ.val
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one,
      hsq, smul_sub, smul_smul]
    module
  have hmul_q (a₁ b₁ a₂ b₂ : New.LocField v₀) :
      (a₁ • (1 : D_v₀.atFinPlace v₀) + b₁ • δ.val) * (a₂ • 1 + b₂ • δ.val) =
        (a₁ * a₂ - b₁ * b₂ * quatNrd δ.val) • 1 +
        (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * quatTrd δ.val) • δ.val := by
    have hsq : δ.val * δ.val = quatTrd δ.val • δ.val - quatNrd δ.val • (1 : D_v₀.atFinPlace v₀) := quat_sq_eq δ.val
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one,
      hsq, smul_sub, smul_smul]
    module
  let toF (x : Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀)))) :
      Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ) :=
    let hx := mat_comm_eq_lin_comb hnc_γ (congrArg Units.val (Subgroup.mem_centralizer_iff.mp x.2 γ rfl).symm)
    let hxi := mat_comm_eq_lin_comb hnc_γ (congrArg Units.val
      (Subgroup.mem_centralizer_iff.mp ((Subgroup.centralizer _).inv_mem x.2) γ rfl).symm)
    let a := hx.choose; let b := hx.choose_spec.choose
    let c := hxi.choose; let d := hxi.choose_spec.choose
    have h1 : a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) + b • γ.val = x.1.val :=
      hx.choose_spec.choose_spec.symm
    have h2 : c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) + d • γ.val = x.1.inv :=
      hxi.choose_spec.choose_spec.symm
    have h12 : a * c - b * d * (γ.det : New.LocField v₀) = 1 ∧ a * d + b * c + b * d * Matrix.trace γ.val = 0 :=
      mat_lin_comb_unique hnc_γ (by rw [← hmul_m, h1, h2, x.1.val_inv, one_smul, zero_smul, add_zero])
    have h21 : c * a - d * b * (γ.det : New.LocField v₀) = 1 ∧ c * b + d * a + d * b * Matrix.trace γ.val = 0 :=
      mat_lin_comb_unique hnc_γ (by rw [← hmul_m, h2, h1, x.1.inv_val, one_smul, zero_smul, add_zero])
    ⟨⟨a • 1 + b • δ.val, c • 1 + d • δ.val,
      by rw [hmul_q, ← htr, ← hnrd, h12.1, h12.2, one_smul, zero_smul, add_zero],
      by rw [hmul_q, ← htr, ← hnrd, h21.1, h21.2, one_smul, zero_smul, add_zero]⟩,
     Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
       rw [Set.mem_singleton_iff.mp hg]; exact Units.ext (by
         simp only [Units.val_mul, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one])⟩
  let invF (y : Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ)) :
      Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))) :=
    let hy := quat_comm_eq_lin_comb ha hb hnc_δ (congrArg Units.val (Subgroup.mem_centralizer_iff.mp y.2 δ rfl).symm)
    let hyi := quat_comm_eq_lin_comb ha hb hnc_δ (congrArg Units.val
      (Subgroup.mem_centralizer_iff.mp ((Subgroup.centralizer _).inv_mem y.2) δ rfl).symm)
    let a := hy.choose; let b := hy.choose_spec.choose
    let c := hyi.choose; let d := hyi.choose_spec.choose
    have h1 : a • (1 : D_v₀.atFinPlace v₀) + b • δ.val = y.1.val := hy.choose_spec.choose_spec.symm
    have h2 : c • (1 : D_v₀.atFinPlace v₀) + d • δ.val = y.1.inv := hyi.choose_spec.choose_spec.symm
    have h12 : a * c - b * d * quatNrd δ.val = 1 ∧ a * d + b * c + b * d * quatTrd δ.val = 0 :=
      quat_lin_comb_unique hnc_δ (by rw [← hmul_q, h1, h2, y.1.val_inv, one_smul, zero_smul, add_zero])
    have h21 : c * a - d * b * quatNrd δ.val = 1 ∧ c * b + d * a + d * b * quatTrd δ.val = 0 :=
      quat_lin_comb_unique hnc_δ (by rw [← hmul_q, h2, h1, y.1.inv_val, one_smul, zero_smul, add_zero])
    ⟨⟨a • 1 + b • γ.val, c • 1 + d • γ.val,
      by rw [hmul_m, htr, hnrd, h12.1, h12.2, one_smul, zero_smul, add_zero],
      by rw [hmul_m, htr, hnrd, h21.1, h21.2, one_smul, zero_smul, add_zero]⟩,
     Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
       rw [Set.mem_singleton_iff.mp hg]; exact Units.ext (by
         simp only [Units.val_mul, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one])⟩
  have hto_val (x : Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))))
      {a b : New.LocField v₀} (h : x.1.val = a • 1 + b • γ.val) :
      (toF x).1.val = a • 1 + b • δ.val := by
    let hx := mat_comm_eq_lin_comb hnc_γ (congrArg Units.val (Subgroup.mem_centralizer_iff.mp x.2 γ rfl).symm)
    obtain ⟨ha', hb'⟩ := mat_lin_comb_unique hnc_γ (hx.choose_spec.choose_spec.symm.trans h)
    change hx.choose • 1 + hx.choose_spec.choose • δ.val = a • 1 + b • δ.val
    rw [hb', ha']
  have hinv_val (y : Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ))
      {a b : New.LocField v₀} (h : y.1.val = a • 1 + b • δ.val) :
      (invF y).1.val = a • 1 + b • γ.val := by
    let hy := quat_comm_eq_lin_comb ha hb hnc_δ (congrArg Units.val (Subgroup.mem_centralizer_iff.mp y.2 δ rfl).symm)
    obtain ⟨ha', hb'⟩ := quat_lin_comb_unique hnc_δ (hy.choose_spec.choose_spec.symm.trans h)
    change hy.choose • 1 + hy.choose_spec.choose • γ.val = a • 1 + b • γ.val
    rw [hb', ha']
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun x ↦ Subtype.ext <| Units.ext <| by
        obtain ⟨a, b, hab⟩ := mat_comm_eq_lin_comb hnc_γ
          (congrArg Units.val (Subgroup.mem_centralizer_iff.mp x.2 γ rfl).symm)
        rw [hinv_val _ (hto_val x hab), hab]
      right_inv := fun y ↦ Subtype.ext <| Units.ext <| by
        obtain ⟨a, b, hab⟩ := quat_comm_eq_lin_comb ha hb hnc_δ
          (congrArg Units.val (Subgroup.mem_centralizer_iff.mp y.2 δ rfl).symm)
        rw [hto_val _ (hinv_val y hab), hab]
      map_mul' := fun x₁ x₂ ↦ Subtype.ext <| Units.ext <| by
        obtain ⟨a₁, b₁, hx₁⟩ := mat_comm_eq_lin_comb hnc_γ
          (congrArg Units.val (Subgroup.mem_centralizer_iff.mp x₁.2 γ rfl).symm)
        obtain ⟨a₂, b₂, hx₂⟩ := mat_comm_eq_lin_comb hnc_γ
          (congrArg Units.val (Subgroup.mem_centralizer_iff.mp x₂.2 γ rfl).symm)
        have h12 : (x₁ * x₂).1.val = (a₁ * a₂ - b₁ * b₂ * (γ.det : New.LocField v₀)) • 1 +
            (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * Matrix.trace γ.val) • γ.val := by
          change x₁.1.val * x₂.1.val = _; rw [hx₁, hx₂, hmul_m]
        rw [hto_val (x₁ * x₂) h12]
        change _ = (toF x₁).1.val * (toF x₂).1.val
        rw [hto_val x₁ hx₁, hto_val x₂ hx₂, hmul_q, htr, hnrd] }

lemma localCentralizerIso_apply_lin {D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {γ : GL (Fin 2) (New.LocField v₀)} {δ : (D_v₀.atFinPlace v₀)ˣ}
    (hnc_γ : ¬ ∃ c : New.LocField v₀, γ.val = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)))
    (hnc_δ : δ.val.imI ≠ 0 ∨ δ.val.imJ ≠ 0 ∨ δ.val.imK ≠ 0)
    (htr : Matrix.trace γ.val = quatTrd δ.val) (hnrd : (γ.det : New.LocField v₀) = quatNrd δ.val)
    (x : Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))))
    {a b : New.LocField v₀} (h : x.1.val = a • 1 + b • γ.val) :
    (localCentralizerIso hnc_γ hnc_δ htr hnrd x).1.val = a • 1 + b • δ.val := by
  let hx := mat_comm_eq_lin_comb hnc_γ (congrArg Units.val (Subgroup.mem_centralizer_iff.mp x.2 γ rfl).symm)
  obtain ⟨ha', hb'⟩ := mat_lin_comb_unique hnc_γ (hx.choose_spec.choose_spec.symm.trans h)
  change hx.choose • 1 + hx.choose_spec.choose • δ.val = a • 1 + b • δ.val
  rw [hb', ha']

private lemma isHomeomorph_of_lin_mulEquiv {D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {γ : GL (Fin 2) (New.LocField v₀)} {δ : (D_v₀.atFinPlace v₀)ˣ}
    (hnc_γ : ¬ ∃ c : New.LocField v₀, γ.val = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)))
    (hnc_δ : δ.val.imI ≠ 0 ∨ δ.val.imJ ≠ 0 ∨ δ.val.imK ≠ 0)
    (e : Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))) ≃*
      Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ))
    (he_lin : ∀ (x : Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))))
      {a b : New.LocField v₀}, x.1.val = a • 1 + b • γ.val → (e x).1.val = a • 1 + b • δ.val) :
    let _ : TopologicalSpace (D_v₀.atFinPlace v₀) := instTopologicalSpaceQuat
    IsHomeomorph e := by
  intro _
  have hcont_lin_q {X : Type} [TopologicalSpace X] (fa fb : X → New.LocField v₀)
      (hfa : Continuous fa) (hfb : Continuous fb) :
      Continuous fun x : X ↦ fa x • (1 : D_v₀.atFinPlace v₀) + fb x • δ.val := by
    rw [continuous_induced_rng]
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous fun x ↦ fa x * 1 + fb x * δ.val.re
      exact (hfa.mul continuous_const).add (hfb.mul continuous_const)
    · change Continuous fun x ↦ fa x * 0 + fb x * δ.val.imI
      exact (hfa.mul continuous_const).add (hfb.mul continuous_const)
    · change Continuous fun x ↦ fa x * 0 + fb x * δ.val.imJ
      exact (hfa.mul continuous_const).add (hfb.mul continuous_const)
    · change Continuous fun x ↦ fa x * 0 + fb x * δ.val.imK
      exact (hfa.mul continuous_const).add (hfb.mul continuous_const)
  have hcont_lin_m {X : Type} [TopologicalSpace X] (fa fb : X → New.LocField v₀)
      (hfa : Continuous fa) (hfb : Continuous fb) :
      Continuous fun x : X ↦ fa x • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) + fb x • γ.val := by
    refine continuous_matrix fun i j ↦ ?_
    change Continuous fun x ↦ fa x * (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) i j + fb x * γ.val i j
    exact (hfa.mul continuous_const).add (hfb.mul continuous_const)
  have hto_val : Continuous fun x : Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))) ↦
      (e x).1.val := by
    have hcoeff : ∃ (fa fb : Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))) → New.LocField v₀),
        Continuous fa ∧ Continuous fb ∧ ∀ x, x.1.val = fa x • 1 + fb x • γ.val := by
      have hmat (i j : Fin 2) : Continuous fun x : Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))) ↦
          x.1.val i j := by
        have hv : Continuous fun x : Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))) ↦ x.1.val :=
          Units.continuous_val.comp (continuous_induced_dom (f := Subtype.val))
        exact (continuous_apply j).comp ((continuous_apply i).comp hv)
      by_cases h01 : γ.val 0 1 ≠ 0
      · refine ⟨fun x ↦ x.1.val 0 0 - (x.1.val 0 1 * (γ.val 0 1)⁻¹) * γ.val 0 0,
          fun x ↦ x.1.val 0 1 * (γ.val 0 1)⁻¹,
          (hmat 0 0).sub (((hmat 0 1).mul continuous_const).mul continuous_const),
          (hmat 0 1).mul continuous_const, fun x ↦ ?_⟩
        obtain ⟨a, b, hab⟩ := mat_comm_eq_lin_comb hnc_γ
          (congrArg Units.val (Subgroup.mem_centralizer_iff.mp x.2 γ rfl).symm)
        have hb' : b = x.1.val 0 1 * (γ.val 0 1)⁻¹ := by
          have h := congrFun (congrFun hab 0) 1
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            smul_eq_mul, mul_zero, zero_add] at h
          rw [h, mul_inv_cancel_right₀ h01]
        have ha' : a = x.1.val 0 0 - b * γ.val 0 0 := by
          have h := congrFun (congrFun hab 0) 0
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
          exact eq_sub_of_add_eq h.symm
        rw [hab, ha', hb']
      · push Not at h01
        by_cases h10 : γ.val 1 0 ≠ 0
        · refine ⟨fun x ↦ x.1.val 0 0 - (x.1.val 1 0 * (γ.val 1 0)⁻¹) * γ.val 0 0,
            fun x ↦ x.1.val 1 0 * (γ.val 1 0)⁻¹,
            (hmat 0 0).sub (((hmat 1 0).mul continuous_const).mul continuous_const),
            (hmat 1 0).mul continuous_const, fun x ↦ ?_⟩
          obtain ⟨a, b, hab⟩ := mat_comm_eq_lin_comb hnc_γ
            (congrArg Units.val (Subgroup.mem_centralizer_iff.mp x.2 γ rfl).symm)
          have hb' : b = x.1.val 1 0 * (γ.val 1 0)⁻¹ := by
            have h := congrFun (congrFun hab 1) 0
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
              smul_eq_mul, mul_zero, zero_add] at h
            rw [h, mul_inv_cancel_right₀ h10]
          have ha' : a = x.1.val 0 0 - b * γ.val 0 0 := by
            have h := congrFun (congrFun hab 0) 0
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
            exact eq_sub_of_add_eq h.symm
          rw [hab, ha', hb']
        · push Not at h10
          have hsub : γ.val 0 0 - γ.val 1 1 ≠ 0 := sub_ne_zero.mpr fun heq ↦
            hnc_γ ⟨γ.val 0 0, Matrix.ext fun i j ↦ by
              fin_cases i <;> fin_cases j <;>
                simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one, mul_zero,
                  Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, h01, h10, heq]⟩
          refine ⟨fun x ↦ x.1.val 0 0 - ((x.1.val 0 0 - x.1.val 1 1) * (γ.val 0 0 - γ.val 1 1)⁻¹) * γ.val 0 0,
            fun x ↦ (x.1.val 0 0 - x.1.val 1 1) * (γ.val 0 0 - γ.val 1 1)⁻¹,
            (hmat 0 0).sub ((((hmat 0 0).sub (hmat 1 1)).mul continuous_const).mul continuous_const),
            ((hmat 0 0).sub (hmat 1 1)).mul continuous_const, fun x ↦ ?_⟩
          obtain ⟨a, b, hab⟩ := mat_comm_eq_lin_comb hnc_γ
            (congrArg Units.val (Subgroup.mem_centralizer_iff.mp x.2 γ rfl).symm)
          have hb' : b = (x.1.val 0 0 - x.1.val 1 1) * (γ.val 0 0 - γ.val 1 1)⁻¹ := by
            have h0 := congrFun (congrFun hab 0) 0; have h1 := congrFun (congrFun hab 1) 1
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0 h1
            rw [h0, h1, add_sub_add_left_eq_sub, ← mul_sub, mul_inv_cancel_right₀ hsub]
          have ha' : a = x.1.val 0 0 - b * γ.val 0 0 := by
            have h := congrFun (congrFun hab 0) 0
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
            exact eq_sub_of_add_eq h.symm
          rw [hab, ha', hb']
    obtain ⟨fa, fb, hfa, hfb, hfab⟩ := hcoeff
    have heq : (fun x ↦ (e x).1.val) = fun x ↦ fa x • (1 : D_v₀.atFinPlace v₀) + fb x • δ.val :=
      funext fun x ↦ he_lin x (hfab x)
    rw [heq]; exact hcont_lin_q fa fb hfa hfb
  have hinv_val : Continuous fun y : Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ) ↦
      (e.symm y).1.val := by
    have ha_ne : algebraMap F (New.LocField v₀) D_v₀.a ≠ 0 := (map_ne_zero _).mpr D_v₀.ha
    have hb_ne : algebraMap F (New.LocField v₀) D_v₀.b ≠ 0 := (map_ne_zero _).mpr D_v₀.hb
    have htp : Continuous fun y : Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ) ↦
        QuaternionAlgebra.equivTuple (algebraMap F (New.LocField v₀) D_v₀.a) 0
          (algebraMap F (New.LocField v₀) D_v₀.b) y.1.val :=
      continuous_induced_dom.comp (Units.continuous_val.comp (continuous_induced_dom (f := Subtype.val)))
    have hre : Continuous fun y : Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ) ↦ y.1.val.re :=
      (continuous_apply 0).comp htp
    have himI : Continuous fun y : Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ) ↦ y.1.val.imI :=
      (continuous_apply 1).comp htp
    have himJ : Continuous fun y : Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ) ↦ y.1.val.imJ :=
      (continuous_apply 2).comp htp
    have himK : Continuous fun y : Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ) ↦ y.1.val.imK :=
      (continuous_apply 3).comp htp
    have hcoeff : ∃ (fa fb : Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ) → New.LocField v₀),
        Continuous fa ∧ Continuous fb ∧ ∀ y, y.1.val = fa y • 1 + fb y • δ.val := by
      rcases hnc_δ with hi | hj | hk
      · refine ⟨fun y ↦ y.1.val.re - (y.1.val.imI * (δ.val.imI)⁻¹) * δ.val.re,
          fun y ↦ y.1.val.imI * (δ.val.imI)⁻¹,
          hre.sub ((himI.mul continuous_const).mul continuous_const),
          himI.mul continuous_const, fun y ↦ ?_⟩
        obtain ⟨a, b, hab⟩ := quat_comm_eq_lin_comb ha_ne hb_ne (Or.inl hi)
          (congrArg Units.val (Subgroup.mem_centralizer_iff.mp y.2 δ rfl).symm)
        have hb' : b = y.1.val.imI * (δ.val.imI)⁻¹ := by
          have h := congrArg QuaternionAlgebra.imI hab
          change y.1.val.imI = a * 0 + b * δ.val.imI at h
          rw [mul_zero, zero_add] at h; rw [h, mul_inv_cancel_right₀ hi]
        have ha' : a = y.1.val.re - b * δ.val.re := by
          have h := congrArg QuaternionAlgebra.re hab
          change y.1.val.re = a * 1 + b * δ.val.re at h
          rw [mul_one] at h; exact eq_sub_of_add_eq h.symm
        rw [hab, ha', hb']
      · refine ⟨fun y ↦ y.1.val.re - (y.1.val.imJ * (δ.val.imJ)⁻¹) * δ.val.re,
          fun y ↦ y.1.val.imJ * (δ.val.imJ)⁻¹,
          hre.sub ((himJ.mul continuous_const).mul continuous_const),
          himJ.mul continuous_const, fun y ↦ ?_⟩
        obtain ⟨a, b, hab⟩ := quat_comm_eq_lin_comb ha_ne hb_ne (Or.inr (Or.inl hj))
          (congrArg Units.val (Subgroup.mem_centralizer_iff.mp y.2 δ rfl).symm)
        have hb' : b = y.1.val.imJ * (δ.val.imJ)⁻¹ := by
          have h := congrArg QuaternionAlgebra.imJ hab
          change y.1.val.imJ = a * 0 + b * δ.val.imJ at h
          rw [mul_zero, zero_add] at h; rw [h, mul_inv_cancel_right₀ hj]
        have ha' : a = y.1.val.re - b * δ.val.re := by
          have h := congrArg QuaternionAlgebra.re hab
          change y.1.val.re = a * 1 + b * δ.val.re at h
          rw [mul_one] at h; exact eq_sub_of_add_eq h.symm
        rw [hab, ha', hb']
      · refine ⟨fun y ↦ y.1.val.re - (y.1.val.imK * (δ.val.imK)⁻¹) * δ.val.re,
          fun y ↦ y.1.val.imK * (δ.val.imK)⁻¹,
          hre.sub ((himK.mul continuous_const).mul continuous_const),
          himK.mul continuous_const, fun y ↦ ?_⟩
        obtain ⟨a, b, hab⟩ := quat_comm_eq_lin_comb ha_ne hb_ne (Or.inr (Or.inr hk))
          (congrArg Units.val (Subgroup.mem_centralizer_iff.mp y.2 δ rfl).symm)
        have hb' : b = y.1.val.imK * (δ.val.imK)⁻¹ := by
          have h := congrArg QuaternionAlgebra.imK hab
          change y.1.val.imK = a * 0 + b * δ.val.imK at h
          rw [mul_zero, zero_add] at h; rw [h, mul_inv_cancel_right₀ hk]
        have ha' : a = y.1.val.re - b * δ.val.re := by
          have h := congrArg QuaternionAlgebra.re hab
          change y.1.val.re = a * 1 + b * δ.val.re at h
          rw [mul_one] at h; exact eq_sub_of_add_eq h.symm
        rw [hab, ha', hb']
    obtain ⟨fa, fb, hfa, hfb, hfab⟩ := hcoeff
    have heq : (fun y ↦ (e.symm y).1.val) = fun y ↦ fa y • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) + fb y • γ.val :=
      funext fun y ↦ by
        obtain ⟨a, b, hab⟩ := mat_comm_eq_lin_comb hnc_γ
          (congrArg Units.val (Subgroup.mem_centralizer_iff.mp (e.symm y).2 γ rfl).symm)
        have h1 := he_lin (e.symm y) hab
        rw [e.apply_symm_apply y] at h1
        obtain ⟨ha', hb'⟩ := quat_lin_comb_unique hnc_δ (h1.symm.trans (hfab y))
        rw [hab, ha', hb']
    rw [heq]; exact hcont_lin_m fa fb hfa hfb
  have hinv_γ : Continuous fun x : Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))) ↦ x⁻¹ :=
    Continuous.subtype_mk (Units.continuous_iff.mpr
      ⟨(Units.continuous_iff.mp continuous_id).2.comp (continuous_induced_dom (f := Subtype.val)),
       Units.continuous_val.comp (continuous_induced_dom (f := Subtype.val))⟩) _
  have hinv_δ : Continuous fun y : Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ) ↦ y⁻¹ :=
    Continuous.subtype_mk (Units.continuous_iff.mpr
      ⟨(Units.continuous_iff.mp continuous_id).2.comp (continuous_induced_dom (f := Subtype.val)),
       Units.continuous_val.comp (continuous_induced_dom (f := Subtype.val))⟩) _
  have hto_cont : Continuous (e : Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))) →
      Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ)) := by
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨hto_val, ?_⟩) _
    have heq : (fun x : Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))) ↦
        ((e x).1⁻¹ : (D_v₀.atFinPlace v₀)ˣ).val) = fun x ↦ (e x⁻¹).1.val :=
      funext fun x ↦ congrArg (fun u : (D_v₀.atFinPlace v₀)ˣ ↦ u.val)
        ((Subgroup.coe_inv _ (e x)).symm.trans (congrArg Subtype.val (map_inv e x).symm))
    exact heq ▸ hto_val.comp hinv_γ
  have hinv_cont : Continuous (e.symm : Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ) →
      Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀)))) := by
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨hinv_val, ?_⟩) _
    have heq : (fun y : Subgroup.centralizer ({δ} : Set (D_v₀.atFinPlace v₀)ˣ) ↦
        ((e.symm y).1⁻¹ : GL (Fin 2) (New.LocField v₀)).val) = fun y ↦ (e.symm y⁻¹).1.val :=
      funext fun y ↦ congrArg (fun u : GL (Fin 2) (New.LocField v₀) ↦ u.val)
        ((Subgroup.coe_inv _ (e.symm y)).symm.trans (congrArg Subtype.val (map_inv e.symm y).symm))
    exact heq ▸ hinv_val.comp hinv_δ
  exact isHomeomorph_iff_exists_inverse.mpr ⟨hto_cont, e.symm, e.left_inv, e.right_inv, hinv_cont⟩

/-- `localCentralizerIso` is a homeomorphism (with the subspace topology on `D_v₀.atFinPlace v₀`). -/
lemma isHomeomorph_localCentralizerIso {D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {γ : GL (Fin 2) (New.LocField v₀)} {δ : (D_v₀.atFinPlace v₀)ˣ}
    (hnc_γ : ¬ ∃ c : New.LocField v₀, γ.val = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)))
    (hnc_δ : δ.val.imI ≠ 0 ∨ δ.val.imJ ≠ 0 ∨ δ.val.imK ≠ 0)
    (htr : Matrix.trace γ.val = quatTrd δ.val) (hnrd : (γ.det : New.LocField v₀) = quatNrd δ.val) :
    let _ : TopologicalSpace (D_v₀.atFinPlace v₀) := instTopologicalSpaceQuat
    IsHomeomorph (localCentralizerIso hnc_γ hnc_δ htr hnrd) :=
  isHomeomorph_of_lin_mulEquiv hnc_γ hnc_δ (localCentralizerIso hnc_γ hnc_δ htr hnrd)
    (fun x {_ _} h ↦ localCentralizerIso_apply_lin hnc_γ hnc_δ htr hnrd x h)

end Lib.HilbertGalois.SJL
