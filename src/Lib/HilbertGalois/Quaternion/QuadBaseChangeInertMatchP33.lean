module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP10
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP12
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityEllipticW

lemma hensel_inert_quad_lift {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (p₀ q₀ : New.LocInt (w.below F))
    (hirred : ¬ ∃ r : New.ResField (w.below F),
      r ^ 2 - New.residueOrZero p₀.1 * r + New.residueOrZero q₀.1 = 0) :
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    ∃ θ_w : New.LocInt w,
      θ_w.1 ^ 2 - ι p₀.1 * θ_w.1 + ι q₀.1 = 0 ∧
      Valued.v (σ θ_w.1 - θ_w.1) = 1 := by
  intro ι σ
  let resIncl := inertResIncl hd h2 hσ hwσ hinert
  let resSigma := inertResSigma (F := F) hwσ
  obtain ⟨r_w, hr_w, hr_ne⟩ :=
    resField_quad_splits_inert hd h2 hσ hwσ hinert (New.residueOrZero p₀.1) (New.residueOrZero q₀.1) hirred
  obtain ⟨x₀, hx₀⟩ := IsLocalRing.residue_surjective r_w
  rw [← New.residueOrZero_coe x₀] at hx₀
  have hx₀_res : New.residueOrZero x₀.1 = r_w := hx₀
  have hσr_root : (resSigma r_w) ^ 2 - resIncl (New.residueOrZero p₀.1) * (resSigma r_w) +
      resIncl (New.residueOrZero q₀.1) = 0 := by
    have h := congrArg resSigma hr_w
    rw [map_zero, map_add, map_sub, map_pow, map_mul, inertResSigma_comp_incl,
      inertResSigma_comp_incl] at h
    exact h
  have hsum_r : r_w + resSigma r_w = resIncl (New.residueOrZero p₀.1) := by
    have hdiff : (r_w - resSigma r_w) * (r_w + resSigma r_w - resIncl (New.residueOrZero p₀.1)) = 0 := by
      linear_combination hr_w - hσr_root
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hr_ne.symm))
  let u₀ : New.LocField w := 2 * x₀.1 - ι p₀.1
  have hu₀_int : Valued.v u₀ ≤ 1 := by
    have h2x : Valued.v (2 * x₀.1) ≤ 1 := by
      rw [two_mul]; exact Valued.v.map_add_le x₀.2 x₀.2
    refine Valued.v.map_sub_le h2x ?_
    rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact p₀.2
  have hu₀_res : New.residueOrZero u₀ = r_w - resSigma r_w := by
    have hιp : Valued.v (ι p₀.1) ≤ 1 := by rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact p₀.2
    have h2x : Valued.v (2 * x₀.1) ≤ 1 := by
      rw [two_mul]; exact Valued.v.map_add_le x₀.2 x₀.2
    dsimp only [u₀]
    rw [residueOrZero_sub_of_le h2x hιp, two_mul, residueOrZero_add_of_le x₀.2 x₀.2, hx₀_res,
      ← inertResIncl_residueOrZero hd h2 hσ hwσ hinert p₀, ← hsum_r]
    ring
  have hu₀_v : Valued.v u₀ = 1 := by
    refine le_antisymm hu₀_int ?_
    by_contra hlt; rw [not_le] at hlt
    have h0 := (New.residueOrZero_eq_zero_iff_lt hu₀_int).mpr hlt
    rw [hu₀_res, sub_eq_zero] at h0
    exact hr_ne h0.symm
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_v
  let f₀ : New.LocField w := x₀.1 ^ 2 - ι p₀.1 * x₀.1 + ι q₀.1
  have hf₀_int : Valued.v f₀ ≤ 1 := by
    have hιp : Valued.v (ι p₀.1) ≤ 1 := by rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact p₀.2
    have hιq : Valued.v (ι q₀.1) ≤ 1 := by rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact q₀.2
    exact Valued.v.map_add_le (Valued.v.map_sub_le (by rw [map_pow, sq]; exact mul_le_one' x₀.2 x₀.2)
      (by rw [map_mul]; exact mul_le_one' hιp x₀.2)) hιq
  have hf₀_lt : Valued.v f₀ < 1 := by
    refine (New.residueOrZero_eq_zero_iff_lt hf₀_int).mp ?_
    have hιp : Valued.v (ι p₀.1) ≤ 1 := by rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact p₀.2
    have hιq : Valued.v (ι q₀.1) ≤ 1 := by rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact q₀.2
    have hx₀2 : Valued.v (x₀.1 ^ 2) ≤ 1 := by rw [map_pow, sq]; exact mul_le_one' x₀.2 x₀.2
    have hpx : Valued.v (ι p₀.1 * x₀.1) ≤ 1 := by rw [map_mul]; exact mul_le_one' hιp x₀.2
    dsimp only [f₀]
    rw [residueOrZero_add_of_le (Valued.v.map_sub_le hx₀2 hpx) hιq,
      residueOrZero_sub_of_le hx₀2 hpx, show x₀.1 ^ 2 = x₀.1 * x₀.1 from sq _,
      residueOrZero_mul_of_le x₀.2 x₀.2, residueOrZero_mul_of_le hιp x₀.2, hx₀_res, ← sq,
      ← inertResIncl_residueOrZero hd h2 hσ hwσ hinert p₀,
      ← inertResIncl_residueOrZero hd h2 hσ hwσ hinert q₀]
    exact hr_w
  let c : New.LocField w := f₀ / u₀ ^ 2
  have hc_lt : Valued.v c < 1 := by
    dsimp only [c]; rwa [map_div₀, map_pow, hu₀_v, one_pow, div_one]
  obtain ⟨y, hy_le, hy_eq⟩ := hensel_quad_root w hc_lt
  have hy_lt : Valued.v y < 1 := lt_of_le_of_lt hy_le hc_lt
  let θ_w : New.LocField w := x₀.1 - u₀ * y
  have hθ_int : Valued.v θ_w ≤ 1 :=
    Valued.v.map_sub_le x₀.2 (by rw [map_mul, hu₀_v, one_mul]; exact hy_lt.le)
  refine ⟨⟨θ_w, hθ_int⟩, ?_, ?_⟩
  · change θ_w ^ 2 - ι p₀.1 * θ_w + ι q₀.1 = 0
    have hc_eq : u₀ ^ 2 * c = f₀ := mul_div_cancel₀ f₀ (pow_ne_zero 2 hu₀_ne)
    calc θ_w ^ 2 - ι p₀.1 * θ_w + ι q₀.1
        = f₀ - u₀ ^ 2 * y + u₀ ^ 2 * y ^ 2 := by dsimp only [θ_w, u₀, f₀]; ring
      _ = u₀ ^ 2 * (y ^ 2 - y + c) := by rw [← hc_eq]; ring
      _ = 0 := by rw [hy_eq, mul_zero]
  · change Valued.v (σ θ_w - θ_w) = 1
    have hσx₀ : Valued.v (σ x₀.1) ≤ 1 := by rw [v_locSigma F hwσ]; exact x₀.2
    have hdiff_x : Valued.v (σ x₀.1 - x₀.1) = 1 := by
      refine le_antisymm (Valued.v.map_sub_le hσx₀ x₀.2) ?_
      by_contra hlt; rw [not_le] at hlt
      have h0 := (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le hσx₀ x₀.2)).mpr hlt
      rw [residueOrZero_sub_of_le hσx₀ x₀.2, ← inertResSigma_residueOrZero hwσ x₀, hx₀_res, sub_eq_zero] at h0
      exact hr_ne h0
    have hrem_lt : Valued.v (σ (u₀ * y) - u₀ * y) < 1 := by
      have h1 : Valued.v (u₀ * y) < 1 := by rw [map_mul, hu₀_v, one_mul]; exact hy_lt
      have h2' : Valued.v (σ (u₀ * y)) < 1 := by rwa [v_locSigma F hwσ]
      have hneg : Valued.v (-(u₀ * y)) < 1 := by rw [Valuation.map_neg]; exact h1
      rw [sub_eq_add_neg]
      exact (Valuation.map_add_le_max' Valued.v _ _).trans_lt (max_lt h2' hneg)
    have hdecomp : σ θ_w - θ_w = (σ x₀.1 - x₀.1) - (σ (u₀ * y) - u₀ * y) := by
      dsimp only [θ_w]; rw [map_sub]; ring
    rw [hdecomp]
    refine le_antisymm (Valued.v.map_sub_le hdiff_x.le hrem_lt.le) ?_
    by_contra hlt; rw [not_le] at hlt
    have hbad : (1 : WithZero (Multiplicative ℤ)) < 1 := by
      calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (σ x₀.1 - x₀.1) := hdiff_x.symm
        _ = Valued.v (((σ x₀.1 - x₀.1) - (σ (u₀ * y) - u₀ * y)) + (σ (u₀ * y) - u₀ * y)) := by
            congr 1; ring
        _ ≤ max (Valued.v ((σ x₀.1 - x₀.1) - (σ (u₀ * y) - u₀ * y))) (Valued.v (σ (u₀ * y) - u₀ * y)) :=
            Valuation.map_add_le_max' Valued.v _ _
        _ < 1 := max_lt hlt hrem_lt
    exact lt_irrefl 1 hbad

lemma conj_TO_general {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ G₀ : GL (Fin 2) (New.LocField w))
    (hZ_comm : ∀ a ∈ twistedCent (Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)) γ,
      ∀ b ∈ twistedCent (Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)) γ,
        a * b = b * a)
    (φ : GL (Fin 2) (New.LocField w) → ℂ)
    (hφ : ∀ u ∈ New.localIntGL (Fin 2) w, ∀ k ∈ New.localIntGL (Fin 2) w, ∀ g, φ (u * g * k) = φ g) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let γ'' := G₀⁻¹ * γ * σ_loc G₀
    let Z_γ := twistedCent σ_loc γ
    let Z_γ'' := twistedCent σ_loc γ''
    (Summable (fun q : DoubleCoset.Quotient (Z_γ'' : Set _) (K_w : Set _) ↦
      commensIndex (maxCompactSubgroup Z_γ'') (Z_γ'' ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * γ'' * σ_loc q.out)) →
      Summable (fun q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) ↦
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        φ (q.out⁻¹ * γ * σ_loc q.out))) ∧
    ((∑' q : DoubleCoset.Quotient (Z_γ'' : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ'') (Z_γ'' ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * γ'' * σ_loc q.out)) =
     (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * γ * σ_loc q.out))) := by
  intro σ_loc K_w γ'' Z_γ Z_γ''
  have hZ''_eq : Z_γ'' = Z_γ.map (MulAut.conj G₀⁻¹).toMonoidHom := by
    ext x
    simp only [Z_γ'', Z_γ, twistedCent, Subgroup.mem_mk, Subgroup.mem_map,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    constructor
    · intro hx
      refine ⟨G₀ * x * G₀⁻¹, ?_, by group⟩
      change (G₀ * x * G₀⁻¹) * γ * (σ_loc (G₀ * x * G₀⁻¹))⁻¹ = γ
      rw [map_mul, map_mul, map_inv]
      have hx' : x * (G₀⁻¹ * γ * σ_loc G₀) * (σ_loc x)⁻¹ = G₀⁻¹ * γ * σ_loc G₀ := hx
      calc G₀ * x * G₀⁻¹ * γ * (σ_loc G₀ * σ_loc x * (σ_loc G₀)⁻¹)⁻¹
          = G₀ * (x * (G₀⁻¹ * γ * σ_loc G₀) * (σ_loc x)⁻¹) * (σ_loc G₀)⁻¹ := by group
        _ = G₀ * (G₀⁻¹ * γ * σ_loc G₀) * (σ_loc G₀)⁻¹ := by rw [hx']
        _ = γ := by group
    · rintro ⟨y, hy, rfl⟩
      change (G₀⁻¹ * y * G₀) * γ'' * (σ_loc (G₀⁻¹ * y * G₀))⁻¹ = γ''
      rw [map_mul, map_mul, map_inv]
      have hy' : y * γ * (σ_loc y)⁻¹ = γ := hy
      calc G₀⁻¹ * y * G₀ * (G₀⁻¹ * γ * σ_loc G₀) * ((σ_loc G₀)⁻¹ * σ_loc y * σ_loc G₀)⁻¹
          = G₀⁻¹ * (y * γ * (σ_loc y)⁻¹) * σ_loc G₀ := by group
        _ = G₀⁻¹ * γ * σ_loc G₀ := by rw [hy']
  have hσ_Kw : ∀ k ∈ K_w, σ_loc k ∈ K_w := fun k hk ↦ by
    rw [New.mem_intGL] at hk ⊢
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · change Valued.v (New.locMap _ hwσ (k i j)) ≤ 1
      rw [v_locSigma F hwσ]; exact hk.1 i j
    · rw [← map_inv]
      change Valued.v (New.locMap _ hwσ (k⁻¹ i j)) ≤ 1
      rw [v_locSigma F hwσ]; exact hk.2 i j
  have hval : ∀ z ∈ Z_γ, ∀ k ∈ K_w, ∀ g : GL (Fin 2) (New.LocField w),
      φ ((z * g * k)⁻¹ * γ * σ_loc (z * g * k)) = φ (g⁻¹ * γ * σ_loc g) := fun z hz k hk g ↦ by
    have hz' : z⁻¹ * γ * σ_loc z = γ := by
      have h1 : z * γ * (σ_loc z)⁻¹ = γ := hz
      calc z⁻¹ * γ * σ_loc z = z⁻¹ * (z * γ * (σ_loc z)⁻¹) * σ_loc z := by rw [h1]
        _ = γ := by group
    calc φ ((z * g * k)⁻¹ * γ * σ_loc (z * g * k))
        = φ (k⁻¹ * (g⁻¹ * (z⁻¹ * γ * σ_loc z) * σ_loc g) * σ_loc k) := by
          rw [map_mul, map_mul]; group
      _ = φ (g⁻¹ * γ * σ_loc g) := by rw [hz', hφ k⁻¹ (K_w.inv_mem hk) (σ_loc k) (hσ_Kw k hk)]
  have hterm : ∀ q : GL (Fin 2) (New.LocField w),
      φ ((G₀ * q)⁻¹ * γ * σ_loc (G₀ * q)) = φ (q⁻¹ * γ'' * σ_loc q) := fun q ↦ by
    rw [map_mul]; simp only [γ'']; group
  refine ⟨fun hS ↦ conj_orbital_summable Z_γ Z_γ'' K_w G₀ hZ''_eq hZ_comm
      (fun g ↦ φ (g⁻¹ * γ * σ_loc g)) hval (by simpa only [hterm] using hS), ?_⟩
  simpa only [hterm] using conj_orbital_eq Z_γ Z_γ'' K_w G₀ hZ''_eq hZ_comm
    (fun g ↦ φ (g⁻¹ * γ * σ_loc g)) hval

lemma scalar_zpow_eq_diagGL2 {E : Type*} [Field E] (u : Eˣ) (k : ℤ) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) u ^ k = diagGL2 (u ^ k) (u ^ k) := by
  rw [← MonoidHom.map_zpow (Matrix.GeneralLinearGroup.scalar (Fin 2)) u k]
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_scalar, diagGL2_val]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar]

lemma twistedCent_e1_props {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (α' : (New.LocField w)ˣ)
    (hα'_ne : New.locMap (quadExtGalAut F d).toRingHom hwσ α'.1 ≠ α'.1) :
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let σ_loc := Matrix.GeneralLinearGroup.map σ
    let K_w := New.localIntGL (Fin 2) w
    let γ'' : GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.mk'' !![0, 1; α'.1, 0] (by simp [Matrix.det_fin_two])
    let Z'' := twistedCent σ_loc γ''
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let ϖ_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom (New.uniformizer (w.below F))
    let Λ₀ : Subgroup (GL (Fin 2) (New.LocField w)) :=
      Subgroup.zpowers (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w)
    let U'' := Z'' ⊓ K_w
    (∀ g : GL (Fin 2) (New.LocField w), g ∈ Z'' ↔ ∃ u : (New.LocField w)ˣ,
      g = diagGL2 u (Units.map σ.toMonoidHom u)) ∧
    (∀ a ∈ Z'', ∀ b ∈ Z'', a * b = b * a) ∧
    IsClosed (Z'' : Set (GL (Fin 2) (New.LocField w))) ∧
    IsCompact (U'' : Set (GL (Fin 2) (New.LocField w))) ∧
    (∀ V : Subgroup (GL (Fin 2) (New.LocField w)), V ≤ Z'' →
      IsCompact (V : Set (GL (Fin 2) (New.LocField w))) → V ≤ U'') ∧
    Λ₀ ≤ Z'' ∧
    (∀ z ∈ Z'', ∃ l ∈ Λ₀, ∃ u ∈ U'', z = l * u) ∧
    (∀ x, x ∈ Λ₀ → x ∈ U'' → x = 1) := by
  intro σ σ_loc K_w γ'' Z'' ι ϖ_w Λ₀ U''
  have hmem_Z : ∀ g : GL (Fin 2) (New.LocField w),
      g ∈ Z'' ↔ ∃ u : (New.LocField w)ˣ, g = diagGL2 u (Units.map σ.toMonoidHom u) := by
    intro g
    constructor
    · intro hg
      have hmul : g * γ'' = γ'' * σ_loc g := by
        have h1 : g * γ'' * (σ_loc g)⁻¹ = γ'' := hg
        calc g * γ'' = (g * γ'' * (σ_loc g)⁻¹) * σ_loc g := by group
          _ = γ'' * σ_loc g := by rw [h1]
      have hmat := congrArg Units.val hmul
      have h00 := congrFun (congrFun hmat 0) 0
      have h01 := congrFun (congrFun hmat 0) 1
      have h11 := congrFun (congrFun hmat 1) 1
      have γ''_mat : γ''.1 = !![0, 1; α'.1, 0] := rfl
      have hσ_entry (i j : Fin 2) : (σ_loc g).1 i j = σ (g.1 i j) := rfl
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hσ_entry] at h00 h01 h11
      rw [γ''_mat] at h00 h01 h11
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_mul, zero_add, add_zero, mul_one, one_mul] at h00 h01 h11
      have h01_eq : g.1 0 1 * α'.1 = σ α'.1 * g.1 0 1 := by
        calc g.1 0 1 * α'.1 = σ (g.1 1 0) := h00
          _ = σ (α'.1 * σ (g.1 0 1)) := by rw [h11]
          _ = σ α'.1 * σ (σ (g.1 0 1)) := map_mul σ _ _
          _ = σ α'.1 * g.1 0 1 := by rw [locSigma_involutive F hσ hwσ]
      have h01_zero : g.1 0 1 = 0 := by
        have hsub : (α'.1 - σ α'.1) * g.1 0 1 = 0 := by linear_combination h01_eq
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hα'_ne.symm)
      have h10_zero : g.1 1 0 = 0 := by rw [h11, h01_zero, map_zero, mul_zero]
      have hg00_ne : g.1 0 0 ≠ 0 := fun h0 ↦ g.det.ne_zero (by
        change g.1.det = 0; simp [Matrix.det_fin_two, h0, h01_zero])
      let u : (New.LocField w)ˣ := Units.mk0 (g.1 0 0) hg00_ne
      refine ⟨u, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
      have h11_eq : (Units.map σ.toMonoidHom u).1 = g.1 1 1 := by
        change σ (g.1 0 0) = g.1 1 1
        rw [h01, locSigma_involutive F hσ hwσ]
      fin_cases i <;> fin_cases j
      · rfl
      · simpa [diagGL2_val] using h01_zero
      · simpa [diagGL2_val] using h10_zero
      · simpa [diagGL2_val] using h11_eq.symm
    · rintro ⟨u, rfl⟩
      change diagGL2 u (Units.map σ.toMonoidHom u) * γ'' *
        (σ_loc (diagGL2 u (Units.map σ.toMonoidHom u)))⁻¹ = γ''
      rw [mul_inv_eq_iff_eq_mul]
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      change ((diagGL2 u (Units.map σ.toMonoidHom u)).1 * γ''.1) i j =
        (γ''.1 * (σ_loc (diagGL2 u (Units.map σ.toMonoidHom u))).1) i j
      have hσσ : σ (σ u.1) = u.1 := locSigma_involutive F hσ hwσ u.1
      fin_cases i <;> fin_cases j <;>
        simp [γ'', diagGL2_val, σ_loc, Matrix.mul_apply, Fin.sum_univ_two, hσσ]
      rw [mul_comm]
  have hZ_comm : ∀ a ∈ Z'', ∀ b ∈ Z'', a * b = b * a := fun a ha b hb ↦ by
    obtain ⟨ua, rfl⟩ := (hmem_Z a).mp ha
    obtain ⟨ub, rfl⟩ := (hmem_Z b).mp hb
    rw [diagGL2_mul, diagGL2_mul, mul_comm ua ub, mul_comm (Units.map σ.toMonoidHom ua)]
  have hZ_closed : IsClosed (Z'' : Set (GL (Fin 2) (New.LocField w))) :=
    isClosed_twistedCent_GL2 hwσ γ''
  have hU_cpt : IsCompact (U'' : Set (GL (Fin 2) (New.LocField w))) :=
    (New.isCompact_localIntGL (n := Fin 2) w).of_isClosed_subset
      (hZ_closed.inter (New.isCompact_localIntGL (n := Fin 2) w).isClosed) Set.inter_subset_right
  have hU_max : ∀ V : Subgroup (GL (Fin 2) (New.LocField w)), V ≤ Z'' →
      IsCompact (V : Set (GL (Fin 2) (New.LocField w))) → V ≤ U'' := fun V hVZ hVcpt ↦ by
    have hV_diag : V ≤ diagSubgroup (New.LocField w) := fun x hx ↦ by
      obtain ⟨u, rfl⟩ := (hmem_Z x).mp (hVZ hx)
      exact (diagSubgroup_eq_range _).mpr ⟨_, _, rfl⟩
    have hV_int := (diag_maxCompact_aux w).2 V hV_diag hVcpt
    exact fun x hx ↦ ⟨hVZ hx, (hV_int hx).2⟩
  have hσ_ϖw : σ ϖ_w.1 = ϖ_w.1 := locSigma_comp_locIncl F hwσ _
  have hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    change Valued.v (ι (New.uniformizer (w.below F)).1) = _
    rw [v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer]
  have hscalar_mem : Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w ∈ Z'' := by
    rw [hmem_Z]
    refine ⟨ϖ_w, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
    fin_cases i <;> fin_cases j <;> simp [diagGL2_val, Matrix.scalar, hσ_ϖw]
  have hΛ_le : Λ₀ ≤ Z'' := Subgroup.zpowers_le.mpr hscalar_mem
  have hΛU : ∀ z ∈ Z'', ∃ l ∈ Λ₀, ∃ u ∈ U'', z = l * u := by
    intro z hz
    obtain ⟨u, rfl⟩ := (hmem_Z z).mp hz
    have hvu : Valued.v u.1 ≠ 0 := Valued.v.ne_zero_iff.mpr u.ne_zero
    obtain ⟨eu, heu⟩ := WithZero.ne_zero_iff_exists.mp hvu
    let k : ℤ := -Multiplicative.toAdd eu
    let u₀ : (New.LocField w)ˣ := ϖ_w ^ (-k) * u
    have hu₀_v : Valued.v u₀.1 = 1 := by
      simp only [u₀, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hϖw_v,
        ← WithZero.exp_zsmul, smul_eq_mul, ← heu]
      rw [show (eu : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eu) from rfl,
        ← WithZero.exp_add]
      change WithZero.exp (-k * -1 + Multiplicative.toAdd eu) = 1
      simp [k]
    have hσu₀_v : Valued.v (σ u₀.1) = 1 := by
      rw [v_locSigma F hwσ, hu₀_v]
    have hσϖ_u : Units.map σ.toMonoidHom ϖ_w = ϖ_w := Units.ext hσ_ϖw
    refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w ^ k, ⟨k, rfl⟩,
      diagGL2 u₀ (Units.map σ.toMonoidHom u₀), ⟨(hmem_Z _).mpr ⟨u₀, rfl⟩, ?_⟩, ?_⟩
    · change diagGL2 u₀ (Units.map σ.toMonoidHom u₀) ∈ New.localIntGL (Fin 2) w
      rw [mem_intGL_iff_det_fin2]
      refine ⟨fun i j ↦ ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [diagGL2_val, hu₀_v, hσu₀_v]
      · simp [diagGL2_val, Matrix.det_diagonal, map_mul, hu₀_v, hσu₀_v]
    · have hs : Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w ^ k =
          diagGL2 (ϖ_w ^ k) (ϖ_w ^ k) := scalar_zpow_eq_diagGL2 ϖ_w k
      rw [hs, diagGL2_mul]
      congr 1
      · simp [u₀, ← mul_assoc]
      · rw [map_mul, map_zpow, hσϖ_u, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  have hΛU_disj : ∀ x, x ∈ Λ₀ → x ∈ U'' → x = 1 := by
    rintro x ⟨k, rfl⟩ hxU
    have hxK := (mem_intGL_iff_det_fin2 w _).mp hxU.2
    have h00 := hxK.1 0 0
    have hdet := hxK.2
    have hscal := congrArg Units.val (scalar_zpow_eq_diagGL2 ϖ_w k)
    rw [hscal, diagGL2_val] at h00 hdet
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Units.val_zpow_eq_zpow_val,
      map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul, ← WithZero.exp_zero,
      WithZero.exp_le_exp] at h00
    simp only [Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul,
      ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_inj] at hdet
    have hk0 : k = 0 := by omega
    dsimp only
    rw [hk0, zpow_zero]
  exact ⟨hmem_Z, hZ_comm, hZ_closed, hU_cpt, hU_max, hΛ_le, hΛU, hΛU_disj⟩

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
