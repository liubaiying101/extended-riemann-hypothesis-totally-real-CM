module

public import Lib.HilbertGalois.Carayol.CarayolAdelicAlg
public import Lib.HilbertGalois.Carayol.ImaginaryQuadSplit
import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
import Lib.HilbertGalois.Carayol.ExistsCarayolPEL
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Carayol's unitary similitude group `G'(ℚ)` and `G'(𝔸_f)`

Defines `carayolSimilRat` (`G'(ℚ)`), `carayolSimilRatPos` (`G'(ℚ)⁺`), proves the Hilbert 90
identification `G'(ℚ) ≅ (Dˣ × E_dˣ)/Fˣ ∩ {nrd(d) N(e) ∈ ℚˣ}`, and defines `carayolSimilAdelic`
(`G'(𝔸_f)`) with its unique positive rational similitude scale `carayolSimilScaleVal`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Carrier of the rational Carayol similitude group `G'(ℚ)`. -/
def carayolSimilRatSet (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] : Set (carayolAlg D (cmCompositum F d))ˣ :=
  {g | ∃ q : ℚˣ, g.val * carayolStar g.val = ⟨(q : cmCompositum F d), 0, 0, 0⟩}

private lemma quat_central_mul {R : Type*} [CommRing R] {a b : R} (c : R) (x : ℍ[R, a, b]) :
    x * ⟨c, 0, 0, 0⟩ = ⟨c, 0, 0, 0⟩ * x := by
  rcases x with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp <;> ring

private lemma quat_smul_eq_central_mul {R : Type*} [CommRing R] {a b : R} (c : R) (x : ℍ[R, a, b]) :
    c • x = ⟨c, 0, 0, 0⟩ * x := by
  rcases x with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [smul_eq_mul]

private lemma quatNrd_quatMap {R S : Type*} [CommRing R] [CommRing S] {a b : R}
    (φ : R →+* S) (x : ℍ[R, a, b]) : quatNrd (quatMap φ x) = φ (quatNrd x) := by
  rcases x with ⟨_, _, _, _⟩; simp [quatNrd, quatMap]

private lemma quat_mul_star_eq_nrd {R : Type*} [CommRing R] {a b : R} (x : ℍ[R, a, b]) :
    x * star x = ⟨quatNrd x, 0, 0, 0⟩ := by
  rcases x with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatNrd] <;> ring

private lemma quat_star_mul_eq_nrd {R : Type*} [CommRing R] {a b : R} (x : ℍ[R, a, b]) :
    star x * x = ⟨quatNrd x, 0, 0, 0⟩ := by
  rcases x with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatNrd] <;> ring

private lemma carayolAlg_mul_carayolStar {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (e : cmCompositum F d) (d₀ : D.Carrier) :
    (e • quatMap (algebraMap F (cmCompositum F d)) d₀) *
        carayolStar (e • quatMap (algebraMap F (cmCompositum F d)) d₀) =
      ⟨algebraMap F (cmCompositum F d) (D.nrd d₀) * (e * star e), 0, 0, 0⟩ := by
  have hF := cmCompositum_star_algebraMap F d
  have hstar : carayolStar (e • quatMap (algebraMap F (cmCompositum F d)) d₀) =
      star e • quatMap (algebraMap F (cmCompositum F d)) (star d₀) := by
    rcases d₀ with ⟨_, _, _, _⟩
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolStar, quatMap, smul_eq_mul, hF]
  rw [hstar, smul_mul_assoc, mul_smul_comm, ← map_mul, quat_mul_star_eq_nrd, smul_smul]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [quatMap, QuatAlg.nrd, smul_eq_mul, mul_comm (e * star e)]

private lemma carayolSimilAdelic_mul_eq {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {g₁ g₂ : carayolAdelicUnits D (cmCompositum F d)}
    {c₁ c₂ : ℚ} {ε₁ ε₂ : (New.Ô ℚ)ˣ}
    (h₁ : g₁.val * carayolStarAdelic g₁.val = carayolCMInclAdelic D (cmCompositum F d)
      (New.finAdeleIncl ℚ (cmCompositum F d) ((c₁ : New.𝔸f ℚ) * (ε₁.val : New.𝔸f ℚ))))
    (h₂ : g₂.val * carayolStarAdelic g₂.val = carayolCMInclAdelic D (cmCompositum F d)
      (New.finAdeleIncl ℚ (cmCompositum F d) ((c₂ : New.𝔸f ℚ) * (ε₂.val : New.𝔸f ℚ)))) :
    (g₁ * g₂).val * carayolStarAdelic (g₁ * g₂).val = carayolCMInclAdelic D (cmCompositum F d)
      (New.finAdeleIncl ℚ (cmCompositum F d)
        (((c₁ * c₂ : ℚ) : New.𝔸f ℚ) * ((ε₁ * ε₂).val : New.𝔸f ℚ))) := by
  let E := cmCompositum F d
  have hF := cmCompositum_star_algebraMap F d
  rw [Units.val_mul, carayolStarAdelic_mul hF, mul_assoc, ← mul_assoc g₂.val, h₂,
    show carayolCMInclAdelic D E _ = ⟨_, 0, 0, 0⟩ from rfl,
    ← quat_central_mul _ (carayolStarAdelic g₁.val), ← mul_assoc, h₁,
    ← show carayolCMInclAdelic D E _ = ⟨_, 0, 0, 0⟩ from rfl, ← map_mul, ← map_mul]
  congr 2; push_cast; ring

private lemma simil_inv_eq {A : Type*} [Monoid A] {s : A → A}
    (hs_one : s 1 = 1) (hs_mul : ∀ x y : A, s (x * y) = s y * s x)
    (g : Aˣ) {c c' : A} (hcc' : c * c' = 1) (hc_comm : ∀ x : A, x * c = c * x)
    (hg : g.val * s g.val = c) : (g⁻¹ : Aˣ).val * s (g⁻¹ : Aˣ).val = c' := by
  have hs_prod : s g.val * s (g⁻¹ : Aˣ).val = 1 := by
    rw [← hs_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, hs_one]
  calc (g⁻¹ : Aˣ).val * s (g⁻¹ : Aˣ).val
      = ((g⁻¹ : Aˣ).val * (s (g⁻¹ : Aˣ).val * c)) * c' := by simp only [mul_assoc, hcc', mul_one]
    _ = (((g⁻¹ : Aˣ).val * g.val) * (s g.val * s (g⁻¹ : Aˣ).val)) * c' := by
        rw [hc_comm (s (g⁻¹ : Aˣ).val), ← hg]; simp only [mul_assoc]
    _ = c' := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, hs_prod, one_mul, one_mul]

private lemma carayolSimilRat_mul_eq {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {g₁ g₂ : (carayolAlg D (cmCompositum F d))ˣ}
    {q₁ q₂ : cmCompositum F d}
    (h₁ : g₁.val * carayolStar g₁.val = ⟨q₁, 0, 0, 0⟩)
    (h₂ : g₂.val * carayolStar g₂.val = ⟨q₂, 0, 0, 0⟩) :
    (g₁ * g₂).val * carayolStar (g₁ * g₂).val = ⟨q₁ * q₂, 0, 0, 0⟩ := by
  have ha := cmCompositum_star_algebraMap F d D.a
  have hb := cmCompositum_star_algebraMap F d D.b
  rw [Units.val_mul, carayolStar_mul ha hb, mul_assoc, ← mul_assoc g₂.val, h₂,
    ← quat_central_mul _ (carayolStar g₁.val), ← mul_assoc, h₁]
  ext <;> simp

theorem carayolSimilRatSet_subgroup_props (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] :
    (1 : (carayolAlg D (cmCompositum F d))ˣ) ∈ carayolSimilRatSet D d ∧
    (∀ {g₁ g₂}, g₁ ∈ carayolSimilRatSet D d → g₂ ∈ carayolSimilRatSet D d →
      g₁ * g₂ ∈ carayolSimilRatSet D d) ∧
    (∀ {g}, g ∈ carayolSimilRatSet D d → g⁻¹ ∈ carayolSimilRatSet D d) := by
  have ha := cmCompositum_star_algebraMap F d D.a
  have hb := cmCompositum_star_algebraMap F d D.b
  have h1 : carayolStar (1 : carayolAlg D (cmCompositum F d)) = 1 := by ext <;> simp [carayolStar]
  refine ⟨⟨1, by simp [h1]⟩, ?_, ?_⟩
  · rintro g₁ g₂ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
    exact ⟨q₁ * q₂, by simpa using carayolSimilRat_mul_eq h₁ h₂⟩
  · rintro g ⟨q, hq⟩
    exact ⟨q⁻¹, simil_inv_eq h1 (carayolStar_mul ha hb) g (by ext <;> simp) (quat_central_mul _) hq⟩

/-- Rational Carayol similitude group `G'(ℚ) ≤ Bˣ`. -/
def carayolSimilRat (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] :
    Subgroup (carayolAlg D (cmCompositum F d))ˣ where
  carrier := carayolSimilRatSet D d
  one_mem' := (carayolSimilRatSet_subgroup_props D d).1
  mul_mem' := (carayolSimilRatSet_subgroup_props D d).2.1
  inv_mem' := (carayolSimilRatSet_subgroup_props D d).2.2

/-- Carrier of the positive-similitude rational subgroup `G'(ℚ)⁺ ≤ Bˣ`. -/
def carayolSimilRatPosSet (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] : Set (carayolAlg D (cmCompositum F d))ˣ :=
  {g | ∃ q : ℚ, 0 < q ∧ g.val * carayolStar g.val = ⟨(q : cmCompositum F d), 0, 0, 0⟩}

theorem carayolSimilRatPosSet_subgroup_props (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] :
    (1 : (carayolAlg D (cmCompositum F d))ˣ) ∈ carayolSimilRatPosSet D d ∧
    (∀ {g₁ g₂}, g₁ ∈ carayolSimilRatPosSet D d → g₂ ∈ carayolSimilRatPosSet D d →
      g₁ * g₂ ∈ carayolSimilRatPosSet D d) ∧
    (∀ {g}, g ∈ carayolSimilRatPosSet D d → g⁻¹ ∈ carayolSimilRatPosSet D d) := by
  have ha := cmCompositum_star_algebraMap F d D.a
  have hb := cmCompositum_star_algebraMap F d D.b
  have h1 : carayolStar (1 : carayolAlg D (cmCompositum F d)) = 1 := by ext <;> simp [carayolStar]
  refine ⟨⟨1, one_pos, by simp [h1]⟩, ?_, ?_⟩
  · rintro g₁ g₂ ⟨q₁, hq₁, h₁⟩ ⟨q₂, hq₂, h₂⟩
    exact ⟨q₁ * q₂, mul_pos hq₁ hq₂, by simpa using carayolSimilRat_mul_eq h₁ h₂⟩
  · rintro g ⟨q, hq_pos, hq⟩
    exact ⟨q⁻¹, inv_pos.mpr hq_pos,
      simil_inv_eq h1 (carayolStar_mul ha hb) g (by ext <;> simp [hq_pos.ne']) (quat_central_mul _) hq⟩

/-- Positive-similitude rational group `G'(ℚ)⁺ ≤ Bˣ`. -/
def carayolSimilRatPos (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] :
    Subgroup (carayolAlg D (cmCompositum F d))ˣ where
  carrier := carayolSimilRatPosSet D d
  one_mem' := (carayolSimilRatPosSet_subgroup_props D d).1
  mul_mem' := (carayolSimilRatPosSet_subgroup_props D d).2.1
  inv_mem' := (carayolSimilRatPosSet_subgroup_props D d).2.2

/-- Exact Hilbert 90 identification: `g ∈ G'(ℚ)` iff `g = e • ι(d₀)` with `d₀ ∈ Dˣ`, `e ∈ E_dˣ`,
and `nrd(d₀) · N_{E_d/F}(e) ∈ ℚˣ`. -/
theorem mem_carayolSimilRat_iff {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (g : (carayolAlg D (cmCompositum F d))ˣ) :
    g ∈ carayolSimilRat D d ↔
      ∃ (d₀ : D.Carrierˣ) (e : (cmCompositum F d)ˣ) (q : ℚˣ),
        g.val = e.val • quatMap (algebraMap F (cmCompositum F d)) d₀.val ∧
        algebraMap F (cmCompositum F d) (D.nrd d₀.val) * (e.val * star e.val) =
          (q : cmCompositum F d) := by
  classical
  let E := cmCompositum F d
  constructor
  · rintro ⟨q, hq⟩
    let σ : carayolAlg D E → carayolAlg D E :=
      fun x ↦ ⟨star x.re, star x.imI, star x.imJ, star x.imK⟩
    have hσ_star (x : carayolAlg D E) : star (carayolStar x) = σ x := by
      rcases x with ⟨_, _, _, _⟩; ext <;> simp [carayolStar, σ]
    have hσ_smul (c : E) (x : carayolAlg D E) : σ (c • x) = star c • σ x := by
      rcases x with ⟨_, _, _, _⟩; ext <;> simp [σ, smul_eq_mul]
    have hσ_invol (x : carayolAlg D E) : σ (σ x) = x := by
      rcases x with ⟨_, _, _, _⟩; ext <;> simp [σ]
    have hnrd : quatNrd g.val ≠ 0 := fun h0 ↦ by
      have h1 : quatNrd g.val * quatNrd (g⁻¹ : (carayolAlg D E)ˣ).val = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      rw [h0, zero_mul] at h1; exact zero_ne_one h1
    have h_step : quatNrd g.val • carayolStar g.val = (q : E) • star g.val := by
      calc quatNrd g.val • carayolStar g.val
          = ⟨quatNrd g.val, 0, 0, 0⟩ * carayolStar g.val := quat_smul_eq_central_mul _ _
        _ = (star g.val * g.val) * carayolStar g.val := by rw [quat_star_mul_eq_nrd]
        _ = star g.val * (g.val * carayolStar g.val) := by rw [mul_assoc]
        _ = star g.val * ⟨(q : E), 0, 0, 0⟩ := by rw [hq]
        _ = (q : E) • star g.val := by rw [quat_central_mul, ← quat_smul_eq_central_mul]
    have h_conj : quatNrd g.val • σ g.val = (q : E) • g.val := by
      simpa [star_smul, hσ_star] using congrArg star h_step
    let u : E := (q : E) / quatNrd g.val
    have hσ_g : σ g.val = u • g.val := by
      calc σ g.val = (quatNrd g.val)⁻¹ • (quatNrd g.val • σ g.val) := by
            rw [smul_smul, inv_mul_cancel₀ hnrd, one_smul]
        _ = (quatNrd g.val)⁻¹ • ((q : E) • g.val) := by rw [h_conj]
        _ = u • g.val := by rw [smul_smul]; congr 1; ring
    have hu_ne : u ≠ 0 := div_ne_zero (Rat.cast_ne_zero.mpr q.ne_zero) hnrd
    have hu_norm : star u * u = 1 := by
      have h1 : (star u * u) • g.val = g.val := by
        calc (star u * u) • g.val = star u • (u • g.val) := (smul_smul _ _ _).symm
          _ = σ (σ g.val) := by rw [← hσ_g, ← hσ_smul, ← hσ_g]
          _ = g.val := hσ_invol g.val
      have h2 := congrArg (· * (g⁻¹ : (carayolAlg D E)ˣ).val) h1
      rw [smul_mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one] at h2
      simpa using congrArg QuaternionAlgebra.re h2
    let e0 : E := if u = -1 then sqrtNegDGen F d else 1 + star u
    have he0_ne : e0 ≠ 0 := by
      dsimp only [e0]; split_ifs with hu
      · intro h0
        have hd0 : (d : E) = 0 := neg_eq_zero.mp (by simpa [h0] using (sqrtNegDGen_sq F d).symm)
        have : d = 0 := Nat.cast_eq_zero.mp hd0
        have := Fact.out (p := d % 4 = 3); omega
      · intro h0
        exact hu (by simpa using congrArg star (eq_neg_of_add_eq_zero_right h0))
    have hstar_e0 : star e0 = u * e0 := by
      dsimp only [e0]; split_ifs with hu
      · rw [cmCompositum_star_sqrtNegDGen, hu]; ring
      · rw [star_add, star_one, star_star]
        calc 1 + u = star u * u + u := by rw [hu_norm]
          _ = u * (1 + star u) := by ring
    let e : Eˣ := Units.mk0 e0 he0_ne
    let x : carayolAlg D E := e0⁻¹ • g.val
    have hσ_x : σ x = x := by
      change σ (e0⁻¹ • g.val) = e0⁻¹ • g.val
      rw [hσ_smul, hσ_g, smul_smul, star_inv₀, hstar_e0, mul_inv, mul_assoc,
        mul_left_comm u⁻¹, inv_mul_cancel₀ hu_ne, mul_one]
    have h_fixed (y : E) (hy : star y = y) : algebraMap F E (cmRealPart d y) = y := by
      have hsp := (cmPart_spec d y).1; rw [hy] at hsp; simpa [two_mul] using hsp
    have hx_eq : quatMap (algebraMap F E) (carayolPart0 d x) = x := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp only [quatMap, carayolPart0] <;> apply h_fixed
      · exact congrArg QuaternionAlgebra.re hσ_x
      · exact congrArg QuaternionAlgebra.imI hσ_x
      · exact congrArg QuaternionAlgebra.imJ hσ_x
      · exact congrArg QuaternionAlgebra.imK hσ_x
    have hnrd_d0 : D.nrd (carayolPart0 d x) ≠ 0 := fun h0 ↦ by
      have hq0 : quatNrd x = 0 := by
        rw [← hx_eq, quatNrd_quatMap]
        change algebraMap F E (D.nrd (carayolPart0 d x)) = 0; rw [h0, map_zero]
      have hx_unit : IsUnit x := ⟨⟨x, e0 • (g⁻¹ : (carayolAlg D E)ˣ).val,
        by rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ he0_ne, one_smul,
          ← Units.val_mul, mul_inv_cancel, Units.val_one],
        by rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ he0_ne, one_smul,
          ← Units.val_mul, inv_mul_cancel, Units.val_one]⟩, rfl⟩
      obtain ⟨y, hy⟩ := hx_unit.exists_right_inv
      have h1 : quatNrd x * quatNrd y = 1 := by rw [← map_mul, hy, map_one]
      rw [hq0, zero_mul] at h1; exact zero_ne_one h1
    let d0_val := carayolPart0 d x
    let d0_inv : D.Carrier := (D.nrd d0_val)⁻¹ • star d0_val
    have hd0_mul : d0_val * d0_inv = 1 := by
      dsimp only [d0_inv]; rw [mul_smul_comm, quat_mul_star_eq_nrd]
      ext <;> simp [smul_eq_mul]; exact inv_mul_cancel₀ hnrd_d0
    have hd0_inv_mul : d0_inv * d0_val = 1 := by
      dsimp only [d0_inv]; rw [smul_mul_assoc, quat_star_mul_eq_nrd]
      ext <;> simp [smul_eq_mul]; exact inv_mul_cancel₀ hnrd_d0
    let d₀ : D.Carrierˣ := ⟨d0_val, d0_inv, hd0_mul, hd0_inv_mul⟩
    have hg_eq : g.val = e.val • quatMap (algebraMap F E) d₀.val := by
      change g.val = e0 • quatMap (algebraMap F E) (carayolPart0 d x)
      rw [hx_eq, smul_smul, mul_inv_cancel₀ he0_ne, one_smul]
    refine ⟨d₀, e, q, hg_eq, ?_⟩
    have hmul := carayolAlg_mul_carayolStar (D := D) (d := d) e.val d₀.val
    rw [← hg_eq, hq] at hmul
    exact congrArg QuaternionAlgebra.re hmul.symm
  · rintro ⟨d₀, e, q, hg_eq, hnorm⟩
    refine ⟨q, ?_⟩
    rw [hg_eq, carayolAlg_mul_carayolStar (D := D) (d := d) e.val d₀.val, hnorm]

/-- Carrier of the finite-adelic Carayol similitude group `G'(𝔸_f)`. -/
def carayolSimilAdelicSet (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] : Set (carayolAdelicUnits D (cmCompositum F d)) :=
  {g | ∃ (c : ℚ) (ε : (New.Ô ℚ)ˣ), 0 < c ∧
    g.val * carayolStarAdelic g.val =
      carayolCMInclAdelic D (cmCompositum F d)
        (New.finAdeleIncl ℚ (cmCompositum F d) ((c : New.𝔸f ℚ) * (ε.val : New.𝔸f ℚ)))}

theorem carayolSimilAdelicSet_subgroup_props (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] :
    (1 : carayolAdelicUnits D (cmCompositum F d)) ∈ carayolSimilAdelicSet D d ∧
    (∀ {g₁ g₂}, g₁ ∈ carayolSimilAdelicSet D d → g₂ ∈ carayolSimilAdelicSet D d →
      g₁ * g₂ ∈ carayolSimilAdelicSet D d) ∧
    (∀ {g}, g ∈ carayolSimilAdelicSet D d → g⁻¹ ∈ carayolSimilAdelicSet D d) := by
  let E := cmCompositum F d
  have hF := cmCompositum_star_algebraMap F d
  have h1 : carayolStarAdelic (1 : carayolAdelicAlg D E) = 1 := by ext <;> simp [carayolStarAdelic]
  refine ⟨⟨1, 1, one_pos, by simp [h1]⟩, ?_, ?_⟩
  · rintro g₁ g₂ ⟨c₁, ε₁, hc₁, h₁⟩ ⟨c₂, ε₂, hc₂, h₂⟩
    exact ⟨c₁ * c₂, ε₁ * ε₂, mul_pos hc₁ hc₂, carayolSimilAdelic_mul_eq h₁ h₂⟩
  · rintro g ⟨c, ε, hc, hg⟩
    refine ⟨c⁻¹, ε⁻¹, inv_pos.mpr hc, simil_inv_eq h1 (carayolStarAdelic_mul hF)
      g (by
        change carayolCMInclAdelic D E _ * carayolCMInclAdelic D E _ = 1
        rw [← map_mul, ← map_mul, ← map_one (carayolCMInclAdelic D E), ← map_one (New.finAdeleIncl ℚ E)]
        congr 2
        have hcc' : (c : New.𝔸f ℚ) * ((c⁻¹ : ℚ) : New.𝔸f ℚ) = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hc.ne', map_one]
        have hεε' : (ε.val : New.𝔸f ℚ) * ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) = 1 := by
          exact_mod_cast (show (ε * ε⁻¹ : (New.Ô ℚ)ˣ).val.val = 1 by simp)
        rw [mul_mul_mul_comm, hcc', hεε', mul_one])
      (fun x ↦ quat_central_mul _ x) hg⟩

/-- Finite-adelic Carayol similitude group `G'(𝔸_f) ≤ B(𝔸_f)ˣ`. -/
def carayolSimilAdelic (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] :
    Subgroup (carayolAdelicUnits D (cmCompositum F d)) where
  carrier := carayolSimilAdelicSet D d
  one_mem' := (carayolSimilAdelicSet_subgroup_props D d).1
  mul_mem' := (carayolSimilAdelicSet_subgroup_props D d).2.1
  inv_mem' := (carayolSimilAdelicSet_subgroup_props D d).2.2

/-- Uniqueness of the positive rational factor `c` in `c · ε` inside `(𝔸_ℚ^f)ˣ`. -/
theorem rat_pos_mul_unit_Ô_inj {c₁ c₂ : ℚ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {ε₁ ε₂ : (New.Ô ℚ)ˣ} (h : (c₁ : New.𝔸f ℚ) * (ε₁.val : New.𝔸f ℚ) =
      (c₂ : New.𝔸f ℚ) * (ε₂.val : New.𝔸f ℚ)) : c₁ = c₂ := by
  have hint (a b : ℚ) (hb : b ≠ 0) (u₁ u₂ : (New.Ô ℚ)ˣ)
      (hab : (a : New.𝔸f ℚ) * (u₁.val : New.𝔸f ℚ) = (b : New.𝔸f ℚ) * (u₂.val : New.𝔸f ℚ)) :
      ∃ n : ℤ, (n : ℚ) = a / b := by
    have heq : algebraMap ℚ (New.𝔸f ℚ) (a / b) = ((u₂ * u₁⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) := by
      have hb_inv : (b : New.𝔸f ℚ) * ((b⁻¹ : ℚ) : New.𝔸f ℚ) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hb, map_one]
      have hu_inv : (u₁.val : New.𝔸f ℚ) * ((u₁⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) = 1 := by
        exact_mod_cast (show (u₁ * u₁⁻¹ : (New.Ô ℚ)ˣ).val.val = 1 by simp)
      calc algebraMap ℚ (New.𝔸f ℚ) (a / b)
          = (a : New.𝔸f ℚ) * ((b⁻¹ : ℚ) : New.𝔸f ℚ) *
              ((u₁.val : New.𝔸f ℚ) * ((u₁⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ)) := by
            rw [div_eq_mul_inv, map_mul, hu_inv, mul_one]
        _ = (b : New.𝔸f ℚ) * (u₂.val : New.𝔸f ℚ) *
              (((b⁻¹ : ℚ) : New.𝔸f ℚ) * ((u₁⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ)) := by
            rw [mul_mul_mul_comm, hab]
        _ = ((u₂ * u₁⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) := by
            rw [mul_mul_mul_comm, hb_inv, one_mul]; rfl
    exact IsIntegrallyClosed.isIntegral_iff.mp
      (New.algebraMap_mem_Ô.mp (heq ▸ (u₂ * u₁⁻¹).val.property))
  obtain ⟨n, hn⟩ := hint c₁ c₂ hc₂.ne' ε₁ ε₂ h
  obtain ⟨m, hm⟩ := hint c₂ c₁ hc₁.ne' ε₂ ε₁ h.symm
  have hnm : n * m = 1 := by
    exact_mod_cast (show ((n * m : ℤ) : ℚ) = 1 by
      push_cast; rw [hn, hm, div_mul_div_cancel₀ hc₂.ne', div_self hc₁.ne'])
  have hn_pos : 0 < n := by exact_mod_cast (show (0 : ℚ) < n by rw [hn]; exact div_pos hc₁ hc₂)
  have hn1 : n = 1 := Int.eq_one_of_mul_eq_one_right hn_pos.le hnm
  rw [hn1, Int.cast_one] at hn
  exact (div_eq_one_iff_eq hc₂.ne').mp hn.symm

/-- The unique positive rational similitude scale `c > 0` of `g ∈ G'(𝔸_f)`. -/
def carayolSimilScaleVal {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (g : carayolSimilAdelic D d) : ℚ :=
  g.property.choose

theorem carayolSimilScaleVal_pos {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (g : carayolSimilAdelic D d) :
    0 < carayolSimilScaleVal g :=
  g.property.choose_spec.choose_spec.1

theorem carayolSimilScaleVal_mul {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (g₁ g₂ : carayolSimilAdelic D d) :
    carayolSimilScaleVal (g₁ * g₂) = carayolSimilScaleVal g₁ * carayolSimilScaleVal g₂ := by
  let E := cmCompositum F d
  have h₁ := g₁.property.choose_spec.choose_spec.2
  have h₂ := g₂.property.choose_spec.choose_spec.2
  have h₁₂ := (g₁ * g₂).property.choose_spec.choose_spec.2
  have hprod := carayolSimilAdelic_mul_eq (g₁ := g₁.val) (g₂ := g₂.val) h₁ h₂
  have heq_cm : carayolCMInclAdelic D E (New.finAdeleIncl ℚ E _) =
      carayolCMInclAdelic D E (New.finAdeleIncl ℚ E _) := h₁₂.symm.trans hprod
  have hinj_cm : Function.Injective (carayolCMInclAdelic D E) := fun _ _ hxy ↦
    congrArg QuaternionAlgebra.re hxy
  exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos (g₁ * g₂))
    (mul_pos (carayolSimilScaleVal_pos g₁) (carayolSimilScaleVal_pos g₂))
    (New.adeleMap_injective (algebraMap ℚ E) (hinj_cm heq_cm))

theorem diagEmbE_mem_carayolSimilAdelic {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {g : (carayolAlg D (cmCompositum F d))ˣ}
    (hg : g ∈ carayolSimilRatPos D d) :
    Units.map (carayolDiagEmbE D (cmCompositum F d)).toMonoidHom g ∈ carayolSimilAdelic D d := by
  obtain ⟨q, hq_pos, hq⟩ := hg
  refine ⟨q, 1, hq_pos, ?_⟩
  change carayolDiagEmbE D (cmCompositum F d) g.val *
      carayolStarAdelic (carayolDiagEmbE D (cmCompositum F d) g.val) = _
  rw [carayolStarAdelic_diagEmbE, ← map_mul, hq]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [carayolDiagEmbE, quatMap, carayolCMInclAdelic, New.adeleMap_algebraMap]

theorem carayolQuatNormOne_mem_simil {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {g : D.QuatAdelic}
    (hg : ∀ v : New.FinPlace F, quatNrd (D.evalAt v g).val = 1) :
    carayolQuatInclAdelic D (cmCompositum F d) g ∈ carayolSimilAdelic D d := by
  have hF := cmCompositum_star_algebraMap F d
  refine ⟨1, 1, one_pos, ?_⟩
  have hnrd1 : quatNrd g.val = 1 := by
    refine Subtype.ext (funext fun v ↦ ?_)
    have hv := hg v
    have hcomp : quatNrd (D.evalAt v g).val = New.evalAt v (quatNrd g.val) := by
      change quatNrd (quatMap (New.evalAt v) g.val) = New.evalAt v (quatNrd g.val)
      exact quatNrd_quatMap (New.evalAt v) g.val
    rw [hcomp] at hv; exact hv
  have hstar_mul : g.val * star g.val = 1 := by rw [quat_mul_star_eq_nrd, hnrd1]; rfl
  change carayolQuatInclRing D (cmCompositum F d) g.val *
      carayolStarAdelic (carayolQuatInclRing D (cmCompositum F d) g.val) = _
  rw [carayolStarAdelic_quatIncl hF, ← map_mul, hstar_mul, map_one]
  simp [carayolCMInclAdelic]

end Lib.HilbertGalois.Carayol
