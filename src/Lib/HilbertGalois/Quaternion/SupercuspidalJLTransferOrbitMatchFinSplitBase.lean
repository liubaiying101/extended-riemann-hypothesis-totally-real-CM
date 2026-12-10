module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferEmbed
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinSplitField
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinSplitFieldBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Split quadratic element inside `elemCentralizer δ`

Provides `quat_carrier_nrd_pos_of_def` and `exists_split_quat_alg_elt` for definite `D` when
`δ ∉ D.centerUnits` is not `v₀`-elliptic.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain NumberField Polynomial Lib.HilbertModularForms
open scoped Classical Quaternion nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma quat_carrier_nrd_pos_of_def (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (τ : InfinitePlace F) {x : D.Carrier} (hx : x ≠ 0) :
    0 < realEmb τ (D.nrd x) := by
  have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by
    simpa [D.isSplitAtInfPlace_iff τ] using hdef τ
  have ha : realEmb τ D.a < 0 := lt_of_le_of_ne hle.1 ((_root_.map_ne_zero _).mpr D.ha)
  have hb : realEmb τ D.b < 0 := lt_of_le_of_ne hle.2 ((_root_.map_ne_zero _).mpr D.hb)
  have hre : realEmb τ (D.nrd x) =
      (realEmb τ x.re) ^ 2 + (-realEmb τ D.a) * (realEmb τ x.imI) ^ 2 +
        (-realEmb τ D.b) * (realEmb τ x.imJ) ^ 2 +
        ((-realEmb τ D.a) * (-realEmb τ D.b)) * (realEmb τ x.imK) ^ 2 := by
    simp [QuatAlg.nrd, quatNrd]; ring
  rw [hre]
  have h1 : 0 ≤ (realEmb τ x.re) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (-realEmb τ D.a) * (realEmb τ x.imI) ^ 2 := mul_nonneg (neg_pos.mpr ha).le (sq_nonneg _)
  have h3 : 0 ≤ (-realEmb τ D.b) * (realEmb τ x.imJ) ^ 2 := mul_nonneg (neg_pos.mpr hb).le (sq_nonneg _)
  have h4 : 0 ≤ ((-realEmb τ D.a) * (-realEmb τ D.b)) * (realEmb τ x.imK) ^ 2 :=
    mul_nonneg (mul_nonneg (neg_pos.mpr ha).le (neg_pos.mpr hb).le) (sq_nonneg _)
  refine lt_of_le_of_ne (by linarith) fun h0 ↦ hx ?_
  have hr0 : (realEmb τ x.re) ^ 2 = 0 := by linarith
  have hi0 : (-realEmb τ D.a) * (realEmb τ x.imI) ^ 2 = 0 := by linarith
  have hj0 : (-realEmb τ D.b) * (realEmb τ x.imJ) ^ 2 = 0 := by linarith
  have hk0 : ((-realEmb τ D.a) * (-realEmb τ D.b)) * (realEmb τ x.imK) ^ 2 = 0 := by linarith
  have hre0 : x.re = 0 := (RingHom.injective (realEmb τ)).eq_iff.mp <| by
    simpa [map_zero] using sq_eq_zero_iff.mp hr0
  have himI0 : x.imI = 0 := (RingHom.injective (realEmb τ)).eq_iff.mp <| by
    simpa [map_zero] using sq_eq_zero_iff.mp ((mul_eq_zero.mp hi0).resolve_left (neg_pos.mpr ha).ne')
  have himJ0 : x.imJ = 0 := (RingHom.injective (realEmb τ)).eq_iff.mp <| by
    simpa [map_zero] using sq_eq_zero_iff.mp ((mul_eq_zero.mp hj0).resolve_left (neg_pos.mpr hb).ne')
  have himK0 : x.imK = 0 := (RingHom.injective (realEmb τ)).eq_iff.mp <| by
    simpa [map_zero] using sq_eq_zero_iff.mp ((mul_eq_zero.mp hk0).resolve_left
      (mul_pos (neg_pos.mpr ha) (neg_pos.mpr hb)).ne')
  exact QuaternionAlgebra.ext hre0 himI0 himJ0 himK0

private lemma def_trd_sq_lt_four_nrd (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    {δ : D.Carrierˣ} (hnc : δ ∉ D.centerUnits) (τ : InfinitePlace F) :
    (realEmb τ (D.trd δ.1)) ^ 2 < 4 * realEmb τ (D.nrd δ.1) := by
  let x : D.Carrier := ⟨0, δ.1.imI, δ.1.imJ, δ.1.imK⟩
  have hx : x ≠ 0 := fun h0 ↦ hnc ⟨Units.mk0 δ.1.re (fun hr ↦ δ.ne_zero (QuaternionAlgebra.ext hr
    (congrArg QuaternionAlgebra.imI h0 : δ.1.imI = 0)
    (congrArg QuaternionAlgebra.imJ h0 : δ.1.imJ = 0)
    (congrArg QuaternionAlgebra.imK h0 : δ.1.imK = 0))), Units.ext (QuaternionAlgebra.ext
      (by simp [QuatAlg.centerUnitsHom, Algebra.algebraMap_eq_smul_one])
      (by simp [QuatAlg.centerUnitsHom, Algebra.algebraMap_eq_smul_one]
          exact (congrArg QuaternionAlgebra.imI h0).symm)
      (by simp [QuatAlg.centerUnitsHom, Algebra.algebraMap_eq_smul_one]
          exact (congrArg QuaternionAlgebra.imJ h0).symm)
      (by simp [QuatAlg.centerUnitsHom, Algebra.algebraMap_eq_smul_one]
          exact (congrArg QuaternionAlgebra.imK h0).symm))⟩
  have hdiff : 4 * realEmb τ (D.nrd δ.1) - (realEmb τ (D.trd δ.1)) ^ 2 =
      4 * realEmb τ (D.nrd x) := by
    simp [x, QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd, map_ofNat]
    ring
  linarith [quat_carrier_nrd_pos_of_def D hdef τ hx]

omit [NumberField F] [IsTotallyReal F] in
private lemma quad_irreducible_of_no_roots {t n : F}
    (hno : ∀ x : F, x ^ 2 - t * x + n ≠ 0) :
    Irreducible (X ^ 2 - C t * X + C n : F[X]) := by
  let p : F[X] := X ^ 2 - C t * X + C n
  obtain ⟨hp_monic, hp_deg⟩ := quad_monic_deg t n
  have hp0 : p ≠ 0 := hp_monic.ne_zero
  refine ⟨fun hu ↦ by have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := fun h0 ↦ hp0 (hab.trans (by rw [h0, zero_mul]))
  have hb0 : b ≠ 0 := fun h0 ↦ hp0 (hab.trans (by rw [h0, mul_zero]))
  have hdeg : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hp_deg]
  by_cases ha_deg : a.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg]
    exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (by
      intro h; apply ha0; rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg, h, map_zero]))
  · by_cases hb_deg : b.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg]
      exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (by
        intro h; apply hb0; rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg, h, map_zero]))
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      let r : F := -(a.coeff 0) / a.coeff 1
      have har : a.eval r = 0 := by
        have ha_eq : a = C (a.coeff 0) + C (a.coeff 1) * X := by
          ext k; rcases k with _ | _ | k
          · simp
          · simp
          · simp only [coeff_add, coeff_C_succ, coeff_C_mul_X, zero_add]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [ha_eq]; simp [r]
        have ha1_ne : a.coeff 1 ≠ 0 := by
          rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        field_simp; ring
      have hpr : p.eval r = 0 := by
        show (X ^ 2 - C t * X + C n).eval r = 0
        rw [hab, Polynomial.eval_mul, har, zero_mul]
      exact hno r (by simpa [p] using hpr)

theorem exists_split_quat_alg_elt (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (v₀ : New.FinPlace F) {δ : D.Carrierˣ} (hnc : δ ∉ D.centerUnits)
    (hnell : ¬ IsEllipticAtPlace D v₀ δ) :
    ∃ (r₁ r₂ : New.LocField v₀) (u : D.Carrierˣ) (c d : F),
      r₁ ≠ r₂ ∧
      algebraMap F (New.LocField v₀) (D.trd δ.1) = r₁ + r₂ ∧
      algebraMap F (New.LocField v₀) (D.nrd δ.1) = r₁ * r₂ ∧
      u ∈ elemCentralizer δ ∧
      u.1 = c • (1 : D.Carrier) + d • δ.1 ∧
      Valued.v (algebraMap F (New.LocField v₀) c + algebraMap F (New.LocField v₀) d * r₁) ≠
        Valued.v (algebraMap F (New.LocField v₀) c + algebraMap F (New.LocField v₀) d * r₂) ∧
      (∀ w : New.FinPlace F, w ≠ v₀ →
        Valued.v (algebraMap F (New.LocField w) (D.nrd u.1)) = 1 ∧
        algebraMap F (New.LocField w) (D.trd u.1) ∈ New.LocInt w) := by
  have hnot : ∃ r₁ r₂ : New.LocField v₀,
      algebraMap F (New.LocField v₀) (D.trd δ.1) = r₁ + r₂ ∧
      algebraMap F (New.LocField v₀) (D.nrd δ.1) = r₁ * r₂ := by
    by_contra h; exact hnell (fun r₁ r₂ h1 ↦ h ⟨r₁, r₂, h1⟩)
  obtain ⟨r₁, r₂, htr, hnrd⟩ := hnot
  let t := D.trd δ.1; let n := D.nrd δ.1
  let τ : InfinitePlace F := Classical.arbitrary _
  have hdisc := def_trd_sq_lt_four_nrd D hdef hnc τ
  have hr12 : r₁ ≠ r₂ := by
    intro r_eq; subst r_eq
    have h0 : algebraMap F (New.LocField v₀) (4 * n - t ^ 2) = 0 := by
      rw [map_sub, map_mul, map_ofNat, map_pow, htr, hnrd]; ring
    have h0' : 4 * n - t ^ 2 = 0 := RingHom.injective (algebraMap F (New.LocField v₀)) (by simpa using h0)
    have h4 : 4 * realEmb τ n - (realEmb τ t) ^ 2 = 0 := by
      have := congrArg (realEmb τ) h0'
      simpa only [map_sub, map_mul, map_ofNat, map_pow, map_zero] using this
    linarith
  have hp_irr : Irreducible (X ^ 2 - C t * X + C n : F[X]) := by
    refine quad_irreducible_of_no_roots fun x hx ↦ ?_
    have hx' : (realEmb τ x) ^ 2 - realEmb τ t * realEmb τ x + realEmb τ n = 0 := by
      have := congrArg (realEmb τ) hx
      simpa only [map_add, map_sub, map_mul, map_pow, map_zero] using this
    have hsq : (2 * realEmb τ x - realEmb τ t) ^ 2 + (4 * realEmb τ n - (realEmb τ t) ^ 2) = 0 := by
      linear_combination 4 * hx'
    nlinarith [sq_nonneg (2 * realEmb τ x - realEmb τ t)]
  obtain ⟨c, d, hcn_ne, hv_ne, hw_int⟩ := exists_split_prime_of_quad v₀ t n hp_irr hr12 htr hnrd
  let u_val : D.Carrier := c • (1 : D.Carrier) + d • δ.1
  let u_conj : D.Carrier := (c + t * d) • (1 : D.Carrier) - d • δ.1
  have htrd_u : D.trd u_val = 2 * c + t * d := by
    simp [u_val, QuatAlg.trd, quatTrd, t]; ring
  have hnrd_u : D.nrd u_val = c ^ 2 + t * c * d + n * d ^ 2 := by
    simp [u_val, QuatAlg.nrd, quatNrd, t, n, QuatAlg.trd, quatTrd]; ring
  have hδ_sq : δ.1 * δ.1 = t • δ.1 - n • (1 : D.Carrier) := by
    ext <;> simp [t, n, QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd, LinearMap.coe_mk, AddHom.coe_mk] <;>
      ring
  have hmul1 : u_val * u_conj = (c ^ 2 + t * c * d + n * d ^ 2) • (1 : D.Carrier) := by
    calc u_val * u_conj
        = (c * (c + t * d)) • (1 : D.Carrier) + (t * d ^ 2) • δ.1 - (d ^ 2) • (δ.1 * δ.1) := by
          simp only [u_val, u_conj, add_mul, mul_sub, smul_mul_assoc,
            mul_smul_comm, one_mul, mul_one]; module
      _ = (c ^ 2 + t * c * d + n * d ^ 2) • (1 : D.Carrier) := by
          rw [hδ_sq, smul_sub, smul_smul]; module
  have hmul2 : u_conj * u_val = (c ^ 2 + t * c * d + n * d ^ 2) • (1 : D.Carrier) := by
    calc u_conj * u_val
        = (c * (c + t * d)) • (1 : D.Carrier) + (t * d ^ 2) • δ.1 - (d ^ 2) • (δ.1 * δ.1) := by
          simp only [u_val, u_conj, sub_mul, mul_add, smul_mul_assoc,
            mul_smul_comm, one_mul, mul_one]; module
      _ = (c ^ 2 + t * c * d + n * d ^ 2) • (1 : D.Carrier) := by
          rw [hδ_sq, smul_sub, smul_smul]; module
  let u : D.Carrierˣ :=
    { val := u_val
      inv := (c ^ 2 + t * c * d + n * d ^ 2)⁻¹ • u_conj
      val_inv := by rw [mul_smul_comm, hmul1, smul_smul, inv_mul_cancel₀ hcn_ne, one_smul]
      inv_val := by rw [smul_mul_assoc, hmul2, smul_smul, inv_mul_cancel₀ hcn_ne, one_smul] }
  have hu_cent : u ∈ elemCentralizer δ := by
    change u * δ = δ * u; apply Units.ext
    change u_val * δ.1 = δ.1 * u_val
    simp only [u_val, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  refine ⟨r₁, r₂, u, c, d, hr12, htr, hnrd, hu_cent, rfl, hv_ne, fun w hw ↦ ?_⟩
  rw [hnrd_u, htrd_u]; exact hw_int w hw

end Lib.HilbertGalois.SJL
