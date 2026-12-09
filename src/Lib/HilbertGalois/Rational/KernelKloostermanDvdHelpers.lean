module

public import Lib.HilbertGalois.Rational.KernelFourierDefs
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.RealQuadDifferent
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma

/-!
# Reparametrization helpers for `KernelKloostermanDvd`
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

def dvdCexpDiv (M : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (M : ℂ))

def dvdQuadPt {d : ℕ} (hd8 : d % 8 = 1) (u v : ℤ) : 𝓞 (realQuadField d) :=
  (u : 𝓞 (realQuadField d)) + (v : 𝓞 (realQuadField d)) * realQuadOmega d hd8

theorem dvdRealQuadSqrtInt_sq (d : ℕ) : realQuadSqrtInt d ^ 2 = (d : 𝓞 (realQuadField d)) :=
  Subtype.ext (Subtype.ext (realQuadSqrt_sq d))

theorem dvdRealQuadSqrtInt_eq_omega {d : ℕ} (hd8 : d % 8 = 1) :
    realQuadSqrtInt d = (-1 : ℤ) + (2 : ℤ) * realQuadOmega d hd8 := by
  apply Subtype.ext; push_cast
  change realQuadSqrtMem d = (-1 : realQuadField d) + 2 * ((1 + realQuadSqrtMem d) / 2); ring


private lemma realQuadSymp_mul_sqrt_aux {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (ν w : 𝓞 (realQuadField d)) :
    realQuadSymp d ν (realQuadSqrtInt d * w) = realQuadTrace d (realQuadConj d ν * w) := by
  let _ := hd8; rw [realQuadSymp]
  have hmul : realQuadConj d ν * (realQuadSqrtInt d * w) * realQuadSqrtInt d =
      (d : ℤ) • (realQuadConj d ν * w) := by
    rw [zsmul_eq_mul, Int.cast_natCast]; linear_combination (realQuadConj d ν * w) * dvdRealQuadSqrtInt_sq d
  rw [hmul, realQuadTrace, LinearMap.map_smul, smul_eq_mul]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne_zero)

theorem dvdSum_range_cexp_eq (M : ℕ) (hM : 0 < M) (z : ℤ) :
    ∑ T ∈ Finset.range M, dvdCexpDiv M ((T : ℤ) * z) = if (M : ℤ) ∣ z then (M : ℂ) else 0 := by
  let ζ := dvdCexpDiv M z
  have hterm : ∀ T : ℕ, dvdCexpDiv M ((T : ℤ) * z) = ζ ^ T := fun T ↦ by
    dsimp [ζ, dvdCexpDiv]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  simp_rw [hterm]; have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  by_cases hdiv : (M : ℤ) ∣ z
  · obtain ⟨k, rfl⟩ := hdiv
    have hζ1 : ζ = 1 := by
      dsimp [ζ, dvdCexpDiv]
      rw [show 2 * Real.pi * Complex.I * (((M : ℤ) * k : ℤ) : ℂ) / (M : ℂ) =
        (k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hζ1]
  · simp only [hdiv, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := fun hζ1 ↦ by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hζ1
      have h1 : (z : ℂ) / (M : ℂ) = (k : ℂ) := mul_left_cancel₀
        (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * Real.pi * Complex.I : ℂ) ≠ 0) (by linear_combination hk)
      exact hdiv ⟨k, Int.cast_injective (α := ℂ) (by push_cast; rw [← h1]; field_simp)⟩
    have hζM : ζ ^ M = 1 := by
      dsimp [ζ, dvdCexpDiv]; rw [← Complex.exp_natCast_mul, show (M : ℂ) * (2 * Real.pi * Complex.I *
        (z : ℂ) / (M : ℂ)) = z * (2 * Real.pi * Complex.I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I z
    rw [geom_sum_eq hζ_ne M, hζM, sub_self, zero_div]

theorem dvdCexpDiv_periodic (M : ℕ) (hM : M ≠ 0) {a b : ℤ} (h : (M : ℤ) ∣ a - b) :
    dvdCexpDiv M a = dvdCexpDiv M b := by
  obtain ⟨k, hk⟩ := h; have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM; dsimp [dvdCexpDiv]
  rw [show 2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ) = 2 * Real.pi * Complex.I * (b : ℂ) / (M : ℂ) +
    (k : ℤ) * (2 * Real.pi * Complex.I) by rw [show a = b + k * M by linarith]; push_cast; field_simp]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem dvdRealQuadNorm_add_mul_int (d : ℕ) (hd : d.Prime) (hd8 : d % 8 = 1)
    (s : ℤ) (y z : 𝓞 (realQuadField d)) :
    realQuadNorm d (y + (s : 𝓞 (realQuadField d)) * z) =
      realQuadNorm d y + s * realQuadTrace d (realQuadConj d y * z) + s ^ 2 * realQuadNorm d z := by
  apply Int.cast_injective (α := 𝓞 (realQuadField d)); rw [← realQuadConj_mul_self hd hd8]
  simp only [map_add, map_mul, map_intCast, Int.cast_add, Int.cast_mul, Int.cast_pow]
  have htr : ((realQuadTrace d (realQuadConj d y * z) : ℤ) : 𝓞 (realQuadField d)) =
      realQuadConj d y * z + y * realQuadConj d z := by
    rw [← realQuadConj_add_self hd hd8, map_mul, realQuadConj_involutive hd]
  rw [htr, ← realQuadConj_mul_self hd hd8 y, ← realQuadConj_mul_self hd hd8 z]; ring

theorem dvdRealQuadSymp_congr {d M : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (ν : 𝓞 (realQuadField d)) {y₁ y₂ z : 𝓞 (realQuadField d)} (hy : y₁ = y₂ + (M : 𝓞 (realQuadField d)) * z) :
    (M : ℤ) ∣ realQuadSymp d ν y₁ - realQuadSymp d ν y₂ := by
  have hz : realQuadModD hd hd8 (realQuadConj d ν * z * realQuadSqrtInt d) = 0 := by
    rw [map_mul, (realQuadModD_eq_zero_iff hd hd8 _).mpr dvd_rfl, mul_zero]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
    (by rw [(realQuadModD_conj_norm_trace hd hd8 _).2.2, hz, mul_zero])
  have htr : realQuadTrace d (realQuadConj d ν * y₁ * realQuadSqrtInt d) =
      realQuadTrace d (realQuadConj d ν * y₂ * realQuadSqrtInt d) + ((M : ℤ) * k) * (d : ℤ) := by
    rw [realQuadTrace, show realQuadConj d ν * y₁ * realQuadSqrtInt d = realQuadConj d ν * y₂ * realQuadSqrtInt d +
      (M : ℤ) • (realQuadConj d ν * z * realQuadSqrtInt d) by rw [hy, zsmul_eq_mul]; push_cast; ring,
      map_add, map_smul, smul_eq_mul, ← realQuadTrace, ← realQuadTrace, hk]; ring
  rw [realQuadSymp, realQuadSymp, htr, Int.add_ediv_of_dvd_right (dvd_mul_left (d : ℤ) _),
    Int.mul_ediv_cancel _ (by exact_mod_cast hd.ne_zero)]
  exact ⟨k, by ring⟩

theorem dvdSum_range_eq_zmod (M : ℕ) [NeZero M] (f : ℕ → ℂ) :
    ∑ u ∈ Finset.range M, f u = ∑ u : ZMod M, f u.val :=
  (Finset.sum_bij (fun (u : ZMod M) _ ↦ u.val) (fun u _ ↦ Finset.mem_range.mpr u.val_lt)
    (fun u₁ _ u₂ _ h ↦ by rw [← ZMod.natCast_zmod_val u₁, ← ZMod.natCast_zmod_val u₂, h])
    (fun u hu ↦ ⟨(u : ZMod M), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hu)⟩)
    fun _ _ ↦ rfl).symm

theorem dvdZmod_sqrt_coord {d M : ℕ} [NeZero M] (hd8 : d % 8 = 1) (u v : ZMod M) :
    let k₀ : ℤ := ((d : ℤ) - 1) / 4
    let φx : ZMod M × ZMod M := (-u + ((2 * k₀ : ℤ) : ZMod M) * v, 2 * u + v)
    ∃ z : 𝓞 (realQuadField d),
      realQuadSqrtInt d * dvdQuadPt hd8 u.val v.val = dvdQuadPt hd8 φx.1.val φx.2.val + (M : 𝓞 (realQuadField d)) * z := by
  intro k₀ φx
  obtain ⟨z₁, hz₁⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (φx.1.val : ℤ) (-u.val + 2 * k₀ * v.val : ℤ) M).mp
    (by simp [φx])
  obtain ⟨z₂, hz₂⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (φx.2.val : ℤ) (2 * u.val + v.val : ℤ) M).mp
    (by simp [φx])
  refine ⟨dvdQuadPt hd8 z₁ z₂, ?_⟩
  have hmul : realQuadSqrtInt d * dvdQuadPt hd8 u.val v.val = dvdQuadPt hd8 (-u.val + 2 * k₀ * v.val) (2 * u.val + v.val) := by
    dsimp [dvdQuadPt]; rw [dvdRealQuadSqrtInt_eq_omega hd8]; push_cast
    linear_combination 2 * (v.val : 𝓞 (realQuadField d)) * realQuadOmega_sq hd8
  rw [hmul]; dsimp [dvdQuadPt]
  have h1' : ((-u.val + 2 * k₀ * v.val : ℤ) : 𝓞 (realQuadField d)) =
      (φx.1.val : 𝓞 (realQuadField d)) + (M : 𝓞 (realQuadField d)) * z₁ := by exact_mod_cast (by linarith : (-u.val + 2 * k₀ * v.val : ℤ) = φx.1.val + M * z₁)
  have h2' : ((2 * u.val + v.val : ℤ) : 𝓞 (realQuadField d)) =
      (φx.2.val : 𝓞 (realQuadField d)) + (M : 𝓞 (realQuadField d)) * z₂ := by exact_mod_cast (by linarith : (2 * u.val + v.val : ℤ) = φx.2.val + M * z₂)
  rw [h1', h2']; push_cast; ring

theorem dvdZmod_sqrt_sum_eq {d M' M : ℕ} [Fact d.Prime] [NeZero M] (hd8 : d % 8 = 1) (hM' : 0 < M') (hM : M = d * M')
    (g : ZMod M × ZMod M → ℂ) :
    (d : ℂ) * ∑ y ∈ (Finset.univ : Finset (ZMod M × ZMod M)).filter
        (fun y ↦ realQuadSqrtInt d ∣ dvdQuadPt hd8 y.1.val y.2.val), g y =
      ∑ x : ZMod M × ZMod M, g (-x.1 + ((2 * (((d : ℤ) - 1) / 4) : ℤ) : ZMod M) * x.2, 2 * x.1 + x.2) := by
  have hd : d.Prime := Fact.out; set k₀ : ℤ := ((d : ℤ) - 1) / 4
  have hk₀ : 1 + 4 * k₀ = (d : ℤ) := by dsimp [k₀]; omega
  let φ : ZMod M × ZMod M →+ ZMod M × ZMod M :=
    { toFun := fun x ↦ (-x.1 + ((2 * k₀ : ℤ) : ZMod M) * x.2, 2 * x.1 + x.2)
      map_zero' := by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp <;> ring }
  have hfib : ∀ y ∈ (Finset.univ : Finset (ZMod M × ZMod M)).filter
        (fun y ↦ realQuadSqrtInt d ∣ dvdQuadPt hd8 y.1.val y.2.val),
      ((Finset.univ : Finset (ZMod M × ZMod M)).filter fun x ↦ φ x = y).card = d := by
    intro ⟨p, q⟩ hy
    have hd2 : d ≠ 2 := by omega
    have h2d : (2 : ZMod d) ≠ 0 := fun h ↦
      hd2 ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 d).mp h) |>.resolve_left hd.ne_one)
    have homega : realQuadModD hd hd8 (realQuadOmega d hd8) = (2 : ZMod d)⁻¹ := by
      have h0 := (realQuadModD_eq_zero_iff hd hd8 (realQuadSqrtInt d)).mpr dvd_rfl
      rw [dvdRealQuadSqrtInt_eq_omega hd8, map_add, map_mul, map_intCast, map_intCast] at h0
      exact mul_left_cancel₀ h2d (by rw [mul_inv_cancel₀ h2d]; linear_combination h0)
    have hmod : (p.val : ZMod d) + (q.val : ZMod d) * (2 : ZMod d)⁻¹ = 0 := by
      have h0 := (realQuadModD_eq_zero_iff hd hd8 _).mpr (Finset.mem_filter.mp hy).2
      rw [show dvdQuadPt hd8 p.val q.val = (p.val : 𝓞 (realQuadField d)) + (q.val : 𝓞 (realQuadField d)) *
        realQuadOmega d hd8 by dsimp [dvdQuadPt]; norm_cast, map_add, map_mul, map_natCast, map_natCast, homega] at h0
      exact h0
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp (show ((2 * p.val + q.val : ℤ) : ZMod d) = 0 by
      calc ((2 * p.val + q.val : ℤ) : ZMod d)
          = 2 * (p.val : ZMod d) + (q.val : ZMod d) * (2 * (2 : ZMod d)⁻¹) := by push_cast; rw [mul_inv_cancel₀ h2d, mul_one]
        _ = 2 * ((p.val : ZMod d) + (q.val : ZMod d) * (2 : ZMod d)⁻¹) := by ring
        _ = 0 := by rw [hmod, mul_zero])
    let x₀ : ZMod M × ZMod M := (((2 * k₀ * k - p.val : ℤ) : ZMod M), (k : ZMod M))
    have hx₀ : φ x₀ = (p, q) := by
      ext <;> simp only [φ, x₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      · push_cast; ring_nf; simp
      · have hkM : ((2 : ZMod M) * ((2 * k₀ * k - p.val : ℤ) : ZMod M) + (k : ZMod M)) =
            (((1 + 4 * k₀ : ℤ) * k - 2 * p.val : ℤ) : ZMod M) := by push_cast; ring
        rw [hkM, hk₀, ← hk]; push_cast; simp
    let emb : ZMod d → ZMod M × ZMod M := fun j ↦ x₀ + (((j.val * M' : ℕ) : ZMod M), -2 * ((j.val * M' : ℕ) : ZMod M))
    rw [show d = Fintype.card (ZMod d) from (ZMod.card d).symm]
    refine (Finset.card_bij (fun j _ ↦ emb j) (fun j _ ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun x hx ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb, map_add, hx₀]
      have h0 : φ (((j.val * M' : ℕ) : ZMod M), -2 * ((j.val * M' : ℕ) : ZMod M)) = 0 := by
        ext <;> simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_zero, Prod.snd_zero]
        · rw [show -((j.val * M' : ℕ) : ZMod M) + ((2 * k₀ : ℤ) : ZMod M) * (-2 * ((j.val * M' : ℕ) : ZMod M)) =
              ((-((1 + 4 * k₀ : ℤ)) : ℤ) : ZMod M) * ((j.val * M' : ℕ) : ZMod M) by push_cast; ring,
            hk₀, Int.cast_neg, Int.cast_natCast, neg_mul, ← Nat.cast_mul,
            show d * (j.val * M') = j.val * M by rw [hM]; ring, Nat.cast_mul, ZMod.natCast_self, mul_zero, neg_zero]
        · ring
      rw [h0, add_zero]
    · have h1 := congrArg (fun r : ZMod M × ZMod M ↦ (r.1 - x₀.1).val) h
      simp only [emb, Prod.fst_add, add_sub_cancel_left,
        ZMod.val_natCast_of_lt (hM ▸ Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hM')] at h1
      rw [← ZMod.natCast_zmod_val j₁, ← ZMod.natCast_zmod_val j₂, Nat.eq_of_mul_eq_mul_right hM' h1]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hsub : φ (x - x₀) = 0 := by rw [map_sub, hx, hx₀, sub_self]
      have hv : (x - x₀).2 = -2 * (x - x₀).1 := by
        have h2 := congrArg Prod.snd hsub; change 2 * (x - x₀).1 + (x - x₀).2 = 0 at h2; linear_combination h2
      have hdu : (d : ZMod M) * (x - x₀).1 = 0 := by
        have h1 := congrArg Prod.fst hsub; change -(x - x₀).1 + ((2 * k₀ : ℤ) : ZMod M) * (x - x₀).2 = 0 at h1
        rw [hv, show ((2 * k₀ : ℤ) : ZMod M) = 2 * (k₀ : ZMod M) by push_cast; rfl] at h1
        have h2 : ((1 + 4 * k₀ : ℤ) : ZMod M) * (x - x₀).1 = 0 := by push_cast; linear_combination -h1
        rwa [hk₀, Int.cast_natCast] at h2
      obtain ⟨j, hj⟩ := (Nat.mul_dvd_mul_iff_left hd.pos).mp
        (by rw [← hM, ← ZMod.natCast_eq_zero_iff]; simpa using hdu : d * M' ∣ d * (x - x₀).1.val)
      have hj_lt : j < d := Nat.lt_of_mul_lt_mul_left (by rw [← hj, mul_comm M' d, ← hM]; exact ZMod.val_lt _)
      refine ⟨(j : ZMod d), Finset.mem_univ _, ?_⟩
      have hu : (x - x₀).1 = (((j : ZMod d).val * M' : ℕ) : ZMod M) := by
        rw [ZMod.val_natCast_of_lt hj_lt, mul_comm, ← hj, ZMod.natCast_zmod_val]
      have hx1 : x.1 = (emb (j : ZMod d)).1 := by dsimp [emb]; rw [← hu]; change x.1 = x₀.1 + (x.1 - x₀.1); ring
      have hx2 : x.2 = (emb (j : ZMod d)).2 := by dsimp [emb]; rw [← hu, ← hv]; change x.2 = x₀.2 + (x.2 - x₀.2); ring
      exact Prod.ext hx1.symm hx2.symm
  have him : ∀ x : ZMod M × ZMod M, realQuadSqrtInt d ∣ dvdQuadPt hd8 (φ x).1.val (φ x).2.val := fun ⟨u, v⟩ ↦ by
    obtain ⟨z, hz⟩ := dvdZmod_sqrt_coord hd8 u v
    have hM_dvd : realQuadSqrtInt d ∣ (M : 𝓞 (realQuadField d)) :=
      ⟨realQuadSqrtInt d * M', by rw [hM]; push_cast; rw [← dvdRealQuadSqrtInt_sq d]; ring⟩
    have hsub : dvdQuadPt hd8 (φ (u, v)).1.val (φ (u, v)).2.val =
        realQuadSqrtInt d * dvdQuadPt hd8 u.val v.val - (M : 𝓞 (realQuadField d)) * z :=
      eq_sub_of_add_eq hz.symm
    exact hsub ▸ dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hM_dvd _)
  have hfib_sum := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (ZMod M × ZMod M)))
    (t := (Finset.univ : Finset (ZMod M × ZMod M)).filter
      (fun y ↦ realQuadSqrtInt d ∣ dvdQuadPt hd8 y.1.val y.2.val)) (g := φ)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, him x⟩) (fun x ↦ g (φ x))
  change (d : ℂ) * _ = ∑ x : ZMod M × ZMod M, g (φ x)
  rw [← hfib_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]),
    Finset.sum_const, nsmul_eq_mul, hfib y hy]

theorem dvdKernelKloosterman_sqrt_reparam {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (m : ℕ) {a' : ℕ} (ha' : 1 ≤ a') (ν : 𝓞 (realQuadField d)) :
    (d : ℂ) * kernelKloosterman d hd8 𝔫 ψ m (d * a') ν =
      ∑ u ∈ Finset.range (Ideal.absNorm 𝔫.1 * (d * a')),
        ∑ v ∈ Finset.range (Ideal.absNorm 𝔫.1 * (d * a')),
          let Y : ℤ := (m : ℤ) - realQuadNorm d (dvdQuadPt hd8 u v)
          (if ((kernelCofactor 𝔫 ψ * a' : ℕ) : ℤ) ∣ Y then
              kernelLevelWeight 𝔫 ψ (-(Y / ((kernelCofactor 𝔫 ψ * a' : ℕ) : ℤ))) *
                (legendreSym d (-(Y / ((kernelCofactor 𝔫 ψ * a' : ℕ) : ℤ))) : ℂ)
            else 0) * dvdCexpDiv (Ideal.absNorm 𝔫.1 * (d * a')) (realQuadTrace d (realQuadConj d ν * dvdQuadPt hd8 u v)) := by
  have hd : d.Prime := Fact.out
  set N := Ideal.absNorm 𝔫.1; set N₁' := kernelCofactor 𝔫 ψ; set f' := kernelModulus 𝔫 ψ
  set a₁ := d * a'; set M' := N * a'; set M := N * a₁
  obtain ⟨hf'N, _, hN₁'_ne, -⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  have hM' : 0 < M' := Nat.mul_pos (Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫)) ha'
  have hM_eq : M = d * M' := by dsimp [M, M', a₁]; ring
  have : NeZero M := ⟨(hM_eq ▸ Nat.mul_pos hd.pos hM').ne'⟩
  let g : ZMod M × ZMod M → ℂ := fun x ↦
    let y := dvdQuadPt hd8 x.1.val x.2.val
    if ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d y + (d : ℤ) * (m : ℤ) then
      let c := -((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))
      kernelLevelWeight 𝔫 ψ c * (legendreSym d c : ℂ) * dvdCexpDiv M (realQuadSymp d ν y)
    else 0
  have hk_eq : kernelKloosterman d hd8 𝔫 ψ m (d * a') ν =
      ∑ x ∈ (Finset.univ : Finset (ZMod M × ZMod M)).filter
        (fun x ↦ realQuadSqrtInt d ∣ dvdQuadPt hd8 x.1.val x.2.val), g x := by
    unfold kernelKloosterman; dsimp only
    rw [show N * (d * a') = M from rfl, dvdSum_range_eq_zmod M]; simp_rw [dvdSum_range_eq_zmod M]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp [g, dvdQuadPt, kernelWeight, kernelGenusChar]
    have hda : (d : ℤ) ∣ (a₁ : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_right d a')
    have ha1z : (a₁ : ℤ) = (d : ℤ) * (a' : ℤ) := by push_cast [a₁]; rfl
    simp only [show kernelCofactor 𝔫 ψ = N₁' from rfl]
    split_ifs with h1 h2 h3 <;> simp_all [dvdCexpDiv, mul_div_assoc, legendreSym.eq_zero_iff,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [hk_eq, dvdZmod_sqrt_sum_eq hd8 hM' hM_eq g]
  change _ = ∑ u ∈ Finset.range M, ∑ v ∈ Finset.range M, _
  rw [dvdSum_range_eq_zmod M]; simp_rw [dvdSum_range_eq_zmod M]; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  let k₀ : ℤ := ((d : ℤ) - 1) / 4
  let y := dvdQuadPt hd8 (-u + ((2 * k₀ : ℤ) : ZMod M) * v).val (2 * u + v).val
  let w := dvdQuadPt hd8 u.val v.val
  obtain ⟨z, hwy⟩ := dvdZmod_sqrt_coord hd8 u v
  change realQuadSqrtInt d * w = y + (M : 𝓞 (realQuadField d)) * z at hwy
  have hy_sqrt : realQuadSqrtInt d ∣ y :=
    (eq_sub_of_add_eq hwy.symm) ▸ dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left
      ⟨realQuadSqrtInt d * M', by rw [hM_eq]; push_cast; rw [← dvdRealQuadSqrtInt_sq d]; ring⟩ _)
  have hn_sqrt : realQuadNorm d (realQuadSqrtInt d * w) = -(d : ℤ) * realQuadNorm d w := by
    apply Int.cast_injective (α := 𝓞 (realQuadField d))
    rw [← realQuadConj_mul_self hd hd8, map_mul, realQuadConj_sqrtInt hd, Int.cast_mul,
      Int.cast_neg, Int.cast_natCast, ← realQuadConj_mul_self hd hd8 w]
    linear_combination -(w * realQuadConj d w) * dvdRealQuadSqrtInt_sq d
  have hnorm_diff : realQuadNorm d y + (d : ℤ) * (m : ℤ) = (d : ℤ) * ((m : ℤ) - realQuadNorm d w) -
      ((M : ℤ) * realQuadTrace d (realQuadConj d y * z) + (M : ℤ) ^ 2 * realQuadNorm d z) := by
    have := dvdRealQuadNorm_add_mul_int d hd hd8 M y z
    change realQuadNorm d (y + (M : 𝓞 (realQuadField d)) * z) = _ at this
    rw [← hwy, hn_sqrt] at this; linarith
  have hM_eq2 : M = f' * (N₁' * a₁) := by dsimp [M, N, f', N₁', a₁]; rw [← hf'N]; ring
  have hdvd_M : ((N₁' * a₁ : ℕ) : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr (hM_eq2 ▸ dvd_mul_left _ _)
  have hdvd_iff : ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d y + (d : ℤ) * (m : ℤ) ↔
      ((N₁' * a' : ℕ) : ℤ) ∣ (m : ℤ) - realQuadNorm d w := by
    have hsub : ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d y + (d : ℤ) * (m : ℤ) ↔
        ((N₁' * a₁ : ℕ) : ℤ) ∣ (d : ℤ) * ((m : ℤ) - realQuadNorm d w) := by
      rw [hnorm_diff]; exact dvd_sub_left (dvd_add (dvd_mul_of_dvd_left hdvd_M _) (dvd_mul_of_dvd_left (dvd_pow hdvd_M two_ne_zero) _))
    rw [hsub, show ((N₁' * a₁ : ℕ) : ℤ) = (d : ℤ) * ((N₁' * a' : ℕ) : ℤ) by push_cast [a₁]; ring,
      mul_dvd_mul_iff_left (by exact_mod_cast hd.ne_zero)]
  by_cases hY : ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d y + (d : ℤ) * (m : ℤ)
  · have hY' := hdvd_iff.mp hY
    dsimp only [w] at hY'
    change (if ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d y + (d : ℤ) * (m : ℤ) then
        kernelLevelWeight 𝔫 ψ (-((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))) *
          (legendreSym d (-((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))) : ℂ) *
          dvdCexpDiv M (realQuadSymp d ν y)
      else 0) = _
    simp only [hY, hY', ↓reduceIte]
    have htr_dvd : (d : ℤ) ∣ realQuadTrace d (realQuadConj d y * z) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp (by
        rw [(realQuadModD_conj_norm_trace hd hd8 _).2.2, map_mul, (realQuadModD_conj_norm_trace hd hd8 y).1,
          (realQuadModD_eq_zero_iff hd hd8 y).mpr hy_sqrt, zero_mul, mul_zero])
    have hc_congr : ((f' * d : ℕ) : ℤ) ∣ -((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ)) -
        (-(((m : ℤ) - realQuadNorm d w) / ((N₁' * a' : ℕ) : ℤ))) := by
      have hX : realQuadNorm d y + (d : ℤ) * (m : ℤ) = (d : ℤ) * ((m : ℤ) - realQuadNorm d w) -
          ((N₁' * a₁ : ℕ) : ℤ) * ((f' : ℤ) * realQuadTrace d (realQuadConj d y * z) +
            (f' : ℤ) ^ 2 * ((N₁' * a₁ : ℕ) : ℤ) * realQuadNorm d z) := by rw [hnorm_diff, hM_eq2]; push_cast; ring
      have hNa0 : ((N₁' * a₁ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast mul_ne_zero hN₁'_ne (mul_ne_zero hd.ne_zero (by omega))
      rw [hX, Int.sub_ediv_of_dvd _ (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hNa0,
        show (d : ℤ) * ((m : ℤ) - realQuadNorm d w) / ((N₁' * a₁ : ℕ) : ℤ) =
          ((m : ℤ) - realQuadNorm d w) / ((N₁' * a' : ℕ) : ℤ) by
          rw [show ((N₁' * a₁ : ℕ) : ℤ) = (d : ℤ) * ((N₁' * a' : ℕ) : ℤ) by push_cast [a₁]; ring,
            Int.mul_ediv_mul_of_pos _ _ (by exact_mod_cast hd.pos)]]
      rw [show -(((m : ℤ) - realQuadNorm d w) / ((N₁' * a' : ℕ) : ℤ) -
          ((f' : ℤ) * realQuadTrace d (realQuadConj d y * z) + (f' : ℤ) ^ 2 * ((N₁' * a₁ : ℕ) : ℤ) * realQuadNorm d z)) -
          -(((m : ℤ) - realQuadNorm d w) / ((N₁' * a' : ℕ) : ℤ)) =
          (f' : ℤ) * realQuadTrace d (realQuadConj d y * z) + (f' : ℤ) ^ 2 * ((N₁' * a₁ : ℕ) : ℤ) * realQuadNorm d z by ring]
      refine dvd_add (mul_dvd_mul_left (f' : ℤ) htr_dvd) ?_
      rw [show (f' : ℤ) ^ 2 * ((N₁' * a₁ : ℕ) : ℤ) * realQuadNorm d z =
          ((f' * d : ℕ) : ℤ) * ((f' : ℤ) * (N₁' : ℤ) * (a' : ℤ) * realQuadNorm d z) by push_cast [a₁]; ring]
      exact dvd_mul_right _ _
    rw [show kernelLevelWeight 𝔫 ψ (-((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))) =
          kernelLevelWeight 𝔫 ψ (-(((m : ℤ) - realQuadNorm d w) / ((N₁' * a' : ℕ) : ℤ))) from by
          simpa using kernelLevelWeight_congr_mul 𝔫 ψ isCoprime_one_left
            (by simpa using dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right f' d)) hc_congr),
      show legendreSym d (-((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))) =
          legendreSym d (-(((m : ℤ) - realQuadNorm d w) / ((N₁' * a' : ℕ) : ℤ))) from by
          have hzd : ((-((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ)) : ℤ) : ZMod d) =
              ((-(((m : ℤ) - realQuadNorm d w) / ((N₁' * a' : ℕ) : ℤ)) : ℤ) : ZMod d) :=
            (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ d).mpr
              (dvd_sub_comm.mp (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left d f')) hc_congr))
          simp only [legendreSym, hzd],
      show dvdCexpDiv M (realQuadSymp d ν y) = dvdCexpDiv M (realQuadTrace d (realQuadConj d ν * w)) from by
          rw [← realQuadSymp_mul_sqrt_aux hd hd8 ν w]
          exact dvdCexpDiv_periodic M (NeZero.ne M) (dvd_sub_comm.mp (dvdRealQuadSymp_congr hd hd8 ν hwy))]
  · have hY' : ¬((N₁' * a' : ℕ) : ℤ) ∣ (m : ℤ) - realQuadNorm d w := mt hdvd_iff.mpr hY
    dsimp only [w] at hY'
    change (if ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d y + (d : ℤ) * (m : ℤ) then
        kernelLevelWeight 𝔫 ψ (-((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))) *
          (legendreSym d (-((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))) : ℂ) *
          dvdCexpDiv M (realQuadSymp d ν y)
      else 0) = _
    simp only [hY, hY', ↓reduceIte, zero_mul]

theorem dvdSum_range_mul_split (B r : ℕ) (f : ℕ → ℂ) :
    ∑ u ∈ Finset.range (B * r), f u = ∑ u₀ ∈ Finset.range B, ∑ u₁ ∈ Finset.range r, f (u₀ + B * u₁) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ, Finset.sum_range_add, ih]; simp_rw [Finset.sum_range_succ, add_comm (B * r)]; rw [Finset.sum_add_distrib]

end Lib.HilbertGalois.Rational
