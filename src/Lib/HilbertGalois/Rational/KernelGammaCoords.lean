module

public import Lib.HilbertGalois.Rational.DLevel
public import Lib.HilbertGalois.Rational.KernelLatticeDefs
public import Lib.HilbertGalois.Rational.RealQuadDifferent
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant

/-!
# Explicit matrix coordinates for `Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1`

* `Gamma_le_Gamma0`: `Gamma P 𝔫 c ≤ Gamma0 P 𝔫 c`.
* `mem_Gamma0_iff`: DK characterization of `γ ∈ Gamma0 P 𝔫 c` (analogous to `mem_Gamma_iff` without
  the `d - 1 ∈ 𝔫` condition).
* `exists_gamma0_coords`: for `P'.t 1 = 1` and `γ ∈ Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1`, there
  exist `α, δ, w, v ∈ 𝓞 K_d` such that `γ = [[α, w / √d], [N d √d v, δ]]`,
  `N(det γ) = 1`, `IsCoprime (N δ) (N * d)`, and `realQuadModD α ≠ 0`, `realQuadModD δ ≠ 0`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Lib.HilbertModularForms
  TauCeti.HilbertModular
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- `Γ₁(𝔫)_c ≤ Γ₀(𝔫)_c` (`K₁ ≤ K₀`). -/
theorem Gamma_le_Gamma0 {F : Type*} [Field F] [NumberField F] (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    Gamma P 𝔫 c ≤ Gamma0 P 𝔫 c :=
  inf_le_inf_left _ (Subgroup.comap_mono (Subgroup.map_mono (level1_le_level0 F 𝔫.1)))

/-- Entrywise characterization of `Gamma0 P 𝔫 cl` (DK §7.2.1): `γ ∈ GL₂⁺(F)`, `a, d ∈ 𝓞_F`,
`b ∈ (t_cl 𝔡)⁻¹`, `c ∈ t_cl 𝔡 𝔫`, and `det γ ∈ (𝓞_F)ˣ`. -/
theorem mem_Gamma0_iff {F : Type*} [Field F] [NumberField F] (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} :
    γ ∈ Gamma0 P 𝔫 cl ↔
      γ ∈ GL2Plus F ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
          ((periodIdeal P cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
            (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
        γ.det ∈ (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range := by
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  let I𝔫 : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F 𝔫
  have hI𝔫_iff : ∀ x : 𝔸ᶠ[𝓞 F, F],
      x ∈ finiteAdelicIdeal I𝔫 ↔
        ∃ hx : x ∈ integralAdeles (𝓞 F) F, (⟨x, hx⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
    intro x
    refine ⟨fun hx ↦ ?_, fun ⟨hx, hxc⟩ ↦
      (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0 ⟨x, hx⟩).mpr hxc⟩
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I𝔫
    have ht_int : (t : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
      rw [← toFractionalIdeal_le_one_iff, ht]
      exact FractionalIdeal.coeIdeal_le_one
    have hx_int : x ∈ integralAdeles (𝓞 F) F := by
      have htx := (mem_finiteAdelicIdeal_iff t ht).mp hx
      simpa [← mul_assoc] using mul_mem ht_int htx
    exact ⟨hx_int, (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0 ⟨x, hx_int⟩).mp hx⟩
  let d : Fin 2 → 𝔸ᶠ[𝓞 F, F]ˣ := ![(P.ϖ cl)⁻¹, 1]
  have hcomp_inv : (componentRep P cl)⁻¹ = TauCeti.diagGL d := by
    apply inv_eq_of_mul_eq_one_right
    change diagGL (P.ϖ cl) 1 * TauCeti.diagGL d = 1
    rw [diagGL, ← map_mul]
    convert map_one (TauCeti.diagGL (k := 𝔸ᶠ[𝓞 F, F]) (ι := Fin 2))
    ext i; fin_cases i <;> simp [d]
  let g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := TauCeti.diagGL d * diagEmb γ * (TauCeti.diagGL d)⁻¹
  have hg_conj : diagEmb γ ∈ (K0 𝔫).map (MulAut.conj (componentRep P cl)).toMonoidHom ↔ g ∈ K0 𝔫 := by
    have hg_eq : g = (componentRep P cl)⁻¹ * diagEmb γ * componentRep P cl := by
      simp [g, ← hcomp_inv]
    rw [hg_eq]
    refine ⟨?_, fun h ↦ ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩⟩
    rintro ⟨k, hk, hk_eq⟩
    have hk_eq' : componentRep P cl * k * (componentRep P cl)⁻¹ = diagEmb γ := hk_eq
    simpa [← hk_eq', mul_assoc] using hk
  have hg00 : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) := by
    rw [TauCeti.diagGL_mul_mul_inv_apply_self]
    rfl
  have hg11 : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 =
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) := by
    rw [TauCeti.diagGL_mul_mul_inv_apply_self]
    rfl
  have hg01 : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 =
      ((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ : Matrix (Fin 2) (Fin 2) F) 0 1) := by
    rw [TauCeti.diagGL_mul_mul_inv_apply]
    simp [d, diagEmb]
  have hg10 : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 =
      (P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) := by
    rw [TauCeti.diagGL_mul_mul_inv_apply]
    simp [d, diagEmb, mul_comm]
  have h00_iff : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 ∈ integralAdeles (𝓞 F) F ↔
      (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hg00, algebraMap_mem_integralAdeles_iff, FractionalIdeal.mem_one_iff, RingHom.mem_range]
  have h11_iff : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 ∈ integralAdeles (𝓞 F) F ↔
      (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hg11, algebraMap_mem_integralAdeles_iff, FractionalIdeal.mem_one_iff, RingHom.mem_range]
  have h01_iff : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 ∈ integralAdeles (𝓞 F) F ↔
      (γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hg01, ← mem_finiteAdelicIdeal_iff (P.ϖ cl) (P.toFractionalIdeal_ϖ cl),
      algebraMap_mem_finiteAdelicIdeal_iff]
    rfl
  have h10_iff : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 ∈ finiteAdelicIdeal I𝔫 ↔
      (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
        ((periodIdeal P cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I𝔫
    have hpt : toFractionalIdeal ((P.ϖ cl)⁻¹ * t) = (periodIdeal P cl)⁻¹ * I𝔫 := by
      rw [map_mul, map_inv, P.toFractionalIdeal_ϖ cl, ht]; rfl
    rw [hg10, mem_finiteAdelicIdeal_iff t ht, ← mul_assoc]
    have hmul : (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (P.ϖ cl : 𝔸ᶠ[𝓞 F, F])) =
        ((((P.ϖ cl)⁻¹ * t)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) := by
      simp [mul_inv_rev]
    rw [hmul, ← mem_finiteAdelicIdeal_iff ((P.ϖ cl)⁻¹ * t) hpt, algebraMap_mem_finiteAdelicIdeal_iff]
    simp [I𝔫]
  have hdet_iff : Matrix.GeneralLinearGroup.det g ∈ integralUnits (𝓞 F) F ↔
      γ.det ∈ (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range := by
    have hg_det : Matrix.GeneralLinearGroup.det g =
        Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom γ.det := by
      simp only [g, map_mul, map_inv, diagEmb, Matrix.GeneralLinearGroup.map_det]
      rw [mul_right_comm, mul_inv_cancel, one_mul]
      rfl
    rw [hg_det, mem_integralUnits_iff_val_mem_and_inv_mem]
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ← map_inv,
      algebraMap_mem_integralAdeles_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have hab : a * b = 1 := IsFractionRing.injective (𝓞 F) F
        (by rw [map_mul, ha, hb, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one])
      exact ⟨Units.mk a b hab (mul_comm a b ▸ hab), Units.ext ha⟩
    · rintro ⟨u, hu⟩
      refine ⟨⟨u, by simp [← hu]⟩, ⟨(u⁻¹ : (𝓞 F)ˣ), by simp [← hu]⟩⟩
  rw [Gamma0, Subgroup.mem_inf, Subgroup.mem_comap, hg_conj]
  constructor
  · rintro ⟨hGL, hgK0⟩
    have hdet : Matrix.GeneralLinearGroup.det g ∈ integralUnits (𝓞 F) F := by
      rw [← map_det_level0 F 𝔫.1]
      exact Subgroup.mem_map_of_mem _ hgK0
    obtain ⟨hg, _, hc⟩ := mem_level0_iff.mp hgK0
    have h10 : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 ∈ finiteAdelicIdeal I𝔫 :=
      (hI𝔫_iff _).mpr ⟨hg 1 0, hc⟩
    exact ⟨hGL, h00_iff.mp (hg 0 0), h01_iff.mp (hg 0 1), h10_iff.mp h10, h11_iff.mp (hg 1 1),
      hdet_iff.mp hdet⟩
  · rintro ⟨hGL, h00, h01, h10, h11, hdet⟩
    have hg00_int := h00_iff.mpr h00
    have hg01_int := h01_iff.mpr h01
    have hg10_fin := h10_iff.mpr h10
    have ⟨hg10_int, hc⟩ := (hI𝔫_iff _).mp hg10_fin
    have hg11_int := h11_iff.mpr h11
    have hg_int : ∀ i j, (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
      intro i j; fin_cases i <;> fin_cases j <;> assumption
    have hg_det : Matrix.GeneralLinearGroup.det g ∈ integralUnits (𝓞 F) F := hdet_iff.mpr hdet
    have hg_inv_int : ∀ i j, (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
      have hinv : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
          (↑(Matrix.GeneralLinearGroup.det g)⁻¹ : 𝔸ᶠ[𝓞 F, F]) •
            (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).adjugate := by
        rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply,
          Ring.inverse_unit]
      have hdet_inv := (mem_integralUnits_iff_val_mem_and_inv_mem.mp hg_det).2
      intro i j
      rw [hinv, Matrix.smul_apply, smul_eq_mul]
      refine mul_mem hdet_inv ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, hg_int]
    exact ⟨hGL, mem_level0_iff.mpr ⟨hg_int, hg_inv_int, hc⟩⟩

/-- Explicit integral coordinates `γ = [[α, w / √d], [N d √d v, δ]]` for `γ ∈ Γ₀(N d 𝓞_K)_1`
when `P'.t 1 = 1`. -/
theorem exists_gamma0_coords {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {γ : GL (Fin 2) (realQuadField d)} (hγ : γ ∈ Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1) :
    ∃ (α δ w v : 𝓞 (realQuadField d)),
      (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) 0 0 = (α : realQuadField d) ∧
      (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) 0 1 =
        (w : realQuadField d) / realQuadSqrtMem d ∧
      (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) 1 0 =
        (Ideal.absNorm 𝔫.1 : realQuadField d) * (d : realQuadField d) * realQuadSqrtMem d *
          (v : realQuadField d) ∧
      (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) 1 1 = (δ : realQuadField d) ∧
      Algebra.norm ℚ (γ.det : realQuadField d) = 1 ∧
      IsCoprime (realQuadNorm d δ) ((Ideal.absNorm 𝔫.1 : ℤ) * (d : ℤ)) ∧
      realQuadModD hd hd8 α ≠ 0 ∧
      realQuadModD hd hd8 δ ≠ 0 := by
  let K := realQuadField d
  obtain ⟨hGL, h00, h01, h10, h11, hdet⟩ :=
    (mem_Gamma0_iff P' (liftLevel d (dLevel d 𝔫)) 1).mp hγ
  rw [FractionalIdeal.mem_one_iff] at h00 h11
  obtain ⟨α, hα⟩ := h00
  obtain ⟨δ, hδ⟩ := h11
  have hsq : (realQuadSqrtMem d) ^ 2 = (d : K) := Subtype.ext (realQuadSqrt_sq d)
  have hsqrt_ne : realQuadSqrtMem d ≠ 0 := by
    intro h0
    have hd0 : (d : K) = 0 := by rw [← hsq, h0, zero_pow two_ne_zero]
    exact hd.ne_zero (Nat.cast_injective (R := K) (by simpa using hd0))
  have hper : (periodIdeal P' 1 : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (realQuadSqrtMem d)⁻¹ := by
    rw [periodIdeal, coe_polarizationCoordinateIdeal, ht1, Units.val_one, inv_one, one_mul,
      realQuad_dual_one_eq hd hd8]
  rw [hper, FractionalIdeal.mem_spanSingleton] at h01
  obtain ⟨w, hw⟩ := h01
  have h01_eq : (γ : Matrix (Fin 2) (Fin 2) K) 0 1 = (w : K) / realQuadSqrtMem d := by
    rw [← hw, Algebra.smul_def, div_eq_mul_inv]
  have hd0 : d ≠ 0 := hd.ne_zero
  have hdLevel_norm : Ideal.absNorm (dLevel d 𝔫).1 = Ideal.absNorm 𝔫.1 * d := by
    have hd_span : Ideal.absNorm (Ideal.span {(d : 𝓞 ℚ)}) = d := by
      rw [Ideal.absNorm_span_singleton]
      have hz : Algebra.norm ℤ (d : 𝓞 ℚ) = (d : ℤ) := by
        exact_mod_cast (by rw [Algebra.coe_norm_int]; simp :
          (Algebra.norm ℤ (d : 𝓞 ℚ) : ℚ) = (d : ℚ))
      rw [hz, Int.natAbs_natCast]
    simp [dLevel, hd0, map_mul, hd_span]
  have h10_ideal : ((periodIdeal P' 1)⁻¹ : FractionalIdeal (𝓞 K)⁰ K) *
      ((liftLevel d (dLevel d 𝔫)).1 : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰
        ((Ideal.absNorm 𝔫.1 : K) * (d : K) * realQuadSqrtMem d) := by
    have hinv_per : ((periodIdeal P' 1)⁻¹ : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (realQuadSqrtMem d) := by
      rw [hper, FractionalIdeal.spanSingleton_inv, inv_inv]
    have hlev : ((liftLevel d (dLevel d 𝔫)).1 : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ ((Ideal.absNorm 𝔫.1 : K) * (d : K)) := by
      rw [liftLevel_eq_span_absNorm, hdLevel_norm, FractionalIdeal.coeIdeal_span_singleton]
      push_cast; rfl
    rw [hinv_per, hlev, ← map_mul]
    congr 1; ring
  rw [h10_ideal, FractionalIdeal.mem_spanSingleton] at h10
  obtain ⟨v, hv⟩ := h10
  have h10_eq : (γ : Matrix (Fin 2) (Fin 2) K) 1 0 =
      (Ideal.absNorm 𝔫.1 : K) * (d : K) * realQuadSqrtMem d * (v : K) := by
    rw [← hv, Algebra.smul_def, mul_comm]
  obtain ⟨u, hu⟩ := hdet
  have hu_val : (u : K) = (γ.det : K) := congrArg Units.val hu
  have hu_norm : Algebra.norm ℤ (u : 𝓞 K) = 1 := by
    have hunit : IsUnit (Algebra.norm ℤ (u : 𝓞 K)) :=
      isUnit_iff_exists_inv.mpr ⟨Algebra.norm ℤ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K),
        by rw [← map_mul, Units.mul_inv, map_one]⟩
    have hpos : 0 < Algebra.norm ℚ (γ.det : K) :=
      NumberField.norm_pos_of_isTotallyPositive γ.det.ne_zero (mem_GL2Plus_iff.mp hGL)
    have hpos_z : 0 < Algebra.norm ℤ (u : 𝓞 K) := by
      have hcast : ((Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℚ) = Algebra.norm ℚ (γ.det : K) := by
        rw [← hu_val, Algebra.coe_norm_int]
      exact_mod_cast hcast.symm ▸ hpos
    rcases Int.isUnit_iff.mp hunit with h1 | h1 <;> omega
  have hnorm_det : Algebra.norm ℚ (γ.det : K) = 1 := by
    rw [← hu_val]
    change Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1
    rw [← Algebra.coe_norm_int, hu_norm, Int.cast_one]
  have hαδ : α * δ = (u : 𝓞 K) + ((Ideal.absNorm 𝔫.1 * d : ℕ) : 𝓞 K) * (w * v) := by
    apply Subtype.coe_injective
    have hdet_mat : (u : K) =
        (γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (γ : Matrix (Fin 2) (Fin 2) K) 1 1 -
        (γ : Matrix (Fin 2) (Fin 2) K) 0 1 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0 := by
      rw [hu_val, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    rw [← hα, ← hδ, h01_eq, h10_eq] at hdet_mat
    push_cast
    have hmul : ((w : K) / realQuadSqrtMem d) *
        ((Ideal.absNorm 𝔫.1 : K) * (d : K) * realQuadSqrtMem d * (v : K)) =
        (Ideal.absNorm 𝔫.1 : K) * (d : K) * ((w : K) * (v : K)) := by
      field_simp [hsqrt_ne]
    rw [hmul] at hdet_mat
    change (α : K) * (δ : K) = (u : K) + (Ideal.absNorm 𝔫.1 : K) * (d : K) * ((w : K) * (v : K))
    linear_combination -hdet_mat
  let k : ℕ := Ideal.absNorm 𝔫.1 * d
  have hcop : IsCoprime (realQuadNorm d δ) ((Ideal.absNorm 𝔫.1 : ℤ) * (d : ℤ)) := by
    let B := Module.Free.chooseBasis ℤ (𝓞 K)
    have hmat : (Int.castRingHom (ZMod k)).mapMatrix (Algebra.leftMulMatrix B (α * δ)) =
        (Int.castRingHom (ZMod k)).mapMatrix (Algebra.leftMulMatrix B (u : 𝓞 K)) := by
      ext i j
      have hαδ' : α * δ = (u : 𝓞 K) + (k : 𝓞 K) * (w * v) := hαδ
      simp [hαδ', map_add, map_mul, map_natCast, Matrix.mul_apply, Matrix.natCast_apply]
      rw [ZMod.natCast_self, zero_mul]
    have hnorm_mod : ((realQuadNorm d (α * δ) : ℤ) : ZMod k) =
        ((realQuadNorm d (u : 𝓞 K) : ℤ) : ZMod k) := by
      simp only [realQuadNorm, Algebra.norm_eq_matrix_det B]
      change (Int.castRingHom (ZMod k)) (Algebra.leftMulMatrix B (α * δ)).det =
        (Int.castRingHom (ZMod k)) (Algebra.leftMulMatrix B (u : 𝓞 K)).det
      rw [RingHom.map_det, RingHom.map_det, hmat]
    have hmul_norm : realQuadNorm d (α * δ) = realQuadNorm d α * realQuadNorm d δ :=
      map_mul (Algebra.norm ℤ) α δ
    rw [hmul_norm, show realQuadNorm d (u : 𝓞 K) = 1 from hu_norm,
      ZMod.intCast_eq_intCast_iff_dvd_sub] at hnorm_mod
    obtain ⟨c, hc⟩ := hnorm_mod
    refine ⟨realQuadNorm d α, c, ?_⟩
    have hk : (k : ℤ) = (Ideal.absNorm 𝔫.1 : ℤ) * (d : ℤ) := by simp [k]
    rw [← hk]
    linarith
  let φ := realQuadModD hd hd8
  have hφ_eq : φ α * φ δ = φ (u : 𝓞 K) := by
    have h := congrArg φ hαδ
    simp only [map_mul, map_add, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero,
      zero_mul, add_zero] at h
    exact h
  have hu_ne : φ (u : 𝓞 K) ≠ 0 := by
    intro h0
    have h1 : (1 : ZMod d) = 0 := by
      calc (1 : ZMod d) = φ ((u : 𝓞 K) * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) := by simp
        _ = φ (u : 𝓞 K) * φ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := map_mul _ _ _
        _ = 0 := by rw [h0, zero_mul]
    have hdvd : d ∣ 1 := (ZMod.natCast_eq_zero_iff 1 d).mp (by simpa using h1)
    exact hd.not_dvd_one hdvd
  exact ⟨α, δ, w, v, hα.symm, h01_eq, h10_eq, hδ.symm, hnorm_det, hcop,
    fun h ↦ hu_ne (by rw [← hφ_eq, h, zero_mul]),
    fun h ↦ hu_ne (by rw [← hφ_eq, h, mul_zero])⟩

end Lib.HilbertGalois.Rational
