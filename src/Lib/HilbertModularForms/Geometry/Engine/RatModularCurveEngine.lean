module

public import Lib.HilbertModularForms.Analytic.QExpansion
public import TauCeti.NumberTheory.ModularForms.Integral.Diamond
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.ModularForms.Integral.Trace

/-!
# The `g = 1` (`F = ℚ`) Modular-Curve Bridge to Adelic Hilbert Modular Forms

Bridges the `g = 1` (`F = ℚ`) specialization of `Lib.HilbertModularForms` (`NarrowClassGroup ℚ`,
`posGenerator`, `Gamma`, `ModularForms`, `CuspForms`, `qExp`) to classical elliptic modular forms
over `Γ₁(N)` in Tau Ceti (`TauCeti.ModularForm.integralAtCusps`, `diamondIntegral`,
`span_integralAtCusps_eq_top_of_Gamma`), handling the `g = 1` case.
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm NumberField UpperHalfPlane
open Lib.HilbertModularForms
open scoped MatrixGroups nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

private lemma rat_ringOfIntegers_isPID : IsPrincipalIdealRing (𝓞 ℚ) :=
  IsPrincipalIdealRing.of_surjective
    Rat.ringOfIntegersEquiv.symm Rat.ringOfIntegersEquiv.symm.surjective

private lemma rat_realEmb_eq_algebraMap (w : InfinitePlace ℚ) :
    realEmb w = algebraMap ℚ ℝ :=
  RingHom.ext fun q ↦ by simp

private lemma rat_isTotallyPositive_iff {x : ℚ} :
    NumberField.IsTotallyPositive x ↔ 0 < x := by
  rw [NumberField.isTotallyPositive_iff]
  constructor
  · intro h
    have hw := h Rat.infinitePlace (NumberField.IsTotallyReal.isReal _)
    change 0 < realEmb Rat.infinitePlace x at hw
    simpa [rat_realEmb_eq_algebraMap] using hw
  · intro hx w _
    change 0 < realEmb w x
    simpa [rat_realEmb_eq_algebraMap] using hx

private lemma rat_unit_eq_one_or_neg_one (u : (𝓞 ℚ)ˣ) : u = 1 ∨ u = -1 := by
  rcases Int.isUnit_iff.mp (u.isUnit.map Rat.ringOfIntegersEquiv) with h1 | hm1
  · left; ext1; exact Rat.ringOfIntegersEquiv.injective (by simpa using h1)
  · right; ext1; exact Rat.ringOfIntegersEquiv.injective (by simpa using hm1)

private lemma rat_unit_eq_one_of_pos {u : (𝓞 ℚ)ˣ}
    (hpos : 0 < (algebraMap (𝓞 ℚ) ℚ (u : 𝓞 ℚ))) : u = 1 := by
  rcases rat_unit_eq_one_or_neg_one u with rfl | rfl
  · rfl
  · norm_num at hpos

theorem subsingleton_narrowClassGroup_rat : Subsingleton (NarrowClassGroup ℚ) := by
  have hclass : Subsingleton (ClassGroup (𝓞 ℚ)) := by
    rw [← Fintype.card_le_one_iff_subsingleton]
    have hcard : Fintype.card (ClassGroup (𝓞 ℚ)) = 1 := Rat.classNumber_eq
    omega
  refine ⟨fun a b ↦ ?_⟩
  have h_one : ∀ c : NarrowClassGroup ℚ, c = 1 := fun c ↦ by
    have hker : c ∈ MonoidHom.ker (NarrowClassGroup.toClassGroup (K := ℚ)) := by
      rw [MonoidHom.mem_ker]
      exact Subsingleton.elim _ _
    rw [NarrowClassGroup.toClassGroup_ker] at hker
    obtain ⟨x, rfl⟩ := hker
    rcases lt_trichotomy (x : ℚ) 0 with hneg | h0 | hpos
    · rw [← NarrowClassGroup.mkPrincipal_neg]
      exact NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive
        (rat_isTotallyPositive_iff.mpr (by simpa using neg_pos.mpr hneg))
    · exact absurd h0 x.ne_zero
    · exact NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive
        (rat_isTotallyPositive_iff.mpr hpos)
  rw [h_one a, h_one b]

theorem rat_ideal_eq_span_absNorm (𝔫 : (Ideal (𝓞 ℚ))⁰) :
    𝔫.1 = Ideal.span {((Ideal.absNorm 𝔫.1 : ℕ) : 𝓞 ℚ)} ∧ 0 < Ideal.absNorm 𝔫.1 := by
  have hpid : IsPrincipalIdealRing (𝓞 ℚ) := rat_ringOfIntegers_isPID
  have hpos : 0 < Ideal.absNorm 𝔫.1 :=
    Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors 𝔫)
  refine ⟨?_, hpos⟩
  obtain ⟨x, hx⟩ := (IsPrincipalIdealRing.principal 𝔫.1).principal
  let z : ℤ := Rat.ringOfIntegersEquiv x
  have hxz : x = (z : 𝓞 ℚ) := by
    have : (z : 𝓞 ℚ) = Rat.ringOfIntegersEquiv.symm z := by simp [eq_intCast]
    rw [this]
    exact (Rat.ringOfIntegersEquiv.symm_apply_apply x).symm
  have hnorm : Ideal.absNorm 𝔫.1 = z.natAbs := by
    rw [hx, hxz, Ideal.absNorm_span_singleton]
    have hfr : Module.finrank ℤ (𝓞 ℚ) = 1 := by
      rw [Rat.ringOfIntegersEquiv.toIntLinearEquiv.finrank_eq, Module.finrank_self]
    have hzn : Algebra.norm ℤ (z : 𝓞 ℚ) = z := by
      change Algebra.norm ℤ (algebraMap ℤ (𝓞 ℚ) z) = z
      rw [Algebra.norm_algebraMap, hfr, pow_one]
    rw [hzn]
  have hspan_z : Ideal.span {((z.natAbs : ℕ) : 𝓞 ℚ)} = Ideal.span {(z : 𝓞 ℚ)} := by
    rcases Int.natAbs_eq z with h | h
    · conv_rhs => rw [h]
      simp
    · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast]
      rw [Ideal.span_singleton_neg]
  conv_lhs => rw [hx, hxz]
  rw [hnorm, hspan_z]

theorem rat_posGenerator_eq_absNorm (P : PolarizationData ℚ) (hP : P.t 1 = 1)
    (𝔪 : (Ideal (𝓞 ℚ))⁰) :
    posGenerator P 𝔪 = (Ideal.absNorm 𝔪.1 : ℚ) := by
  have hsub : Subsingleton (NarrowClassGroup ℚ) := subsingleton_narrowClassGroup_rat
  obtain ⟨hbpos, hbspan⟩ := posGenerator_spec P 𝔪
  have hcl : posGeneratorClass 𝔪 = 1 := @Subsingleton.elim _ hsub _ _
  have hm_span := (rat_ideal_eq_span_absNorm 𝔪).1
  have hm_pos : (0 : ℚ) < (Ideal.absNorm 𝔪.1 : ℚ) :=
    Nat.cast_pos.mpr (rat_ideal_eq_span_absNorm 𝔪).2
  rw [hcl, hP, Units.val_one, mul_one, hm_span, FractionalIdeal.coeIdeal_span_singleton,
    map_natCast] at hbspan
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hbspan
  have hu1 : u = 1 := by
    rcases rat_unit_eq_one_or_neg_one u with rfl | rfl
    · rfl
    · have hb_pos : 0 < posGenerator P 𝔪 := rat_isTotallyPositive_iff.mp hbpos
      simp only [Units.smul_def, Units.coe_neg_one, Algebra.smul_def, map_neg, map_one,
        neg_one_mul] at hu
      linarith
  rw [hu1, one_smul] at hu
  simpa using hu

theorem rat_dual_one_eq_one :
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 := by
  ext x
  rw [FractionalIdeal.mem_dual one_ne_zero, FractionalIdeal.mem_one_iff]
  constructor
  · intro h
    have h1 := h 1 ((FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mpr ⟨1, map_one _⟩)
    simp only [Algebra.traceForm_apply, mul_one, Algebra.trace_self, LinearMap.id_apply,
      RingHom.mem_range, eq_intCast] at h1
    obtain ⟨z, rfl⟩ := h1
    exact ⟨(z : 𝓞 ℚ), by simp⟩
  · rintro ⟨a, rfl⟩ b hb
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mp hb
    simp only [Algebra.traceForm_apply, Algebra.trace_self, LinearMap.id_apply,
      RingHom.mem_range, eq_intCast]
    refine ⟨Rat.ringOfIntegersEquiv (a * c), ?_⟩
    rw [Rat.ringOfIntegersEquiv_apply_coe, map_mul, hc]

theorem rat_periodIdeal_eq_one (P : PolarizationData ℚ) (hP : P.t 1 = 1) :
    periodIdeal P 1 = 1 :=
  Units.ext <| by
    rw [periodIdeal, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, hP,
      Units.val_one, inv_one, one_mul, rat_dual_one_eq_one]

theorem rat_mem_gamma_iff_mem_gamma1 (P : PolarizationData ℚ) (hP : P.t 1 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (γ : GL (Fin 2) ℚ) :
    γ ∈ Gamma P 𝔫 1 ↔
      ∃ g ∈ CongruenceSubgroup.Gamma1 (Ideal.absNorm 𝔫.1),
        toGLReal Rat.infinitePlace γ = Matrix.SpecialLinearGroup.mapGL ℝ g := by
  have hper : periodIdeal P 1 = 1 := rat_periodIdeal_eq_one P hP
  have h𝔫_span : 𝔫.1 = Ideal.span {((Ideal.absNorm 𝔫.1 : ℕ) : 𝓞 ℚ)} :=
    (rat_ideal_eq_span_absNorm 𝔫).1
  have hmem_one_iff : ∀ q : ℚ, q ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ↔ ∃ z : ℤ, (z : ℚ) = q := by
    intro q
    rw [FractionalIdeal.mem_one_iff]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨Rat.ringOfIntegersEquiv a, Rat.ringOfIntegersEquiv_apply_coe a⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z : 𝓞 ℚ), by simp⟩
  have hmem_𝔫_iff : ∀ q : ℚ, q ∈ (𝔫.1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ↔
      ∃ k : ℤ, ((Ideal.absNorm 𝔫.1 : ℤ) * k : ℚ) = q := by
    intro q
    nth_rw 1 [h𝔫_span]
    rw [FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
      refine ⟨Rat.ringOfIntegersEquiv b, ?_⟩
      rw [hb, map_mul, map_natCast, Rat.ringOfIntegersEquiv_apply_coe]
      push_cast
      rfl
    · rintro ⟨k, rfl⟩
      refine ⟨((Ideal.absNorm 𝔫.1 : ℕ) : 𝓞 ℚ) * (k : 𝓞 ℚ),
        Ideal.mem_span_singleton.mpr ⟨(k : 𝓞 ℚ), rfl⟩, ?_⟩
      rw [map_mul, map_natCast, map_intCast]
      push_cast
      rfl
  rw [mem_Gamma_iff, hper, Units.val_one, inv_one, one_mul]
  constructor
  · rintro ⟨hGL, h00, h01, h10, h11, h11_sub, hdet⟩
    have hdet_pos : 0 < (γ.det : ℚ) := rat_isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hGL)
    obtain ⟨u, hu⟩ := hdet
    have hu1 : u = 1 := rat_unit_eq_one_of_pos (by simpa [← hu] using hdet_pos)
    have hγdet : (γ.det : ℚ) = 1 := by
      have := congrArg Units.val hu.symm
      simpa [hu1] using this
    obtain ⟨a, ha⟩ := (hmem_one_iff _).mp h00
    obtain ⟨b, hb⟩ := (hmem_one_iff _).mp h01
    obtain ⟨c0, hc0⟩ := (hmem_𝔫_iff _).mp h10
    obtain ⟨d, hd⟩ := (hmem_one_iff _).mp h11
    obtain ⟨k1, hk1⟩ := (hmem_𝔫_iff _).mp h11_sub
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; (Ideal.absNorm 𝔫.1 : ℤ) * c0, d]
    have hM_coe : M.map (Int.castRingHom ℚ) = (γ : Matrix (Fin 2) (Fin 2) ℚ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, ha, hb, ← hc0, hd]
    have hM_det : M.det = 1 := Int.cast_injective (α := ℚ) (by
      have hdet_eq : ((M.det : ℤ) : ℚ) = (γ : Matrix (Fin 2) (Fin 2) ℚ).det := by
        rw [← hM_coe, Matrix.det_fin_two, Matrix.det_fin_two]
        simp
      rw [hdet_eq]
      simpa using hγdet)
    let g : SL(2, ℤ) := ⟨M, hM_det⟩
    have hg10 : (g 1 0 : ZMod (Ideal.absNorm 𝔫.1)) = 0 := by
      change (((Ideal.absNorm 𝔫.1 : ℤ) * c0 : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) = 0
      simp
    have hg11 : (g 1 1 : ZMod (Ideal.absNorm 𝔫.1)) = 1 := by
      have hd1 : d - 1 = (Ideal.absNorm 𝔫.1 : ℤ) * k1 := Int.cast_injective (α := ℚ) (by
        have hk1' := hk1
        push_cast at hk1' ⊢
        rw [hd, hk1'])
      have hd' : d = 1 + (Ideal.absNorm 𝔫.1 : ℤ) * k1 := sub_eq_iff_eq_add'.mp hd1
      change (d : ZMod (Ideal.absNorm 𝔫.1)) = 1
      rw [hd']
      simp
    have hg00 : (g 0 0 : ZMod (Ideal.absNorm 𝔫.1)) = 1 := by
      have hdet_z : (g.1.det : ZMod (Ideal.absNorm 𝔫.1)) = 1 := by simp [g.2]
      rw [Matrix.det_fin_two] at hdet_z
      push_cast at hdet_z
      simpa [hg10, hg11] using hdet_z
    refine ⟨g, (CongruenceSubgroup.Gamma1_mem _ g).mpr ⟨hg00, hg11, hg10⟩, ?_⟩
    ext i j
    have hij := congr_fun (congr_fun hM_coe i) j
    change realEmb Rat.infinitePlace ((γ : Matrix (Fin 2) (Fin 2) ℚ) i j) =
      ((g : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ)) i j
    rw [← hij, rat_realEmb_eq_algebraMap]
    simp [g]
  · rintro ⟨g, hg, hgl⟩
    have hγ_eq : ∀ i j, (γ : Matrix (Fin 2) (Fin 2) ℚ) i j = ((g i j : ℤ) : ℚ) := fun i j ↦ by
      have hij : realEmb Rat.infinitePlace ((γ : Matrix (Fin 2) (Fin 2) ℚ) i j) =
          realEmb Rat.infinitePlace ((g i j : ℤ) : ℚ) := by
        have h1 := congrArg (fun x : GL (Fin 2) ℝ ↦ (x : Matrix (Fin 2) (Fin 2) ℝ) i j) hgl
        change realEmb Rat.infinitePlace ((γ : Matrix (Fin 2) (Fin 2) ℚ) i j) =
          ((g : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ)) i j at h1
        simpa [rat_realEmb_eq_algebraMap] using h1
      exact (realEmb Rat.infinitePlace).injective hij
    have hγdet : (γ.det : ℚ) = 1 := by
      change (γ : Matrix (Fin 2) (Fin 2) ℚ).det = 1
      rw [Matrix.det_fin_two, hγ_eq 0 0, hγ_eq 1 1, hγ_eq 0 1, hγ_eq 1 0]
      have hgdet : ((g.1.det : ℤ) : ℚ) = 1 := by simp [g.2]
      rw [Matrix.det_fin_two] at hgdet
      exact_mod_cast hgdet
    obtain ⟨_, hg11, hg10⟩ := (CongruenceSubgroup.Gamma1_mem _ g).mp hg
    have hdvd10 : (Ideal.absNorm 𝔫.1 : ℤ) ∣ g 1 0 := by
      rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hdvd11 : (Ideal.absNorm 𝔫.1 : ℤ) ∣ g 1 1 - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [hg11]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_GL2Plus_iff, hγdet]
      exact NumberField.isTotallyPositive_one
    · exact (hmem_one_iff _).mpr ⟨g 0 0, (hγ_eq 0 0).symm⟩
    · exact (hmem_one_iff _).mpr ⟨g 0 1, (hγ_eq 0 1).symm⟩
    · obtain ⟨k, hk⟩ := hdvd10
      exact (hmem_𝔫_iff _).mpr ⟨k, by rw [hγ_eq 1 0, hk]; push_cast; rfl⟩
    · exact (hmem_one_iff _).mpr ⟨g 1 1, (hγ_eq 1 1).symm⟩
    · obtain ⟨k, hk⟩ := hdvd11
      refine (hmem_𝔫_iff _).mpr ⟨k, ?_⟩
      have hk' : ((Ideal.absNorm 𝔫.1 : ℤ) * k : ℚ) = ((g 1 1 : ℤ) : ℚ) - 1 := by
        exact_mod_cast hk.symm
      rw [hγ_eq 1 1, hk']
    · refine ⟨1, Units.ext ?_⟩
      simpa using hγdet.symm

theorem rat_span_integralAtCusps_gamma1_of_gamma (N : ℕ) [NeZero N] (k : ℤ)
    (R : Subring ℂ)
    (h : Submodule.span ℂ
      (TauCeti.ModularForm.integralAtCusps R (CongruenceSubgroup.Gamma N) k :
        Set (ModularForm (CongruenceSubgroup.Gamma N) k)) = ⊤) :
    Submodule.span ℂ
      (TauCeti.ModularForm.integralAtCusps R (CongruenceSubgroup.Gamma1 N) k :
        Set (ModularForm (CongruenceSubgroup.Gamma1 N) k)) = ⊤ :=
  TauCeti.ModularForm.span_integralAtCusps_eq_top_of_Gamma (CongruenceSubgroup.Gamma_le_Gamma1 N) h

theorem rat_diamondOp_mem_diamondIntegral_of_cusps (N : ℕ) [NeZero N] (k : ℤ) (R : Subring ℂ)
    (e : (ZMod N)ˣ) {f : CuspForm ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k}
    (hf : (f : ModularForm ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k) ∈
      TauCeti.ModularForm.integralAtCusps R ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k) :
    TauCeti.diamondOpCusp k e f ∈ TauCeti.CuspForm.diamondIntegral R N k :=
  TauCeti.CuspForm.diamondOpCusp_mem_diamondIntegral e
    (TauCeti.CuspForm.mem_diamondIntegral_of_mem_integralAtCusps hf)

end Lib.HilbertModularForms.Geometry.Engine
