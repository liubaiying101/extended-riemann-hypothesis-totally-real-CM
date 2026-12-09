module

public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQ
import Lib.Adelic.Adeles.Basic
import Lib.DeligneRibet.GlobalProofs.UnitLogLatticeBoundedTranslate
import Lib.HilbertModularForms.Geometry.Compactification.DualPosBasis
import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic

/-!
# Totally-Positive Norm Filtration and Bounded-Norm Unit Orbits (`M2a` Part 1a)

Defines the real and integer-valued norms `posNormReal`, `posNormInt` on `PosSupport M_hi`, proves
`U`-invariance and superadditivity (`posNormInt_add_ge`), and shows that every finite-index
subgroup `U ≤ (𝓞 F)ˣ_+` has finitely many orbit representatives of bounded norm.
-/

@[expose] public section

noncomputable section

open NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section PosNorm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem prod_realEmb_eq_norm_real (x : F) :
    ∏ w : InfinitePlace F, realEmb w x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod, ← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x),
      Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun _ ↦ rfl)]
    exact Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F,
      fun φ ↦ ⟨InfinitePlace.mk φ,
        InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _
      fun w ↦ by simp [realEmb, InfinitePlace.embedding_of_isReal_apply]
  exact_mod_cast h

/-- Real field norm `∏_w σ_w(ν)` on `PosSupport M_hi`. -/
def posNormReal {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (ν : PosSupport M_hi) : ℝ :=
  ∏ w : InfinitePlace F, realEmb w ν.1

omit [NumberField F] in
lemma realEmb_nonneg_of_posSupport {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (ν : PosSupport M_hi)
    (w : InfinitePlace F) : 0 ≤ realEmb w ν.1 :=
  ν.2.2.elim (fun h ↦ by simp [h])
    fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w (IsTotallyReal.isReal w)).le

omit [NumberField F] in
lemma realEmb_pos_of_posSupport_ne_zero {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {ν : PosSupport M_hi}
    (hν : ν ≠ PosSupport.zero M_hi) (w : InfinitePlace F) : 0 < realEmb w ν.1 :=
  NumberField.isTotallyPositive_iff.mp (ν.2.2.resolve_left fun h ↦ hν (Subtype.ext h)) w
    (IsTotallyReal.isReal w)

theorem posNormReal_zero (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    posNormReal (PosSupport.zero M_hi) = 0 := by
  have : Nonempty (InfinitePlace F) :=
    Fintype.card_pos_iff.mp (by rw [card_infinitePlace_eq_finrank]; exact Module.finrank_pos)
  exact Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary _)) (by simp [PosSupport.zero])

theorem posNormReal_pos {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {ν : PosSupport M_hi}
    (hν : ν ≠ PosSupport.zero M_hi) : 0 < posNormReal ν :=
  Finset.prod_pos fun w _ ↦ realEmb_pos_of_posSupport_ne_zero hν w

theorem posNormReal_nonneg {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (ν : PosSupport M_hi) :
    0 ≤ posNormReal ν :=
  Finset.prod_nonneg fun w _ ↦ realEmb_nonneg_of_posSupport ν w

theorem posNormReal_eq_zero_iff {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (ν : PosSupport M_hi) :
    posNormReal ν = 0 ↔ ν = PosSupport.zero M_hi :=
  ⟨fun h ↦ by by_contra hne; exact (posNormReal_pos hne).ne' h,
   fun h ↦ h ▸ posNormReal_zero M_hi⟩

theorem prod_realEmb_totPosUnit_eq_one {u : (𝓞 F)ˣ}
    (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) :
    ∏ w : InfinitePlace F, realEmb w ((u : 𝓞 F) : F) = 1 := by
  have hpos : 0 < ∏ w : InfinitePlace F, realEmb w ((u : 𝓞 F) : F) :=
    Finset.prod_pos fun w _ ↦
      NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp hu) w
        (IsTotallyReal.isReal w)
  have hnorm_rat : Algebra.norm ℚ ((u : 𝓞 F) : F) = (Algebra.norm ℤ (u : 𝓞 F) : ℚ) :=
    (Algebra.coe_norm_int (u : 𝓞 F)).symm
  have hunit_z : IsUnit (Algebra.norm ℤ (u : 𝓞 F)) :=
    (Units.map (Algebra.norm ℤ) u).isUnit
  rw [prod_realEmb_eq_norm_real, hnorm_rat, Rat.cast_intCast] at hpos ⊢
  rcases Int.isUnit_iff.mp hunit_z with h1 | hm1
  · simp [h1]
  · rw [hm1, Int.cast_neg, Int.cast_one] at hpos; linarith

theorem posNormReal_smulUnit {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u : (𝓞 F)ˣ}
    (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (ν : PosSupport M_hi) :
    posNormReal (PosSupport.smulUnit u hu ν) = posNormReal ν := by
  simp only [posNormReal, PosSupport.smulUnit, map_mul, Finset.prod_mul_distrib,
    prod_realEmb_totPosUnit_eq_one hu, one_mul]

private lemma prod_add_ge_sum_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∏ i ∈ s, a i + ∏ i ∈ s, b i ≤ ∏ i ∈ s, (a i + b i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    simp only [Finset.prod_cons]
    have ha_i : 0 ≤ a i := ha i (Finset.mem_cons_self _ _)
    have hb_i : 0 ≤ b i := hb i (Finset.mem_cons_self _ _)
    have ha_s : 0 ≤ ∏ j ∈ s, a j := Finset.prod_nonneg fun j hj ↦ ha j (Finset.mem_cons_of_mem hj)
    have hb_s : 0 ≤ ∏ j ∈ s, b j := Finset.prod_nonneg fun j hj ↦ hb j (Finset.mem_cons_of_mem hj)
    have hih := ih (fun j hj ↦ ha j (Finset.mem_cons_of_mem hj))
      (fun j hj ↦ hb j (Finset.mem_cons_of_mem hj))
    calc a i * ∏ j ∈ s, a j + b i * ∏ j ∈ s, b j
        ≤ a i * ∏ j ∈ s, a j + b i * ∏ j ∈ s, b j +
            (a i * ∏ j ∈ s, b j + b i * ∏ j ∈ s, a j) := by nlinarith
      _ = (a i + b i) * (∏ j ∈ s, a j + ∏ j ∈ s, b j) := by ring
      _ ≤ (a i + b i) * ∏ j ∈ s, (a j + b j) := mul_le_mul_of_nonneg_left hih (add_nonneg ha_i hb_i)

theorem posNormReal_add_ge {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (a b : PosSupport M_hi) :
    posNormReal a + posNormReal b ≤ posNormReal (PosSupport.add a b) := by
  have hne : (Finset.univ : Finset (InfinitePlace F)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp
      (by rw [card_infinitePlace_eq_finrank]; exact Module.finrank_pos))
  simpa only [posNormReal, PosSupport.add, map_add] using
    prod_add_ge_sum_prod hne (fun w _ ↦ realEmb_nonneg_of_posSupport a w)
      (fun w _ ↦ realEmb_nonneg_of_posSupport b w)

/-- Clearing denominator `d ∈ (𝓞 F)⁰` for `M_hi`. -/
def posNormDenom (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (𝓞 F)⁰ :=
  ⟨Classical.choose M_hi.val.2, (Classical.choose_spec M_hi.val.2).1⟩

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma posNormDenom_spec (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∀ x ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F),
      IsLocalization.IsInteger (𝓞 F) ((posNormDenom M_hi : 𝓞 F) • x) :=
  (Classical.choose_spec M_hi.val.2).2

/-- Positive integer scale `|N_{F/ℚ}(d)| ∈ ℕ` clearing denominators of norms on `M_hi`. -/
def posNormScale (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : ℕ :=
  (Algebra.norm ℤ (posNormDenom M_hi : 𝓞 F)).natAbs

omit [NumberField.IsTotallyReal F] in
theorem posNormScale_pos (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : 0 < posNormScale M_hi :=
  Int.natAbs_pos.mpr <| by
    intro h0
    have hq : Algebra.norm ℚ ((posNormDenom M_hi : 𝓞 F) : F) = 0 := by
      rw [← Algebra.coe_norm_int, h0, Int.cast_zero]
    have hd0 : ((posNormDenom M_hi : 𝓞 F) : F) = 0 := Algebra.norm_eq_zero_iff.mp hq
    exact nonZeroDivisors.ne_zero (posNormDenom M_hi).2
      ((IsFractionRing.injective (𝓞 F) F) (hd0.trans (map_zero _).symm))

/-- Integer-valued norm `N_int(ν) := |N(d · ν)| ∈ ℕ` on `PosSupport M_hi`. -/
def posNormInt (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ν : PosSupport M_hi) : ℕ :=
  (Algebra.norm ℤ (Classical.choose (posNormDenom_spec M_hi ν.1 ν.2.1))).natAbs

theorem posNormReal_eq_div_scale (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ν : PosSupport M_hi) :
    posNormReal ν = (posNormInt M_hi ν : ℝ) / (posNormScale M_hi : ℝ) := by
  let d : 𝓞 F := posNormDenom M_hi
  let a : 𝓞 F := Classical.choose (posNormDenom_spec M_hi ν.1 ν.2.1)
  have ha : (a : F) = (d : F) * ν.1 := by
    simpa [a, d, Algebra.smul_def] using Classical.choose_spec (posNormDenom_spec M_hi ν.1 ν.2.1)
  have hprod : ∏ w : InfinitePlace F, realEmb w (a : F) =
      (∏ w : InfinitePlace F, realEmb w (d : F)) * posNormReal ν := by
    simp only [ha, map_mul, Finset.prod_mul_distrib, posNormReal]
  have habs := congrArg abs hprod
  rw [abs_mul, abs_of_nonneg (posNormReal_nonneg ν),
    prod_realEmb_eq_norm_real, prod_realEmb_eq_norm_real,
    ← Algebra.coe_norm_int, ← Algebra.coe_norm_int, Rat.cast_intCast, Rat.cast_intCast,
    ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs,
    Int.cast_natCast, Int.cast_natCast] at habs
  have hsc : (posNormScale M_hi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (posNormScale_pos M_hi).ne'
  rw [eq_div_iff hsc, mul_comm]
  exact habs.symm

theorem posNormInt_eq_zero_iff (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ν : PosSupport M_hi) :
    posNormInt M_hi ν = 0 ↔ ν = PosSupport.zero M_hi := by
  have hsc : (0 : ℝ) < posNormScale M_hi := Nat.cast_pos.mpr (posNormScale_pos M_hi)
  rw [← posNormReal_eq_zero_iff, posNormReal_eq_div_scale, div_eq_zero_iff,
    or_iff_left hsc.ne', Nat.cast_eq_zero]

theorem posNormInt_pos_of_ne_zero (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {ν : PosSupport M_hi}
    (hν : ν ≠ PosSupport.zero M_hi) : 0 < posNormInt M_hi ν :=
  Nat.pos_of_ne_zero fun h ↦ hν ((posNormInt_eq_zero_iff M_hi ν).mp h)

theorem posNormInt_le_iff (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {a b : PosSupport M_hi} :
    posNormInt M_hi a ≤ posNormInt M_hi b ↔ posNormReal a ≤ posNormReal b := by
  have hsc : (0 : ℝ) < posNormScale M_hi := Nat.cast_pos.mpr (posNormScale_pos M_hi)
  rw [posNormReal_eq_div_scale, posNormReal_eq_div_scale, div_le_div_iff_of_pos_right hsc]
  exact_mod_cast Iff.rfl

theorem posNormInt_lt_iff (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {a b : PosSupport M_hi} :
    posNormInt M_hi a < posNormInt M_hi b ↔ posNormReal a < posNormReal b := by
  have hsc : (0 : ℝ) < posNormScale M_hi := Nat.cast_pos.mpr (posNormScale_pos M_hi)
  rw [posNormReal_eq_div_scale, posNormReal_eq_div_scale, div_lt_div_iff_of_pos_right hsc]
  exact_mod_cast Iff.rfl

theorem posNormInt_smulUnit (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {u : (𝓞 F)ˣ}
    (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (ν : PosSupport M_hi) :
    posNormInt M_hi (PosSupport.smulUnit u hu ν) = posNormInt M_hi ν := by
  have hsc : (posNormScale M_hi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (posNormScale_pos M_hi).ne'
  have h := posNormReal_smulUnit hu ν
  rw [posNormReal_eq_div_scale, posNormReal_eq_div_scale] at h
  exact_mod_cast (div_left_inj₀ hsc).mp h

theorem posNormInt_add_ge (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (a b : PosSupport M_hi) :
    posNormInt M_hi a + posNormInt M_hi b ≤ posNormInt M_hi (PosSupport.add a b) := by
  have hsc : (0 : ℝ) < posNormScale M_hi := Nat.cast_pos.mpr (posNormScale_pos M_hi)
  have h := posNormReal_add_ge a b
  rw [posNormReal_eq_div_scale, posNormReal_eq_div_scale, posNormReal_eq_div_scale, ← add_div,
    div_le_div_iff_of_pos_right hsc] at h
  exact_mod_cast h

end PosNorm

section BoundedNormOrbits

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Every finite-index subgroup `U ≤ (𝓞 F)ˣ_+` has a finite set of orbit representatives for all
`ν : PosSupport M_hi` with `posNormInt M_hi ν ≤ B`. -/
theorem exists_finite_orbit_reps_posNormInt_le (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    [U.FiniteIndex] (B : ℕ) :
    ∃ S : Finset (PosSupport M_hi), ∀ ν : PosSupport M_hi, posNormInt M_hi ν ≤ B →
      ∃ s ∈ S, ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) s = ν := by
  classical
  let e : ℕ := U.index
  have he_pos : 0 < e := Subgroup.index_pos
  have hpow_mem (u : (𝓞 F)ˣ) : u ^ e ∈ U := by
    have h1 : (QuotientGroup.mk u : (𝓞 F)ˣ ⧸ U) ^ e = 1 := by
      have : Finite ((𝓞 F)ˣ ⧸ U) := Subgroup.finite_quotient_of_finiteIndex
      let _ := Fintype.ofFinite ((𝓞 F)ˣ ⧸ U)
      rw [show e = Fintype.card ((𝓞 F)ˣ ⧸ U) by rw [← Nat.card_eq_fintype_card]; rfl]
      exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
    exact h1
  obtain ⟨C, hC0, hC⟩ :=
    GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.UnitLattice.multiples_relativelyDense F e he_pos
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos : (0 : ℝ) < g := by
    dsimp only [g]; rw [card_infinitePlace_eq_finrank]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  let R_bd : ℝ := max 1 (((B : ℝ) / (posNormScale M_hi : ℝ)) ^ (1 / (g : ℝ)) * Real.exp ((g : ℝ) * C))
  let T : Set (PosSupport M_hi) := {ν | ∀ w : InfinitePlace F, realEmb w ν.1 ≤ R_bd}
  have hT_fin : T.Finite := by
    refine (finite_posSupport_trace_le_lat M_hi ((g : ℝ) * R_bd)).subset fun ν hν ↦ ?_
    change ∑ w : InfinitePlace F, realEmb w ν.1 ≤ (g : ℝ) * R_bd
    calc ∑ w : InfinitePlace F, realEmb w ν.1
        ≤ ∑ _ : InfinitePlace F, R_bd := Finset.sum_le_sum fun w _ ↦ hν w
      _ = (g : ℝ) * R_bd := by simp [g]
  refine ⟨insert (PosSupport.zero M_hi) hT_fin.toFinset, fun ν hνB ↦ ?_⟩
  by_cases hν0 : ν = PosSupport.zero M_hi
  · exact ⟨PosSupport.zero M_hi, Finset.mem_insert_self _ _, 1,
      by rw [hν0]; exact Subtype.ext (by simp [PosSupport.smulUnit])⟩
  · let t_ν : ℝ := (posNormReal ν) ^ (1 / (g : ℝ))
    have ht_ν_pos : 0 < t_ν := Real.rpow_pos_of_pos (posNormReal_pos hν0) _
    let y : NumberField.Units.dirichletUnitTheorem.logSpace F :=
      fun w ↦ Real.log (realEmb w.1 ν.1 / t_ν)
    obtain ⟨u₀, hu₀⟩ := hC y
    let u : U := ⟨u₀ ^ e, hpow_mem u₀⟩
    let s : PosSupport M_hi := PosSupport.smulUnit u.1 (hU u.2) ν
    have hs_ne0 : s ≠ PosSupport.zero M_hi := fun h0 ↦ hν0 <| Subtype.ext <| by
      have h1 := congrArg (fun z : PosSupport M_hi ↦ (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) z).1) h0
      simpa [s, PosSupport.smulUnit, PosSupport.zero, ← mul_assoc, ← map_mul, ← Units.val_mul] using h1
    have hlog_ne (w : {w : InfinitePlace F // w ≠ NumberField.Units.dirichletUnitTheorem.w₀}) :
        |Real.log (realEmb w.1 s.1 / t_ν)| ≤ C := by
      have hpos_u : 0 < realEmb w.1 ((u.1 : 𝓞 F) : F) :=
        NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp (hU u.2))
          w.1 (IsTotallyReal.isReal w.1)
      have hlog_u : NumberField.Units.logEmbedding F (Additive.ofMul u₀) w =
          Real.log (w.1 ((u₀ : 𝓞 F) : F)) := by
        simp [NumberField.Units.dirichletUnitTheorem.logEmbedding_component, IsTotallyReal.mult_eq]
      have habs_u : realEmb w.1 ((u.1 : 𝓞 F) : F) = (w.1 ((u₀ : 𝓞 F) : F)) ^ e := by
        rw [← abs_of_pos hpos_u, ← Real.norm_eq_abs,
          show realEmb w.1 ((u.1 : 𝓞 F) : F) =
            InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w.1)
              (((u₀ ^ e : (𝓞 F)ˣ) : 𝓞 F) : F) from rfl,
          InfinitePlace.norm_embedding_of_isReal, Units.val_pow_eq_pow_val]
        push_cast; rw [map_pow]
      have hlog_eq : Real.log (realEmb w.1 s.1 / t_ν) =
          y w + (e : ℝ) * NumberField.Units.logEmbedding F (Additive.ofMul u₀) w := by
        dsimp only [s, PosSupport.smulUnit, y]
        rw [map_mul, mul_div_assoc, Real.log_mul hpos_u.ne'
          (div_pos (realEmb_pos_of_posSupport_ne_zero hν0 w.1) ht_ν_pos).ne',
          habs_u, Real.log_pow, hlog_u, add_comm]
      rw [hlog_eq]
      exact hu₀ w
    have hsum_log : ∑ w : InfinitePlace F, Real.log (realEmb w s.1 / t_ν) = 0 := by
      rw [← Real.log_prod fun w _ ↦ (div_pos (realEmb_pos_of_posSupport_ne_zero hs_ne0 w) ht_ν_pos).ne',
        Finset.prod_div_distrib, Finset.prod_const, show Finset.univ.card = g from rfl,
        ← Real.rpow_natCast t_ν g, show t_ν ^ (g : ℝ) = posNormReal ν from by
          dsimp only [t_ν]; rw [← Real.rpow_mul (posNormReal_nonneg ν), one_div_mul_cancel hg_pos.ne',
            Real.rpow_one]]
      change Real.log (posNormReal s / posNormReal ν) = 0
      rw [posNormReal_smulUnit, div_self (posNormReal_pos hν0).ne', Real.log_one]
    have hle_gC (w : InfinitePlace F) : Real.log (realEmb w s.1 / t_ν) ≤ (g : ℝ) * C := by
      let w₀ := NumberField.Units.dirichletUnitTheorem.w₀ (K := F)
      by_cases hw : w = w₀
      · subst hw
        have hsplit : Real.log (realEmb w₀ s.1 / t_ν) =
            - ∑ w' ∈ Finset.univ.erase w₀, Real.log (realEmb w' s.1 / t_ν) := by
          have := Finset.add_sum_erase Finset.univ (fun w' ↦ Real.log (realEmb w' s.1 / t_ν))
            (Finset.mem_univ w₀)
          linarith
        rw [hsplit]
        calc - ∑ w' ∈ Finset.univ.erase w₀, Real.log (realEmb w' s.1 / t_ν)
            ≤ |- ∑ w' ∈ Finset.univ.erase w₀, Real.log (realEmb w' s.1 / t_ν)| := le_abs_self _
          _ = |∑ w' ∈ Finset.univ.erase w₀, Real.log (realEmb w' s.1 / t_ν)| := abs_neg _
          _ ≤ ∑ w' ∈ Finset.univ.erase w₀, |Real.log (realEmb w' s.1 / t_ν)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ w' ∈ Finset.univ.erase w₀, C :=
            Finset.sum_le_sum fun w' hw' ↦ hlog_ne ⟨w', Finset.ne_of_mem_erase hw'⟩
          _ = ((Finset.univ.erase w₀).card : ℝ) * C := by simp
          _ ≤ (g : ℝ) * C := mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_le_univ _) hC0
      · exact ((le_abs_self _).trans (hlog_ne ⟨w, hw⟩)).trans
          (le_mul_of_one_le_left hC0 (by exact_mod_cast (show 1 ≤ g by
            rw [show g = Fintype.card (InfinitePlace F) from rfl, card_infinitePlace_eq_finrank]
            exact Module.finrank_pos)))
    have hs_mem : s ∈ T := fun w ↦ by
      have hdiv_le : realEmb w s.1 / t_ν ≤ Real.exp ((g : ℝ) * C) := by
        have := Real.exp_le_exp.mpr (hle_gC w)
        rwa [Real.exp_log (div_pos (realEmb_pos_of_posSupport_ne_zero hs_ne0 w) ht_ν_pos)] at this
      have ht_le : t_ν ≤ ((B : ℝ) / (posNormScale M_hi : ℝ)) ^ (1 / (g : ℝ)) := by
        refine Real.rpow_le_rpow (posNormReal_nonneg ν) ?_ (by positivity)
        rw [posNormReal_eq_div_scale]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hνB) (Nat.cast_nonneg _)
      calc realEmb w s.1 = (realEmb w s.1 / t_ν) * t_ν := (div_mul_cancel₀ _ ht_ν_pos.ne').symm
        _ ≤ Real.exp ((g : ℝ) * C) * ((B : ℝ) / (posNormScale M_hi : ℝ)) ^ (1 / (g : ℝ)) :=
          mul_le_mul hdiv_le ht_le ht_ν_pos.le (Real.exp_pos _).le
        _ ≤ R_bd := by rw [mul_comm]; exact le_max_right _ _
    refine ⟨s, Finset.mem_insert_of_mem (hT_fin.mem_toFinset.mpr hs_mem), u⁻¹, Subtype.ext ?_⟩
    change (((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ((((u.1 : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1) = ν.1
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]

end BoundedNormOrbits

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
