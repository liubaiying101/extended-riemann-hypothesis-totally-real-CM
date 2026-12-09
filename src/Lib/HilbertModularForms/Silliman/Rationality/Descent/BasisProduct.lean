module

public import Lib.HilbertModularForms.Geometry.Compactification.TateSemiAbelian
public import Lib.HilbertModularForms.Geometry.Engine.FormalStalkSplit
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.QExpDivision
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtDedekindQNormal
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic

/-!
# Formal-Series Ring Bridge and Integral-Closure Denominator Clearing (`BasisProduct`)

1. `qExpToFormalSeries` & `qExpToFormalSeries_mul`: ring-homomorphism compatibility between
   `QExpansion.mul P` and `FormalQSeries F (P.t cl) A`.
2. `bddDenom_of_mul_and_pow_bddDenom`: clears all denominators of `q_f` into `𝓞 K` from
   `q_f * q_H = q_G` and `q_f^W = q_F` (`1 ≤ W`) via `isIntegrallyClosed_formalQSeries_of_dedekind`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Descent

section FormalSeriesBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Convert a DK `QExpansion F A` to a component formal series in `FormalQSeries F (P.t cl) A`. -/
def qExpToFormalSeries (P : PolarizationData F) {A : Type*} [CommRing A]
    (cl : NarrowClassGroup F) (q : QExpansion F A) : FormalQSeries F (P.t cl) A :=
  ⟨fun ν ↦ if ν.1 = 0 then q.2 cl else q.1 (idealOfPosElem P cl ν.1)⟩

lemma qExpToFormalSeries_zero_coeff (P : PolarizationData F) {A : Type*} [CommRing A]
    (cl : NarrowClassGroup F) (q : QExpansion F A) :
    (qExpToFormalSeries P cl q).coeff (PosSupport.zero (P.t cl)) = q.2 cl := by
  simp [qExpToFormalSeries, PosSupport.zero]

lemma qExpToFormalSeries_posGenerator_coeff (P : PolarizationData F) {A : Type*} [CommRing A]
    (𝔪 : (Ideal (𝓞 F))⁰) (q : QExpansion F A) :
    (qExpToFormalSeries P (posGeneratorClass 𝔪) q).coeff
        ⟨posGenerator P 𝔪, posGenerator_mem_t P 𝔪, Or.inr (posGenerator_spec P 𝔪).1⟩ =
      q.1 𝔪 := by
  have hb0 := ne_zero_of_isTotallyPositive' (posGenerator_spec P 𝔪).1
  simp [qExpToFormalSeries, hb0, idealOfPosElem_posGenerator]

lemma qExpToFormalSeries_map (P : PolarizationData F) {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (cl : NarrowClassGroup F) (q : QExpansion F A) :
    qExpToFormalSeries P cl (QExpansion.map φ q) =
      TateCuspData.mapFormalQSeries φ (qExpToFormalSeries P cl q) := by
  ext ν
  change (if ν.1 = 0 then φ (q.2 cl) else φ (q.1 (idealOfPosElem P cl ν.1))) =
    φ (if ν.1 = 0 then q.2 cl else q.1 (idealOfPosElem P cl ν.1))
  split_ifs <;> rfl

lemma qExpToFormalSeries_smul (P : PolarizationData F) {A : Type*} [CommRing A]
    (cl : NarrowClassGroup F) (a : A) (q : QExpansion F A) :
    qExpToFormalSeries P cl (a • q) = a • qExpToFormalSeries P cl q := by
  ext ν
  rw [Algebra.smul_def]
  have hmem : (PosSupport.zero (P.t cl), ν) ∈ posPairs (P.t cl) ν :=
    FormalQSeries.mem_posPairs.mpr (zero_add _)
  change (if ν.1 = 0 then a * q.2 cl else a * q.1 (idealOfPosElem P cl ν.1)) =
    ∑ p ∈ posPairs (P.t cl) ν,
      (if p.1 = PosSupport.zero (P.t cl) then a else 0) * (qExpToFormalSeries P cl q).coeff p.2
  rw [Finset.sum_eq_single (PosSupport.zero (P.t cl), ν) (fun p hp hne ↦ by
    split_ifs with h0
    · exfalso; apply hne; refine Prod.ext h0 (Subtype.ext ?_)
      have hp' := FormalQSeries.mem_posPairs.mp hp
      have h0' : p.1.1 = 0 := congrArg Subtype.val h0
      change p.2.1 = ν.1; rw [h0', zero_add] at hp'; exact hp'
    · exact zero_mul _) (fun h ↦ absurd hmem h)]
  simp only [↓reduceIte, qExpToFormalSeries]; split_ifs <;> rfl

/-- Ring-homomorphism compatibility: `qExpToFormalSeries P cl` turns `QExpansion.mul P` into
multiplication in `FormalQSeries F (P.t cl) A`. -/
theorem qExpToFormalSeries_mul (P : PolarizationData F) {A : Type*} [CommRing A]
    (cl : NarrowClassGroup F) (f g : QExpansion F A) :
    qExpToFormalSeries P cl (QExpansion.mul P f g) =
      qExpToFormalSeries P cl f * qExpToFormalSeries P cl g := by
  ext ν
  change (if ν.1 = 0 then f.2 cl * g.2 cl else (QExpansion.mul P f g).1 (idealOfPosElem P cl ν.1)) =
    ∑ p ∈ posPairs (P.t cl) ν,
      (qExpToFormalSeries P cl f).coeff p.1 * (qExpToFormalSeries P cl g).coeff p.2
  rcases ν.2.2 with hν0 | hνpos
  · rw [ite_eq_left hν0]
    have hmem : (PosSupport.zero (P.t cl), PosSupport.zero (P.t cl)) ∈ posPairs (P.t cl) ν :=
      FormalQSeries.mem_posPairs.mpr (by simp [hν0, PosSupport.zero])
    rw [Finset.sum_eq_single (PosSupport.zero (P.t cl), PosSupport.zero (P.t cl)) (fun p hp hne ↦ by
      exfalso; apply hne
      have hp' : p.1.1 + p.2.1 = 0 := (FormalQSeries.mem_posPairs.mp hp).trans hν0
      have hle (x : PosSupport (P.t cl)) (w : InfinitePlace F) : 0 ≤ realEmb w x.1 := by
        rcases x.2.2 with h0 | hpos
        · simp [h0]
        · exact (NumberField.isTotallyPositive_iff.mp hpos w (IsTotallyReal.isReal w)).le
      have hp1 : p.1.1 = 0 := by
        rcases p.1.2.2 with h | hpos
        · exact h
        · exfalso; let w : InfinitePlace F := Classical.arbitrary _
          have hlt : 0 < realEmb w p.1.1 :=
            NumberField.isTotallyPositive_iff.mp hpos w (IsTotallyReal.isReal w)
          have hw := congrArg (realEmb w) hp'
          rw [map_add, map_zero] at hw; linarith [hle p.2 w]
      have hp2 : p.2.1 = 0 := by simpa [hp1] using hp'
      exact Prod.ext (Subtype.ext hp1) (Subtype.ext hp2)) (fun h ↦ absurd hmem h)]
    simp [qExpToFormalSeries_zero_coeff]
  · have hν_ne : ν.1 ≠ 0 := ne_zero_of_isTotallyPositive' hνpos
    rw [ite_eq_right hν_ne]
    set 𝔪 := idealOfPosElem P cl ν.1
    have hcl : posGeneratorClass 𝔪 = cl := posGeneratorClass_idealOfPosElem P cl ν.2.1 hνpos
    set b := posGenerator P 𝔪
    have hgen := posGenerator_spec P 𝔪
    have hspec := idealOfPosElem_spec P cl ν.2.1 hν_ne
    have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ ν.1 =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ b := by
      rw [hgen.2, hcl, hspec, mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, mul_one]
    obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hsp
    have hu_eq : ((u : 𝓞 F) : F) * ν.1 = b := by simpa [Units.smul_def, Algebra.smul_def] using hu
    have hupos : NumberField.IsTotallyPositive ((u : 𝓞 F) : F) := by
      rw [NumberField.isTotallyPositive_iff]; intro w hw
      have h2 : 0 < InfinitePlace.embedding_of_isReal hw b :=
        NumberField.isTotallyPositive_iff.mp hgen.1 w hw
      rw [← hu_eq, map_mul] at h2
      exact pos_of_mul_pos_left h2 (NumberField.isTotallyPositive_iff.mp hνpos w hw).le
    have huinv_pos : NumberField.IsTotallyPositive (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) := by
      have hmul : (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ((u : 𝓞 F) : F) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rw [NumberField.isTotallyPositive_iff]; intro w hw
      have h1 : (0 : ℝ) < InfinitePlace.embedding_of_isReal hw
          ((((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ((u : 𝓞 F) : F)) := by
        rw [hmul, map_one]; norm_num
      rw [map_mul] at h1
      exact pos_of_mul_pos_left h1 (NumberField.isTotallyPositive_iff.mp hupos w hw).le
    let p₀ : PosSupport (P.t cl) × PosSupport (P.t cl) := (PosSupport.zero (P.t cl), ν)
    let p₁ : PosSupport (P.t cl) × PosSupport (P.t cl) := (ν, PosSupport.zero (P.t cl))
    let sp (x : {x : F // x ∈ posSplits P 𝔪}) : PosSupport (P.t cl) × PosSupport (P.t cl) :=
      let hx := (Set.Finite.mem_toFinset _).mp x.2
      (⟨(((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * x.1, by
          rw [← Algebra.smul_def]
          exact Submodule.smul_mem ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) _
            (hcl ▸ hx.1),
          Or.inr (huinv_pos.mul hx.2.1)⟩,
       ⟨(((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * (b - x.1), by
          rw [← Algebra.smul_def]
          exact Submodule.smul_mem ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) _
            (Submodule.sub_mem _ (hcl ▸ posGenerator_mem_t P 𝔪) (hcl ▸ hx.1)),
          Or.inr (huinv_pos.mul hx.2.2)⟩)
    have hsp_mem (x : {x : F // x ∈ posSplits P 𝔪}) : sp x ∈ posPairs (P.t cl) ν := by
      rw [FormalQSeries.mem_posPairs]
      change (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * x.1 + (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * (b - x.1) = ν.1
      rw [← mul_add, add_sub_cancel, ← hu_eq, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    have hpairs : posPairs (P.t cl) ν = insert p₀ (insert p₁ ((posSplits P 𝔪).attach.image sp)) := by
      ext p; constructor
      · intro hp
        have hsum := FormalQSeries.mem_posPairs.mp hp
        rcases p.1.2.2 with h10 | h1pos
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext (Subtype.ext h10)
            (Subtype.ext (by simpa [h10] using hsum))))
        · rcases p.2.2.2 with h20 | h2pos
          · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl
              (Prod.ext (Subtype.ext (by simpa [h20] using hsum)) (Subtype.ext h20))))
          · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_))
            let x : F := ((u : 𝓞 F) : F) * p.1.1
            have hx_t : x ∈ (P.t (posGeneratorClass 𝔪) : FractionalIdeal (𝓞 F)⁰ F) := by
              rw [hcl]; dsimp only [x]; rw [← Algebra.smul_def]
              exact Submodule.smul_mem ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) _
                p.1.2.1
            have hsub : b - x = ((u : 𝓞 F) : F) * p.2.1 := by
              rw [← hu_eq, ← hsum]; dsimp only [x]; ring
            have hx_sp : x ∈ posSplits P 𝔪 :=
              (Set.Finite.mem_toFinset _).mpr ⟨hx_t, hupos.mul h1pos, hsub ▸ hupos.mul h2pos⟩
            refine ⟨⟨x, hx_sp⟩, Finset.mem_attach _ _, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
            · change (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * (((u : 𝓞 F) : F) * p.1.1) = p.1.1
              rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
            · change (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * (b - x) = p.2.1
              rw [hsub, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      · intro hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact FormalQSeries.mem_posPairs.mpr (zero_add _)
        · rcases Finset.mem_insert.mp hp with rfl | hp
          · exact FormalQSeries.mem_posPairs.mpr (add_zero _)
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp; exact hsp_mem x
    have hp₀ : p₀ ∉ insert p₁ ((posSplits P 𝔪).attach.image sp) := by
      simp only [Finset.mem_insert, Finset.mem_image, p₀, p₁, sp, Prod.ext_iff]
      rintro (⟨h, _⟩ | ⟨⟨x, hx⟩, _, h, _⟩)
      · exact hν_ne (congrArg Subtype.val h).symm
      · exact ne_zero_of_isTotallyPositive' (huinv_pos.mul ((Set.Finite.mem_toFinset _).mp hx).2.1)
          (by simpa [PosSupport.zero] using congrArg Subtype.val h)
    have hp₁ : p₁ ∉ (posSplits P 𝔪).attach.image sp := by
      simp only [Finset.mem_image, p₁, sp, Prod.ext_iff]
      rintro ⟨⟨x, hx⟩, _, _, h⟩
      exact ne_zero_of_isTotallyPositive' (huinv_pos.mul ((Set.Finite.mem_toFinset _).mp hx).2.2)
        (by simpa [PosSupport.zero] using congrArg Subtype.val h)
    have hsp_inj : Set.InjOn sp ((posSplits P 𝔪).attach : Set _) := fun x _ y _ hxy ↦ by
      have h1 : (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * x.1 = (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * y.1 :=
        congrArg (fun p : PosSupport (P.t cl) × PosSupport (P.t cl) ↦ p.1.1) hxy
      exact Subtype.ext (mul_left_cancel₀ (ne_zero_of_isTotallyPositive' huinv_pos) h1)
    rw [hpairs, Finset.sum_insert hp₀, Finset.sum_insert hp₁, Finset.sum_image hsp_inj]
    have ht0 : (qExpToFormalSeries P cl f).coeff p₀.1 * (qExpToFormalSeries P cl g).coeff p₀.2 =
        f.2 cl * g.1 𝔪 := by
      dsimp only [p₀]; rw [qExpToFormalSeries_zero_coeff]; simp [qExpToFormalSeries, hν_ne, 𝔪]
    have ht1 : (qExpToFormalSeries P cl f).coeff p₁.1 * (qExpToFormalSeries P cl g).coeff p₁.2 =
        f.1 𝔪 * g.2 cl := by
      dsimp only [p₁]; rw [qExpToFormalSeries_zero_coeff]; simp [qExpToFormalSeries, hν_ne, 𝔪]
    have ht_sum : ∑ x ∈ (posSplits P 𝔪).attach,
          (qExpToFormalSeries P cl f).coeff (sp x).1 * (qExpToFormalSeries P cl g).coeff (sp x).2 =
        ∑ b₁ ∈ posSplits P 𝔪, f.1 (idealOfPosElem P cl b₁) * g.1 (idealOfPosElem P cl (b - b₁)) := by
      rw [← Finset.sum_attach (posSplits P 𝔪)
        (fun b₁ ↦ f.1 (idealOfPosElem P cl b₁) * g.1 (idealOfPosElem P cl (b - b₁)))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx := (Set.Finite.mem_toFinset _).mp x.2
      have h10 : (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * x.1 ≠ 0 :=
        ne_zero_of_isTotallyPositive' (huinv_pos.mul hx.2.1)
      have h20 : (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * (b - x.1) ≠ 0 :=
        ne_zero_of_isTotallyPositive' (huinv_pos.mul hx.2.2)
      dsimp only [sp, qExpToFormalSeries]
      rw [ite_eq_right h10, ite_eq_right h20,
        idealOfPosElem_unit_mul P cl (hcl ▸ hx.1) (ne_zero_of_isTotallyPositive' hx.2.1) u⁻¹,
        idealOfPosElem_unit_mul P cl
          (Submodule.sub_mem _ (hcl ▸ posGenerator_mem_t P 𝔪) (hcl ▸ hx.1))
          (ne_zero_of_isTotallyPositive' hx.2.2) u⁻¹]
    rw [ht0, ht1, ht_sum]
    change f.2 (posGeneratorClass 𝔪) * g.1 𝔪 + f.1 𝔪 * g.2 (posGeneratorClass 𝔪) +
        ∑ b₁ ∈ posSplits P 𝔪, f.1 (idealOfPosElem P (posGeneratorClass 𝔪) b₁) *
          g.1 (idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪 - b₁)) = _
    rw [hcl]; ring

lemma qExpToFormalSeries_powPos (P : PolarizationData F) {A : Type*} [CommRing A]
    (cl : NarrowClassGroup F) (q : QExpansion F A) (n : ℕ) :
    qExpToFormalSeries P cl (qExpPowPos P q n) = (qExpToFormalSeries P cl q) ^ (n + 1) := by
  induction n with
  | zero => simp [qExpPowPos]
  | succ n ih =>
    dsimp only [qExpPowPos]
    rw [qExpToFormalSeries_mul, ih, ← pow_succ']

end FormalSeriesBridge

section IntegralClosureDenomClearing

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Integral-closure denominator clearing (`BasisProduct`):**
if `q_f * q_H = q_G` and `q_f^W = q_F` (`1 ≤ W`) in `QExpansion F K` with `q_H.2 = 1` and
bounded `ℤ`-denominators `dH, dG, dF ≠ 0` into `𝓞 K`, then `dF` clears all coefficients of `q_f`
into `𝓞 K` (via `isIntegrallyClosed_formalQSeries_of_dedekind`). -/
theorem bddDenom_of_mul_and_pow_bddDenom (P : PolarizationData F) {K : Type} [Field K]
    [NumberField K] {W : ℕ} (hW : 1 ≤ W) {qf qH qG qF : QExpansion F K}
    (hmul : QExpansion.mul P qf qH = qG) (hpow : qExpPowPos P qf (W - 1) = qF)
    (hH1 : qH.2 = fun _ ↦ 1)
    {dH dG dF : ℤ} (hdH : dH ≠ 0) (hdG : dG ≠ 0) (_hdF : dF ≠ 0)
    (hH_bdd : (∀ 𝔪, ∃ a : 𝓞 K, (a : K) = (dH : K) * qH.1 𝔪) ∧
      (∀ cl, ∃ a : 𝓞 K, (a : K) = (dH : K) * qH.2 cl))
    (hG_bdd : (∀ 𝔪, ∃ a : 𝓞 K, (a : K) = (dG : K) * qG.1 𝔪) ∧
      (∀ cl, ∃ a : 𝓞 K, (a : K) = (dG : K) * qG.2 cl))
    (hF_bdd : (∀ 𝔪, ∃ a : 𝓞 K, (a : K) = (dF : K) * qF.1 𝔪) ∧
      (∀ cl, ∃ a : 𝓞 K, (a : K) = (dF : K) * qF.2 cl)) :
    (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 K, (a : K) = (dF : K) * qf.1 𝔪) ∧
      (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 K, (a : K) = (dF : K) * qf.2 cl) := by
  have hcomp (cl : NarrowClassGroup F) :
      ∃ y : FormalQSeries F (P.t cl) (𝓞 K),
        TateCuspData.mapFormalQSeries (algebraMap (𝓞 K) K) y =
          (dF : K) • qExpToFormalSeries P cl qf := by
    let R := FormalQSeries F (P.t cl) (𝓞 K)
    let RK := FormalQSeries F (P.t cl) K
    have : IsDomain R := isDomain_formalQSeries
    have : IsDomain RK := isDomain_formalQSeries
    have hIC : IsIntegrallyClosed R := isIntegrallyClosed_formalQSeries_of_dedekind
    let mapK : R →+* RK := TateCuspData.mapFormalQSeries (algebraMap (𝓞 K) K)
    have hinjK : Function.Injective mapK := fun x y hxy ↦
      FormalQSeries.ext (funext fun ν ↦ IsFractionRing.injective (𝓞 K) K
        (congrArg (fun u : RK ↦ u.coeff ν) hxy))
    have hlift (q : QExpansion F K) (d : ℤ)
        (hbdd : (∀ 𝔪, ∃ a : 𝓞 K, (a : K) = (d : K) * q.1 𝔪) ∧
          (∀ c, ∃ a : 𝓞 K, (a : K) = (d : K) * q.2 c)) :
        ∃ r : R, mapK r = (d : K) • qExpToFormalSeries P cl q := by
      choose a1 ha1 using hbdd.1
      choose a2 ha2 using hbdd.2
      refine ⟨qExpToFormalSeries P cl (a1, a2), ?_⟩
      rw [← qExpToFormalSeries_map, ← qExpToFormalSeries_smul]
      congr 1; exact Prod.ext (funext ha1) (funext ha2)
    obtain ⟨hR, hhR⟩ := hlift qH dH hH_bdd
    obtain ⟨gR, hgR⟩ := hlift qG dG hG_bdd
    obtain ⟨fR, hfR⟩ := hlift qF dF hF_bdd
    let sf := qExpToFormalSeries P cl qf
    let sH := qExpToFormalSeries P cl qH
    let sG := qExpToFormalSeries P cl qG
    let sF := qExpToFormalSeries P cl qF
    have hmul_s : sf * sH = sG := by rw [← qExpToFormalSeries_mul, hmul]
    have hpow_s : sf ^ W = sF := by
      have hp := qExpToFormalSeries_powPos P cl qf (W - 1)
      rw [Nat.sub_add_cancel hW, hpow] at hp; exact hp.symm
    let b : R := (dG : 𝓞 K) • hR
    let a : R := ((dF * dH : ℤ) : 𝓞 K) • gR
    have hmap_smul (n : ℤ) (r : R) : mapK ((n : 𝓞 K) • r) = (n : K) • mapK r := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]; congr 1
      ext ν; change algebraMap (𝓞 K) K (if ν = PosSupport.zero _ then (n : 𝓞 K) else 0) =
        if ν = PosSupport.zero _ then (n : K) else 0
      split_ifs <;> simp
    have hbK : mapK b = (dG * dH : K) • sH := by
      rw [hmap_smul, hhR, smul_smul]
    have haK : mapK a = (dF * dH * dG : K) • sG := by
      dsimp only [a]; rw [hmap_smul, hgR, smul_smul]; push_cast; rfl
    have hrel : mapK b * ((dF : K) • sf) = mapK a := by
      rw [hbK, haK, ← hmul_s, smul_mul_smul_comm, mul_comm sH sf]
      congr 1; ring
    have hb0 : b ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun u : RK ↦ u.coeff (PosSupport.zero (P.t cl)))
        (by rw [← hbK, h0, map_zero] : (dG * dH : K) • sH = 0)
      rw [← qExpToFormalSeries_smul, qExpToFormalSeries_zero_coeff] at hc
      change (dG * dH : K) * qH.2 cl = 0 at hc
      rw [hH1, mul_one] at hc
      exact mul_ne_zero (Int.cast_ne_zero.mpr hdG) (Int.cast_ne_zero.mpr hdH) hc
    let b' : R⁰ := ⟨b, mem_nonZeroDivisors_of_ne_zero hb0⟩
    let z : FractionRing R := IsLocalization.mk' (FractionRing R) a b'
    have hzab : algebraMap R (FractionRing R) b * z = algebraMap R (FractionRing R) a := by
      rw [mul_comm]; exact IsLocalization.mk'_spec (FractionRing R) a b'
    let cR : R := ((dF ^ (W - 1) : ℤ) : 𝓞 K) • fR
    have hcK : mapK cR = ((dF : K) ^ W) • sF := by
      dsimp only [cR]; rw [hmap_smul, hfR, smul_smul]
      congr 1; push_cast; rw [← pow_succ, Nat.sub_add_cancel hW]
    have hpow_R : a ^ W = b ^ W * cR := hinjK <| by
      rw [map_pow, map_mul, map_pow, ← hrel, mul_pow, hcK, smul_pow, hpow_s]
    have hz_pow : z ^ W = algebraMap R (FractionRing R) cR := by
      have hbF : algebraMap R (FractionRing R) b ^ W ≠ 0 :=
        pow_ne_zero W ((map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hb0)
      refine mul_left_cancel₀ hbF ?_
      rw [← mul_pow, hzab, ← map_pow, hpow_R, map_mul, map_pow]
    have hz_int : IsIntegral R z :=
      ⟨Polynomial.X ^ W - Polynomial.C cR, Polynomial.monic_X_pow_sub_C cR (by omega), by
        simp [hz_pow]⟩
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (FractionRing R)).mp hIC hz_int
    have hby : b * y = a := IsFractionRing.injective R (FractionRing R) (by
      rw [map_mul, hy, hzab])
    have hbK0 : mapK b ≠ 0 := fun h0 ↦ hb0 (hinjK (h0.trans (map_zero mapK).symm))
    exact ⟨y, mul_left_cancel₀ hbK0 (by rw [← map_mul, hby, hrel])⟩
  choose y hy using hcomp
  refine ⟨fun 𝔪 ↦ ?_, fun cl ↦ ?_⟩
  · let cl := posGeneratorClass 𝔪
    let ν : PosSupport (P.t cl) :=
      ⟨posGenerator P 𝔪, posGenerator_mem_t P 𝔪, Or.inr (posGenerator_spec P 𝔪).1⟩
    refine ⟨(y cl).coeff ν, ?_⟩
    have hc := congrArg (fun u : FormalQSeries F (P.t cl) K ↦ u.coeff ν) (hy cl)
    rw [← qExpToFormalSeries_smul, qExpToFormalSeries_posGenerator_coeff] at hc
    exact hc
  · refine ⟨(y cl).coeff (PosSupport.zero (P.t cl)), ?_⟩
    have hc := congrArg (fun u : FormalQSeries F (P.t cl) K ↦ u.coeff (PosSupport.zero (P.t cl)))
      (hy cl)
    rw [← qExpToFormalSeries_smul, qExpToFormalSeries_zero_coeff] at hc
    exact hc

end IntegralClosureDenomClearing

end Lib.HilbertModularForms.Silliman.Rationality.Descent
