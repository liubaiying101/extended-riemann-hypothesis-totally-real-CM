module

public import Lib.HilbertModularForms.Geometry.Engine.RatFinrankOneCusp
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFClauses12
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondAdeles2
public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Lib.HilbertModularForms.Geometry.Engine.RatPolDataTransport
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TypeStar

/-!
# `[F : ℚ] = 1` `QExpansion`, `qExp`, `ModularFormsChar`, and `diamond` Transport

Constructs `finrankOneQExpEquiv : QExpansion F A ≃ₗ[A] QExpansion ℚ A`, proves compatibility
with `QExpansion.map`, `qExpPush`, `QExpansion.mul`, `qExp`, `diamond`, `ModularFormsChar`,
and `formsOverChar`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section QExpTransport

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Additive equivalence `QExpansion F A ≃+ QExpansion ℚ A` for `[F : ℚ] = 1`. -/
def finrankOneQExpAddEquiv (C : FinrankOneCore F) (A : Type*) [AddCommMonoid A] :
    QExpansion F A ≃+ QExpansion ℚ A where
  toFun c := (fun 𝔪' ↦ c.1 ((finrankOneIdealEquiv C).symm 𝔪'), fun _ ↦ c.2 1)
  invFun c := (fun 𝔪 ↦ c.1 (finrankOneIdealEquiv C 𝔪), fun _ ↦ c.2 1)
  left_inv _ := Prod.ext (funext fun _ ↦ by simp)
    (funext fun cl ↦ by rw [@Subsingleton.elim _ C.hsub_nc cl 1])
  right_inv _ := Prod.ext (funext fun _ ↦ by simp)
    (funext fun cl ↦ by rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1])
  map_add' _ _ := rfl

/-- `A`-linear equivalence `QExpansion F A ≃ₗ[A] QExpansion ℚ A` for `[F : ℚ] = 1`. -/
def finrankOneQExpEquiv (C : FinrankOneCore F) (A : Type*) [CommRing A] :
    QExpansion F A ≃ₗ[A] QExpansion ℚ A :=
  { finrankOneQExpAddEquiv C A with map_smul' := fun _ _ ↦ rfl }

theorem finrankOneQExpEquiv_map (C : FinrankOneCore F) {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (c : QExpansion F A) :
    finrankOneQExpEquiv C B (QExpansion.map φ c) = QExpansion.map φ (finrankOneQExpEquiv C A c) :=
  rfl

theorem finrankOneQExpAddEquiv_qExpPush (C : FinrankOneCore F) {p : ℕ} [Fact p.Prime]
    {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [AddCommGroup B₂] [Module ℤ_[p] B₂]
    (f : B₁ →ₗ[ℤ_[p]] B₂) (c : QExpansion F B₁) :
    finrankOneQExpAddEquiv C B₂ (qExpPush f c) = qExpPush f (finrankOneQExpAddEquiv C B₁ c) :=
  rfl

lemma finrankOne_isTotallyPositive_iff (C : FinrankOneCore F) (x : F) :
    NumberField.IsTotallyPositive x ↔ NumberField.IsTotallyPositive (C.e x) := by
  rw [NumberField.isTotallyPositive_iff, NumberField.isTotallyPositive_iff]
  refine ⟨fun h w _ ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain rfl : w = Rat.infinitePlace := rat_infinitePlace_uniq w
    change 0 < realEmb Rat.infinitePlace (C.e x)
    rw [← C.hreal]
    exact h C.wF (NumberField.IsTotallyReal.isReal _)
  · obtain rfl : w = C.wF := C.hwF w
    change 0 < realEmb C.wF x
    rw [C.hreal]
    exact h Rat.infinitePlace (NumberField.IsTotallyReal.isReal _)

lemma finrankOne_posGenerator_eq (C : FinrankOneCore F) (x' : (Ideal (𝓞 ℚ))⁰) :
    C.e (posGenerator (finrankOnePolData C) ((finrankOneIdealEquiv C).symm x')) =
      posGenerator ratDefaultPolData x' := by
  let x := (finrankOneIdealEquiv C).symm x'
  have h1 := posGenerator_spec (finrankOnePolData C) x
  have h2 := posGenerator_spec ratDefaultPolData x'
  have htF : ((finrankOnePolData C).t (posGeneratorClass x) : FractionalIdeal (𝓞 F)⁰ F) = 1 :=
    rfl
  have htQ : (ratDefaultPolData.t (posGeneratorClass x') : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 := rfl
  have hsp1 : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (C.e (posGenerator (finrankOnePolData C) x)) =
      (x'.1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
    refine FractionalIdeal.ext fun y ↦ ?_
    have hx_eq : (x.1 : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (posGenerator (finrankOnePolData C) x) := by
      rw [h1.2, htF, mul_one]
    have hpre : y ∈ (x'.1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ↔ C.e.symm y ∈ (x.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show x' = finrankOneIdealEquiv C x from ((finrankOneIdealEquiv C).apply_symm_apply x').symm]
      change y ∈ ((x.1.map C.eO.toRingHom : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ↔ _
      rw [FractionalIdeal.mem_coeIdeal, FractionalIdeal.mem_coeIdeal]
      constructor
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective C.eO.toRingHom C.eO.surjective).mp hb
        exact ⟨a, ha, C.e.injective (by simp [← C.heO])⟩
      · rintro ⟨a, ha, ha_eq⟩
        refine ⟨C.eO a, Ideal.mem_map_of_mem _ ha, ?_⟩
        calc (algebraMap (𝓞 ℚ) ℚ) (C.eO a) = C.e (algebraMap (𝓞 F) F a) := C.heO a
          _ = y := by rw [ha_eq, C.e.apply_symm_apply]
    rw [hpre, hx_eq, FractionalIdeal.mem_spanSingleton, FractionalIdeal.mem_spanSingleton]
    simp only [Algebra.smul_def]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨C.eO.symm b, C.e.injective ?_⟩
      rw [map_mul, ← C.heO (C.eO.symm b), C.eO.apply_symm_apply, hb, C.e.apply_symm_apply]
    · rintro ⟨a, ha⟩
      refine ⟨C.eO a, ?_⟩
      have ha' := congrArg C.e ha
      rw [map_mul, ← C.heO a, C.e.apply_symm_apply] at ha'
      exact ha'
  have hsp : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (C.e (posGenerator (finrankOnePolData C) x)) =
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (posGenerator ratDefaultPolData x') := by
    rw [hsp1, h2.2, htQ, mul_one]
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hsp
  have hu' : ((u : 𝓞 ℚ) : ℚ) * C.e (posGenerator (finrankOnePolData C) x) =
      posGenerator ratDefaultPolData x' := by
    simpa [Units.smul_def, Algebra.smul_def] using hu
  have hpos1 : (0 : ℚ) < C.e (posGenerator (finrankOnePolData C) x) := by
    have hR := (NumberField.isTotallyPositive_iff.mp ((finrankOne_isTotallyPositive_iff C _).mp h1.1))
      Rat.infinitePlace (NumberField.IsTotallyReal.isReal _)
    change 0 < realEmb Rat.infinitePlace (Rat.cast (C.e (posGenerator (finrankOnePolData C) x))) at hR
    rw [map_ratCast] at hR
    exact_mod_cast hR
  have hpos2 : (0 : ℚ) < posGenerator ratDefaultPolData x' := by
    have hR := (NumberField.isTotallyPositive_iff.mp h2.1)
      Rat.infinitePlace (NumberField.IsTotallyReal.isReal _)
    change 0 < realEmb Rat.infinitePlace (Rat.cast (posGenerator ratDefaultPolData x')) at hR
    rw [map_ratCast] at hR
    exact_mod_cast hR
  have hu_pos : (0 : ℚ) < ((u : 𝓞 ℚ) : ℚ) := by
    rw [← hu'] at hpos2; exact pos_of_mul_pos_left hpos2 hpos1.le
  have hu_one : (u : 𝓞 ℚ) = 1 := by
    have huZ : Rat.ringOfIntegersEquiv (u : 𝓞 ℚ) = 1 ∨
        Rat.ringOfIntegersEquiv (u : 𝓞 ℚ) = -1 := by
      rw [← Int.isUnit_iff]
      exact (Rat.ringOfIntegersEquiv).toRingHom.isUnit_map u.isUnit
    rcases huZ with h | h
    · exact Rat.ringOfIntegersEquiv.injective (by simpa using h)
    · have hq : (u : 𝓞 ℚ) = -1 := Rat.ringOfIntegersEquiv.injective (by simpa using h)
      rw [hq] at hu_pos
      norm_num at hu_pos
  change C.e (posGenerator (finrankOnePolData C) x) = posGenerator ratDefaultPolData x'
  rw [← hu', hu_one]
  simp

private lemma finrankOne_idealOfPosElem_eq (C : FinrankOneCore F) {b : F}
    (hb : b ∈ ((finrankOnePolData C).t 1 : FractionalIdeal (𝓞 F)⁰ F)) (hb0 : b ≠ 0)
    (hbQ : C.e b ∈ (ratDefaultPolData.t 1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)) (hbQ0 : C.e b ≠ 0) :
    idealOfPosElem ratDefaultPolData 1 (C.e b) =
      finrankOneIdealEquiv C (idealOfPosElem (finrankOnePolData C) 1 b) := by
  apply Subtype.ext
  refine FractionalIdeal.coeIdeal_injective (K := ℚ) ?_
  have h1 := idealOfPosElem_spec ratDefaultPolData 1 hbQ hbQ0
  have h2 := idealOfPosElem_spec (finrankOnePolData C) 1 hb hb0
  have ht1 : (ratDefaultPolData.t 1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 := rfl
  have ht2 : ((finrankOnePolData C).t 1 : FractionalIdeal (𝓞 F)⁰ F) = 1 := rfl
  rw [ht1, inv_one, mul_one] at h1
  rw [ht2, inv_one, mul_one] at h2
  change ((idealOfPosElem ratDefaultPolData 1 (C.e b)).1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
    ((finrankOneIdealEquiv C (idealOfPosElem (finrankOnePolData C) 1 b)).1 :
      FractionalIdeal (𝓞 ℚ)⁰ ℚ)
  rw [h1]
  refine FractionalIdeal.ext fun y ↦ ?_
  change y ∈ FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (C.e b) ↔
    y ∈ ((finrankOneIdealEquiv C (idealOfPosElem (finrankOnePolData C) 1 b)).1 :
      FractionalIdeal (𝓞 ℚ)⁰ ℚ)
  rw [FractionalIdeal.mem_spanSingleton, FractionalIdeal.mem_coeIdeal]
  simp only [Algebra.smul_def]
  constructor
  · rintro ⟨q, rfl⟩
    have hmem : C.e.symm (q : ℚ) * b ∈
        ((idealOfPosElem (finrankOnePolData C) 1 b).1 : FractionalIdeal (𝓞 F)⁰ F) := by
      simp only [h2, FractionalIdeal.mem_spanSingleton, Algebra.smul_def]
      exact ⟨C.eO.symm q, by congr 1; exact C.e.injective (by simp [← C.heO])⟩
    obtain ⟨a, ha, hae⟩ := (FractionalIdeal.mem_coeIdeal _).mp hmem
    refine ⟨C.eO a, Ideal.mem_map_of_mem _ ha, ?_⟩
    calc (algebraMap (𝓞 ℚ) ℚ) (C.eO a) = C.e (algebraMap (𝓞 F) F a) := C.heO a
      _ = (q : ℚ) * C.e b := by rw [hae, map_mul, C.e.apply_symm_apply]
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective C.eO.toRingHom C.eO.surjective).mp hq
    have hmem : (a : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ b := by
      rw [← h2]; exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨a, ha, rfl⟩
    rw [FractionalIdeal.mem_spanSingleton] at hmem
    obtain ⟨r, hr⟩ := hmem
    refine ⟨C.eO r, ?_⟩
    change (algebraMap (𝓞 ℚ) ℚ) (C.eO r) * C.e b = (algebraMap (𝓞 ℚ) ℚ) (C.eO a)
    calc (algebraMap (𝓞 ℚ) ℚ) (C.eO r) * C.e b = C.e (algebraMap (𝓞 F) F r * b) := by
          rw [map_mul]; congr 1; exact C.heO r
      _ = C.e (algebraMap (𝓞 F) F a) := by
          rw [← Algebra.smul_def, hr]
      _ = (algebraMap (𝓞 ℚ) ℚ) (C.eO a) := (C.heO a).symm

private lemma mem_one_frac_iff {K : Type} [Field K] [NumberField K] (y : K) :
    y ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) ↔ ∃ b : 𝓞 K, (b : K) = y := by
  change y ∈ ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ↔ _
  simp

theorem finrankOneQExpEquiv_mul (C : FinrankOneCore F) (P : PolarizationData F)
    (A : Type*) [CommRing A] (c₁ c₂ : QExpansion F A) :
    finrankOneQExpEquiv C A (QExpansion.mul P c₁ c₂) =
      QExpansion.mul ratDefaultPolData (finrankOneQExpEquiv C A c₁)
        (finrankOneQExpEquiv C A c₂) := by
  rw [qExpansion_mul_independent_of_P P (finrankOnePolData C)]
  refine Prod.ext (funext fun x' ↦ ?_) (funext fun cl' ↦ rfl)
  · let x := (finrankOneIdealEquiv C).symm x'
    have hcl1 : posGeneratorClass x = 1 := @Subsingleton.elim _ C.hsub_nc _ 1
    have hcl2 : posGeneratorClass x' = 1 := @Subsingleton.elim _ subsingleton_narrowClassGroup_rat _ 1
    change c₁.const (posGeneratorClass x) * c₂.coeff x +
        c₁.coeff x * c₂.const (posGeneratorClass x) +
        ∑ b₁ ∈ posSplits (finrankOnePolData C) x,
          c₁.coeff (idealOfPosElem (finrankOnePolData C) (posGeneratorClass x) b₁) *
            c₂.coeff (idealOfPosElem (finrankOnePolData C) (posGeneratorClass x)
              (posGenerator (finrankOnePolData C) x - b₁)) =
      c₁.const 1 * c₂.coeff x + c₁.coeff x * c₂.const 1 +
        ∑ b₁ ∈ posSplits ratDefaultPolData x',
          c₁.coeff ((finrankOneIdealEquiv C).symm
              (idealOfPosElem ratDefaultPolData (posGeneratorClass x') b₁)) *
            c₂.coeff ((finrankOneIdealEquiv C).symm
              (idealOfPosElem ratDefaultPolData (posGeneratorClass x')
                (posGenerator ratDefaultPolData x' - b₁)))
    rw [hcl1, hcl2]
    have hpg : C.e (posGenerator (finrankOnePolData C) x) = posGenerator ratDefaultPolData x' :=
      finrankOne_posGenerator_eq C x'
    have htF : ((finrankOnePolData C).t 1 : FractionalIdeal (𝓞 F)⁰ F) = 1 := rfl
    have htQ : (ratDefaultPolData.t 1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 := rfl
    have he1 : ∀ b₁ ∈ posSplits (finrankOnePolData C) x, C.e b₁ ∈ posSplits ratDefaultPolData x' := by
      intro b₁ hb₁
      obtain ⟨hbt, hbpos, hbrem⟩ := (Set.Finite.mem_toFinset _).mp hb₁
      rw [hcl1, htF] at hbt
      obtain ⟨a, rfl⟩ := (mem_one_frac_iff b₁).mp hbt
      refine (Set.Finite.mem_toFinset _).mpr ⟨?_, (finrankOne_isTotallyPositive_iff C _).mp hbpos, ?_⟩
      · rw [hcl2, htQ, mem_one_frac_iff]; exact ⟨C.eO a, C.heO a⟩
      · change NumberField.IsTotallyPositive (posGenerator ratDefaultPolData x' - C.e (a : F))
        rw [← hpg, ← map_sub]
        exact (finrankOne_isTotallyPositive_iff C _).mp hbrem
    congr 1
    refine Finset.sum_bij (fun b₁ _ ↦ C.e b₁) he1 (fun _ _ _ _ h ↦ C.e.injective h) ?_ ?_
    · intro b₂ hb₂
      obtain ⟨hb2t, hb2pos, hb2rem⟩ := (Set.Finite.mem_toFinset _).mp hb₂
      rw [hcl2, htQ] at hb2t
      obtain ⟨q, rfl⟩ := (mem_one_frac_iff b₂).mp hb2t
      have hq_eq : C.e (C.eO.symm q : F) = (q : ℚ) := by
        rw [← C.heO (C.eO.symm q), C.eO.apply_symm_apply]
      refine ⟨(C.eO.symm q : F), (Set.Finite.mem_toFinset _).mpr ⟨?_, ?_, ?_⟩, hq_eq⟩
      · rw [hcl1, htF, mem_one_frac_iff]; exact ⟨C.eO.symm q, rfl⟩
      · rw [finrankOne_isTotallyPositive_iff, hq_eq]; exact hb2pos
      · rw [finrankOne_isTotallyPositive_iff, map_sub, hpg, hq_eq]
        exact hb2rem
    · intro b₁ hb₁
      obtain ⟨hbt, hbpos, hbrem⟩ := (Set.Finite.mem_toFinset _).mp hb₁
      rw [hcl1] at hbt
      have hne0 : ∀ {z : F}, NumberField.IsTotallyPositive z → z ≠ 0 := fun hz h0 ↦ by
        have := NumberField.isTotallyPositive_iff.mp hz C.wF (NumberField.IsTotallyReal.isReal _)
        simp [h0] at this
      have hb0 := hne0 hbpos
      have hr0 := hne0 hbrem
      have hbQ0 : C.e b₁ ≠ 0 := fun h ↦ hb0 (C.e.injective (h.trans (map_zero C.e).symm))
      have hrQ0 : C.e (posGenerator (finrankOnePolData C) x - b₁) ≠ 0 :=
        fun h ↦ hr0 (C.e.injective (h.trans (map_zero C.e).symm))
      have hbtQ : C.e b₁ ∈ (ratDefaultPolData.t 1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
        obtain ⟨a, rfl⟩ := (mem_one_frac_iff b₁).mp (htF ▸ hbt)
        rw [htQ, mem_one_frac_iff]; exact ⟨C.eO a, C.heO a⟩
      have hrtF : posGenerator (finrankOnePolData C) x - b₁ ∈
          ((finrankOnePolData C).t 1 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [htF]; exact Submodule.sub_mem _ (by
          have hp := (posGenerator_spec (finrankOnePolData C) x).2
          rw [hcl1, htF, mul_one] at hp
          have hp_mem : posGenerator (finrankOnePolData C) x ∈ (x.1 : FractionalIdeal (𝓞 F)⁰ F) := by
            rw [← hp]
            exact FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ _
          exact FractionalIdeal.coeIdeal_le_one hp_mem) (htF ▸ hbt)
      have hrtQ : C.e (posGenerator (finrankOnePolData C) x - b₁) ∈
          (ratDefaultPolData.t 1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
        obtain ⟨a, ha⟩ := (mem_one_frac_iff _).mp (htF ▸ hrtF)
        rw [htQ, mem_one_frac_iff]; exact ⟨C.eO a, by rw [← ha, C.heO]⟩
      have hi1 := finrankOne_idealOfPosElem_eq C hbt hb0 hbtQ hbQ0
      have hi2 := finrankOne_idealOfPosElem_eq C hrtF hr0 hrtQ hrQ0
      rw [← hpg, ← map_sub, hi1, hi2]
      simp

end QExpTransport

end Lib.HilbertModularForms.Geometry.Engine
