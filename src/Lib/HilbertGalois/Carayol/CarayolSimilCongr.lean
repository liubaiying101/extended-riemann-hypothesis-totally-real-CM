module

public import Lib.HilbertGalois.Carayol.CarayolSelfDualBase
public import Lib.HilbertGalois.Carayol.CarayolSimilGroup
import Lib.HilbertGalois.Carayol.CarayolSimilFactor
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open NumberField
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Carrier of the congruence subgroup `K'(M) = {g ∈ G'(𝔸_f) | scale g = 1 ∧ g, g⁻¹ ∈ 1 + M 𝒪_{B,f}}`. -/
def carayolCongruenceSimilSet {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (M : ℕ) : Set (carayolSimilAdelic D d) :=
  {g | carayolSimilScaleVal g = 1 ∧
    (∃ y ∈ adelicCarayolOrder 𝒪 d, g.val.val = 1 + (M : ℤ) • y) ∧
    (∃ y' ∈ adelicCarayolOrder 𝒪 d, (g.val⁻¹ : _).val = 1 + (M : ℤ) • y')}

theorem carayolCongruenceSimilSet_props {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (M : ℕ) :
    (1 : carayolSimilAdelic D d) ∈ carayolCongruenceSimilSet 𝒪 d M ∧
    (∀ {g₁ g₂}, g₁ ∈ carayolCongruenceSimilSet 𝒪 d M → g₂ ∈ carayolCongruenceSimilSet 𝒪 d M →
      g₁ * g₂ ∈ carayolCongruenceSimilSet 𝒪 d M) ∧
    (∀ {g}, g ∈ carayolCongruenceSimilSet 𝒪 d M → g⁻¹ ∈ carayolCongruenceSimilSet 𝒪 d M) := by
  have h1_scale : carayolSimilScaleVal (1 : carayolSimilAdelic D d) = 1 :=
    mul_left_cancel₀ (carayolSimilScaleVal_pos (1 : carayolSimilAdelic D d)).ne' <| by
      simpa using (carayolSimilScaleVal_mul (1 : carayolSimilAdelic D d) 1).symm
  have hmul_congr {a b y₁ y₂ : carayolAdelicAlg D (cmCompositum F d)}
      (hy₁ : y₁ ∈ adelicCarayolOrder 𝒪 d) (hy₂ : y₂ ∈ adelicCarayolOrder 𝒪 d)
      (ha : a = 1 + (M : ℤ) • y₁) (hb : b = 1 + (M : ℤ) • y₂) :
      ∃ y ∈ adelicCarayolOrder 𝒪 d, a * b = 1 + (M : ℤ) • y := by
    refine ⟨y₁ + y₂ + (M : ℤ) • (y₁ * y₂), (adelicCarayolOrder 𝒪 d).add_mem
      ((adelicCarayolOrder 𝒪 d).add_mem hy₁ hy₂)
      ((adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem ((adelicCarayolOrder 𝒪 d).mul_mem hy₁ hy₂) _), ?_⟩
    rw [ha, hb, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul]
    simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]; abel
  refine ⟨⟨h1_scale, ⟨0, (adelicCarayolOrder 𝒪 d).zero_mem, by simp⟩,
      ⟨0, (adelicCarayolOrder 𝒪 d).zero_mem, by simp⟩⟩, ?_, ?_⟩
  · rintro g₁ g₂ ⟨hs₁, ⟨y₁, hy₁, hg₁⟩, ⟨y₁', hy₁', hg₁'⟩⟩ ⟨hs₂, ⟨y₂, hy₂, hg₂⟩, ⟨y₂', hy₂', hg₂'⟩⟩
    refine ⟨by rw [carayolSimilScaleVal_mul, hs₁, hs₂, mul_one],
      hmul_congr hy₁ hy₂ hg₁ hg₂, ?_⟩
    simpa [mul_inv_rev] using hmul_congr hy₂' hy₁' hg₂' hg₁'
  · rintro g ⟨hs, hy, hy'⟩
    have hinv_scale : carayolSimilScaleVal g⁻¹ = 1 :=
      mul_left_cancel₀ (carayolSimilScaleVal_pos g).ne' <| by
        rw [← carayolSimilScaleVal_mul, mul_inv_cancel, h1_scale, hs, mul_one]
    exact ⟨hinv_scale, hy', by simpa using hy⟩

/-- Concrete open congruence level subgroup `K'(M) ≤ G'(𝔸_f)` of scale `1`. -/
def carayolCongruenceSimil {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (M : ℕ) : Subgroup (carayolSimilAdelic D d) where
  carrier := carayolCongruenceSimilSet 𝒪 d M
  one_mem' := (carayolCongruenceSimilSet_props 𝒪 d M).1
  mul_mem' := (carayolCongruenceSimilSet_props 𝒪 d M).2.1
  inv_mem' := (carayolCongruenceSimilSet_props 𝒪 d M).2.2


lemma isOpen_one_add_nsmul_adelicOrder {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] {N : ℕ} (hN : 0 < N) :
    IsOpen {z : carayolAdelicAlg D (cmCompositum F d) |
      ∃ y ∈ adelicCarayolOrder 𝒪 d, z = 1 + (N : ℤ) • y} := by
  let E := cmCompositum F d
  let uN := (New.isUnit_natCast_finAdele (E := E) hN.ne').unit
  let _ : ContinuousAdd (carayolAdelicAlg D E) := quat_continuousAdd
  have : ContinuousMul (carayolAdelicAlg D E) := ⟨continuous_carayolAdelicAlg_mul D E⟩
  let T : carayolAdelicAlg D E → carayolAdelicAlg D E := fun z ↦ ⟨uN⁻¹.val, 0, 0, 0⟩ * (z + (-1))
  have hT : Continuous T := by fun_prop
  have hset : {z : carayolAdelicAlg D E | ∃ y ∈ adelicCarayolOrder 𝒪 d, z = 1 + (N : ℤ) • y} =
      T ⁻¹' (adelicCarayolOrder 𝒪 d : Set _) := by
    have hsmul (w : carayolAdelicAlg D E) : (N : ℤ) • w = ⟨uN.val, 0, 0, 0⟩ * w := by
      rcases w with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [uN, zsmul_eq_mul]
    have h1 : (⟨uN⁻¹.val, 0, 0, 0⟩ : carayolAdelicAlg D E) * ⟨uN.val, 0, 0, 0⟩ = 1 := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [← Units.val_mul]
    have h2 : (⟨uN.val, 0, 0, 0⟩ : carayolAdelicAlg D E) * ⟨uN⁻¹.val, 0, 0, 0⟩ = 1 := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [← Units.val_mul]
    ext z; refine ⟨?_, fun hz ↦ ⟨T z, hz, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [T, hsmul, ← mul_assoc, h1] using hy
    · dsimp [T]; rw [hsmul, ← mul_assoc, h2, one_mul]; abel
  rw [hset]; exact (isOpen_adelicCarayolOrder 𝒪 d).preimage hT

lemma isOpen_congrSimilUnits {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {N : ℕ} (hN : 0 < N) :
    IsOpen {g : carayolSimilAdelic D d |
      (∃ y ∈ adelicCarayolOrder 𝒪 d, g.val.val = 1 + (N : ℤ) • y) ∧
      (∃ y' ∈ adelicCarayolOrder 𝒪 d, (g.val⁻¹ : carayolAdelicUnits D (cmCompositum F d)).val =
        1 + (N : ℤ) • y')} := by
  let E := cmCompositum F d
  let U := {z : carayolAdelicAlg D E | ∃ y ∈ adelicCarayolOrder 𝒪 d, z = 1 + (N : ℤ) • y}
  have hU : IsOpen U := isOpen_one_add_nsmul_adelicOrder 𝒪 d hN
  have hval : Continuous (fun g : carayolSimilAdelic D d ↦ g.val.val) :=
    (continuous_fst.comp Units.isInducing_embedProduct.continuous).comp continuous_subtypeVal
  have hinv : Continuous (fun g : carayolSimilAdelic D d ↦ (g.val⁻¹ : carayolAdelicUnits D E).val) :=
    (MulOpposite.continuous_unop.comp (continuous_snd.comp Units.isInducing_embedProduct.continuous)).comp
      continuous_subtypeVal
  exact (hU.preimage hval).inter (hU.preimage hinv)

/-- Right `𝒪_{B,f}`-stability of `carayolSelfDualAdelicLat` (`ℳ · 𝒪_{B,f} ⊆ ℳ`), openness of
`carayolCongruenceSimil 𝒪 d M` (`M > 0`), and trivial action on `ℳ^∨ / ℳ` when `M` kills `ℳ^∨ / ℳ`. -/
theorem carayolCongruenceSimil_open_and_stab {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) {M : ℕ} (hM : 0 < M) :
    IsOpen (carayolCongruenceSimil 𝒪 d M : Set (carayolSimilAdelic D d)) ∧
    (∀ u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, ∀ r ∈ adelicCarayolOrder 𝒪 d,
      u * r ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) ∧
    (∀ (k : carayolSimilAdelic D d), k ∈ carayolCongruenceSimil 𝒪 d M →
      ∀ (x : carayolAdelicUnits D (cmCompositum F d)),
        carayolSelfDualFrameLat 𝒪 d α Q b (x * k.val) = carayolSelfDualFrameLat 𝒪 d α Q b x ∧
        ∀ y : carayolAdelicAlg D (cmCompositum F d),
          (M : ℤ) • y ∈ carayolSelfDualAdelicLat 𝒪 d α Q b →
          y * k.val.val - y ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) := by
  let E := cmCompositum F d
  have hF := cmCompositum_star_algebraMap F d
  have hstab : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, ∀ r ∈ adelicCarayolOrder 𝒪 d,
      u * r ∈ carayolSelfDualAdelicLat 𝒪 d α Q b := by
    intro u hu r hr w
    rw [map_mul]
    set uw := carayolEvalAtE D E w u; set rw := carayolEvalAtE D E w r
    have hrw : rw ∈ localCarayolOrder 𝒪 d w := hr w
    have huw : uw ∈ carayolSelfDualLocal 𝒪 d α Q b w := hu w
    open scoped Classical in by_cases hw : w ∈ carayolSplitNegHalf (F := F) d Q b
    · simp only [carayolSelfDualLocal, hw, ↓reduceIte] at huw ⊢
      intro x hx
      let S := carayolDiagEmbE D E (carayolSkewElem F D d)
      let αf := carayolDiagEmbE D E α.val
      have hr_su : localConjStar w rw ∈ localCarayolOrder 𝒪 d (star w) :=
        localConjStar_mem_localCarayolOrder 𝒪 d w hrw
      have hS_comm (z : carayolAdelicAlg D E) : S * z = z * S := by
        rcases z with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          simp [S, carayolDiagEmbE, quatMap, carayolSkewElem] <;> ring
      have heq : carayolSingleAdd D d (star w) x * S *
          carayolStarAdelic (carayolSingleAdd D d w (uw * rw)) * αf =
          carayolSingleAdd D d (star w) (x * localConjStar w rw) * S *
          carayolStarAdelic (carayolSingleAdd D d w uw) * αf := by
        rw [carayolSingleAdd_mul, carayolStarAdelic_mul hF, carayolStarAdelic_singleAdd,
          carayolSingleAdd_mul]
        simp only [mul_assoc]
        rw [← mul_assoc S (carayolSingleAdd D d (star w) (localConjStar w rw)),
          hS_comm (carayolSingleAdd D d (star w) (localConjStar w rw))]
        simp only [mul_assoc]
      change New.ψf E (quatTrd _) = 1
      rw [heq]
      exact huw (x * localConjStar w rw) ((localCarayolOrder 𝒪 d (star w)).mul_mem hx hr_su)
    · simp only [carayolSelfDualLocal, hw, ↓reduceIte] at huw ⊢
      exact (localCarayolOrder 𝒪 d w).mul_mem huw hrw
  have hopen : IsOpen (carayolCongruenceSimil 𝒪 d M : Set (carayolSimilAdelic D d)) := by
    have hre_cont : Continuous (QuaternionAlgebra.re : carayolAdelicAlg D E → New.𝔸f E) :=
      (continuous_apply 0).comp (continuous_induced_dom :
        Continuous (QuaternionAlgebra.equivTuple
          (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
          (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b)))
    obtain ⟨N₂, hN₂_ne, hN₂⟩ := New.exists_natCast_smul_mem_of_isCompact E
      ((isCompact_adelicCarayolOrder 𝒪 d).image hre_cont) (New.isOpen_Ô.mem_nhds (zero_mem _))
    have hN₂_pos : 0 < N₂ := Nat.pos_of_ne_zero hN₂_ne
    let W_M := {g : carayolSimilAdelic D d |
      (∃ y ∈ adelicCarayolOrder 𝒪 d, g.val.val = 1 + (M : ℤ) • y) ∧
      (∃ y' ∈ adelicCarayolOrder 𝒪 d, (g.val⁻¹ : carayolAdelicUnits D E).val = 1 + (M : ℤ) • y')}
    let W_N := {g : carayolSimilAdelic D d |
      (∃ y ∈ adelicCarayolOrder 𝒪 d, g.val.val = 1 + (N₂ : ℤ) • y) ∧
      (∃ y' ∈ adelicCarayolOrder 𝒪 d, (g.val⁻¹ : carayolAdelicUnits D E).val = 1 + (N₂ : ℤ) • y')}
    have hWN_scale : ∀ h ∈ W_N, carayolSimilScaleVal h = 1 := by
      intro h ⟨⟨y, hy, hy_eq⟩, ⟨y', hy', hy'_eq⟩⟩
      let c := carayolSimilScaleVal h
      have hc_pos : 0 < c := carayolSimilScaleVal_pos h
      let ε := h.property.choose_spec.choose
      have hspec : h.val.val * carayolStarAdelic h.val.val = carayolCMInclAdelic D E
          (New.finAdeleIncl ℚ E ((c : New.𝔸f ℚ) * (ε.val : New.𝔸f ℚ))) :=
        h.property.choose_spec.choose_spec.2
      have hstar_prod (a b : carayolAdelicAlg D E)
          (hb : b ∈ adelicCarayolOrder 𝒪 d) (hab : a = 1 + (N₂ : ℤ) • b) :
          ∃ z ∈ adelicCarayolOrder 𝒪 d, (a * carayolStarAdelic a).re = 1 + ((N₂ : ℤ) • z).re := by
        have hst : carayolStarAdelic a = 1 + (N₂ : ℤ) • carayolStarAdelic b := by
          rw [hab]; rcases b with ⟨_, _, _, _⟩
          refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolStarAdelic]
        let z := b + carayolStarAdelic b + (N₂ : ℤ) • (b * carayolStarAdelic b)
        refine ⟨z, (adelicCarayolOrder 𝒪 d).add_mem
          ((adelicCarayolOrder 𝒪 d).add_mem hb (star_mem_adelicCarayolOrder 𝒪 d hb))
          ((adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem
            ((adelicCarayolOrder 𝒪 d).mul_mem hb (star_mem_adelicCarayolOrder 𝒪 d hb)) _), ?_⟩
        have hmul : a * carayolStarAdelic a = 1 + (N₂ : ℤ) • z := by
          rw [hst, hab, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul]
          simp only [z, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]; abel
        rw [hmul]; rfl
      obtain ⟨z₁, hz₁, hz₁_eq⟩ := hstar_prod h.val.val y hy hy_eq
      obtain ⟨z₂, hz₂, hz₂_eq⟩ := hstar_prod (h.val⁻¹ : carayolAdelicUnits D E).val y' hy' hy'_eq
      have hre₁ : New.finAdeleIncl ℚ E ((c : New.𝔸f ℚ) * ε.val) ∈ New.Ô E := by
        have h1 : New.finAdeleIncl ℚ E ((c : New.𝔸f ℚ) * ε.val) =
            (h.val.val * carayolStarAdelic h.val.val).re := by rw [hspec]; rfl
        rw [h1, hz₁_eq]
        exact (New.Ô E).add_mem (New.Ô E).one_mem (by simpa using hN₂ _ ⟨z₁, hz₁, rfl⟩)
      have hce_inv : ((c : New.𝔸f ℚ) * ε.val) * (((c⁻¹ : ℚ) : New.𝔸f ℚ) * (ε⁻¹ : (New.Ô ℚ)ˣ).val) = 1 := by
        have hcc' : (c : New.𝔸f ℚ) * ((c⁻¹ : ℚ) : New.𝔸f ℚ) = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hc_pos.ne', map_one]
        have hεε' : (ε.val : New.𝔸f ℚ) * ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) = 1 := by
          exact_mod_cast (show (ε * ε⁻¹ : (New.Ô ℚ)ˣ).val.val = 1 by simp)
        rw [mul_mul_mul_comm, hcc', hεε', mul_one]
      have hce_inv' : (((c⁻¹ : ℚ) : New.𝔸f ℚ) * (ε⁻¹ : (New.Ô ℚ)ˣ).val) * ((c : New.𝔸f ℚ) * ε.val) = 1 := by
        rw [mul_comm, hce_inv]
      have hre₂ : New.finAdeleIncl ℚ E (((c⁻¹ : ℚ) : New.𝔸f ℚ) * (ε⁻¹ : (New.Ô ℚ)ˣ).val) ∈ New.Ô E := by
        have h_inv_eq : (h.val⁻¹ : carayolAdelicUnits D E).val *
            carayolStarAdelic (h.val⁻¹ : carayolAdelicUnits D E).val =
            carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (((c⁻¹ : ℚ) : New.𝔸f ℚ) * (ε⁻¹ : (New.Ô ℚ)ˣ).val)) := by
          have h1 : carayolStarAdelic (1 : carayolAdelicAlg D E) = 1 := by ext <;> simp [carayolStarAdelic]
          have hcc' : carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((c : New.𝔸f ℚ) * ε.val)) *
              carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (((c⁻¹ : ℚ) : New.𝔸f ℚ) * (ε⁻¹ : (New.Ô ℚ)ˣ).val)) = 1 := by
            rw [← map_mul, ← map_mul, hce_inv, map_one, map_one]
          have hprod : (h.val⁻¹ : carayolAdelicUnits D E).val *
              carayolStarAdelic (h.val⁻¹ : carayolAdelicUnits D E).val *
              carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((c : New.𝔸f ℚ) * ε.val)) = 1 := by
            have hs : carayolStarAdelic h.val.val *
                carayolStarAdelic (h.val⁻¹ : carayolAdelicUnits D E).val = 1 := by
              rw [← carayolStarAdelic_mul hF, ← Units.val_mul, inv_mul_cancel, Units.val_one, h1]
            have hcentral : ∀ x : carayolAdelicAlg D E,
                x * carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((c : New.𝔸f ℚ) * ε.val)) =
                carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((c : New.𝔸f ℚ) * ε.val)) * x := fun x ↦ by
              rcases x with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
                simp [carayolCMInclAdelic] <;> ring
            rw [mul_assoc, hcentral, ← hspec, ← mul_assoc, ← mul_assoc, ← Units.val_mul,
              inv_mul_cancel, Units.val_one, one_mul, hs]
          calc (h.val⁻¹ : carayolAdelicUnits D E).val *
                carayolStarAdelic (h.val⁻¹ : carayolAdelicUnits D E).val
              = ((h.val⁻¹ : carayolAdelicUnits D E).val *
                  carayolStarAdelic (h.val⁻¹ : carayolAdelicUnits D E).val *
                  carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((c : New.𝔸f ℚ) * ε.val))) *
                  carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (((c⁻¹ : ℚ) : New.𝔸f ℚ) * (ε⁻¹ : (New.Ô ℚ)ˣ).val)) := by
                rw [mul_assoc, hcc', mul_one]
            _ = _ := by rw [hprod, one_mul]
        have h2 : New.finAdeleIncl ℚ E (((c⁻¹ : ℚ) : New.𝔸f ℚ) * (ε⁻¹ : (New.Ô ℚ)ˣ).val) =
            ((h.val⁻¹ : carayolAdelicUnits D E).val *
              carayolStarAdelic (h.val⁻¹ : carayolAdelicUnits D E).val).re := by
          rw [h_inv_eq]; rfl
        rw [h2, hz₂_eq]
        exact (New.Ô E).add_mem (New.Ô E).one_mem (by simpa using hN₂ _ ⟨z₂, hz₂, rfl⟩)
      have hq₁ : (c : New.𝔸f ℚ) * ε.val ∈ New.Ô ℚ := (New.adeleMap_mem_Ô (f := algebraMap ℚ E)).mp hre₁
      have hq₂ : ((c⁻¹ : ℚ) : New.𝔸f ℚ) * (ε⁻¹ : (New.Ô ℚ)ˣ).val ∈ New.Ô ℚ :=
        (New.adeleMap_mem_Ô (f := algebraMap ℚ E)).mp hre₂
      let u_q : (New.Ô ℚ)ˣ := ⟨⟨(c : New.𝔸f ℚ) * ε.val, hq₁⟩,
        ⟨((c⁻¹ : ℚ) : New.𝔸f ℚ) * (ε⁻¹ : (New.Ô ℚ)ˣ).val, hq₂⟩, Subtype.ext hce_inv, Subtype.ext hce_inv'⟩
      exact rat_pos_mul_unit_Ô_inj hc_pos one_pos (ε₁ := ε) (ε₂ := u_q)
        (by change _ = 1 * ((c : New.𝔸f ℚ) * ε.val); rw [one_mul])
    have hcont_left (a : carayolSimilAdelic D d) : Continuous fun x : carayolSimilAdelic D d ↦ a * x := by
      have : ContinuousMul (carayolAdelicAlg D E) := ⟨continuous_carayolAdelicAlg_mul D E⟩
      rw [Topology.IsInducing.subtypeVal.continuous_iff]
      rw [Units.isInducing_embedProduct.continuous_iff]
      have h1 : Continuous fun x : carayolSimilAdelic D d ↦ a.val.val * x.val.val :=
        continuous_const.mul ((continuous_fst.comp Units.isInducing_embedProduct.continuous).comp continuous_subtypeVal)
      have h2 : Continuous fun x : carayolSimilAdelic D d ↦
          MulOpposite.op ((x.val⁻¹ : carayolAdelicUnits D E).val * (a.val⁻¹ : carayolAdelicUnits D E).val) :=
        MulOpposite.continuous_op.comp (((MulOpposite.continuous_unop.comp
          (continuous_snd.comp Units.isInducing_embedProduct.continuous)).comp continuous_subtypeVal).mul continuous_const)
      exact h1.prodMk h2
    refine isOpen_iff_forall_mem_open.mpr fun g hg ↦ ⟨W_M ∩ ((fun x ↦ g⁻¹ * x) ⁻¹' W_N),
      fun x ⟨hxM, hxN⟩ ↦ ⟨?_, hxM.1, hxM.2⟩,
      (isOpen_congrSimilUnits 𝒪 d hM).inter ((isOpen_congrSimilUnits 𝒪 d hN₂_pos).preimage (hcont_left g⁻¹)),
      ⟨⟨hg.2.1, hg.2.2⟩, ⟨⟨0, (adelicCarayolOrder 𝒪 d).zero_mem, by simp⟩,
        ⟨0, (adelicCarayolOrder 𝒪 d).zero_mem, by simp⟩⟩⟩⟩
    have hs := hWN_scale (g⁻¹ * x) hxN
    rw [carayolSimilScaleVal_mul] at hs
    have hgs : carayolSimilScaleVal g⁻¹ = 1 :=
      mul_left_cancel₀ (carayolSimilScaleVal_pos g).ne' <| by
        rw [← carayolSimilScaleVal_mul, mul_inv_cancel, hg.1, mul_one]
        simpa using (carayolCongruenceSimilSet_props 𝒪 d M).1.1
    rw [hgs, one_mul] at hs; exact hs
  refine ⟨hopen, hstab, fun k hk x ↦ ⟨?_, fun y hy ↦ ?_⟩⟩
  · ext a
    change carayolDiagEmbE D E a * (x.val * k.val.val) ∈ carayolSelfDualAdelicLat 𝒪 d α Q b ↔
      carayolDiagEmbE D E a * x.val ∈ carayolSelfDualAdelicLat 𝒪 d α Q b
    obtain ⟨y₁, hy₁, hk₁⟩ := hk.2.1
    obtain ⟨y₂, hy₂, hk₂⟩ := hk.2.2
    have hkm : k.val.val ∈ adelicCarayolOrder 𝒪 d :=
      hk₁ ▸ (adelicCarayolOrder 𝒪 d).add_mem (adelicCarayolOrder 𝒪 d).one_mem
        ((adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy₁ _)
    have hkim : (k.val⁻¹ : carayolAdelicUnits D E).val ∈ adelicCarayolOrder 𝒪 d :=
      hk₂ ▸ (adelicCarayolOrder 𝒪 d).add_mem (adelicCarayolOrder 𝒪 d).one_mem
        ((adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy₂ _)
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [← mul_assoc]; exact hstab _ h _ hkm⟩
    have h' := hstab _ h _ hkim
    rwa [mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h'
  · obtain ⟨z, hz, hk_eq⟩ := hk.2.1
    have hdiff : y * k.val.val - y = ((M : ℤ) • y) * z := by
      rw [hk_eq, mul_add, mul_one, mul_smul_comm, smul_mul_assoc]; abel
    rw [hdiff]; exact hstab _ hy _ hz

end Lib.HilbertGalois.Carayol
