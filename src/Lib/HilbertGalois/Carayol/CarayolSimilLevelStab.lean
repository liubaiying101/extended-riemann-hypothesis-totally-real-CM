module

public import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux1
import Mathlib.Tactic.Lemma

/-!
# Exact Level Stabilizer `carayolLevelStab` in `G'(𝔸_f)`

Defines `carayolLevelStab 𝒪 d α Q b N₁ m ≤ carayolSimilAdelic D d`, the exact finite-adelic
stabilizer of `(ℳ, ℳ_lev / ℳ)` with scale `1`, and proves `carayolCongruenceSimil 𝒪 d M_kill ≤
carayolLevelStab`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped NumberField Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma carayolSelfDualAdelicLat_smul_Ô {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (ε : New.Ô ℚ) {u : carayolAdelicAlg D (cmCompositum F d)}
    (hu : u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) :
    carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ (cmCompositum F d) ε.val) * u ∈
      carayolSelfDualAdelicLat 𝒪 d α Q b := by
  let E := cmCompositum F d
  let r₀ : carayolAdelicAlg D E := carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ε.val)
  have hr₀ : r₀ ∈ adelicCarayolOrder 𝒪 d := fun w ↦ by
    let c : New.LocInt w :=
      ⟨New.evalAt w (New.finAdeleIncl ℚ E ε.val),
        New.mem_LocInt.mpr ((New.mem_Ô.mp ((New.adeleMap_mem_Ô (f := algebraMap ℚ E)).mpr ε.2)) w)⟩
    change algebraMap (New.LocField w) (carayolLocalAlg D E w) (algebraMap (New.LocInt w) _ c) ∈
      localCarayolOrder 𝒪 d w
    exact Subring.subset_closure (Or.inl ⟨c, rfl⟩)
  have hcomm : r₀ * u = u * r₀ := by
    rcases u with ⟨_, _, _, _⟩; ext <;> simp [r₀, carayolCMInclAdelic] <;> ring
  rw [hcomm]
  exact (carayolCongruenceSimil_open_and_stab 𝒪 d α Q b Nat.one_pos).2.1 u hu r₀ hr₀

omit [IsTotallyReal F] in
private lemma carayolStarAdelic_cmIncl_rat {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (x : New.𝔸f ℚ) :
    carayolStarAdelic (carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ (cmCompositum F d) x)) =
      carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ (cmCompositum F d) x) := by
  let E := cmCompositum F d
  have hst : ∀ a : New.𝔸f ℚ, star (New.finAdeleIncl ℚ E a) = New.finAdeleIncl ℚ E a := by
    refine New.denseRange_algebraMap_finAdele.eq fun q : ℚ ↦ ?_
    rw [finAdeleIncl_algebraMap_eq, RingHom.comp_apply, New.star_algebraMap_finAdele]
    simp
  rw [carayolStarAdelic_cmIncl, hst x]

private lemma carayolLevelStab_inv_dual_step {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ m : ℕ) {k : carayolSimilAdelic D d}
    (ε : (New.Ô ℚ)ˣ)
    (hspec : k.val.val * carayolStarAdelic k.val.val =
      carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ (cmCompositum F d) ε.val))
    (hstab : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b,
      u * k.val.val ∈ carayolSelfDualAdelicLat 𝒪 d α Q b)
    (hdual : ∀ a ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ m,
      a * k.val.val - a ∈ carayolSelfDualAdelicLat 𝒪 d α Q b)
    {a : carayolAdelicAlg D (cmCompositum F d)} (ha : a ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ m) :
    a * (k.val⁻¹ : carayolAdelicUnits D (cmCompositum F d)).val - a ∈
      carayolSelfDualAdelicLat 𝒪 d α Q b := by
  let E := cmCompositum F d
  let rε : carayolAdelicAlg D E :=
    carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))
  have hr_mul : rε * carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) = 1 := by
    rw [← map_mul, ← map_mul, show ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) * (ε.val : New.𝔸f ℚ) = 1 from by
      exact_mod_cast (show (ε⁻¹ * ε : (New.Ô ℚ)ˣ).val.val = 1 by simp), map_one, map_one]
  have hkinv : (k.val⁻¹ : carayolAdelicUnits D E).val = rε * carayolStarAdelic k.val.val := by
    have hm : k.val.val * (rε * carayolStarAdelic k.val.val) = 1 := by
      have hcomm : k.val.val * rε = rε * k.val.val := by
        rcases k.val.val with ⟨_, _, _, _⟩; ext <;> simp [rε, carayolCMInclAdelic] <;> ring
      rw [← mul_assoc, hcomm, mul_assoc, hspec, hr_mul]
    calc (k.val⁻¹ : carayolAdelicUnits D E).val
        = (k.val⁻¹ : carayolAdelicUnits D E).val * (k.val.val * (rε * carayolStarAdelic k.val.val)) := by rw [hm, mul_one]
      _ = _ := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hss : ∀ x : carayolAdelicAlg D E, carayolStarAdelic (carayolStarAdelic x) = x := fun x ↦ by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [carayolStarAdelic]
  have hst_kinv : carayolStarAdelic (k.val⁻¹ : carayolAdelicUnits D E).val = rε * k.val.val := by
    rw [hkinv, carayolStarAdelic_mul (cmCompositum_star_algebraMap F d), carayolStarAdelic_cmIncl_rat, hss]
    rcases k.val.val with ⟨_, _, _, _⟩; ext <;> simp [rε, carayolCMInclAdelic] <;> ring
  have ha_inv : a * (k.val⁻¹ : carayolAdelicUnits D E).val ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ m := by
    intro u hu
    let s := carayolDiagEmbE D E (carayolSkewElem F D d)
    have hcomm_s : ∀ x : carayolAdelicAlg D E, x * s = s * x := fun x ↦ by
      rcases x with ⟨_, _, _, _⟩; ext <;> simp [s, carayolDiagEmbE, quatMap, carayolSkewElem] <;> ring
    have huk : rε * (u * k.val.val) ∈ carayolSelfDualAdelicLat 𝒪 d α Q b :=
      carayolSelfDualAdelicLat_smul_Ô 𝒪 d α Q b (ε⁻¹ : (New.Ô ℚ)ˣ).1 (hstab u hu)
    have hpair := ha (rε * (u * k.val.val)) huk
    have hnm : carayolStarAdelic (N₁ • (m : ℤ) • (a * (k.val⁻¹ : carayolAdelicUnits D E).val)) =
        (rε * k.val.val) * carayolStarAdelic (N₁ • (m : ℤ) • a) := by
      have hn : ∀ (n : ℕ) (x : carayolAdelicAlg D E), carayolStarAdelic (n • x) = n • carayolStarAdelic x :=
        fun n x ↦ by rcases x with ⟨_, _, _, _⟩; ext <;> simp [carayolStarAdelic]
      have hz : ∀ (n : ℤ) (x : carayolAdelicAlg D E), carayolStarAdelic (n • x) = n • carayolStarAdelic x :=
        fun n x ↦ by rcases x with ⟨_, _, _, _⟩; ext <;> simp [carayolStarAdelic]
      rw [hn, hz, carayolStarAdelic_mul (cmCompositum_star_algebraMap F d), hst_kinv]
      symm
      rw [hn, hz, mul_smul_comm, mul_smul_comm]
    have hcr : u * rε = rε * u := by
      rcases u with ⟨_, _, _, _⟩; ext <;> simp [rε, carayolCMInclAdelic] <;> ring
    have hmul3 : u * s * carayolStarAdelic (N₁ • (m : ℤ) • (a * (k.val⁻¹ : carayolAdelicUnits D E).val)) =
        (rε * (u * k.val.val)) * s * carayolStarAdelic (N₁ • (m : ℤ) • a) := by
      rw [hnm]
      calc u * s * ((rε * k.val.val) * carayolStarAdelic (N₁ • (m : ℤ) • a))
          = u * (s * (rε * k.val.val)) * carayolStarAdelic (N₁ • (m : ℤ) • a) := by simp only [mul_assoc]
        _ = (u * (rε * k.val.val)) * s * carayolStarAdelic (N₁ • (m : ℤ) • a) := by
            rw [← hcomm_s (rε * k.val.val)]; simp only [mul_assoc]
        _ = ((rε * u) * k.val.val) * s * carayolStarAdelic (N₁ • (m : ℤ) • a) := by rw [← mul_assoc u rε, hcr]
        _ = (rε * (u * k.val.val)) * s * carayolStarAdelic (N₁ • (m : ℤ) • a) := by rw [mul_assoc rε u]
    dsimp only [carayolAdelicPairing]
    change New.ψf (cmCompositum F d) (quatTrd (u * s * carayolStarAdelic (N₁ • (m : ℤ) • (a * (k.val⁻¹ : carayolAdelicUnits D E).val)) * carayolDiagEmbE D E α.val)) = 1
    rw [hmul3]
    exact hpair
  have hmem := hdual _ ha_inv
  rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] at hmem
  simpa using (carayolSelfDualAdelicLat 𝒪 d α Q b).neg_mem hmem

private lemma carayolLevelStab_inv_dual {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ m : ℕ) {k : carayolSimilAdelic D d}
    (hs : carayolSimilScaleVal k = 1)
    (hstab : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b,
      u * k.val.val ∈ carayolSelfDualAdelicLat 𝒪 d α Q b)
    (hdual : ∀ a ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ m,
      a * k.val.val - a ∈ carayolSelfDualAdelicLat 𝒪 d α Q b)
    {a : carayolAdelicAlg D (cmCompositum F d)} (ha : a ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ m) :
    a * (k.val⁻¹ : carayolAdelicUnits D (cmCompositum F d)).val - a ∈
      carayolSelfDualAdelicLat 𝒪 d α Q b := by
  let E := cmCompositum F d
  let ε := k.property.choose_spec.choose
  have hspec : k.val.val * carayolStarAdelic k.val.val =
      carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) := by
    have h0 := k.property.choose_spec.choose_spec.2
    have h1 : carayolCMInclAdelic D E (New.finAdeleIncl ℚ E
        ((algebraMap ℚ (New.𝔸f ℚ) (carayolSimilScaleVal k)) * ε.val)) =
        carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) := by
      rw [hs, map_one, one_mul]
    exact h0.trans h1
  exact carayolLevelStab_inv_dual_step 𝒪 d α Q b N₁ m ε hspec hstab hdual ha

/-- Exact adelic level stabilizer `K'(N_lev) ≤ G'(𝔸_f)`: scale `1`, stabilizes `ℳ` on the right,
and acts trivially on `ℳ_lev / ℳ`. -/
def carayolLevelStab {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ m : ℕ) : Subgroup (carayolSimilAdelic D d) where
  carrier := {k | carayolSimilScaleVal k = 1 ∧
    (∀ u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b,
      u * k.val.val ∈ carayolSelfDualAdelicLat 𝒪 d α Q b ∧
      u * (k.val⁻¹ : carayolAdelicUnits D (cmCompositum F d)).val ∈
        carayolSelfDualAdelicLat 𝒪 d α Q b) ∧
    (∀ a ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ m,
      a * k.val.val - a ∈ carayolSelfDualAdelicLat 𝒪 d α Q b)}
  one_mem' := ⟨mul_left_cancel₀ (carayolSimilScaleVal_pos (1 : carayolSimilAdelic D d)).ne'
      (by simpa using (carayolSimilScaleVal_mul (1 : carayolSimilAdelic D d) 1).symm),
    fun _ hu ↦ ⟨by simpa using hu, by simpa using hu⟩,
    fun _ _ ↦ by simp⟩
  mul_mem' {k₁ k₂} hk₁ hk₂ := by
    refine ⟨by rw [carayolSimilScaleVal_mul, hk₁.1, hk₂.1, mul_one], fun u hu ↦ ⟨?_, ?_⟩, fun a ha ↦ ?_⟩
    · rw [show (k₁ * k₂).val.val = k₁.val.val * k₂.val.val from rfl, ← mul_assoc]
      exact (hk₂.2.1 _ (hk₁.2.1 u hu).1).1
    · rw [show ((k₁ * k₂).val⁻¹ : _).val = (k₂.val⁻¹ : _).val * (k₁.val⁻¹ : _).val from by
        simp [mul_inv_rev], ← mul_assoc]
      exact (hk₁.2.1 _ (hk₂.2.1 u hu).2).2
    · have h1 := (hk₂.2.1 _ (hk₁.2.2 a ha)).1
      rw [show a * (k₁ * k₂).val.val - a = (a * k₁.val.val - a) * k₂.val.val + (a * k₂.val.val - a) from by
        rw [sub_mul]; change a * (k₁.val.val * k₂.val.val) - a = _; rw [mul_assoc]; abel]
      exact (carayolSelfDualAdelicLat 𝒪 d α Q b).add_mem h1 (hk₂.2.2 a ha)
  inv_mem' {k} hk := by
    have h1_scale : carayolSimilScaleVal (1 : carayolSimilAdelic D d) = 1 :=
      mul_left_cancel₀ (carayolSimilScaleVal_pos (1 : carayolSimilAdelic D d)).ne'
        (by simpa using (carayolSimilScaleVal_mul (1 : carayolSimilAdelic D d) 1).symm)
    have hinv_s : carayolSimilScaleVal k⁻¹ = 1 := mul_left_cancel₀ (carayolSimilScaleVal_pos k).ne' <| by
      rw [← carayolSimilScaleVal_mul, mul_inv_cancel, h1_scale, hk.1, mul_one]
    exact ⟨hinv_s, fun u hu ↦ ⟨(hk.2.1 u hu).2, by simpa using (hk.2.1 u hu).1⟩,
      fun a ha ↦ carayolLevelStab_inv_dual 𝒪 d α Q b N₁ m hk.1 (fun u hu ↦ (hk.2.1 u hu).1) hk.2.2 ha⟩

/-- Any congruence subgroup `carayolCongruenceSimil 𝒪 d M_kill` killing `ℳ_lev / ℳ` sits inside
`carayolLevelStab`. -/
lemma carayolCongruenceSimil_le_carayolLevelStab {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ m M_kill : ℕ) (hM : 0 < M_kill)
    (hkill : ∀ a ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ m, (M_kill : ℤ) • a ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) :
    carayolCongruenceSimil 𝒪 d M_kill ≤ carayolLevelStab 𝒪 d α Q b N₁ m := by
  intro k hk
  have hstab := (carayolCongruenceSimil_open_and_stab 𝒪 d α Q b Nat.one_pos).2.1
  obtain ⟨y₁, hy₁, hk₁⟩ := hk.2.1; obtain ⟨y₂, hy₂, hk₂⟩ := hk.2.2
  have hkm : k.val.val ∈ adelicCarayolOrder 𝒪 d :=
    hk₁ ▸ (adelicCarayolOrder 𝒪 d).add_mem (adelicCarayolOrder 𝒪 d).one_mem
      ((adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy₁ _)
  have hkim : (k.val⁻¹ : carayolAdelicUnits D (cmCompositum F d)).val ∈ adelicCarayolOrder 𝒪 d :=
    hk₂ ▸ (adelicCarayolOrder 𝒪 d).add_mem (adelicCarayolOrder 𝒪 d).one_mem
      ((adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy₂ _)
  refine ⟨hk.1, fun u hu ↦ ⟨hstab u hu _ hkm, hstab u hu _ hkim⟩, fun a ha ↦ ?_⟩
  exact (carayolCongruenceSimil_open_and_stab 𝒪 d α Q b hM).2.2 k hk 1 |>.2 a (hkill a ha)

end Lib.HilbertGalois.Carayol
