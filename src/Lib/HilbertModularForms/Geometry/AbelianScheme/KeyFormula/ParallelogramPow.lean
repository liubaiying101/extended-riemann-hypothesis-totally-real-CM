module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.GroupPairing
import Mathlib.Tactic.Lemma

/-!
# Parallelogram Law Consequences on an Arbitrary Base Scheme

For any abelian scheme `A → S` over an arbitrary base `S` and any line bundle class
`M : LineBundleClass A.toScheme` satisfying `LineBundleClass.ParallelogramLaw`:
1. The zero-normalized class `M₀ := M * (π^* e^* M)⁻¹` satisfies `e^* M₀ = 1` and
   `ParallelogramLaw`.
2. `[n]^* M₀ = M₀ ^ (n^2)` for all `n : ℕ` (over any base `S`, with zero relative seesaw!).
3. For any section `z : 𝟙_ (Over S) ⟶ A.toOver` and `k : ℕ`,
   `t_{k z}^* M₀ = M₀ * (t_z^* M₀ * M₀⁻¹)^k * (π^* (z^* M₀))^(k*(k-1))`.
4. If `y, z : 𝟙_ (Over S) ⟶ A.toOver` satisfy `2^s • z = y` and `2^s • y = 0` (so `4^s • z = 0`),
   then `(y^* M₀) ^ (4^s) = 1` in `LineBundleClass S` and `[2^s]^* 𝒬_y = 1` in `LineBundleClass A`,
   where `𝒬_y := t_y^* M₀ * M₀⁻¹ * (π^* (y^* M₀))⁻¹`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

universe u

variable {S : Scheme.{u}} (A : AbelianScheme S)

/-- Multiplication-by-`n` endomorphism of `A.toOver` in `Over S` (`(𝟙 A.toOver) ^ n`). -/
def mulByOver (n : ℕ) : A.toOver ⟶ A.toOver :=
  (𝟙 A.toOver : A.toOver ⟶ A.toOver) ^ n

/-- Translation by a section `y : 𝟙_ (Over S) ⟶ A.toOver` on `A.toOver`. -/
def translateOver (y : 𝟙_ (Over S) ⟶ A.toOver) : A.toOver ⟶ A.toOver :=
  (𝟙 A.toOver : A.toOver ⟶ A.toOver) * (toUnit A.toOver ≫ y)

/-- Zero-normalized line bundle class `M₀ := M * (π^* e^* M)⁻¹`. -/
def normalizedClass (M : LineBundleClass A.toScheme) : LineBundleClass A.toScheme :=
  M * (LineBundleClass.pullback A.toOver.hom (LineBundleClass.pullback A.zeroSection M))⁻¹

/-- Normalized Mumford translation class `𝒬_y := t_y^* M₀ * M₀⁻¹ * (π^* (y^* M₀))⁻¹`. -/
def transTwistClass (M : LineBundleClass A.toScheme) (y : 𝟙_ (Over S) ⟶ A.toOver) :
    LineBundleClass A.toScheme :=
  LineBundleClass.pullback (translateOver A y).left (normalizedClass A M) *
    (normalizedClass A M)⁻¹ *
    (LineBundleClass.pullback A.toOver.hom (LineBundleClass.pullback y.left (normalizedClass A M)))⁻¹

lemma pullback_toOver_hom_parallelogramLaw (b : LineBundleClass S) :
    @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj
      (LineBundleClass.pullback A.toOver.hom b) := by
  let _ : GrpObj A.toOver := A.grpObj
  rw [LineBundleClass.parallelogramLaw_iff]
  intro T x y
  have h (f : T ⟶ A.toOver) :
      LineBundleClass.pullback f.left (LineBundleClass.pullback A.toOver.hom b) =
        LineBundleClass.pullback T.hom b := by
    rw [LineBundleClass.pullback_comp, Over.w]
  rw [h, h, h, h, h, mul_pow]
  group

lemma normalizedClass_zeroSection (M : LineBundleClass A.toScheme) :
    LineBundleClass.pullback A.zeroSection (normalizedClass A M) = 1 := by
  simp only [normalizedClass, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv]
  rw [LineBundleClass.pullback_comp A.zeroSection A.toOver.hom, A.zeroSection_comp_toOver_hom,
    LineBundleClass.pullback_id, mul_inv_cancel]

lemma normalizedClass_parallelogramLaw (M : LineBundleClass A.toScheme)
    (hM : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj M) :
    @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (normalizedClass A M) := by
  let _ : GrpObj A.toOver := A.grpObj
  exact hM.mul (pullback_toOver_hom_parallelogramLaw A _).inv

lemma one_over_left_eq_toOver_comp_zeroSection {T : Over S} :
    (1 : T ⟶ A.toOver).left = T.hom ≫ A.zeroSection := by
  have h : (1 : T ⟶ A.toOver) = toUnit T ≫ η[A.toOver] := rfl
  rw [h, Over.comp_left]
  rfl

lemma pullback_one_normalizedClass {T : Over S} (M : LineBundleClass A.toScheme) :
    LineBundleClass.pullback (1 : T ⟶ A.toOver).left (normalizedClass A M) = 1 := by
  rw [one_over_left_eq_toOver_comp_zeroSection, ← LineBundleClass.pullback_comp,
    normalizedClass_zeroSection, LineBundleClass.pullback_one]

/-- **`[n]^* M₀ = M₀ ^ (n^2)` over ANY base scheme `S`** from `ParallelogramLaw` alone! -/
theorem pullback_mulByOver_normalizedClass (M : LineBundleClass A.toScheme)
    (hM : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj M) (n : ℕ) :
    LineBundleClass.pullback (mulByOver A n).left (normalizedClass A M) =
      (normalizedClass A M) ^ (n ^ 2) := by
  let _ : GrpObj A.toOver := A.grpObj
  have hpar := normalizedClass_parallelogramLaw A M hM
  let M₀ := normalizedClass A M
  suffices h : ∀ k : ℕ,
      LineBundleClass.pullback (mulByOver A k).left M₀ = M₀ ^ (k ^ 2) ∧
      LineBundleClass.pullback (mulByOver A (k + 1)).left M₀ = M₀ ^ ((k + 1) ^ 2) from
    (h n).1
  intro k
  induction k with
  | zero =>
    constructor
    · change LineBundleClass.pullback (1 : A.toOver ⟶ A.toOver).left M₀ = M₀ ^ 0
      rw [pullback_one_normalizedClass, pow_zero]
    · change LineBundleClass.pullback ((𝟙 A.toOver : A.toOver ⟶ A.toOver) ^ 1).left M₀ = M₀ ^ 1
      rw [pow_one, Over.id_left, LineBundleClass.pullback_id, pow_one]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hstep := (LineBundleClass.parallelogramLaw_iff M₀).mp hpar A.toOver
      (mulByOver A (k + 1)) (𝟙 A.toOver)
    have hmul : mulByOver A (k + 1) * (𝟙 A.toOver : A.toOver ⟶ A.toOver) =
        mulByOver A (k + 2) := by
      simp [mulByOver, pow_succ]
    have hdiv : mulByOver A (k + 1) / (𝟙 A.toOver : A.toOver ⟶ A.toOver) =
        mulByOver A k := by
      rw [mulByOver, pow_succ, mul_div_cancel_right]; rfl
    rw [hmul, hdiv, pullback_one_normalizedClass, one_pow, mul_one,
      Over.id_left, LineBundleClass.pullback_id, ih.1, ih.2] at hstep
    have hexp : LineBundleClass.pullback (mulByOver A (k + 2)).left M₀ =
        ((M₀ ^ (k + 1) ^ 2 * M₀) ^ 2) * (M₀ ^ k ^ 2)⁻¹ := by
      rw [← hstep]; group
    rw [hexp, mul_pow, ← pow_mul, ← pow_add]
    have hnat : (k + 1) ^ 2 * 2 + 2 = (k + 2) ^ 2 + k ^ 2 := by ring
    rw [hnat, pow_add, mul_inv_cancel_right]

lemma translateOver_pow_mul_const (z : 𝟙_ (Over S) ⟶ A.toOver) (k : ℕ) :
    translateOver A (z ^ k) * (toUnit A.toOver ≫ z) = translateOver A (z ^ (k + 1)) := by
  let _ : GrpObj A.toOver := A.grpObj
  simp only [translateOver, mul_assoc]
  congr 1
  rw [pow_succ, MonObj.comp_mul]

lemma translateOver_pow_div_const (z : 𝟙_ (Over S) ⟶ A.toOver) (k : ℕ) :
    translateOver A (z ^ (k + 1)) / (toUnit A.toOver ≫ z) = translateOver A (z ^ k) := by
  let _ : GrpObj A.toOver := A.grpObj
  rw [← translateOver_pow_mul_const A z k, mul_div_cancel_right]

lemma toUnit_comp_left_eq_toOver_hom {T : Over S} (z : 𝟙_ (Over S) ⟶ A.toOver) :
    (toUnit T ≫ z).left = T.hom ≫ z.left := by
  rw [Over.comp_left]
  rfl

/-- **Translation power formula over ANY base `S`**:
`t_{z^k}^* M₀ = M₀ * (t_z^* M₀ * M₀⁻¹)^k * (π^* (z^* M₀))^(k*(k-1))`. -/
theorem pullback_translateOver_pow_normalizedClass (M : LineBundleClass A.toScheme)
    (hM : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj M)
    (z : 𝟙_ (Over S) ⟶ A.toOver) (k : ℕ) :
    let M₀ := normalizedClass A M
    let R₁ := LineBundleClass.pullback (translateOver A z).left M₀
    let C := LineBundleClass.pullback A.toOver.hom (LineBundleClass.pullback z.left M₀)
    LineBundleClass.pullback (translateOver A (z ^ k)).left M₀ =
      M₀ * (R₁ * M₀⁻¹) ^ k * C ^ (k * (k - 1)) := by
  let _ : GrpObj A.toOver := A.grpObj
  have hpar := normalizedClass_parallelogramLaw A M hM
  dsimp only
  let M₀ := normalizedClass A M
  let R₁ := LineBundleClass.pullback (translateOver A z).left M₀
  let C := LineBundleClass.pullback A.toOver.hom (LineBundleClass.pullback z.left M₀)
  have hC : LineBundleClass.pullback (toUnit A.toOver ≫ z).left M₀ = C := by
    rw [toUnit_comp_left_eq_toOver_hom, ← LineBundleClass.pullback_comp]
  suffices h : ∀ n : ℕ,
      LineBundleClass.pullback (translateOver A (z ^ n)).left M₀ =
        M₀ * (R₁ * M₀⁻¹) ^ n * C ^ (n * (n - 1)) ∧
      LineBundleClass.pullback (translateOver A (z ^ (n + 1))).left M₀ =
        M₀ * (R₁ * M₀⁻¹) ^ (n + 1) * C ^ ((n + 1) * n) from
    (h k).1
  intro n
  induction n with
  | zero =>
    constructor
    · have h0 : translateOver A (z ^ 0) = 𝟙 A.toOver := by
        simp [translateOver, pow_zero, MonObj.comp_one]
      rw [h0, Over.id_left, LineBundleClass.pullback_id]
      simp
    · rw [pow_one, pow_one, mul_zero, pow_zero, mul_one]
      change R₁ = M₀ * (R₁ * M₀⁻¹)
      rw [mul_comm R₁ M₀⁻¹, mul_inv_cancel_left]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hstep := (LineBundleClass.parallelogramLaw_iff M₀).mp hpar A.toOver
      (translateOver A (z ^ (n + 1))) (toUnit A.toOver ≫ z)
    rw [translateOver_pow_mul_const, translateOver_pow_div_const,
      pullback_one_normalizedClass, one_pow, mul_one, hC, ih.1, ih.2] at hstep
    have hsol : LineBundleClass.pullback (translateOver A (z ^ (n + 2))).left M₀ =
        ((M₀ * (R₁ * M₀⁻¹) ^ (n + 1) * C ^ ((n + 1) * n) * C) ^ 2) *
          (M₀ * (R₁ * M₀⁻¹) ^ n * C ^ (n * (n - 1)))⁻¹ := by
      rw [← hstep]; group
    rw [hsol]
    have hC_exp : ((n + 1) * n + 1) * 2 = (n + 2) * (n + 1) + n * (n - 1) := by
      cases n with
      | zero => norm_num
      | succ m =>
        have : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [this]; ring
    have hR_exp : (n + 1) * 2 = (n + 2) + n := by ring
    have h1 : (M₀ * (R₁ * M₀⁻¹) ^ (n + 1) * C ^ ((n + 1) * n) * C) ^ 2 =
        M₀ ^ 2 * (R₁ * M₀⁻¹) ^ ((n + 1) * 2) * C ^ (((n + 1) * n + 1) * 2) := by
      rw [mul_assoc (M₀ * (R₁ * M₀⁻¹) ^ (n + 1)), ← pow_succ, mul_pow, mul_pow,
        ← pow_mul, ← pow_mul]
    rw [h1, hR_exp, hC_exp, pow_add (R₁ * M₀⁻¹), pow_add C, sq M₀, mul_inv, mul_inv]
    have hcancel :
        M₀ * M₀ * ((R₁ * M₀⁻¹) ^ (n + 2) * (R₁ * M₀⁻¹) ^ n) *
          (C ^ ((n + 2) * (n + 1)) * C ^ (n * (n - 1))) *
          (M₀⁻¹ * ((R₁ * M₀⁻¹) ^ n)⁻¹ * (C ^ (n * (n - 1)))⁻¹) =
        (M₀ * (R₁ * M₀⁻¹) ^ (n + 2) * C ^ ((n + 2) * (n + 1))) *
          (M₀ * M₀⁻¹) * ((R₁ * M₀⁻¹) ^ n * ((R₁ * M₀⁻¹) ^ n)⁻¹) *
          (C ^ (n * (n - 1)) * (C ^ (n * (n - 1)))⁻¹) := by ac_rfl
    rw [hcancel, mul_inv_cancel, mul_inv_cancel, mul_inv_cancel, mul_one, mul_one, mul_one]

lemma zeroSection_comp_translateOver (y : 𝟙_ (Over S) ⟶ A.toOver) :
    A.zeroSection ≫ (translateOver A y).left = y.left := by
  let _ : GrpObj A.toOver := A.grpObj
  have h : η[A.toOver] ≫ translateOver A y = y := by
    rw [translateOver, MonObj.comp_mul, Category.comp_id]
    have h1 : η[A.toOver] = (1 : 𝟙_ (Over S) ⟶ A.toOver) := by
      change η[A.toOver] = toUnit (𝟙_ (Over S)) ≫ η[A.toOver]
      rw [toUnit_unique (toUnit (𝟙_ (Over S))) (𝟙 _), Category.id_comp]
    have h2 : η[A.toOver] ≫ toUnit A.toOver ≫ y = y := by
      rw [← Category.assoc, toUnit_unique (η[A.toOver] ≫ toUnit A.toOver) (𝟙 _), Category.id_comp]
    rw [h2, h1, one_mul]
  exact (Over.comp_left (f := η[A.toOver]) (g := translateOver A y)).symm.trans
    (congrArg Over.Hom.left h)

lemma mulByOver_comp_translateOver [IsCommMonObj A.toOver]
    {n : ℕ} {y z : 𝟙_ (Over S) ⟶ A.toOver} (hyz : z ^ n = y) :
    mulByOver A n ≫ translateOver A y = translateOver A z ≫ mulByOver A n := by
  let _ : GrpObj A.toOver := A.grpObj
  have h1 : mulByOver A n ≫ translateOver A y =
      mulByOver A n * (toUnit A.toOver ≫ y) := by
    rw [translateOver, MonObj.comp_mul, Category.comp_id]
    congr 1
    rw [← Category.assoc, toUnit_unique (mulByOver A n ≫ toUnit A.toOver) (toUnit A.toOver)]
  have h2 : translateOver A z ≫ mulByOver A n = (translateOver A z) ^ n := by
    rw [mulByOver, MonObj.comp_pow, Category.comp_id]
  rw [h1, h2, translateOver, mul_pow, ← MonObj.comp_pow, hyz]
  rfl

/-- **Exact `[n]^* 𝒬_y = 1` and `(y^* M₀)^(n^2) = 1` over ANY base `S`** whenever `y = z^n` and
`z^(n^2) = 1` (`y` is `n`-torsion with an `n`-division lift `z`). -/
theorem pullback_mulByOver_transTwistClass [IsCommMonObj A.toOver]
    (M : LineBundleClass A.toScheme)
    (hM : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj M)
    {n : ℕ} {y z : 𝟙_ (Over S) ⟶ A.toOver} (hyz : z ^ n = y) (hz : z ^ (n ^ 2) = 1) :
    (LineBundleClass.pullback y.left (normalizedClass A M)) ^ (n ^ 2) = 1 ∧
      LineBundleClass.pullback (mulByOver A n).left (transTwistClass A M y) = 1 := by
  let _ : GrpObj A.toOver := A.grpObj
  let M₀ := normalizedClass A M
  let R₁ := LineBundleClass.pullback (translateOver A z).left M₀
  let zM₀ := LineBundleClass.pullback z.left M₀
  let C := LineBundleClass.pullback A.toOver.hom zM₀
  -- Step 1: apply translation formula at k = n^2, where t_{z^(n^2)} = id
  have h_n2 : LineBundleClass.pullback (translateOver A (z ^ (n ^ 2))).left M₀ =
      M₀ * (R₁ * M₀⁻¹) ^ (n ^ 2) * C ^ (n ^ 2 * (n ^ 2 - 1)) :=
    pullback_translateOver_pow_normalizedClass A M hM z (n ^ 2)
  have ht_id : translateOver A (z ^ (n ^ 2)) = 𝟙 A.toOver := by
    rw [hz]; simp [translateOver, MonObj.comp_one]
  rw [ht_id, Over.id_left, LineBundleClass.pullback_id] at h_n2
  have hR_n2 : (R₁ * M₀⁻¹) ^ (n ^ 2) * C ^ (n ^ 2 * (n ^ 2 - 1)) = 1 := by
    have := congrArg (M₀⁻¹ * ·) h_n2.symm
    simpa [mul_assoc] using this
  have hM₀_zero : LineBundleClass.pullback A.zeroSection M₀ = 1 := normalizedClass_zeroSection A M
  have hR₁_zero : LineBundleClass.pullback A.zeroSection R₁ = zM₀ := by
    dsimp only [R₁, zM₀]
    rw [LineBundleClass.pullback_comp, zeroSection_comp_translateOver]
  have hC_zero : LineBundleClass.pullback A.zeroSection C = zM₀ := by
    dsimp only [C]
    rw [LineBundleClass.pullback_comp, A.zeroSection_comp_toOver_hom, LineBundleClass.pullback_id]
  -- Step 2: pull back at zeroSection to get zM₀^(n^4) = 1
  have hz_ord : zM₀ ^ (n ^ 2 * n ^ 2) = 1 := by
    have h0 := congrArg (LineBundleClass.pullback A.zeroSection) hR_n2
    simp only [LineBundleClass.pullback_mul, LineBundleClass.pullback_pow,
      LineBundleClass.pullback_inv, LineBundleClass.pullback_one,
      hR₁_zero, hC_zero, hM₀_zero, inv_one, mul_one, ← pow_add] at h0
    have hexp : n ^ 2 + n ^ 2 * (n ^ 2 - 1) = n ^ 2 * n ^ 2 := by
      cases hn : n ^ 2 with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rwa [hexp] at h0
  -- Step 3: pull back translation formula at k = n along zeroSection to get y^* M₀ = zM₀^(n^2)
  have hy_eq : LineBundleClass.pullback y.left M₀ = zM₀ ^ (n ^ 2) := by
    have h_n := congrArg (LineBundleClass.pullback A.zeroSection)
      (show LineBundleClass.pullback (translateOver A (z ^ n)).left M₀ =
        M₀ * (R₁ * M₀⁻¹) ^ n * C ^ (n * (n - 1)) from
        pullback_translateOver_pow_normalizedClass A M hM z n)
    simp only [hyz, LineBundleClass.pullback_mul, LineBundleClass.pullback_pow,
      LineBundleClass.pullback_inv, LineBundleClass.pullback_comp,
      zeroSection_comp_translateOver, hR₁_zero, hC_zero, hM₀_zero,
      inv_one, one_mul, mul_one, ← pow_add] at h_n
    have hexp : n + n * (n - 1) = n ^ 2 := by
      cases n with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rwa [hexp] at h_n
  constructor
  · rw [hy_eq, ← pow_mul]; exact hz_ord
  · -- Step 4: compute [n]^* 𝒬_y directly!
    have hmul_hom : (mulByOver A n).left ≫ A.toOver.hom = A.toOver.hom := Over.w (mulByOver A n)
    have hcomm : (mulByOver A n).left ≫ (translateOver A y).left =
        (translateOver A z).left ≫ (mulByOver A n).left := by
      rw [← Over.comp_left, ← Over.comp_left, mulByOver_comp_translateOver A hyz]
    simp only [transTwistClass, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv]
    rw [LineBundleClass.pullback_comp (mulByOver A n).left (translateOver A y).left, hcomm,
      ← LineBundleClass.pullback_comp, pullback_mulByOver_normalizedClass A M hM n,
      LineBundleClass.pullback_pow,
      LineBundleClass.pullback_comp (mulByOver A n).left A.toOver.hom, hmul_hom,
      hy_eq, LineBundleClass.pullback_pow]
    change R₁ ^ (n ^ 2) * (M₀ ^ (n ^ 2))⁻¹ * (C ^ (n ^ 2))⁻¹ = 1
    rw [← inv_pow, ← mul_pow]
    have hR_sol : (R₁ * M₀⁻¹) ^ (n ^ 2) = (C ^ (n ^ 2 * (n ^ 2 - 1)))⁻¹ :=
      eq_inv_of_mul_eq_one_left hR_n2
    rw [hR_sol, ← mul_inv, ← pow_add]
    have hexp : n ^ 2 + n ^ 2 * (n ^ 2 - 1) = n ^ 2 * n ^ 2 := by
      cases hn : n ^ 2 with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [add_comm, hexp]
    have hC_ord : C ^ (n ^ 2 * n ^ 2) = 1 := by
      dsimp only [C]
      rw [← LineBundleClass.pullback_pow, hz_ord, LineBundleClass.pullback_one]
    rw [hC_ord, inv_one]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
