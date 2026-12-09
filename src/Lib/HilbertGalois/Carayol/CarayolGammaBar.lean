module

public import Lib.HilbertGalois.Carayol.CarayolCentralUnits
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Lib.HilbertGalois.Carayol.CarayolDiscreteGamma
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Quotient Fuchsian Group `Γ_g / Z_K` and Discreteness on `ℍ`

Defines `gammaCenterStab` (`Z_K ∩ Γ_g`) and the quotient `GammaBar D τ₀ K g := Γ_g ⧸ Z_K`:
* `toGL2Real_mem_center_iff`: `gammaCenterStab` equals the kernel of `Γ_g →* GL₂(ℝ) / Z(GL₂(ℝ))`.
* `barSmul`, `barSmulHomeo`, `measurePreserving_barSmul`: measure-preserving homeomorphic action on `ℍ`.
* `finite_gammaBar_inter_compact`, `countable_gammaBar`: proper discontinuity and countability.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped UpperHalfPlane MatrixGroups

namespace Lib.HilbertGalois.Carayol

section GammaBarAction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Central units `z ∈ centralStab D K` embedded into `gammaStab D τ₀ K g`. -/
lemma centralUnit_mem_gammaStab (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic) {z : Fˣ} (hz : z ∈ centralStab D K) :
    (⟨centralUnit D z, centralUnit_mem_plusGroup D τ₀ z⟩ : D.plusGroup τ₀) ∈ gammaStab D τ₀ K g := by
  change g⁻¹ * D.diagEmb (centralUnit D z) * g ∈ K
  rw [centralUnit_comm]; exact hz

/-- The central subgroup `Z_K ∩ Γ_g` inside `gammaStab D τ₀ K g`. -/
def gammaCenterStab (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic) : Subgroup (gammaStab D τ₀ K g) where
  carrier := {γ | ∃ z ∈ centralStab D K, γ.1.1 = centralUnit D z}
  one_mem' := ⟨1, (centralStab D K).one_mem, by simp [centralUnit]⟩
  mul_mem' := by
    rintro _ _ ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩
    refine ⟨z₁ * z₂, (centralStab D K).mul_mem hz₁ hz₂, ?_⟩
    change _ * _ = _; rw [h₁, h₂, map_mul]
  inv_mem' := by
    rintro γ ⟨z, hz, h⟩
    refine ⟨z⁻¹, (centralStab D K).inv_mem hz, ?_⟩
    change (γ.1.1)⁻¹ = _; rw [h, map_inv]

instance (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic) :
    (gammaCenterStab D τ₀ K g).Normal where
  conj_mem γ hγ η := by
    rcases hγ with ⟨z, hz, hγz⟩
    refine ⟨z, hz, ?_⟩
    change η.1.1 * γ.1.1 * (η.1.1)⁻¹ = centralUnit D z
    rw [hγz]; apply Units.ext
    rw [Units.val_mul, Units.val_mul, show (centralUnit D z).val = algebraMap F D.Carrier z.val from rfl,
      ← Algebra.commutes z.val (η.1.1 : D.Carrier), mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]

/-- Quotient of `Γ_g` by `Z_K`, acting faithfully on `ℍ` away from elliptic points. -/
abbrev GammaBar (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic) : Type _ :=
  gammaStab D τ₀ K g ⧸ gammaCenterStab D τ₀ K g

lemma toGL2Real_det_pos_of_plus (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {γ : D.Carrierˣ} (hγ : γ ∈ D.plusGroup τ₀) :
    0 < ((D.toGL2Real τ₀ hsplit γ).det : ℝ) := by
  let φ := Classical.choice hsplit
  let x := quatMap (realEmb τ₀) γ.val
  have hx : x ^ 2 - quatTrd x • x + quatNrd x • 1 = 0 := by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [quatTrd, quatNrd, pow_two] <;> ring
  have hM : (φ x) ^ 2 - quatTrd x • φ x + quatNrd x • 1 = 0 := by
    simpa [map_sub, map_add, map_pow, map_smul, map_one] using congrArg φ hx
  have hCH : (φ x) ^ 2 - (φ x).trace • φ x + (φ x).det • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have hlin : ((φ x).trace - quatTrd x) • φ x = ((φ x).det - quatNrd x) • 1 := by
    have := congrArg₂ (· - ·) hM hCH; simp only [sub_zero] at this
    rw [sub_smul, sub_smul]
    calc (φ x).trace • φ x - quatTrd x • φ x
        = (φ x ^ 2 - quatTrd x • φ x + quatNrd x • 1) -
          (φ x ^ 2 - (φ x).trace • φ x + (φ x).det • 1) + ((φ x).det • 1 - quatNrd x • 1) := by abel
      _ = (φ x).det • 1 - quatNrd x • 1 := by rw [this, zero_add]
  have hdet_eq : (φ x).det = quatNrd x := by
    by_cases h : (φ x).trace - quatTrd x = 0
    · rw [h, zero_smul] at hlin
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hlin
      simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      linarith
    · set r : ℝ := ((φ x).det - quatNrd x) / ((φ x).trace - quatTrd x)
      have hMr : φ x = r • 1 := by
        have := congrArg (((φ x).trace - quatTrd x)⁻¹ • ·) hlin
        simpa [smul_smul, h, r, div_eq_inv_mul] using this
      have hxr : x = r • (1 : D.atInfPlace τ₀) :=
        φ.injective (by simpa [map_smul, map_one] using hMr)
      rw [hMr, hxr]; simp [quatNrd, pow_two]
  change 0 < (φ x).det
  rw [hdet_eq, show quatNrd x = realEmb τ₀ (D.nrd γ.val) by simp [x, quatNrd, quatMap, QuatAlg.nrd]]
  exact hγ

lemma toGL2Real_mem_center_iff (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic)
    (γ : gammaStab D τ₀ K g) :
    D.toGL2Real τ₀ hsplit γ.1.1 ∈ Subgroup.center (GL (Fin 2) ℝ) ↔
      γ ∈ gammaCenterStab D τ₀ K g := by
  rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  let φ := Classical.choice hsplit
  constructor
  · rintro ⟨r, hr⟩
    have hM_eq : φ (quatMap (realEmb τ₀) γ.1.1.val) = φ (algebraMap ℝ (D.atInfPlace τ₀) r) := by
      rw [φ.commutes]; change (D.toGL2Real τ₀ hsplit γ.1.1).val = _; rw [← hr]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
    have hq := φ.injective hM_eq
    have himI : γ.1.1.val.imI = 0 := (realEmb τ₀).injective <| by
      simpa [quatMap] using congrArg QuaternionAlgebra.imI hq
    have himJ : γ.1.1.val.imJ = 0 := (realEmb τ₀).injective <| by
      simpa [quatMap] using congrArg QuaternionAlgebra.imJ hq
    have himK : γ.1.1.val.imK = 0 := (realEmb τ₀).injective <| by
      simpa [quatMap] using congrArg QuaternionAlgebra.imK hq
    have hre_ne : γ.1.1.val.re ≠ 0 := fun h0 ↦ γ.1.1.ne_zero (by ext <;> simp [h0, himI, himJ, himK])
    let z : Fˣ := Units.mk0 γ.1.1.val.re hre_ne
    have hγ_eq : γ.1.1 = centralUnit D z := Units.ext (by ext <;> simp [z, centralUnit, himI, himJ, himK])
    refine ⟨z, ?_, hγ_eq⟩
    have hmem : g⁻¹ * D.diagEmb (centralUnit D z) * g ∈ K := hγ_eq ▸ γ.2
    rwa [centralUnit_comm] at hmem
  · rintro ⟨z, _, hγz⟩
    refine ⟨realEmb τ₀ z.val, ?_⟩
    change _ = (D.toGL2Real τ₀ hsplit γ.1.1).val
    rw [hγz]; change _ = φ (quatMap (realEmb τ₀) (algebraMap F D.Carrier z.val))
    rw [show quatMap (realEmb τ₀) (algebraMap F D.Carrier z.val) =
        algebraMap ℝ (D.atInfPlace τ₀) (realEmb τ₀ z.val) by ext <;> simp [quatMap], φ.commutes]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]

/-- Action of `GammaBar D τ₀ K g` on `UpperHalfPlane`. -/
def barSmul (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic) (q : GammaBar D τ₀ K g) (z : UpperHalfPlane) :
    UpperHalfPlane :=
  Quotient.liftOn' q (fun γ ↦ D.toGL2Real τ₀ hsplit γ.1.1 • z) fun γ₁ γ₂ h ↦ by
    rcases (QuotientGroup.leftRel_apply).mp h with ⟨c, _, hc⟩
    have hc' : γ₁.1.1⁻¹ * γ₂.1.1 = centralUnit D c := hc
    have hγ₂ : γ₂.1.1 = γ₁.1.1 * centralUnit D c := eq_mul_of_inv_mul_eq hc'
    rw [hγ₂, map_mul, mul_smul, toGL2Real_centralUnit]

@[simp]
lemma barSmul_mk (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic) (γ : gammaStab D τ₀ K g) (z : UpperHalfPlane) :
    barSmul D τ₀ hsplit K g (γ : GammaBar D τ₀ K g) z = D.toGL2Real τ₀ hsplit γ.1.1 • z := rfl

@[simp]
lemma barSmul_one (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic) (z : UpperHalfPlane) :
    barSmul D τ₀ hsplit K g 1 z = z := by
  rw [show (1 : GammaBar D τ₀ K g) = ((1 : gammaStab D τ₀ K g) : GammaBar D τ₀ K g) from rfl,
    barSmul_mk, Subgroup.coe_one, OneMemClass.coe_one, map_one, one_smul]

lemma barSmul_mul (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic) (q₁ q₂ : GammaBar D τ₀ K g) (z : UpperHalfPlane) :
    barSmul D τ₀ hsplit K g (q₁ * q₂) z =
      barSmul D τ₀ hsplit K g q₁ (barSmul D τ₀ hsplit K g q₂ z) := by
  induction q₁ using QuotientGroup.induction_on with | _ γ₁ =>
  induction q₂ using QuotientGroup.induction_on with | _ γ₂ =>
  rw [show (γ₁ : GammaBar D τ₀ K g) * (γ₂ : GammaBar D τ₀ K g) = ((γ₁ * γ₂ : gammaStab D τ₀ K g) : GammaBar D τ₀ K g) from
    (QuotientGroup.mk_mul (gammaCenterStab D τ₀ K g) γ₁ γ₂).symm, barSmul_mk, barSmul_mk, barSmul_mk]
  change D.toGL2Real τ₀ hsplit (γ₁.1.1 * γ₂.1.1) • z = _
  rw [map_mul, mul_smul]

lemma barSmul_inv_smul (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic) (q : GammaBar D τ₀ K g) (z : UpperHalfPlane) :
    barSmul D τ₀ hsplit K g q⁻¹ (barSmul D τ₀ hsplit K g q z) = z := by
  rw [← barSmul_mul, inv_mul_cancel, barSmul_one]

lemma barSmul_smul_inv (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic) (q : GammaBar D τ₀ K g) (z : UpperHalfPlane) :
    barSmul D τ₀ hsplit K g q (barSmul D τ₀ hsplit K g q⁻¹ z) = z := by
  rw [← barSmul_mul, mul_inv_cancel, barSmul_one]

/-- `barSmul q` as a homeomorphism on `ℍ`. -/
def barSmulHomeo (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic) (q : GammaBar D τ₀ K g) :
    UpperHalfPlane ≃ₜ UpperHalfPlane where
  toFun := barSmul D τ₀ hsplit K g q
  invFun := barSmul D τ₀ hsplit K g q⁻¹
  left_inv := barSmul_inv_smul D τ₀ hsplit K g q
  right_inv := barSmul_smul_inv D τ₀ hsplit K g q
  continuous_toFun := by
    induction q using QuotientGroup.induction_on with | _ γ =>
    change Continuous fun z ↦ barSmul D τ₀ hsplit K g (γ : GammaBar D τ₀ K g) z
    simp_rw [barSmul_mk]; exact continuous_const_smul _
  continuous_invFun := by
    induction q using QuotientGroup.induction_on with | _ γ =>
    change Continuous fun z ↦ barSmul D τ₀ hsplit K g (γ : GammaBar D τ₀ K g)⁻¹ z
    rw [show (γ : GammaBar D τ₀ K g)⁻¹ = ((γ⁻¹ : gammaStab D τ₀ K g) : GammaBar D τ₀ K g) from
      (QuotientGroup.mk_inv (gammaCenterStab D τ₀ K g) γ).symm]
    simp_rw [barSmul_mk]; exact continuous_const_smul _

lemma measurePreserving_barSmul (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic)
    (q : GammaBar D τ₀ K g) :
    MeasurePreserving (barSmul D τ₀ hsplit K g q) volume volume := by
  induction q using QuotientGroup.induction_on with | _ γ =>
  change MeasurePreserving (fun z ↦ barSmul D τ₀ hsplit K g (γ : GammaBar D τ₀ K g) z) volume volume
  simp_rw [barSmul_mk]
  exact MeasureTheory.measurePreserving_smul (D.toGL2Real τ₀ hsplit γ.1.1) volume

lemma finite_gammaBar_inter_compact (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪)
    (g : D.QuatAdelic) {K₁ K₂ : Set UpperHalfPlane} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    {q : GammaBar D τ₀ K g | ∃ w ∈ K₁, barSmul D τ₀ hsplit K g q w ∈ K₂}.Finite := by
  classical
  obtain ⟨S, hS⟩ := finite_doubleCoset_inter_compact hindef hsplit 𝒪 hKo hK g g 1 hK₁ hK₂
  let f : D.plusGroup τ₀ → Option (GammaBar D τ₀ K g) := fun s ↦
    if hs : s ∈ gammaStab D τ₀ K g then some (QuotientGroup.mk ⟨s, hs⟩) else none
  refine (S.finite_toSet.image f).preimage (fun a _ b _ h ↦ Option.some_injective _ h) |>.subset ?_
  rintro q ⟨w, hw1, hw2⟩
  induction q using QuotientGroup.induction_on with | _ γ =>
  have hγK : g⁻¹ * D.diagEmb γ.1.1 * (g * 1) ∈ K := by rw [mul_one]; exact γ.2
  have hcomp : ∃ w ∈ K₁, D.toGL2Real τ₀ hsplit γ.1.1 • w ∈ K₂ := ⟨w, hw1, by simpa using hw2⟩
  obtain ⟨z, hz, s, hsS, hγzs⟩ := hS γ.1 hγK hcomp
  have hs_stab : s ∈ gammaStab D τ₀ K g := by
    have h1 : s.1 = (centralUnit D z)⁻¹ * γ.1.1 := by rw [hγzs, inv_mul_cancel_left]
    change g⁻¹ * D.diagEmb s.1 * g ∈ K
    rw [h1, map_mul, map_inv, ← mul_assoc g⁻¹ _,
      show g⁻¹ * (D.diagEmb (centralUnit D z))⁻¹ = (D.diagEmb (centralUnit D z))⁻¹ * g⁻¹ by
        have := centralUnit_comm D z⁻¹ g; simpa [map_inv] using eq_mul_inv_iff_mul_eq.mpr this,
      mul_assoc (D.diagEmb (centralUnit D z))⁻¹, mul_assoc]
    exact K.mul_mem (K.inv_mem hz) γ.2
  have hf_eq : f s = some (QuotientGroup.mk ⟨s, hs_stab⟩) := by dsimp only [f]; split_ifs; rfl
  refine ⟨s, hsS, hf_eq.trans (congrArg some ?_)⟩
  symm; apply QuotientGroup.eq.mpr
  refine ⟨z⁻¹, (centralStab D K).inv_mem hz, ?_⟩
  change (γ.1.1)⁻¹ * s.1 = centralUnit D z⁻¹
  rw [hγzs, mul_inv_rev, ← map_inv]; apply Units.ext
  have hc : ((centralUnit D z⁻¹ : D.Carrierˣ) : D.Carrier) = algebraMap F D.Carrier (z⁻¹).val := rfl
  rw [Units.val_mul, Units.val_mul, hc, mul_assoc (s.1⁻¹ : D.Carrierˣ).val,
    Algebra.commutes (z⁻¹).val (s.1 : D.Carrier), ← mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

lemma countable_gammaBar (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic) :
    Countable (GammaBar D τ₀ K g) := by
  let Bbox (n : ℕ) : Set UpperHalfPlane :=
    {z | |z.re| ≤ (n + 1 : ℝ) ∧ (n + 1 : ℝ)⁻¹ ≤ z.im ∧ z.im ≤ (n + 1 : ℝ)}
  have hBbox_comp (n : ℕ) : IsCompact (Bbox n) := by
    rw [UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isCompact_iff]
    let R := Set.Icc (-(n + 1 : ℝ)) (n + 1) ×ˢ Set.Icc ((n + 1 : ℝ)⁻¹) (n + 1)
    have hR : IsCompact (Complex.equivRealProdCLM.symm '' R) :=
      (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    convert hR using 1; ext z
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc, Prod.exists, R, Bbox, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨hw1, hw2, hw3⟩, rfl⟩
      exact ⟨w.re, w.im, ⟨abs_le.mp hw1, hw2, hw3⟩, by apply Complex.ext <;> simp⟩
    · rintro ⟨x, y, ⟨hx, hy1, hy2⟩, rfl⟩
      exact ⟨⟨⟨x, y⟩, lt_of_lt_of_le (inv_pos.mpr (by positivity)) hy1⟩,
        ⟨abs_le.mpr hx, hy1, hy2⟩, by apply Complex.ext <;> simp⟩
  have hcov : (Set.univ : Set (GammaBar D τ₀ K g)) ⊆
      ⋃ n : ℕ, {q | ∃ w ∈ ({UpperHalfPlane.I} : Set UpperHalfPlane),
        barSmul D τ₀ hsplit K g q w ∈ Bbox n} := by
    intro q _
    let w := barSmul D τ₀ hsplit K g q UpperHalfPlane.I
    let n : ℕ := Nat.ceil (max |w.re| (max w.im w.im⁻¹))
    have hn1 : max |w.re| (max w.im w.im⁻¹) ≤ (n : ℝ) + 1 :=
      (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
    exact Set.mem_iUnion.mpr ⟨n, UpperHalfPlane.I, rfl, (le_max_left _ _).trans hn1,
      inv_le_of_inv_le₀ w.im_pos ((le_max_right _ _).trans ((le_max_right _ _).trans hn1)),
      (le_max_left _ _).trans ((le_max_right _ _).trans hn1)⟩
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion fun n ↦
    (finite_gammaBar_inter_compact D τ₀ hindef hsplit 𝒪 hKo hK g
      isCompact_singleton (hBbox_comp n)).countable).mono hcov)

end GammaBarAction

end Lib.HilbertGalois.Carayol
