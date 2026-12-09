module

public import Lib.Adelic.Adeles.AdditiveCharacter
public import Lib.HilbertGalois.Carayol.CarayolAdelicOrder
import Lib.Adelic.Adeles.StrongApproximation
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! Base definitions and algebraic/stability lemmas for the self-dual-at-`Q` adelic `𝒪_B`-lattice. -/
@[expose] public section
noncomputable section
open NumberField
open scoped Quaternion NumberField
namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

def carayolSingleAdd (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)] (w : New.FinPlace (cmCompositum F d))
    (x : carayolLocalAlg D (cmCompositum F d) w) : carayolAdelicAlg D (cmCompositum F d) :=
  ⟨New.singleAdele w x.re, New.singleAdele w x.imI, New.singleAdele w x.imJ, New.singleAdele w x.imK⟩

def carayolAdelicPairing {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (x y : carayolAdelicAlg D (cmCompositum F d)) : Circle :=
  New.ψf (cmCompositum F d) (quatTrd (x * carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
    carayolStarAdelic y * carayolDiagEmbE D (cmCompositum F d) α.val))

def carayolSplitNegHalf (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (Q : Finset ℕ) (b : ℕ → ℤ) : Set (New.FinPlace (cmCompositum F d)) :=
  {w | ∃ q ∈ Q, (q : 𝓞 (cmCompositum F d)) ∈ w.asIdeal ∧
    star (carayolHalfInt F d) - (b q : 𝓞 (cmCompositum F d)) ∈ w.asIdeal}

section Helpers

lemma quat_continuousAdd {T : Type*} [Ring T] [TopologicalSpace T] [ContinuousAdd T] {c₁ c₂ c₃ : T} :
    ContinuousAdd (QuaternionAlgebra T c₁ c₂ c₃) := by
  have h : Continuous (QuaternionAlgebra.equivTuple c₁ c₂ c₃) := continuous_induced_dom
  have h0 : Continuous fun x : QuaternionAlgebra T c₁ c₂ c₃ ↦ x.re := (continuous_apply 0).comp h
  have h1 : Continuous fun x : QuaternionAlgebra T c₁ c₂ c₃ ↦ x.imI := (continuous_apply 1).comp h
  have h2 : Continuous fun x : QuaternionAlgebra T c₁ c₂ c₃ ↦ x.imJ := (continuous_apply 2).comp h
  have h3 : Continuous fun x : QuaternionAlgebra T c₁ c₂ c₃ ↦ x.imK := (continuous_apply 3).comp h
  refine ⟨continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)⟩
  fin_cases i <;> dsimp [Function.comp_def, QuaternionAlgebra.equivTuple] <;> fun_prop

omit [NumberField.IsTotallyReal F] in
lemma carayolAdelicAlg_ext {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    {x y : carayolAdelicAlg D (cmCompositum F d)}
    (h : ∀ w, carayolEvalAtE D (cmCompositum F d) w x = carayolEvalAtE D (cmCompositum F d) w y) : x = y :=
  QuaternionAlgebra.ext (Subtype.ext (funext fun w ↦ congrArg QuaternionAlgebra.re (h w)))
    (Subtype.ext (funext fun w ↦ congrArg QuaternionAlgebra.imI (h w)))
    (Subtype.ext (funext fun w ↦ congrArg QuaternionAlgebra.imJ (h w)))
    (Subtype.ext (funext fun w ↦ congrArg QuaternionAlgebra.imK (h w)))

def carayolSingleAddHom (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)] (w : New.FinPlace (cmCompositum F d)) :
    carayolLocalAlg D (cmCompositum F d) w →+ carayolAdelicAlg D (cmCompositum F d) where
  toFun := carayolSingleAdd D d w
  map_zero' := by ext <;> simp [carayolSingleAdd]
  map_add' x y := by ext <;> simp [carayolSingleAdd]

omit [NumberField.IsTotallyReal F] in
lemma carayolEvalAtE_singleAdd_same {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) (x : carayolLocalAlg D (cmCompositum F d) w) :
    carayolEvalAtE D (cmCompositum F d) w (carayolSingleAdd D d w x) = x :=
  QuaternionAlgebra.ext (New.singleAdele_same w x.re) (New.singleAdele_same w x.imI)
    (New.singleAdele_same w x.imJ) (New.singleAdele_same w x.imK)

omit [NumberField.IsTotallyReal F] in
lemma carayolEvalAtE_singleAdd_ne {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    {v w : New.FinPlace (cmCompositum F d)} (hvw : v ≠ w) (x : carayolLocalAlg D (cmCompositum F d) w) :
    carayolEvalAtE D (cmCompositum F d) v (carayolSingleAdd D d w x) = 0 :=
  QuaternionAlgebra.ext (New.singleAdele_of_ne hvw x.re) (New.singleAdele_of_ne hvw x.imI)
    (New.singleAdele_of_ne hvw x.imJ) (New.singleAdele_of_ne hvw x.imK)

omit [NumberField.IsTotallyReal F] in
lemma carayolSingleAdd_mul {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) (x y : carayolLocalAlg D (cmCompositum F d) w) :
    carayolSingleAdd D d w (x * y) = carayolSingleAdd D d w x * carayolSingleAdd D d w y := by
  refine carayolAdelicAlg_ext fun v ↦ ?_; rw [map_mul]
  by_cases hv : v = w
  · subst hv; simp [carayolEvalAtE_singleAdd_same]
  · simp [carayolEvalAtE_singleAdd_ne hv]

omit [NumberField.IsTotallyReal F] in
lemma continuous_carayolSingleAdd (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) : Continuous (carayolSingleAdd D d w) := by
  have h : Continuous (QuaternionAlgebra.equivTuple _ 0 _ :
      carayolLocalAlg D (cmCompositum F d) w → Fin 4 → New.LocField w) := continuous_induced_dom
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (New.continuous_singleAdele (w := w)).comp ((continuous_apply 0).comp h)
  · exact (New.continuous_singleAdele (w := w)).comp ((continuous_apply 1).comp h)
  · exact (New.continuous_singleAdele (w := w)).comp ((continuous_apply 2).comp h)
  · exact (New.continuous_singleAdele (w := w)).comp ((continuous_apply 3).comp h)

omit [NumberField.IsTotallyReal F] in
lemma continuous_carayolEvalAtE (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) : Continuous (carayolEvalAtE D (cmCompositum F d) w) := by
  have h : Continuous (QuaternionAlgebra.equivTuple _ 0 _ :
      carayolAdelicAlg D (cmCompositum F d) → Fin 4 → New.𝔸f (cmCompositum F d)) := continuous_induced_dom
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (New.continuous_evalAt (w := w)).comp ((continuous_apply 0).comp h)
  · exact (New.continuous_evalAt (w := w)).comp ((continuous_apply 1).comp h)
  · exact (New.continuous_evalAt (w := w)).comp ((continuous_apply 2).comp h)
  · exact (New.continuous_evalAt (w := w)).comp ((continuous_apply 3).comp h)

omit [NumberField.IsTotallyReal F] in
lemma carayolAdelicPairing_zero_right {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (x : carayolAdelicAlg D (cmCompositum F d)) : carayolAdelicPairing α x 0 = 1 := by
  have h0 : carayolStarAdelic (0 : carayolAdelicAlg D (cmCompositum F d)) = 0 := by ext <;> simp [carayolStarAdelic]
  simp [carayolAdelicPairing, h0]

omit [NumberField.IsTotallyReal F] in
lemma carayolAdelicPairing_add_right {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (x y₁ y₂ : carayolAdelicAlg D (cmCompositum F d)) :
    carayolAdelicPairing α x (y₁ + y₂) = carayolAdelicPairing α x y₁ * carayolAdelicPairing α x y₂ := by
  have ha : carayolStarAdelic (y₁ + y₂) = carayolStarAdelic y₁ + carayolStarAdelic y₂ := by
    rcases y₁ with ⟨_, _, _, _⟩; rcases y₂ with ⟨_, _, _, _⟩; ext <;> simp [carayolStarAdelic, add_comm]
  simp only [carayolAdelicPairing, ha, mul_add, add_mul, map_add, AddChar.map_add_eq_mul]

omit [NumberField.IsTotallyReal F] in
lemma carayolAdelicPairing_neg_right {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (x y : carayolAdelicAlg D (cmCompositum F d)) :
    carayolAdelicPairing α x (-y) = (carayolAdelicPairing α x y)⁻¹ := by
  have hn : carayolStarAdelic (-y) = -carayolStarAdelic y := by
    rcases y with ⟨_, _, _, _⟩; ext <;> simp [carayolStarAdelic]
  simp only [carayolAdelicPairing, hn, mul_neg, neg_mul, map_neg, AddChar.map_neg_eq_inv]

omit [NumberField.IsTotallyReal F] in
lemma quatTrd_adelic_mul_comm {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    (a b : carayolAdelicAlg D (cmCompositum F d)) : quatTrd (a * b) = quatTrd (b * a) := by
  rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩
  simp only [quatTrd, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; simp; ring

lemma carayolAdelicPairing_skew {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {α : (carayolAlg D (cmCompositum F d))ˣ}
    (hα_herm : carayolStar α.val = α.val) (x y : carayolAdelicAlg D (cmCompositum F d)) :
    carayolAdelicPairing α x y = (carayolAdelicPairing α y x)⁻¹ := by
  have hF := cmCompositum_star_algebraMap F d
  let S := carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d)
  let αf := carayolDiagEmbE D (cmCompositum F d) α.val
  have hS_star : carayolStarAdelic S = -S := by
    rw [carayolStarAdelic_diagEmbE, ← map_neg]; congr 1
    refine QuaternionAlgebra.ext (cmCompositum_star_sqrtNegDGen d) (by simp [carayolStar, carayolSkewElem])
      (by simp [carayolStar, carayolSkewElem]) (by simp [carayolStar, carayolSkewElem])
  have hα_star : carayolStarAdelic αf = αf := by rw [carayolStarAdelic_diagEmbE, hα_herm]
  have htrd_star (z : carayolAdelicAlg D (cmCompositum F d)) : quatTrd (carayolStarAdelic z) = star (quatTrd z) := by
    simp only [quatTrd, carayolStarAdelic, LinearMap.coe_mk, AddHom.coe_mk, star_mul', star_ofNat, mul_comm]
  have hstar_prod : carayolStarAdelic (x * S * carayolStarAdelic y * αf) = -(αf * (y * S * carayolStarAdelic x)) := by
    rw [carayolStarAdelic_mul hF, carayolStarAdelic_mul hF, carayolStarAdelic_mul hF,
      hα_star, carayolStarAdelic_involutive, hS_star]; simp only [mul_neg, neg_mul, mul_assoc]
  rw [carayolAdelicPairing, ← New.ψf_star, ← htrd_star, hstar_prod, map_neg, AddChar.map_neg_eq_inv,
    quatTrd_adelic_mul_comm αf]; rfl

def localConjStar {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w : New.FinPlace (cmCompositum F d)) :
    carayolLocalAlg D (cmCompositum F d) w →+ carayolLocalAlg D (cmCompositum F d) (star w) where
  toFun y := ⟨New.conjLoc rfl y.re, -New.conjLoc rfl y.imI, -New.conjLoc rfl y.imJ, -New.conjLoc rfl y.imK⟩
  map_zero' := QuaternionAlgebra.ext (map_zero _) (by simp) (by simp) (by simp)
  map_add' y₁ y₂ := QuaternionAlgebra.ext (map_add _ _ _)
    (by simp only [QuaternionAlgebra.imI_add, map_add]; ring)
    (by simp only [QuaternionAlgebra.imJ_add, map_add]; ring)
    (by simp only [QuaternionAlgebra.imK_add, map_add]; ring)

omit [NumberField.IsTotallyReal F] in
lemma carayolStarAdelic_singleAdd {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d))
    (y : carayolLocalAlg D (cmCompositum F d) w) :
    carayolStarAdelic (carayolSingleAdd D d w y) = carayolSingleAdd D d (star w) (localConjStar w y) :=
  QuaternionAlgebra.ext (New.star_singleAdele (rfl : star w = star w) y.re)
    (by rw [show (carayolStarAdelic (carayolSingleAdd D d w y)).imI = -star (New.singleAdele w y.imI) from rfl, New.star_singleAdele (rfl : star w = star w) y.imI, ← map_neg]; rfl)
    (by rw [show (carayolStarAdelic (carayolSingleAdd D d w y)).imJ = -star (New.singleAdele w y.imJ) from rfl, New.star_singleAdele (rfl : star w = star w) y.imJ, ← map_neg]; rfl)
    (by rw [show (carayolStarAdelic (carayolSingleAdd D d w y)).imK = -star (New.singleAdele w y.imK) from rfl, New.star_singleAdele (rfl : star w = star w) y.imK, ← map_neg]; rfl)

lemma localCarayolOrder_isOpen_isCompact {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] (w : New.FinPlace (cmCompositum F d)) :
    IsOpen (localCarayolOrder 𝒪 d w : Set (carayolLocalAlg D (cmCompositum F d) w)) ∧
      IsCompact (localCarayolOrder 𝒪 d w : Set (carayolLocalAlg D (cmCompositum F d) w)) := by
  have hpre : carayolSingleAdd D d w ⁻¹' (adelicCarayolOrder 𝒪 d : Set _) = localCarayolOrder 𝒪 d w := by
    ext y; refine ⟨fun hy ↦ by simpa [carayolEvalAtE_singleAdd_same] using hy w, fun hy v ↦ ?_⟩
    by_cases hv : v = w
    · subst hv; simpa [carayolEvalAtE_singleAdd_same] using hy
    · simp [carayolEvalAtE_singleAdd_ne hv]
  have him : carayolEvalAtE D (cmCompositum F d) w '' (adelicCarayolOrder 𝒪 d : Set _) = localCarayolOrder 𝒪 d w :=
    Set.ext fun y ↦ ⟨by rintro ⟨z, hz, rfl⟩; exact hz w,
      fun hy ↦ ⟨carayolSingleAdd D d w y, hpre.ge hy, carayolEvalAtE_singleAdd_same w y⟩⟩
  exact ⟨hpre ▸ (isOpen_adelicCarayolOrder 𝒪 d).preimage (continuous_carayolSingleAdd D d w),
    him ▸ (isCompact_adelicCarayolOrder 𝒪 d).image (continuous_carayolEvalAtE D d w)⟩

lemma carayolSplitNegHalf_finite (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (Q : Finset ℕ) (b : ℕ → ℤ) : (carayolSplitNegHalf (F := F) d Q b).Finite := by
  let m (k : ℤ) : ℕ := (k ^ 2 - k + (((d + 1) / 4 : ℕ) : ℤ)).natAbs
  have hpos (k : ℤ) : (0 : ℤ) < k ^ 2 - k + (((d + 1) / 4 : ℕ) : ℤ) := by
    have hd : 4 ∣ d + 1 := by have := Fact.out (p := d % 4 = 3); omega
    have hdiv : (((d + 1) / 4 : ℕ) : ℤ) * 4 = (d : ℤ) + 1 := by exact_mod_cast Nat.div_mul_cancel hd
    have : (0 : ℤ) < (d : ℤ) := by have := Fact.out (p := d % 4 = 3); omega
    nlinarith [sq_nonneg (2 * k - 1)]
  have hm_ne (k : ℤ) : m k ≠ 0 := Int.natAbs_ne_zero.mpr (hpos k).ne'
  have hmem (k : ℤ) (w : New.FinPlace (cmCompositum F d)) (hw : star (carayolHalfInt F d) - (k : 𝓞 _) ∈ w.asIdeal) :
      (m k : 𝓞 (cmCompositum F d)) ∈ w.asIdeal := by
    have h_eq : (carayolHalfInt F d - (k : 𝓞 _)) * (star (carayolHalfInt F d) - (k : 𝓞 _)) =
        ((k ^ 2 - k + (((d + 1) / 4 : ℕ) : ℤ) : ℤ) : 𝓞 (cmCompositum F d)) := by
      apply Subtype.ext; apply mul_right_cancel₀ (by norm_num : (4 : cmCompositum F d) ≠ 0)
      have hd : 4 ∣ d + 1 := by have := Fact.out (p := d % 4 = 3); omega
      have hdiv : (((d + 1) / 4 : ℕ) : cmCompositum F d) * 4 = (d : cmCompositum F d) + 1 := by exact_mod_cast Nat.div_mul_cancel hd
      have hβs : ((star (carayolHalfInt F d) : 𝓞 (cmCompositum F d)) : cmCompositum F d) = 1 - (1 + sqrtNegDGen F d) / 2 := by rw [carayolHalfInt_star]; rfl
      change (((carayolHalfInt F d : 𝓞 _) : cmCompositum F d) - k) * (((star (carayolHalfInt F d) : 𝓞 _) : cmCompositum F d) - k) * 4 =
        ((k ^ 2 - k + (((d + 1) / 4 : ℕ) : ℤ) : ℤ) : cmCompositum F d) * 4
      rw [show ((carayolHalfInt F d : 𝓞 _) : cmCompositum F d) = (1 + sqrtNegDGen F d) / 2 from rfl, hβs]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_natCast]; linear_combination -sqrtNegDGen_sq F d - hdiv
    have hm_eq : (m k : ℤ) = k ^ 2 - k + (((d + 1) / 4 : ℕ) : ℤ) := Int.natAbs_of_nonneg (hpos k).le
    exact_mod_cast hm_eq ▸ (h_eq ▸ w.asIdeal.mul_mem_left _ hw)
  refine (Q.finite_toSet.biUnion fun q _ ↦ @New.finite_natCast_mem _ _ _ (m (b q)) ⟨hm_ne (b q)⟩).subset
    fun w ⟨q, hq, _, hbw⟩ ↦ Set.mem_iUnion₂.mpr ⟨q, Finset.mem_coe.mpr hq, hmem (b q) w hbw⟩
end Helpers

section SelfDualBody
variable {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
variable (α : (carayolAlg D (cmCompositum F d))ˣ)

def carayolLocalDualSet (w : New.FinPlace (cmCompositum F d)) : Set (carayolLocalAlg D (cmCompositum F d) w) :=
  {y | ∀ x ∈ localCarayolOrder 𝒪 d (star w),
    carayolAdelicPairing α (carayolSingleAdd D d (star w) x) (carayolSingleAdd D d w y) = 1}

theorem carayolLocalDualSet_props (w : New.FinPlace (cmCompositum F d)) :
    (0 : carayolLocalAlg D (cmCompositum F d) w) ∈ carayolLocalDualSet 𝒪 d α w ∧
    (∀ {y₁ y₂}, y₁ ∈ carayolLocalDualSet 𝒪 d α w → y₂ ∈ carayolLocalDualSet 𝒪 d α w → y₁ + y₂ ∈ carayolLocalDualSet 𝒪 d α w) ∧
    (∀ {y}, y ∈ carayolLocalDualSet 𝒪 d α w → -y ∈ carayolLocalDualSet 𝒪 d α w) := by
  let _ := ‹NumberField.IsTotallyReal F›
  refine ⟨fun x _ ↦ by rw [show carayolSingleAdd D d w 0 = 0 from (carayolSingleAddHom D d w).map_zero, carayolAdelicPairing_zero_right],
    fun hy₁ hy₂ x hx ↦ by rw [show carayolSingleAdd D d w (_ + _) = carayolSingleAdd D d w _ + carayolSingleAdd D d w _ from (carayolSingleAddHom D d w).map_add _ _, carayolAdelicPairing_add_right, hy₁ x hx, hy₂ x hx, mul_one],
    fun hy x hx ↦ by rw [show carayolSingleAdd D d w (-_) = -carayolSingleAdd D d w _ from (carayolSingleAddHom D d w).map_neg _, carayolAdelicPairing_neg_right, hy x hx, inv_one]⟩

def carayolLocalDual (w : New.FinPlace (cmCompositum F d)) : AddSubgroup (carayolLocalAlg D (cmCompositum F d) w) :=
  ⟨⟨⟨carayolLocalDualSet 𝒪 d α w, (carayolLocalDualSet_props 𝒪 d α w).2.1⟩, (carayolLocalDualSet_props 𝒪 d α w).1⟩, (carayolLocalDualSet_props 𝒪 d α w).2.2⟩

def carayolSelfDualLocal (Q : Finset ℕ) (b : ℕ → ℤ) (w : New.FinPlace (cmCompositum F d)) :
    AddSubgroup (carayolLocalAlg D (cmCompositum F d) w) :=
  open scoped Classical in if w ∈ carayolSplitNegHalf (F := F) d Q b then carayolLocalDual 𝒪 d α w else (localCarayolOrder 𝒪 d w).toAddSubgroup

def carayolSelfDualAdelicLat (Q : Finset ℕ) (b : ℕ → ℤ) : AddSubgroup (carayolAdelicAlg D (cmCompositum F d)) where
  carrier := {x | ∀ w, carayolEvalAtE D (cmCompositum F d) w x ∈ carayolSelfDualLocal 𝒪 d α Q b w}
  zero_mem' w := by rw [map_zero]; exact zero_mem _
  add_mem' hx hy w := by rw [map_add]; exact add_mem (hx w) (hy w)
  neg_mem' hx w := by rw [map_neg]; exact neg_mem (hx w)

def carayolSelfDualFrameLat (Q : Finset ℕ) (b : ℕ → ℤ) (x : carayolAdelicUnits D (cmCompositum F d)) :
    Submodule ℤ (carayolAlg D (cmCompositum F d)) where
  carrier := {a | carayolDiagEmbE D (cmCompositum F d) a * x.val ∈ carayolSelfDualAdelicLat 𝒪 d α Q b}
  zero_mem' := by simp
  add_mem' ha hb := by change carayolDiagEmbE D (cmCompositum F d) (_ + _) * x.val ∈ carayolSelfDualAdelicLat 𝒪 d α Q b; rw [map_add, add_mul]; exact add_mem ha hb
  smul_mem' n a ha := by change carayolDiagEmbE D (cmCompositum F d) (n • a) * x.val ∈ carayolSelfDualAdelicLat 𝒪 d α Q b; rw [map_zsmul, smul_mul_assoc]; exact zsmul_mem ha n

def carayolBaseDualSet (Q : Finset ℕ) (b : ℕ → ℤ) (N₀ : ℕ) : Set (carayolAlg D (cmCompositum F d)) :=
  {y | ∀ a ∈ carayolSelfDualFrameLat 𝒪 d α Q b 1, ∃ m : ℤ, (N₀ : ℚ) * carayolForm α (carayolTwistSkew F D d α) a y = m}

theorem carayolBaseDualSet_props (Q : Finset ℕ) (b : ℕ → ℤ) (N₀ : ℕ) :
    (0 : carayolAlg D (cmCompositum F d)) ∈ carayolBaseDualSet 𝒪 d α Q b N₀ ∧
    (∀ {y₁ y₂}, y₁ ∈ carayolBaseDualSet 𝒪 d α Q b N₀ → y₂ ∈ carayolBaseDualSet 𝒪 d α Q b N₀ → y₁ + y₂ ∈ carayolBaseDualSet 𝒪 d α Q b N₀) ∧
    (∀ (n : ℤ) {y}, y ∈ carayolBaseDualSet 𝒪 d α Q b N₀ → n • y ∈ carayolBaseDualSet 𝒪 d α Q b N₀) := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hs0 : carayolStar (0 : carayolAlg D (cmCompositum F d)) = 0 := by ext <;> simp [carayolStar]
  have hs_add (u v : carayolAlg D (cmCompositum F d)) : carayolStar (u + v) = carayolStar u + carayolStar v := by
    rcases u with ⟨_, _, _, _⟩; rcases v with ⟨_, _, _, _⟩; ext <;> simp [carayolStar, add_comm]
  have hs_zsmul (n : ℤ) (u : carayolAlg D (cmCompositum F d)) : carayolStar (n • u) = n • carayolStar u := by
    rcases u with ⟨_, _, _, _⟩; ext <;> simp [carayolStar]
  refine ⟨fun a _ ↦ ⟨0, by simp [carayolForm, carayolInv, hs0]⟩, @fun y₁ y₂ hy₁ hy₂ a ha ↦ ?_, @fun n y hy a ha ↦ ?_⟩
  · obtain ⟨m₁, hm₁⟩ := hy₁ a ha; obtain ⟨m₂, hm₂⟩ := hy₂ a ha; refine ⟨m₁ + m₂, ?_⟩
    have hform : carayolForm α (carayolTwistSkew F D d α) a (y₁ + y₂) = carayolForm α (carayolTwistSkew F D d α) a y₁ + carayolForm α (carayolTwistSkew F D d α) a y₂ := by
      simp only [carayolForm, carayolInv, hs_add, mul_add, add_mul, map_add]
    rw [hform, mul_add, hm₁, hm₂]; push_cast; ring
  · obtain ⟨m, hm⟩ := hy a ha; refine ⟨n * m, ?_⟩
    have hform : carayolForm α (carayolTwistSkew F D d α) a (n • y) = (n : ℚ) * carayolForm α (carayolTwistSkew F D d α) a y := by
      simp only [carayolForm, carayolInv]; rw [hs_zsmul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, map_zsmul, map_zsmul, zsmul_eq_mul]
    rw [hform, mul_left_comm, hm]; push_cast; ring

def carayolBaseDualLat (Q : Finset ℕ) (b : ℕ → ℤ) (N₀ : ℕ) : Submodule ℤ (carayolAlg D (cmCompositum F d)) :=
  ⟨⟨⟨carayolBaseDualSet 𝒪 d α Q b N₀, (carayolBaseDualSet_props 𝒪 d α Q b N₀).2.1⟩,
    (carayolBaseDualSet_props 𝒪 d α Q b N₀).1⟩, fun n _ hy ↦ (carayolBaseDualSet_props 𝒪 d α Q b N₀).2.2 n hy⟩

abbrev carayolBaseDualQuot (Q : Finset ℕ) (b : ℕ → ℤ) (N₀ : ℕ) : Type :=
  carayolBaseDualLat 𝒪 d α Q b N₀ ⧸ (carayolSelfDualFrameLat 𝒪 d α Q b 1).comap (carayolBaseDualLat 𝒪 d α Q b N₀).subtype
end SelfDualBody

theorem carayolAdelicPairing_diagEmbE {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ) (x y : carayolAlg D (cmCompositum F d)) :
    carayolAdelicPairing α (carayolDiagEmbE D (cmCompositum F d) x) (carayolDiagEmbE D (cmCompositum F d) y) =
      Real.fourierChar (carayolForm α (carayolTwistSkew F D d α) x y) := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hR : α.val * (α⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have heq : x * carayolSkewElem F D d * carayolStar y * α.val = x * carayolTwistSkew F D d α * carayolInv α y := by
    simp only [carayolTwistSkew, carayolInv, mul_assoc]; rw [← mul_assoc α.val (α⁻¹ : _).val, hR, one_mul]
  have htrd (z : carayolAlg D (cmCompositum F d)) : quatTrd (carayolDiagEmbE D (cmCompositum F d) z) = algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (quatTrd z) := by
    simp only [quatTrd, carayolDiagEmbE, quatMap, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_ofNat]; rfl
  rw [carayolAdelicPairing, carayolStarAdelic_diagEmbE, ← map_mul, ← map_mul, ← map_mul, htrd, New.ψf_coe, heq]; rfl

theorem carayolSelfDualFrameLat_left_stable {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {α : (carayolAlg D (cmCompositum F d))ˣ}
    (hα_herm : carayolStar α.val = α.val) {Q : Finset ℕ} {b : ℕ → ℤ}
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    (x : carayolAdelicUnits D (cmCompositum F d)) {r a : carayolAlg D (cmCompositum F d)}
    (hr : r ∈ carayolOrder 𝒪 d) (ha : a ∈ carayolSelfDualFrameLat 𝒪 d α Q b x) :
    r * a ∈ carayolSelfDualFrameLat 𝒪 d α Q b x := by
  let _ := hα_herm; intro w
  change carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D _ (r * a) * x.val) ∈ carayolSelfDualLocal 𝒪 d α Q b w
  rw [map_mul, map_mul, map_mul, mul_assoc]
  set rw := carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D _ r)
  let yw := carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D _ a * x.val)
  rw [show carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D _ a) * carayolEvalAtE D (cmCompositum F d) w x.val = yw by rw [← map_mul]]
  have hrw : rw ∈ localCarayolOrder 𝒪 d w := Subring.subset_closure (Or.inr ⟨r, hr, rfl⟩)
  have hyw : yw ∈ carayolSelfDualLocal 𝒪 d α Q b w := ha w
  open scoped Classical in by_cases hw : w ∈ carayolSplitNegHalf (F := F) d Q b
  · simp only [carayolSelfDualLocal, hw, ↓reduceIte] at hyw ⊢
    obtain ⟨q, hq, hqw, _⟩ := hw
    obtain ⟨hαu, hαiu⟩ := hα_unit (star w) ⟨q, hq, by rw [New.mem_star_place, star_natCast]; exact hqw⟩
    let r_su := carayolEvalAtE D (cmCompositum F d) (star w) (carayolDiagEmbE D _ (carayolStar r))
    have hr_su : r_su ∈ localCarayolOrder 𝒪 d (star w) := Subring.subset_closure (Or.inr ⟨_, carayolOrder_star_mem 𝒪 d hr, rfl⟩)
    intro z hz; have hF := cmCompositum_star_algebraMap F d
    let S := carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d)
    let αf := carayolDiagEmbE D (cmCompositum F d) α.val; let αif := carayolDiagEmbE D (cmCompositum F d) (α⁻¹ : _).val
    have hα_mul : αf * αif = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hr_ad : carayolStarAdelic (carayolSingleAdd D d w rw) = carayolSingleAdd D d (star w) r_su := by
      rw [carayolStarAdelic_singleAdd]; congr 1
      have hloc (c : cmCompositum F d) : New.conjLoc (rfl : star w = star w) (New.evalAt w (algebraMap _ (New.𝔸f _) c)) = New.evalAt (star w) (algebraMap _ (New.𝔸f _) (star c)) :=
        New.locMap_algebraMap (starRingEnd (cmCompositum F d)) (star_eq_iff_star_eq.mp rfl) c
      let evs : cmCompositum F d →+* New.LocField (star w) := (New.evalAt (star w)).comp (algebraMap _ (New.𝔸f _))
      refine QuaternionAlgebra.ext (hloc r.re) ?_ ?_ ?_ <;> exact (congrArg Neg.neg (hloc _)).trans (map_neg evs _).symm
    have hmul_single (A : carayolAdelicAlg D (cmCompositum F d)) (u : New.FinPlace (cmCompositum F d)) (t : carayolLocalAlg D (cmCompositum F d) u) :
        A * carayolSingleAdd D d u t = carayolSingleAdd D d u (carayolEvalAtE D _ u A * t) := by
      refine carayolAdelicAlg_ext fun v ↦ ?_; rw [map_mul]
      by_cases hv : v = u
      · subst hv; simp [carayolEvalAtE_singleAdd_same]
      · simp [carayolEvalAtE_singleAdd_ne hv]
    have htrd_eq : quatTrd (carayolSingleAdd D d (star w) z * S * carayolStarAdelic (carayolSingleAdd D d w (rw * yw)) * αf) =
        quatTrd (carayolSingleAdd D d (star w) (carayolEvalAtE D _ (star w) αif * r_su * carayolEvalAtE D _ (star w) αf * z) *
          S * carayolStarAdelic (carayolSingleAdd D d w yw) * αf) := by
      rw [carayolSingleAdd_mul, carayolStarAdelic_mul hF, hr_ad]
      have h1 : carayolSingleAdd D d (star w) z * S * (carayolStarAdelic (carayolSingleAdd D d w yw) * carayolSingleAdd D d (star w) r_su) * αf =
          (carayolSingleAdd D d (star w) z * S * carayolStarAdelic (carayolSingleAdd D d w yw) * αf) * (αif * carayolSingleAdd D d (star w) r_su * αf) := by
        simp only [mul_assoc]; rw [← mul_assoc αf αif, hα_mul, one_mul]
      rw [h1, quatTrd_adelic_mul_comm]; congr 1
      calc (αif * carayolSingleAdd D d (star w) r_su * αf) * (carayolSingleAdd D d (star w) z * S * carayolStarAdelic (carayolSingleAdd D d w yw) * αf)
          = (αif * (carayolSingleAdd D d (star w) r_su * (αf * carayolSingleAdd D d (star w) z))) * (S * carayolStarAdelic (carayolSingleAdd D d w yw) * αf) := by simp only [mul_assoc]
        _ = _ := by rw [hmul_single, ← carayolSingleAdd_mul, hmul_single]; simp only [mul_assoc]
    rw [carayolAdelicPairing, htrd_eq]
    exact hyw _ ((localCarayolOrder 𝒪 d (star w)).mul_mem ((localCarayolOrder 𝒪 d (star w)).mul_mem ((localCarayolOrder 𝒪 d (star w)).mul_mem hαiu hr_su) hαu) hz)
  · simp only [carayolSelfDualLocal, hw, ↓reduceIte] at hyw ⊢; exact (localCarayolOrder 𝒪 d w).mul_mem hrw hyw
end Lib.HilbertGalois.Carayol
