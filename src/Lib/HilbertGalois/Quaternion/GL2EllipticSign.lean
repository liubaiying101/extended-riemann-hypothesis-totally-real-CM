module

public import Lib.HilbertGalois.Quaternion.GL2EllipticArch
import Lib.HilbertGalois.Quaternion.WeakApprox
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# `2^g` orientation double-coset bijection for elliptic orbital integrals

Round-7 ticket:
* `sum_elliptic_orbits_eq_gl2EllOrbitalTerm`: `T_γ`-equivariant double-coset bijection summing
  the `2^g` orientations over `c ∈ NarrowClassGroup F` to `gl2EllOrbitalTerm k 𝔫 φ c'`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

abbrev SignVec (F : Type*) [Field F] [NumberField F] : Type _ := InfinitePlace F → ℤˣ

def sgn1 (x : ℝ) : ℤˣ := if 0 < x then 1 else -1

lemma sgn1_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : sgn1 (x * y) = sgn1 x * sgn1 y := by
  dsimp only [sgn1]; by_cases px : 0 < x <;> by_cases py : 0 < y
  · simp [px, py, mul_pos px py]
  · simp [px, py, (mul_neg_of_pos_of_neg px (lt_of_le_of_ne (not_lt.mp py) hy)).not_gt]
  · simp [px, py, (mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.mp px) hx) py).not_gt]
  · simp [px, py, mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp px) hx) (lt_of_le_of_ne (not_lt.mp py) hy)]

def detSign : GL (Fin 2) F →* SignVec F where
  toFun s τ := sgn1 (realEmb τ (s.det : F))
  map_one' := funext fun τ ↦ by simp [sgn1]
  map_mul' s₁ s₂ := funext fun τ ↦ by
    dsimp only [Pi.mul_apply]; rw [map_mul, Units.val_mul, map_mul]
    exact sgn1_mul ((map_ne_zero (realEmb τ)).mpr s₁.det.ne_zero) ((map_ne_zero (realEmb τ)).mpr s₂.det.ne_zero)

lemma detSign_eq_one_iff {s : GL (Fin 2) F} : detSign s = 1 ↔ s ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff, NumberField.isTotallyPositive_iff, funext_iff]
  refine ⟨fun h τ _ ↦ ?_, fun h τ ↦ ?_⟩
  · have h1 : sgn1 (realEmb τ (s.det : F)) = 1 := h τ
    by_contra! hle
    have hn : ¬ 0 < realEmb τ (s.det : F) := not_lt.mpr hle
    dsimp only [sgn1] at h1; simp only [hn, ite_false] at h1; contradiction
  · have hp : 0 < realEmb τ (s.det : F) := h τ (IsTotallyReal.isReal τ)
    change sgn1 (realEmb τ (s.det : F)) = 1; dsimp only [sgn1]; simp only [hp, ite_true]

lemma detSign_gl2CenterUnitsIn (𝔫 : (Ideal (𝓞 F))⁰) {a : GL (Fin 2) F}
    (ha : a ∈ gl2CenterUnitsIn 𝔫) : detSign a = 1 := by
  obtain ⟨⟨α, rfl⟩, _⟩ := ha
  exact detSign_eq_one_iff.mpr (by rw [mem_GL2Plus_iff, Matrix.GeneralLinearGroup.det_scalar]; exact isTotallyPositive_sq α.ne_zero)

lemma detSign_surjective : Function.Surjective (detSign (F := F)) := fun ε ↦ by
  obtain ⟨α, hα⟩ := exists_units_neg_iff_mem_realEmb F (Finset.univ.filter fun τ ↦ ε τ = -1)
  refine ⟨diagGLF α 1, funext fun τ ↦ ?_⟩
  have hdet : ((diagGLF α 1 : GL (Fin 2) F).det : F) = α := by simp [diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two]
  have hne : realEmb τ (α : F) ≠ 0 := (map_ne_zero (realEmb τ)).mpr α.ne_zero
  change sgn1 (realEmb τ ((diagGLF α 1 : GL (Fin 2) F).det : F)) = ε τ; rw [hdet]
  rcases Int.units_eq_one_or (ε τ) with h1 | h1
  · simp [sgn1, h1, lt_of_le_of_ne (not_lt.mp fun hlt ↦ by have := (hα τ).mp hlt; simp [h1] at this) hne.symm]
  · simp [sgn1, h1, ((hα τ).mpr (by simp [h1])).not_gt]

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma trace_conj (γ s : GL (Fin 2) F) :
    Matrix.trace ((s⁻¹ * γ * s : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) := by
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_inv]
  rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.mul_nonsing_inv _ (by simpa using s.det.isUnit), one_mul]

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma det_conj (γ s : GL (Fin 2) F) : (s⁻¹ * γ * s).det = γ.det := by
  simp only [map_mul, map_inv]; rw [inv_mul_cancel_comm]

omit [NumberField F] in
lemma isTotallyImaginaryElliptic_conj {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ) (s : GL (Fin 2) F) :
    IsTotallyImaginaryElliptic (s⁻¹ * γ * s) := fun τ ↦ by rw [trace_conj, det_conj]; exact hγ τ

omit [NumberField F] in
lemma ellAngle_conj {γ : GL (Fin 2) F} (s : GL (Fin 2) F) (τ : InfinitePlace F) :
    ellAngle (s⁻¹ * γ * s) τ = ellAngle γ τ := by simp only [ellAngle, trace_conj, det_conj]

def archProd (k : ℕ) (γ : GL (Fin 2) F) : ℂ :=
  ∏ τ : InfinitePlace F, ellOrbital1D k (ellOrientSign γ τ * ellAngle γ τ)

lemma archProd_conj_mul_center {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {γ δ a : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ) (hδ : δ ∈ GL2Plus F)
    (ha : a ∈ gl2CenterUnitsIn 𝔫) : archProd k (δ * γ * δ⁻¹ * a) = archProd k γ := by
  have hδγ : IsTotallyImaginaryElliptic (δ * γ * δ⁻¹) := by
    rw [show δ * γ * δ⁻¹ = (δ⁻¹)⁻¹ * γ * δ⁻¹ by group]; exact isTotallyImaginaryElliptic_conj hγ δ⁻¹
  have hδγa : IsTotallyImaginaryElliptic (δ * γ * δ⁻¹ * a) := by
    obtain ⟨⟨α, rfl⟩, _⟩ := ha
    rw [show (δ * γ * δ⁻¹) * Matrix.GeneralLinearGroup.scalar (Fin 2) α =
        Matrix.GeneralLinearGroup.scalar (Fin 2) α * (δ * γ * δ⁻¹) from
      Units.ext (Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm])]
    exact isTotallyImaginaryElliptic_scalar_mul hδγ α
  have hmul : archProd k (δ * γ * δ⁻¹ * a) = archProd k (δ * γ * δ⁻¹) := by
    rw [archProd, archProd, ← (integral_bergmanDiagArch_elliptic hk hδγa).2, ← (integral_bergmanDiagArch_elliptic hk hδγ).2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
      bergmanDiagArch_mul_center 𝔫 hZ (isTotallyImaginaryElliptic_mem_GL2Plus hδγ) ha z)
  rw [hmul]; refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [show δ * γ * δ⁻¹ = (δ⁻¹)⁻¹ * γ * δ⁻¹ by group, ellAngle_conj, ellOrientSign_conj hγ]
  have hdp : 0 < realEmb τ ((δ⁻¹ : GL (Fin 2) F).det : F) := by
    simpa [realEmb, InfinitePlace.embedding_of_isReal_apply] using
      (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp ((GL2Plus F).inv_mem hδ))) τ (IsTotallyReal.isReal τ)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdp h), one_mul]

lemma ellOrbital1D_neg_pi_div_two {k : ℕ} (hk : 3 ≤ k) :
    ellOrbital1D k (-(Real.pi / 2)) = (-1 : ℂ) ^ k * ellOrbital1D k (Real.pi / 2) := by
  rw [ellOrbital1D_eq hk (by simp), ellOrbital1D_eq hk (by simp)]
  have hp : Complex.exp (Complex.I * (Real.pi / 2 : ℝ)) = Complex.I := by rw [mul_comm, Complex.exp_mul_I]; simp
  have hm : Complex.exp (-Complex.I * (Real.pi / 2 : ℝ)) = -Complex.I := by
    rw [show -Complex.I * (Real.pi / 2 : ℝ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]; simp
  have hkp (x : ℂ) : Complex.exp (Complex.I * ((k : ℂ) - 1) * x) = (Complex.exp (Complex.I * x)) ^ (k - 1) := by
    rw [← Complex.exp_natCast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; congr 1; ring
  rw [hkp (-(Real.pi / 2) : ℝ), hkp (Real.pi / 2 : ℝ),
    show Complex.exp (Complex.I * (-(Real.pi / 2) : ℝ)) = -Complex.I by simpa [Complex.ofReal_neg, mul_neg, neg_mul] using hm,
    show Complex.exp (-Complex.I * (-(Real.pi / 2) : ℝ)) = Complex.I by simpa [Complex.ofReal_neg, mul_neg, neg_mul] using hp,
    hp, hm, neg_pow, show (-1 : ℂ) ^ k = -(-1 : ℂ) ^ (k - 1) by
      conv_lhs => rw [show k = 1 + (k - 1) from (Nat.add_sub_cancel' (by omega : 1 ≤ k)).symm, pow_add]; simp]
  field_simp [show (Complex.I - -Complex.I : ℂ) ≠ 0 from by rw [sub_neg_eq_add, ← two_mul]; simp,
    show (-Complex.I - Complex.I : ℂ) ≠ 0 from by rw [show (-Complex.I - Complex.I : ℂ) = -(2 * Complex.I) by ring]; simp]
  ring

lemma archProd_sign_conj_centralizer {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {γ₀ : GL (Fin 2) F} (hγ₀ : IsTotallyImaginaryElliptic γ₀)
    {t : GL (Fin 2) F} (ht : t ∈ gl2ProjCentralizer 𝔫 γ₀) (ε : SignVec F) :
    (∏ τ : InfinitePlace F, ellOrbital1D k ((((detSign t * ε) τ : ℤ) : ℝ) * ellOrientSign γ₀ τ * ellAngle γ₀ τ)) =
      ∏ τ : InfinitePlace F, ellOrbital1D k (((ε τ : ℤ) : ℝ) * ellOrientSign γ₀ τ * ellAngle γ₀ τ) := by
  obtain ⟨⟨α, hα⟩, hαK⟩ := (gl2ProjCentralizer 𝔫 γ₀).inv_mem ht
  have hconj_eq : t⁻¹ * γ₀ * t = Matrix.GeneralLinearGroup.scalar (Fin 2) α * γ₀ := by
    have h1 : t⁻¹ * γ₀ * t⁻¹⁻¹ * γ₀⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) α := hα.symm
    rw [inv_inv] at h1; rw [← h1, mul_assoc, inv_mul_cancel_right]
  have hα2 : (α : F) ^ 2 = 1 := by
    have hd := congrArg Matrix.GeneralLinearGroup.det hconj_eq
    rw [det_conj, map_mul, Matrix.GeneralLinearGroup.det_scalar] at hd
    exact congrArg Units.val (mul_right_cancel (by simpa using hd.symm : α ^ 2 * γ₀.det = 1 * γ₀.det))
  rcases sq_eq_one_iff.mp hα2 with hα1 | hαm
  · have hα_u : α = 1 := Units.ext hα1
    have ht_pos : detSign t = 1 := funext fun τ ↦ by
      have h1 := ellOrientSign_conj hγ₀ t τ
      rw [show t⁻¹ * γ₀ * t = γ₀ by rw [hconj_eq, hα_u, map_one, one_mul]] at h1
      have hor : ellOrientSign γ₀ τ ≠ 0 := by dsimp [ellOrientSign]; split_ifs <;> norm_num
      have hs := mul_right_cancel₀ hor (by simpa using h1.symm :
        (if 0 < realEmb τ (t.det : F) then (1 : ℝ) else -1) * ellOrientSign γ₀ τ = 1 * ellOrientSign γ₀ τ)
      change sgn1 (realEmb τ (t.det : F)) = 1
      by_cases hp : 0 < realEmb τ (t.det : F)
      · dsimp only [sgn1]; simp only [hp, ite_true]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)] at hs; norm_num at hs
    simp [ht_pos]
  · have htr0 : Matrix.trace (γ₀ : Matrix (Fin 2) (Fin 2) F) = 0 := by
      have htr2 : Matrix.trace ((Matrix.GeneralLinearGroup.scalar (Fin 2) α * γ₀ : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F) = -Matrix.trace (γ₀ : Matrix (Fin 2) (Fin 2) F) := by
        simp [Matrix.trace_fin_two, hαm]; ring
      have htr1 : Matrix.trace (γ₀ : Matrix (Fin 2) (Fin 2) F) = -Matrix.trace (γ₀ : Matrix (Fin 2) (Fin 2) F) :=
        (trace_conj γ₀ t).symm.trans (by rw [hconj_eq, htr2])
      exact (mul_eq_zero.mp (by linear_combination htr1 : (2 : F) * _ = 0)).resolve_left two_ne_zero
    have ht_neg : ∀ τ, detSign t τ = -1 := fun τ ↦ by
      have h1 := ellOrientSign_conj hγ₀ t τ
      have h10 : ((t⁻¹ * γ₀ * t : GL (Fin 2) F).1 1 0) = -(γ₀.1 1 0) := by
        rw [hconj_eq]; simp [hαm, Matrix.GeneralLinearGroup.coe_scalar]
      have hor_neg : ellOrientSign (t⁻¹ * γ₀ * t) τ = -ellOrientSign γ₀ τ := by
        dsimp only [ellOrientSign]; rw [h10, map_neg]
        by_cases hp : 0 < realEmb τ (γ₀.1 1 0)
        · simp [hp, (neg_neg_of_pos hp).not_gt]
        · simp [hp, neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp) (by simpa [toGLReal] using ell_one_zero_ne_zero hγ₀ τ))]
      have hor0 : ellOrientSign γ₀ τ ≠ 0 := by dsimp [ellOrientSign]; split_ifs <;> norm_num
      have hs : (if 0 < realEmb τ (t.det : F) then (1 : ℝ) else -1) = -1 :=
        mul_right_cancel₀ hor0 (by rw [← h1, hor_neg]; ring)
      change sgn1 (realEmb τ (t.det : F)) = -1
      by_cases hp : 0 < realEmb τ (t.det : F)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)] at hs; norm_num at hs
      · dsimp only [sgn1]; simp only [hp, ite_false]
    have hK_neg1 : scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom (-1 : (𝓞 F)ˣ)) ∈ K1 𝔫 := by
      rw [show scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom (-1 : (𝓞 F)ˣ)) =
          diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) from Units.ext (Matrix.ext fun i j ↦ by
            fin_cases i <;> fin_cases j <;> simp [scalarGL, diagEmb, hαm]), hα]; exact hαK
    have heven : Even (Fintype.card (InfinitePlace F)) ∨ Even k := by
      rcases hZ (-1) hK_neg1 with hnorm | hk_ev
      · left; have hpos : 0 < Algebra.norm ℚ (-1 : F) := by simpa using hnorm
        rw [pos_norm_rat_iff_even_neg (F := F) (S := Finset.univ) (by norm_num) (fun _ ↦ by simp)] at hpos
        simpa [Finset.card_univ] using hpos
      · exact Or.inr hk_ev
    have hpi : ellOrbital1D k (Real.pi / 2) = (-1 : ℂ) ^ k * ellOrbital1D k (-(Real.pi / 2)) := by
      rw [ellOrbital1D_neg_pi_div_two hk, ← mul_assoc, ← pow_add, ← two_mul, (even_two_mul k).neg_one_pow, one_mul]
    have hprod : (∏ τ : InfinitePlace F,
          ellOrbital1D k ((((detSign t * ε) τ : ℤ) : ℝ) * ellOrientSign γ₀ τ * ellAngle γ₀ τ)) =
        ∏ τ : InfinitePlace F, ((-1 : ℂ) ^ k * ellOrbital1D k (((ε τ : ℤ) : ℝ) * ellOrientSign γ₀ τ * ellAngle γ₀ τ)) := by
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [Pi.mul_apply, ht_neg τ, show ellAngle γ₀ τ = Real.pi / 2 by simp [ellAngle, htr0, Real.arccos_zero]]
      have hor_pm : ellOrientSign γ₀ τ = 1 ∨ ellOrientSign γ₀ τ = -1 := by dsimp [ellOrientSign]; split_ifs <;> simp
      rcases Int.units_eq_one_or (ε τ) with h1 | h1 <;> rcases hor_pm with h2 | h2 <;>
        [rw [h1, h2]; rw [h1, h2]; rw [h1, h2]; rw [h1, h2]] <;>
        simp only [Int.cast_one, Int.cast_neg, Units.val_one, Units.val_neg, one_mul, neg_one_mul,
          mul_one, mul_neg, neg_neg] <;> first | exact ellOrbital1D_neg_pi_div_two hk | exact hpi
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
    have hev : Even (k * Fintype.card (InfinitePlace F)) := by rcases heven with h | h; exacts [h.mul_left k, h.mul_right _]
    rw [hev.neg_one_pow, one_mul]

abbrev PTGroup (F : Type*) [Field F] [NumberField F] (𝔫 : (Ideal (𝓞 F))⁰) (γ₀ : GL (Fin 2) F) : Type _ :=
  gl2ProjCentralizer 𝔫 γ₀ ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf (gl2ProjCentralizer 𝔫 γ₀)

def detSignPT (𝔫 : (Ideal (𝓞 F))⁰) (γ₀ : GL (Fin 2) F) : PTGroup F 𝔫 γ₀ →* SignVec F :=
  QuotientGroup.lift _ (detSign.comp (gl2ProjCentralizer 𝔫 γ₀).subtype) fun _ ht ↦
    detSign_gl2CenterUnitsIn 𝔫 (Subgroup.mem_subgroupOf.mp ht)

instance instMulActionPTSign (𝔫 : (Ideal (𝓞 F))⁰) (γ₀ : GL (Fin 2) F) :
    MulAction (PTGroup F 𝔫 γ₀) (SignVec F) where
  smul q ε := detSignPT 𝔫 γ₀ q * ε
  one_smul ε := by change detSignPT 𝔫 γ₀ 1 * ε = ε; rw [map_one, one_mul]
  mul_smul q₁ q₂ ε := by change detSignPT 𝔫 γ₀ (q₁ * q₂) * ε = detSignPT 𝔫 γ₀ q₁ * (detSignPT 𝔫 γ₀ q₂ * ε); rw [map_mul, mul_assoc]

instance instMulActionPTCoset (𝔫 : (Ideal (𝓞 F))⁰) (γ₀ : GL (Fin 2) F) :
    MulAction (PTGroup F 𝔫 γ₀) (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) where
  smul q x := Quotient.liftOn₂' q x (fun t g ↦ QuotientGroup.mk (diagEmb t.1 * g))
    (fun t₁ g₁ t₂ g₂ ht hg ↦ QuotientGroup.eq.mpr <| by
      obtain ⟨⟨α, hα⟩, haK⟩ := Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp ht)
      have ht₂ : t₂.1 = t₁.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
        have h1 : t₁.1⁻¹ * t₂.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) α := hα.symm; rw [← h1]; group
      have hcomm : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) * g₂ =
          g₂ * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) :=
        Units.ext (Matrix.ext fun i j ↦ by simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
      show (diagEmb t₁.1 * g₁)⁻¹ * (diagEmb t₂.1 * g₂) ∈ K1 𝔫
      rw [ht₂, map_mul, mul_assoc (diagEmb t₁.1), hcomm,
        show (diagEmb t₁.1 * g₁)⁻¹ * (diagEmb t₁.1 * (g₂ * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α))) =
          (g₁⁻¹ * g₂) * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) by group]
      exact (K1 𝔫).mul_mem (QuotientGroup.leftRel_apply.mp hg) (by rw [hα]; exact haK))
  one_smul x := QuotientGroup.induction_on x fun g ↦ by change QuotientGroup.mk (diagEmb 1 * g) = QuotientGroup.mk g; simp
  mul_smul q₁ q₂ x := QuotientGroup.induction_on q₁ fun t₁ ↦
    QuotientGroup.induction_on q₂ fun t₂ ↦ QuotientGroup.induction_on x fun g ↦ by
      rw [← QuotientGroup.mk_mul]
      change QuotientGroup.mk (diagEmb (t₁.1 * t₂.1) * g) = QuotientGroup.mk (diagEmb t₁.1 * (diagEmb t₂.1 * g)); rw [map_mul, mul_assoc]

lemma stabilizer_conj_card {G X : Type*} [Group G] [MulAction G X]
    {x₁ x₂ : X} (h : x₂ ∈ MulAction.orbit G x₁) :
    Nat.card (MulAction.stabilizer G x₁) = Nat.card (MulAction.stabilizer G x₂) := by
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp h
  exact Nat.card_congr
    { toFun := fun s ↦ ⟨g * s.1 * g⁻¹, by rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, MulAction.mem_stabilizer_iff.mp s.2]⟩
      invFun := fun s ↦ ⟨g⁻¹ * s.1 * g, by rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, MulAction.mem_stabilizer_iff.mp s.2, inv_smul_smul]⟩
      left_inv := fun s ↦ Subtype.ext (by group)
      right_inv := fun s ↦ Subtype.ext (by group) }

omit [NumberField.IsTotallyReal F] in
lemma stabilizer_PT_coset_card {𝔫 : (Ideal (𝓞 F))⁰} {γ₀ : GL (Fin 2) F} (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    Nat.card (MulAction.stabilizer (PTGroup F 𝔫 γ₀) (QuotientGroup.mk (s := K1 𝔫) g)) = gl2EllStabCard 𝔫 γ₀ g := by
  let S : Subgroup (GL (Fin 2) F) := gl2ProjCentralizer 𝔫 γ₀ ⊓ ((K1 𝔫).map (MulAut.conj g).toMonoidHom).comap diagEmb
  let ψ : S →* MulAction.stabilizer (PTGroup F 𝔫 γ₀) (QuotientGroup.mk (s := K1 𝔫) g) :=
    { toFun := fun t ↦ ⟨QuotientGroup.mk ⟨t.1, t.2.1⟩, QuotientGroup.eq.mpr <| by
        obtain ⟨u, hu, hu_eq⟩ := t.2.2; have h1 : g * u * g⁻¹ = diagEmb t.1 := hu_eq
        rw [show (diagEmb t.1 * g)⁻¹ * g = u⁻¹ by rw [← h1]; group]; exact (K1 𝔫).inv_mem hu⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  have hsurj : Function.Surjective ψ := by
    rintro ⟨q, hq⟩; induction q using QuotientGroup.induction_on with
    | H t =>
      have hmem : g⁻¹ * diagEmb t.1 * g ∈ K1 𝔫 := by
        rw [show g⁻¹ * diagEmb t.1 * g = ((diagEmb t.1 * g)⁻¹ * g)⁻¹ by group]; exact (K1 𝔫).inv_mem (QuotientGroup.eq.mp hq)
      exact ⟨⟨t.1, t.2, ⟨_, hmem, by simp [MulAut.conj_apply, mul_assoc]⟩⟩, rfl⟩
  have hker : ψ.ker = (gl2CenterUnitsIn 𝔫).subgroupOf S := by
    ext t; simp only [MonoidHom.mem_ker, Subtype.ext_iff, ψ, MonoidHom.coe_mk, OneHom.coe_mk,
      OneMemClass.coe_one, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact (Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj)).toEquiv).symm

omit [NumberField.IsTotallyReal F] in
lemma gl2EllDoubleCoset_inv (𝔫 : (Ideal (𝓞 F))⁰) {γ₀ : GL (Fin 2) F}
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    {g₁ g₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hrel : (gl2EllDoubleCosetSetoid 𝔫 γ₀).r g₁ g₂) :
    φ (g₂⁻¹ * diagEmb γ₀ * g₂) = φ (g₁⁻¹ * diagEmb γ₀ * g₁) ∧ gl2EllStabCard 𝔫 γ₀ g₂ = gl2EllStabCard 𝔫 γ₀ g₁ := by
  obtain ⟨t, u, rfl⟩ := hrel; obtain ⟨⟨α, hα⟩, hαK⟩ := (gl2ProjCentralizer 𝔫 γ₀).inv_mem t.2
  have hconj_t : t.1⁻¹ * γ₀ * t.1 = γ₀ * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
    have h1 : t.1⁻¹ * γ₀ * t.1 * γ₀⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) α := by simpa using hα.symm
    have hc : Matrix.GeneralLinearGroup.scalar (Fin 2) α * γ₀ = γ₀ * Matrix.GeneralLinearGroup.scalar (Fin 2) α :=
      Units.ext (Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm])
    rw [← hc, ← h1]; group
  have hφ_eq : φ ((diagEmb t.1 * g₁ * u.1)⁻¹ * diagEmb γ₀ * (diagEmb t.1 * g₁ * u.1)) = φ (g₁⁻¹ * diagEmb γ₀ * g₁) := by
    rw [show (diagEmb t.1 * g₁ * u.1)⁻¹ * diagEmb γ₀ * (diagEmb t.1 * g₁ * u.1) =
        u.1⁻¹ * (g₁⁻¹ * diagEmb (t.1⁻¹ * γ₀ * t.1) * g₁) * u.1 by simp only [map_mul, map_inv]; group,
      hφ.2.1 u.1 u.2, hφ.1 u.1⁻¹ ((K1 𝔫).inv_mem u.2), hconj_t, map_mul]
    have hc : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) * g₁ =
        g₁ * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) :=
      Units.ext (Matrix.ext fun i j ↦ by simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
    rw [show g₁⁻¹ * (diagEmb γ₀ * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α)) * g₁ =
        (g₁⁻¹ * diagEmb γ₀ * g₁) * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) by rw [mul_assoc (g₁⁻¹), mul_assoc (diagEmb γ₀), hc]; group]
    exact hφ.2.1 (diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α)) (by rw [hα]; exact hαK) _
  have hcard_eq : gl2EllStabCard 𝔫 γ₀ (diagEmb t.1 * g₁ * u.1) = gl2EllStabCard 𝔫 γ₀ g₁ := by
    rw [← stabilizer_PT_coset_card (diagEmb t.1 * g₁ * u.1), ← stabilizer_PT_coset_card g₁]
    exact (stabilizer_conj_card ⟨QuotientGroup.mk t, QuotientGroup.eq.mpr (by
      rw [show (diagEmb t.1 * g₁)⁻¹ * (diagEmb t.1 * g₁ * u.1) = u.1 by group]; exact u.2)⟩).symm
  exact ⟨hφ_eq, hcard_eq⟩


end Lib.HilbertGalois
