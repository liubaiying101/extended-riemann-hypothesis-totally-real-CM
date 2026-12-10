module

public import Lib.HilbertModularForms.Geometry.Igusa.OrdinaryCMTorusBase
public import Lib.Shimura.GoodReduction.TorsionSizes
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.WittVector.Domain
import Lib.Shimura.GoodReduction.MultiplicativeNorm
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Good Ordinary Reduction of `A_K` over `W(𝔽_{q^b})`

Proves that the ordinary CM torus `A_K` has good ordinary reduction at `p` (uniformly for `p = 2`
and `p ∣ d_F`) by:
1. Applying `New.ThetaTori.hasMultiplicativeNorm_of_expanding` from
   `Lib.Shimura.GoodReduction.MultiplicativeNorm` to `c_j = (star π)^j`, whose conjugate `π^j`
   has `v`-unit determinant on `CMVec F = Lie(A_K)` by definition of `ordinaryCMType`.
2. Splitting the `p^n`-torsion `A_K[p^n]` into its multiplicative part `ker(star π)` and étale
   part `ker(π)`, each of order `p^g` at `n = 1` (`p`-rank `g`, i.e., **ordinary**).
3. Packaging the unramified Witt-vector base `W(𝔽_{q^b})` (`UnramifiedWittRing`).
-/

@[expose] public section

noncomputable section

open NumberField Complex NNReal Filter Topology
open scoped NumberField

namespace Lib.HilbertModularForms.Geometry.Igusa

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable {p r m n a : ℕ} {u : (𝓞 F ⧸ pPowIdeal F p n)ˣ}

/-- The finite field `𝔽_{p^e}` over which the reduced ordinary CM abelian variety is defined. -/
abbrev ResidueFiniteField (p e : ℕ) [Fact p.Prime] : Type :=
  GaloisField p e

/-- The unramified Witt-vector ring `W(𝔽_{p^e})`. -/
abbrev UnramifiedWittRing (p e : ℕ) [Fact p.Prime] : Type :=
  WittVector p (GaloisField p e)

/-- `W(𝔽_{q^b})` is a discrete valuation ring unramified over `ℤ_p`. -/
lemma isDiscreteValuationRing_unramifiedWittRing (p e : ℕ) [Fact p.Prime] :
    IsDiscreteValuationRing (UnramifiedWittRing p e) :=
  inferInstance

section CMReduction

variable {P : OrdinaryCMParams F p r m n a u} {v : Valuation ℂ ℝ≥0} {hv : v p < 1}
  {cl : NarrowClassGroup F}

/-- The multiplicative `p^k`-torsion `A_K[p^k]^{mult} = A_K[p^k] ∩ ker(Frob_{q^b})`, where
`Frob_{q^b}` corresponds to `star π` (which vanishes mod `p` on `Lie(A_K) = CMVec F`). -/
def multTorsionPart (D : CMPolarizationData P hv cl) (k : ℕ) : AddSubgroup D.Torus :=
  D.torsionSubgroup (p ^ k) ⊓ AddMonoidHom.ker (D.torusAction (star P.frobRootInt))

/-- The étale `p^k`-torsion `A_K[p^k]^{ét} = A_K[p^k] ∩ ker(Ver_{q^b})`, where
`Ver_{q^b}` corresponds to `π` (which acts as a `v`-unit on `Lie(A_K) = CMVec F`). -/
def etaleTorsionPart (D : CMPolarizationData P hv cl) (k : ℕ) : AddSubgroup D.Torus :=
  D.torsionSubgroup (p ^ k) ⊓ AddMonoidHom.ker (D.torusAction P.frobRootInt)

/-- Geometric Frobenius `star π` restricted to the `p^k`-torsion subgroup `A_K[p^k]`. -/
def frobEndOnPK (D : CMPolarizationData P hv cl) (k : ℕ) :
    D.torsionSubgroup (p ^ k) →+ D.torsionSubgroup (p ^ k) where
  toFun x := ⟨D.torusAction (star P.frobRootInt) x.1, by
    change (p ^ k) • D.torusAction (star P.frobRootInt) x.1 = 0
    rw [← map_nsmul]
    have hx : (p ^ k) • x.1 = 0 := x.2
    rw [hx, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)

/-- Verschiebung `π` restricted to the `p^k`-torsion subgroup `A_K[p^k]`. -/
def verEndOnPK (D : CMPolarizationData P hv cl) (k : ℕ) :
    D.torsionSubgroup (p ^ k) →+ D.torsionSubgroup (p ^ k) where
  toFun x := ⟨D.torusAction P.frobRootInt x.1, by
    change (p ^ k) • D.torusAction P.frobRootInt x.1 = 0
    rw [← map_nsmul]
    have hx : (p ^ k) • x.1 = 0 := x.2
    rw [hx, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)

/-- The canonical inclusion-sum homomorphism `A_K[p^k]^{mult} × A_K[p^k]^{ét} →+ A_K[p^k]`. -/
def pTorsionSumHom (D : CMPolarizationData P hv cl) (k : ℕ) :
    (multTorsionPart D k × etaleTorsionPart D k) →+ D.torsionSubgroup (p ^ k) where
  toFun z := ⟨z.1.1 + z.2.1, add_mem z.1.2.1 z.2.2.1⟩
  map_zero' := Subtype.ext (add_zero 0)
  map_add' x y := Subtype.ext (by
    change (x.1.1 + y.1.1) + (x.2.1 + y.2.1) = (x.1.1 + x.2.1) + (y.1.1 + y.2.1)
    abel)

/-- Good ordinary reduction package for `A_K` at `v` (over `W(𝔽_{q^b})`). -/
structure GoodOrdinaryReductionData (D : CMPolarizationData P hv cl) where
  levelR : ℕ
  one_lt_levelR : 1 < levelR
  val_levelR : v levelR = 1
  hasGoodRed :
    New.ThetaTori.HasGoodReduction (L := D.L) (cmHermitianForm P hv D.α)
      D.isHermitian.multiplier v levelR
  pRank_eq_deg : Nat.card (etaleTorsionPart D 1) = p ^ Module.finrank ℚ F
  splitting_bijective : Function.Bijective (pTorsionSumHom D n)

private lemma val_le_one_of_isIntegral (v : Valuation ℂ ℝ≥0) {x : ℂ} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  by_contra! hgt; obtain ⟨q, hqm, hqx⟩ := hx
  have hdeg : 0 < q.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by
    simp [Polynomial.eq_one_of_monic_natDegree_zero hqm h0] at hqx
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hqm.coeff_natDegree,
    eq_intCast, Int.cast_one, one_mul] at hqx
  have hle : v x ^ q.natDegree ≤ v x ^ (q.natDegree - 1) := by
    rw [← map_pow, eq_neg_of_add_eq_zero_right hqx, Valuation.map_neg]
    refine v.map_sum_le fun i hi ↦ ?_; rw [map_mul, map_pow]
    have h1 : v (q.coeff i : ℂ) ≤ 1 := (q.coeff i : v.integer).2
    have h2 : v x ^ i ≤ v x ^ (q.natDegree - 1) :=
      pow_le_pow_right₀ hgt.le (Nat.le_pred_of_lt (Finset.mem_range.mp hi))
    calc v (q.coeff i : ℂ) * v x ^ i ≤ 1 * v x ^ (q.natDegree - 1) := by gcongr
      _ = v x ^ (q.natDegree - 1) := one_mul _
  have hlt : v x ^ (q.natDegree - 1) < v x ^ q.natDegree := by
    simpa [← pow_succ, Nat.sub_add_cancel hdeg] using
      mul_lt_mul_of_pos_left hgt (pow_pos (zero_lt_one.trans hgt) (q.natDegree - 1))
  exact hlt.not_ge hle

private lemma val_eq_one_of_not_dvd {v : Valuation ℂ ℝ≥0} {p N : ℕ} (hp : p.Prime) (hv : v p < 1) (hN : ¬ p ∣ N) : v N = 1 := by
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hN).isCoprime
  have h1 : (1 : ℝ≥0) ≤ max (v p) (v N) := calc
    (1 : ℝ≥0) = v ((a * p + b * N : ℤ) : ℂ) := by rw [hab]; simp
    _ ≤ max (v (a : ℂ) * v p) (v (b : ℂ) * v N) := by simpa [map_add, map_mul] using v.map_add ((a : ℂ) * p) ((b : ℂ) * N)
    _ ≤ max (1 * v p) (1 * v N) := max_le_max (mul_le_mul_of_nonneg_right (a : v.integer).2 zero_le) (mul_le_mul_of_nonneg_right (b : v.integer).2 zero_le)
    _ = max (v p) (v N) := by simp
  exact le_antisymm (N : v.integer).2 ((le_max_iff.mp h1).resolve_left (not_le_of_gt hv))

private lemma frobRootInt_add_star (P : OrdinaryCMParams F p r m n a u) :
    P.frobRootInt + star P.frobRootInt = -(algebraMap (𝓞 F) (𝓞 P.CMField) P.c) := by
  ext; change P.frobRoot + P.conjHom P.frobRoot = -AdjoinRoot.of P.weilPoly (P.c : F)
  rw [show P.conjHom P.frobRoot = -AdjoinRoot.of P.weilPoly (P.c : F) - P.frobRoot from AdjoinRoot.liftAlgHom_root ..]; ring

private lemma frobRootInt_mul_star (P : OrdinaryCMParams F p r m n a u) :
    P.frobRootInt * star P.frobRootInt = (p : 𝓞 P.CMField) ^ (r * P.b) := by
  ext; change P.frobRoot * P.conjHom P.frobRoot = (p : P.CMField) ^ (r * P.b)
  rw [show P.conjHom P.frobRoot = -AdjoinRoot.of P.weilPoly (P.c : F) - P.frobRoot from AdjoinRoot.liftAlgHom_root ..,
    ← show AdjoinRoot.of P.weilPoly (P.qPow : F) = (p : P.CMField) ^ (r * P.b) by simp [OrdinaryCMParams.qPow]]
  linear_combination -P.frobRoot_sq_add

private lemma isCoprime_conjFrobRoot_frobRoot (P : OrdinaryCMParams F p r m n a u) : IsCoprime (star P.frobRootInt) P.frobRootInt := by
  obtain ⟨w₀, hw₀⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ pPowIdeal F p n)
  obtain ⟨y₀, hy₀⟩ := Ideal.mem_span_singleton.mp (show w₀ * (-P.c) - 1 ∈ pPowIdeal F p n by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_neg, hw₀, P.c_mod_pPow, neg_neg, Units.mul_inv, map_one, sub_self])
  obtain ⟨a₀, b₀, hab⟩ := (IsCoprime.pow_right (IsCoprime.mono dvd_rfl (dvd_pow_self _ (Nat.one_le_iff_ne_zero.mp P.hn))
    (⟨w₀, -y₀, by linear_combination hy₀⟩ : IsCoprime (-P.c) ((p : 𝓞 F) ^ n))) :
      IsCoprime (-P.c) ((p : 𝓞 F) ^ (r * P.b))).map (algebraMap (𝓞 F) (𝓞 P.CMField))
  have hc_map : algebraMap (𝓞 F) (𝓞 P.CMField) (-P.c) = P.frobRootInt + star P.frobRootInt := by rw [map_neg]; linear_combination -(frobRootInt_add_star P)
  rw [hc_map, map_pow, map_natCast, ← frobRootInt_mul_star P] at hab; exact ⟨a₀ + b₀ * P.frobRootInt, a₀, by linear_combination hab⟩

private lemma det_cmAction (P : OrdinaryCMParams F p r m n a u) {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (x : 𝓞 P.CMField) :
    (cmAction P hv x).det = ∏ w : InfinitePlace F, ordinaryCMType P hv w (x : P.CMField) := by
  let b := Pi.basisFun ℂ (InfinitePlace F)
  change LinearMap.det ((cmAction P hv x : CMVec F →L[ℂ] CMVec F) : CMVec F →ₗ[ℂ] CMVec F) = _
  rw [← LinearMap.det_toMatrix b, show LinearMap.toMatrix b b _ = Matrix.diagonal (fun w ↦ ordinaryCMType P hv w (x : P.CMField)) from by
    ext i j; simp [b, cmAction, Matrix.diagonal_apply, Pi.single_apply], Matrix.det_diagonal]

private lemma ordinaryCMType_frobRoot_mul_star (P : OrdinaryCMParams F p r m n a u) {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (w : InfinitePlace F) :
    ordinaryCMType P hv w P.frobRoot * star (ordinaryCMType P hv w P.frobRoot) = (P.qPow : ℂ) := by
  rw [← ordinaryCMType_star, ← map_mul]
  have h : P.frobRoot * star P.frobRoot = (p : P.CMField) ^ (r * P.b) := congrArg Subtype.val (frobRootInt_mul_star P)
  rw [h, map_pow, map_natCast, OrdinaryCMParams.qPow, Nat.cast_pow]

/-- Expanding-multiplier criterion (`Lib.Shimura.GoodReduction.MultiplicativeNorm`) holds for
`A_K` via the powers `c_j = (star π)^j`: `star c_j = π^j` has `v`-unit determinant on `CMVec F`,
`c_j` divides a power of `p`, is coprime to `star c_j`, and `(F c_j)⁻¹ → 0` as `j → ∞`. -/
theorem expanding_conjFrobRoot_pow (D : CMPolarizationData P hv cl) :
    ∃ᶠ e : CMVec F →L[ℂ] CMVec F in nhds 0, ∃ (c : 𝓞 P.CMField) (k : ℕ),
      (∀ x : CMVec F, cmAction P hv c (e x) = x) ∧
      ¬IsUnit c ∧ IsCoprime c (star c) ∧ c ∣ (p : 𝓞 P.CMField) ^ k ∧
      v (LinearMap.det ((cmAction P hv (star c) : CMVec F →L[ℂ] CMVec F) :
        CMVec F →ₗ[ℂ] CMVec F)) = 1 := by
  let _ := D
  have hq_gt : (1 : ℝ) < P.qPow := by exact_mod_cast one_lt_pow₀ P.hp.one_lt (Nat.mul_pos P.hr P.hb).ne'
  have hnorm (w : InfinitePlace F) : ‖ordinaryCMType P hv w (star P.frobRoot)‖ = Real.sqrt P.qPow := by
    rw [ordinaryCMType_star, norm_star, ← Real.sqrt_sq (norm_nonneg _)]
    congr 1; simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow] using
      congrArg Complex.re (ordinaryCMType_frobRoot_mul_star P hv w)
  have hne (w : InfinitePlace F) : ordinaryCMType P hv w (star P.frobRoot) ≠ 0 := fun h0 ↦ by
    have hn := hnorm w; rw [h0, norm_zero] at hn
    linarith [show (1 : ℝ) < Real.sqrt P.qPow by simpa using Real.sqrt_lt_sqrt zero_le_one hq_gt]
  let e : ℕ → (CMVec F →L[ℂ] CMVec F) := fun j ↦ LinearMap.toContinuousLinearMap
    { toFun := fun x w ↦ (ordinaryCMType P hv w (star P.frobRoot) ^ j)⁻¹ * x w
      map_add' := fun x y ↦ by ext w; simp [mul_add]
      map_smul' := fun s x ↦ by ext w; simp; ring }
  have he_norm (j : ℕ) : ‖e j‖ ≤ ((Real.sqrt P.qPow)⁻¹) ^ j :=
    ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)
      fun x ↦ (pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)
        (norm_nonneg x))).mpr fun w ↦ by
        change ‖(ordinaryCMType P hv w (star P.frobRoot) ^ j)⁻¹ * x w‖ ≤ _
        rw [norm_mul, norm_inv, norm_pow, hnorm, ← inv_pow]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x w) (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)
  have he_tend : Tendsto e atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_lt_one_of_one_lt₀ (by
        simpa using Real.sqrt_lt_sqrt zero_le_one hq_gt))) (fun j ↦ norm_nonneg (e j)) he_norm)
  refine he_tend.frequently ((eventually_ge_atTop 1).frequently.mono fun j hj ↦ ?_)
  refine ⟨(star P.frobRootInt) ^ j, r * P.b * j, fun x ↦ ?_, ?_, ?_, ?_, ?_⟩
  · ext w; have hcoe : ((star P.frobRootInt : 𝓞 P.CMField) : P.CMField) = star P.frobRoot := rfl
    simp [cmAction, e, hcoe, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero j (hne w))]
  · intro hunit; obtain ⟨u_inv, hu_inv⟩ := ((isUnit_pow_iff (by omega)).mp hunit).exists_right_inv
    let w₀ : InfinitePlace F := Classical.arbitrary _
    have hle2 : v (ordinaryCMType P hv w₀ (u_inv : P.CMField)) ≤ 1 := val_le_one_of_isIntegral v
      ((RingOfIntegers.isIntegral_coe u_inv).tower_top.map (ordinaryCMType P hv w₀).toIntAlgHom)
    have hu : star P.frobRoot * (u_inv : P.CMField) = 1 :=
      congrArg (Subtype.val : 𝓞 P.CMField → P.CMField) hu_inv
    have hprod : v (ordinaryCMType P hv w₀ (star P.frobRoot)) *
        v (ordinaryCMType P hv w₀ (u_inv : P.CMField)) = 1 := by
      rw [← v.map_mul, ← (ordinaryCMType P hv w₀).map_mul, hu, map_one, map_one]
    have hle1 : 1 ≤ v (ordinaryCMType P hv w₀ (star P.frobRoot)) :=
      hprod.symm.le.trans ((mul_le_mul_of_nonneg_left hle2 zero_le).trans_eq (mul_one _))
    rw [ordinaryCMType_val_conj_frobRoot] at hle1
    exact (by simpa [OrdinaryCMParams.qPow] using pow_lt_one₀ zero_le hv (Nat.mul_pos P.hr P.hb).ne' :
      v (P.qPow : ℂ) < 1).not_ge hle1
  · simpa [star_pow] using (isCoprime_conjFrobRoot_frobRoot P).pow
  · simpa [pow_mul] using pow_dvd_pow_of_dvd (⟨P.frobRootInt, by rw [← frobRootInt_mul_star P, mul_comm]⟩ :
      star P.frobRootInt ∣ (p : 𝓞 P.CMField) ^ (r * P.b)) j
  · change v (cmAction P hv (star ((star P.frobRootInt) ^ j))).det = 1
    have hcoe : (algebraMap (𝓞 P.CMField) P.CMField) P.frobRootInt = P.frobRoot := rfl
    rw [det_cmAction]; simp [star_pow, hcoe, ordinaryCMType_val_frobRoot]

/-- Analytic good reduction (`HasMultiplicativeNorm v D.L`) of the ordinary CM torus `A_K`,
directly reusing `New.ThetaTori.hasMultiplicativeNorm_of_expanding`. -/
theorem hasMultiplicativeNorm_cmTorus (D : CMPolarizationData P hv cl) :
    New.ThetaTori.HasMultiplicativeNorm v D.L :=
  New.ThetaTori.hasMultiplicativeNorm_of_expanding D.isHermitian D.hp_ndvd D.dual_torsion
    P.hp hv (expanding_conjFrobRoot_pow D)

/-- Theta-norm good reduction (`HasGoodReduction`) of `A_K` at any auxiliary level `r_lvl > 1`
prime to `p`. -/
theorem hasGoodReduction_cmTorus (D : CMPolarizationData P hv cl) {r_lvl : ℕ}
    (hr_gt : 1 < r_lvl) (hr_val : v r_lvl = 1) :
    New.ThetaTori.HasGoodReduction (L := D.L) (cmHermitianForm P hv D.α)
      D.isHermitian.multiplier v r_lvl :=
  { D.isHermitian.isAmpleType with
    dual_torsion := ⟨D.polDeg, val_eq_one_of_not_dvd P.hp hv D.hp_ndvd, D.dual_torsion⟩
    val_eq_one := hr_val, one_lt := hr_gt, hasMultiplicativeNorm := hasMultiplicativeNorm_cmTorus D }

private def torusActionHom (D : CMPolarizationData P hv cl) : 𝓞 P.CMField →+* AddMonoid.End D.Torus where
  toFun := D.torusAction
  map_one' := AddMonoidHom.ext fun t ↦ by induction t using QuotientAddGroup.induction_on with | H z => exact congrArg QuotientAddGroup.mk (by simp)
  map_mul' x y := AddMonoidHom.ext fun t ↦ by induction t using QuotientAddGroup.induction_on with | H z => exact congrArg QuotientAddGroup.mk (by simp [map_mul])
  map_zero' := AddMonoidHom.ext fun t ↦ by induction t using QuotientAddGroup.induction_on with | H z => exact congrArg QuotientAddGroup.mk (by simp)
  map_add' x y := AddMonoidHom.ext fun t ↦ by induction t using QuotientAddGroup.induction_on with | H z => exact congrArg QuotientAddGroup.mk (by simp [map_add])

private lemma bijective_pTorsionSumHom_of_le (D : CMPolarizationData P hv cl)
    {k : ℕ} (hk : k ≤ r * P.b) : Function.Bijective (pTorsionSumHom D k) := by
  let T := torusActionHom D
  have hmul (x y : 𝓞 P.CMField) (t : D.Torus) : T (x * y) t = T x (T y t) := by rw [T.map_mul]; rfl
  have hadd (x y : 𝓞 P.CMField) (t : D.Torus) : T (x + y) t = T x t + T y t := by rw [T.map_add]; rfl
  have hone (t : D.Torus) : T 1 t = t := by rw [T.map_one]; rfl
  obtain ⟨a₀, b₀, hab⟩ := isCoprime_conjFrobRoot_frobRoot P
  have hkill (z : D.Torus) (hz : z ∈ D.torsionSubgroup (p ^ k)) : T (P.frobRootInt * star P.frobRootInt) z = 0 := by
    rw [frobRootInt_mul_star, ← Nat.cast_pow, map_natCast]; change (p ^ (r * P.b)) • z = 0
    rw [← Nat.sub_add_cancel hk, pow_add, mul_comm (p ^ (r * P.b - k)), mul_nsmul, show (p ^ k) • z = 0 from hz, smul_zero]
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · rintro ⟨⟨x₁, _, hx₁f⟩, ⟨x₂, _, hx₂v⟩⟩ hsum
    have hzero : x₁ + x₂ = 0 := Subtype.ext_iff.mp hsum
    have hx₁v : T P.frobRootInt x₁ = 0 := by rw [eq_neg_of_add_eq_zero_left hzero, map_neg, show T P.frobRootInt x₂ = 0 from hx₂v, neg_zero]
    have hx₁0 : x₁ = 0 := by rw [← hone x₁, ← hab, hadd, hmul, hmul, show T (star P.frobRootInt) x₁ = 0 from hx₁f, hx₁v, map_zero, map_zero, add_zero]
    exact Prod.ext (Subtype.ext hx₁0) (Subtype.ext (by simpa [hx₁0] using hzero))
  · refine ⟨(⟨T (b₀ * P.frobRootInt) z, ?_, ?_⟩, ⟨T (a₀ * star P.frobRootInt) z, ?_, ?_⟩), Subtype.ext ?_⟩
    · show (p ^ k) • T (b₀ * P.frobRootInt) z = 0; rw [← map_nsmul, show (p ^ k) • z = 0 from hz, map_zero]
    · show T (star P.frobRootInt) (T (b₀ * P.frobRootInt) z) = 0
      rw [← hmul, show star P.frobRootInt * (b₀ * P.frobRootInt) = b₀ * (P.frobRootInt * star P.frobRootInt) by ring, hmul, hkill z hz, map_zero]
    · show (p ^ k) • T (a₀ * star P.frobRootInt) z = 0; rw [← map_nsmul, show (p ^ k) • z = 0 from hz, map_zero]
    · show T P.frobRootInt (T (a₀ * star P.frobRootInt) z) = 0
      rw [← hmul, show P.frobRootInt * (a₀ * star P.frobRootInt) = a₀ * (P.frobRootInt * star P.frobRootInt) by ring, hmul, hkill z hz, map_zero]
    · change T (b₀ * P.frobRootInt) z + T (a₀ * star P.frobRootInt) z = z; rw [← hadd, add_comm (b₀ * _), hab, hone]

private lemma card_ker_torusAction (D : CMPolarizationData P hv cl) (a : 𝓞 P.CMField) [NeZero a] :
    (Nat.card (AddMonoidHom.ker (D.torusAction a)) : ℂ) = (cmAction P hv a).det * starRingEnd ℂ (cmAction P hv a).det := by
  let divL := New.ThetaTori.IsHermitianAction.divLattice D.L (cmAction P hv) a
  let φ : divL →+ AddMonoidHom.ker (D.torusAction a) :=
    { toFun := fun y ↦ ⟨Submodule.Quotient.mk y.1, (Submodule.Quotient.mk_eq_zero D.L).mpr y.2⟩
      map_zero' := Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
  have hsurj : Function.Surjective φ := fun ⟨q, hq⟩ ↦ by
    induction q using QuotientAddGroup.induction_on with | H z => exact ⟨⟨z, (Submodule.Quotient.mk_eq_zero D.L).mp hq⟩, rfl⟩
  have hker : φ.ker = D.L.toAddSubgroup.addSubgroupOf divL := by ext y; exact Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero D.L)
  rw [← Nat.card_congr ((QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)).toEquiv, D.isHermitian.card_mulKernel a]

private lemma card_p_pow_torsion_le {G : Type*} [AddCommGroup G] [Finite G] {p k : ℕ} (hkill : ∀ x : G, (p ^ k) • x = 0) :
    Nat.card G ≤ Nat.card (AddMonoidHom.ker (p • AddMonoidHom.id G)) ^ k := by
  let T (m : ℕ) : AddSubgroup G := AddMonoidHom.ker ((p ^ m) • AddMonoidHom.id G)
  have hle (m : ℕ) : Nat.card (T m) ≤ Nat.card (T 1) ^ m := by
    induction m with | zero => simp [T] | succ m ih =>
      let f : T (m + 1) →+ T m :=
        { toFun := fun x ↦ ⟨p • x.1, by change (p ^ m) • (p • x.1) = 0; rw [← mul_smul, ← pow_succ]; exact x.2⟩
          map_zero' := Subtype.ext (smul_zero p), map_add' := fun _ _ ↦ Subtype.ext (smul_add p _ _) }
      have hker_le : Nat.card f.ker ≤ Nat.card (T 1) := Nat.card_le_card_of_injective
        (fun x ↦ ⟨x.1.1, by simpa [T, f] using Subtype.ext_iff.mp x.2⟩) (by rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ h; cases h; rfl)
      have hcard_f : Nat.card (T (m + 1)) = Nat.card f.range * Nat.card f.ker := by
        have h1 := AddSubgroup.card_mul_index f.ker
        rw [AddSubgroup.index_eq_card, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm] at h1; exact h1.symm
      calc Nat.card (T (m + 1)) = Nat.card f.range * Nat.card f.ker := hcard_f
        _ ≤ Nat.card (T m) * Nat.card (T 1) := Nat.mul_le_mul (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective) hker_le
        _ ≤ Nat.card (T 1) ^ m * Nat.card (T 1) := Nat.mul_le_mul_right _ ih
        _ = Nat.card (T 1) ^ (m + 1) := (pow_succ _ _).symm
  have htop : T k = ⊤ := by ext x; simp [T, hkill x]
  rw [← Nat.card_congr (AddSubgroup.topEquiv (G := G)).toEquiv, ← htop]; simpa [T] using hle k

private lemma lb_card_torsion_inter_ker (D : CMPolarizationData P hv cl) (c d : 𝓞 P.CMField) [NeZero c]
    (hcd : c * d = (p : 𝓞 P.CMField) ^ (r * P.b))
    (hnorm : ∀ w : InfinitePlace F, ordinaryCMType P hv w c * starRingEnd ℂ (ordinaryCMType P hv w c) = P.qPow) :
    p ^ Module.finrank ℚ F ≤ Nat.card (↥(D.torsionSubgroup p ⊓ AddMonoidHom.ker (D.torusAction c))) := by
  let k := r * P.b; have hk_pos : 0 < k := Nat.mul_pos P.hr P.hb
  let S := D.torsionSubgroup (p ^ k) ⊓ AddMonoidHom.ker (D.torusAction c)
  have hS_eq : S = AddMonoidHom.ker (D.torusAction c) := by
    ext z; refine ⟨fun hz ↦ hz.2, fun hz ↦ ⟨?_, hz⟩⟩; change (p ^ k) • z = 0
    have h1 := congrArg (fun f : AddMonoid.End D.Torus ↦ f z) ((torusActionHom D).map_mul d c)
    have h2 := congrArg (fun f : AddMonoid.End D.Torus ↦ f z) (map_natCast (torusActionHom D) (p ^ k))
    change D.torusAction (d * c) z = D.torusAction d (D.torusAction c z) at h1; rw [show D.torusAction c z = 0 from hz, map_zero] at h1
    change D.torusAction ((p ^ k : ℕ) : 𝓞 P.CMField) z = (p ^ k) • z at h2; rw [← h2, Nat.cast_pow, ← hcd, mul_comm, h1]
  have hk_det : (cmAction P hv c).det * starRingEnd ℂ (cmAction P hv c).det = ((p ^ (k * Module.finrank ℚ F) : ℕ) : ℂ) := by
    rw [det_cmAction, map_prod, ← Finset.prod_mul_distrib]; simp_rw [hnorm]
    rw [Finset.prod_const, Finset.card_univ, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, IsTotallyReal.finrank]; simp [OrdinaryCMParams.qPow, k, ← pow_mul]
  have hcard_S : Nat.card S = p ^ (k * Module.finrank ℚ F) := by
    rw [hS_eq]; exact Nat.cast_injective (R := ℂ) ((card_ker_torusAction D c).trans hk_det)
  have : Finite S := Nat.finite_of_card_ne_zero (by rw [hcard_S]; exact pow_ne_zero _ P.hp.ne_zero)
  have : Finite (↥(D.torsionSubgroup p ⊓ AddMonoidHom.ker (D.torusAction c))) := Finite.of_injective
    (fun x ↦ (⟨x.1, by change (p ^ k) • x.1 = 0; rw [← Nat.sub_add_cancel hk_pos, pow_add, pow_one,
      mul_smul, show p • x.1 = 0 from x.2.1, smul_zero], x.2.2⟩ : S)) (by rintro ⟨a, _⟩ ⟨b, _⟩ h; cases h; rfl)
  have hle1 : Nat.card (AddMonoidHom.ker (p • AddMonoidHom.id S)) ≤
      Nat.card (↥(D.torsionSubgroup p ⊓ AddMonoidHom.ker (D.torusAction c))) := Nat.card_le_card_of_injective
    (fun x ↦ ⟨x.1.1, by change p • x.1.1 = 0; exact Subtype.ext_iff.mp x.2, x.1.2.2⟩) (by rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ h; cases h; rfl)
  have hle := (card_p_pow_torsion_le (fun x : S ↦ Subtype.ext x.2.1)).trans (Nat.pow_le_pow_left hle1 k)
  rw [hcard_S, mul_comm, pow_mul] at hle; exact le_of_pow_le_pow_left₀ hk_pos.ne' (Nat.zero_le _) hle

private lemma card_etale_and_mult_one (D : CMPolarizationData P hv cl) :
    Nat.card (etaleTorsionPart D 1) = p ^ Module.finrank ℚ F ∧ Nat.card (multTorsionPart D 1) = p ^ Module.finrank ℚ F := by
  have hk_pos : 0 < r * P.b := Nat.mul_pos P.hr P.hb
  have hne_frob : NeZero P.frobRootInt := ⟨fun h0 ↦ by
    have h := congrArg Subtype.val (frobRootInt_mul_star P); rw [h0, zero_mul] at h
    exact pow_ne_zero (r * P.b) (Nat.cast_ne_zero.mpr P.hp.ne_zero) h.symm⟩
  have hne_conj : NeZero (star P.frobRootInt) := ⟨by simp [hne_frob.ne]⟩
  have het_lb : p ^ Module.finrank ℚ F ≤ Nat.card (etaleTorsionPart D 1) := by
    simpa [etaleTorsionPart, pow_one] using lb_card_torsion_inter_ker D P.frobRootInt
      (star P.frobRootInt) (frobRootInt_mul_star P) (ordinaryCMType_frobRoot_mul_star P hv)
  have hmult_lb : p ^ Module.finrank ℚ F ≤ Nat.card (multTorsionPart D 1) := by
    simpa [multTorsionPart, pow_one] using lb_card_torsion_inter_ker D (star P.frobRootInt)
      P.frobRootInt (by rw [mul_comm, frobRootInt_mul_star P]) fun w ↦ by
        have hcoe : ((star P.frobRootInt : 𝓞 P.CMField) : P.CMField) = star P.frobRoot := rfl
        rw [hcoe, ordinaryCMType_star, ← Complex.star_def, star_star, mul_comm]; exact ordinaryCMType_frobRoot_mul_star P hv w
  have hne_p : NeZero (p : 𝓞 P.CMField) := ⟨Nat.cast_ne_zero.mpr P.hp.ne_zero⟩
  have hker_p : D.torsionSubgroup p = AddMonoidHom.ker (D.torusAction (p : 𝓞 P.CMField)) := by
    ext z; change p • z = 0 ↔ torusActionHom D (p : 𝓞 P.CMField) z = 0; rw [map_natCast]; rfl
  have hcard_p : Nat.card (D.torsionSubgroup p) = p ^ (2 * Module.finrank ℚ F) := by
    have hcard := card_ker_torusAction D (p : 𝓞 P.CMField)
    have hdet : (cmAction P hv (p : 𝓞 P.CMField)).det = (p : ℂ) ^ Module.finrank ℚ F := by
      rw [det_cmAction]; simp [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.finrank]
    rw [← hker_p, hdet] at hcard; exact Nat.cast_injective (R := ℂ) (by rw [hcard]; simp only [map_pow, map_natCast]; push_cast; ring)
  have hprod : Nat.card (multTorsionPart D 1) * Nat.card (etaleTorsionPart D 1) = p ^ (2 * Module.finrank ℚ F) := by
    rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ (bijective_pTorsionSumHom_of_le D hk_pos))]; simpa [pow_one] using hcard_p
  have hpg : p ^ Module.finrank ℚ F * p ^ Module.finrank ℚ F = p ^ (2 * Module.finrank ℚ F) := by rw [← pow_add, two_mul]
  have hpg_pos : 0 < p ^ Module.finrank ℚ F := pow_pos P.hp.pos _
  refine ⟨le_antisymm ?_ het_lb, le_antisymm ?_ hmult_lb⟩ <;> nlinarith

/-- Ordinarity (`p`-rank `g = [F : ℚ]`): the étale `p`-torsion `A_K[p]^{ét}` has order `p^g`. -/
theorem card_etaleTorsionPart_one (D : CMPolarizationData P hv cl) :
    Nat.card (etaleTorsionPart D 1) = p ^ Module.finrank ℚ F := (card_etale_and_mult_one D).1

/-- The multiplicative `p`-torsion `A_K[p]^{mult}` also has order `p^g`. -/
theorem card_multTorsionPart_one (D : CMPolarizationData P hv cl) :
    Nat.card (multTorsionPart D 1) = p ^ Module.finrank ℚ F := (card_etale_and_mult_one D).2

/-- Connected–étale splitting of `A_K[p^n]`: since `p^n ∣ q^b = π · star π` and `π`, `star π`
are comaximal modulo `p^n`, `pTorsionSumHom D n` is a bijection
`A_K[p^n]^{mult} × A_K[p^n]^{ét} ≃ A_K[p^n]`. -/
theorem bijective_pTorsionSumHom (D : CMPolarizationData P hv cl) :
    Function.Bijective (pTorsionSumHom D n) := bijective_pTorsionSumHom_of_le D P.hn_le_rb

/-- Every `𝒫`-polarized ordinary CM torus `A_K` has good ordinary reduction at `v`. -/
theorem exists_goodOrdinaryReductionData (D : CMPolarizationData P hv cl) :
    Nonempty (GoodOrdinaryReductionData D) := by
  let r₀ : ℕ := if p = 3 then 5 else 3
  have hr₀_gt : 1 < r₀ := by by_cases hp3 : p = 3 <;> simp [r₀, hp3]
  have hr₀_val : v r₀ = 1 := val_eq_one_of_not_dvd P.hp hv (by
    by_cases hp3 : p = 3 <;> [ (subst hp3; norm_num [r₀]);
      (simp only [r₀, hp3, ↓reduceIte]; exact fun hdvd ↦ hp3 ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd |>.resolve_left P.hp.ne_one)) ])
  exact ⟨⟨r₀, hr₀_gt, hr₀_val, hasGoodReduction_cmTorus D hr₀_gt hr₀_val, card_etaleTorsionPart_one D, bijective_pTorsionSumHom D⟩⟩

end CMReduction

end Lib.HilbertModularForms.Geometry.Igusa
