module

public import Lib.HilbertModularForms.Geometry.Compactification.DualPosBasis
public import Lib.HilbertModularForms.Geometry.Compactification.TateSemiAbelian
public import Lib.HilbertModularForms.Interface.CuspLabels
import Lib.HilbertModularForms.Geometry.Compactification.DualPosBasisRefinement
import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQNormal
import Lib.HilbertModularForms.Hecke.CuspFiniteness
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Formal Tate Cusp Charts, Normalized Theta Ratios, and Codimension-`≥ 2` Boundary Depth

Bridges `TateSemiAbelian` (`TateCuspData.thetaNullChartHom`), `ThetaQSeries`
(`isUnit_thetaNullQSeries_zero`), and `FormalRingQNormal` (`isIntegrallyClosed_formalRingQ0_of_dvr`)
to the minimal-compactification cusp geometry:
1. Normalized theta-ratio chart map `thetaRatioChartHom : MvPolynomial U R →+* FormalQSeries`
   sending `Y_u ↦ θ_u(0, q) / θ_0(0, q)` (valid at EVERY prime `p`, including `p = 2`), mapping the
   principal coordinate `Y_0 ↦ 1`.
2. Constant-term augmentation `constCoeffHom ∘ thetaRatioChartHom` sends `Y_0 ↦ 1` and
   `Y_u ↦ 0` when `-u.a ∉ 𝔟` (realizing the cusp point `e_0 ∈ ℙ^U`).
3. Normality and Krull-dimension lower bound (`g ≤ dim` via `DualPosBasis` embedding) for
   `FormalRingQ0`, supplying `2 ≤ Order.coheight x_C` for `g ≥ 2` Hartogs extension.
4. `R`-linear isomorphism identifying `C_pkSpace p k 𝔫 R` with the finite-orbit boundary module.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Normalized affine theta-null chart homomorphism `Y_u ↦ θ_u(0, q) · θ_0(0, q)⁻¹` into
`FormalQSeries F D.qLattice R`, valid over every commutative ring `R` (including `p = 2`). -/
def thetaRatioChartHom (D : TateCuspData F) (U : Finset (ThetaChar D.toThetaSetup))
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    MvPolynomial U R →+* FormalQSeries F D.qLattice R :=
  let u0 := (isUnit_thetaNullQSeries_zero D.toThetaSetup ζ).unit
  MvPolynomial.eval₂Hom FormalQSeries.constHom
    (fun u ↦ D.toThetaSetup.thetaNullQSeries u.1 ζ *
      ((u0⁻¹ : (FormalQSeries F D.qLattice R)ˣ) : FormalQSeries F D.qLattice R))

/-- The maximal augmentation ideal `{f ∈ FormalQSeries | f.coeff 0 = 0}` at a cusp. -/
def formalQSeriesAugIdeal (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (R : Type*) [CommRing R] :
    Ideal (FormalQSeries F M R) :=
  RingHom.ker (FormalQSeries.constCoeffHom (F := F) (M := M) (R := R))

theorem thetaRatioChartHom_zero_eq_one (D : TateCuspData F)
    (U : Finset (ThetaChar D.toThetaSetup)) (h0 : ThetaChar.zero D.toThetaSetup ∈ U)
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    thetaRatioChartHom D U ζ (MvPolynomial.X ⟨ThetaChar.zero D.toThetaSetup, h0⟩) = 1 := by
  dsimp only [thetaRatioChartHom]
  rw [MvPolynomial.eval₂Hom_X']
  exact (isUnit_thetaNullQSeries_zero D.toThetaSetup ζ).mul_val_inv

theorem constCoeff_thetaRatioChartHom_of_notMem (D : TateCuspData F)
    (U : Finset (ThetaChar D.toThetaSetup)) {R : Type*} [CommRing R] (ζ : Rˣ)
    (u : U) (ha : -u.1.a ∉ (D.toThetaSetup.𝔟 : FractionalIdeal (𝓞 F)⁰ F)) :
    FormalQSeries.constCoeffHom (thetaRatioChartHom D U ζ (MvPolynomial.X u)) = 0 := by
  dsimp only [thetaRatioChartHom]
  rw [MvPolynomial.eval₂Hom_X', map_mul]
  change (D.toThetaSetup.thetaNullQSeries u.1 ζ).coeff (PosSupport.zero D.qLattice) * _ = 0
  rw [thetaNullQSeries_constCoeff_of_notMem D.toThetaSetup u.1 ha ζ, zero_mul]

theorem thetaRatioChartHom_X_sub_one_mem_ker (D : TateCuspData F)
    (U : Finset (ThetaChar D.toThetaSetup)) (h0 : ThetaChar.zero D.toThetaSetup ∈ U)
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    MvPolynomial.X ⟨ThetaChar.zero D.toThetaSetup, h0⟩ - 1 ∈
      RingHom.ker (thetaRatioChartHom D U ζ) := by
  rw [RingHom.mem_ker, map_sub, map_one, thetaRatioChartHom_zero_eq_one D U h0 ζ, sub_self]

theorem formalRingQ0_isDomain_and_isIntegrallyClosed_of_dvr
    (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    IsDomain (FormalRingQ0 M U hU O) ∧ IsIntegrallyClosed (FormalRingQ0 M U hU O) :=
  ⟨isDomain_formalRingQ0, isIntegrallyClosed_formalRingQ0_of_dvr⟩

private def traceDeg {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (B : DualPosBasis M)
    (ν : PosSupport M) : ℕ :=
  ∑ i, B.natCoord ν.1 i

omit [NumberField.IsTotallyReal F] in
private lemma traceDeg_zero {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (B : DualPosBasis M) :
    traceDeg B (PosSupport.zero M) = 0 := by
  simp [traceDeg, DualPosBasis.natCoord, DualPosBasis.coord, PosSupport.zero]

private lemma traceDeg_eq_zero_iff {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (B : DualPosBasis M)
    (ν : PosSupport M) : traceDeg B ν = 0 ↔ ν = PosSupport.zero M := by
  refine ⟨fun h ↦ Subtype.ext (B.eq_of_coord_eq fun i ↦ ?_), fun h ↦ by rw [h, traceDeg_zero]⟩
  have hi : B.natCoord ν.1 i = 0 := by
    simpa using Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
  rw [← B.natCoord_eq_coord ν.2.1 (B.coord_nonneg_of_posSupport _) i, hi, Nat.cast_zero]
  simp [DualPosBasis.coord, PosSupport.zero]

private lemma traceDeg_add {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (B : DualPosBasis M)
    (a b : PosSupport M) : traceDeg B (PosSupport.add a b) = traceDeg B a + traceDeg B b := by
  simp only [traceDeg]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change B.natCoord (a.1 + b.1) i = B.natCoord a.1 i + B.natCoord b.1 i
  rw [B.natCoord_add_of_nonneg a.2.1 b.2.1 (B.coord_nonneg_of_posSupport _)
    (B.coord_nonneg_of_posSupport _), Finsupp.coe_add, Pi.add_apply]

private lemma finite_traceDeg_fiber {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (B : DualPosBasis M)
    (n : ℕ) : {ν : PosSupport M | traceDeg B ν = n}.Finite := by
  classical
  let T : Finset (Fin (Fintype.card (InfinitePlace F)) → ℕ) :=
    Fintype.piFinset fun _ ↦ Finset.range (n + 1)
  refine ((T.finite_toSet).preimage (f := fun ν : PosSupport M ↦ fun i ↦ B.natCoord ν.1 i)
    ?_).subset ?_
  · intro a _ b _ hab
    exact Subtype.ext (B.eq_of_coord_eq fun i ↦ by
      rw [← B.natCoord_eq_coord a.2.1 (B.coord_nonneg_of_posSupport _) i,
        ← B.natCoord_eq_coord b.2.1 (B.coord_nonneg_of_posSupport _) i]
      exact congrArg Nat.cast (congrFun hab i))
  · intro ν (hν : traceDeg B ν = n)
    simp only [Set.mem_preimage, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, T]
    intro i
    exact Nat.lt_succ_of_le (hν ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

private def traceDegFib {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (B : DualPosBasis M)
    (n : ℕ) : Finset (PosSupport M) :=
  (finite_traceDeg_fiber B n).toFinset

private lemma mem_traceDegFib {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (B : DualPosBasis M)
    {n : ℕ} {ν : PosSupport M} : ν ∈ traceDegFib B n ↔ traceDeg B ν = n :=
  Set.Finite.mem_toFinset _

private def toPowerSeriesHom {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (B : DualPosBasis M)
    (k : Type*) [CommRing k] : FormalQSeries F M k →+* PowerSeries k where
  toFun f := PowerSeries.mk fun n ↦ ∑ ν ∈ traceDegFib B n, f.coeff ν
  map_zero' := by
    ext n; rw [PowerSeries.coeff_mk, map_zero]
    exact Finset.sum_eq_zero fun _ _ ↦ rfl
  map_one' := by
    classical
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    have h0 : traceDegFib B 0 = {PosSupport.zero M} := by
      ext ν; simp [mem_traceDegFib, traceDeg_eq_zero_iff]
    split_ifs with hn
    · subst hn; rw [h0, Finset.sum_singleton]
      change (if PosSupport.zero M = PosSupport.zero M then (1 : k) else 0) = 1
      simp
    · refine Finset.sum_eq_zero fun ν hν ↦ ?_
      have hne : ν ≠ PosSupport.zero M := fun h ↦
        hn (by rw [← (mem_traceDegFib B).mp hν, h, traceDeg_zero])
      change (if ν = PosSupport.zero M then (1 : k) else 0) = 0
      simp [hne]
  map_add' f g := by
    ext n; rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  map_mul' f g := by
    classical
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp_rw [PowerSeries.coeff_mk]
    change ∑ ν ∈ traceDegFib B n, ∑ p ∈ posPairs M ν, f.coeff p.1 * g.coeff p.2 =
      ∑ q ∈ Finset.antidiagonal n, (∑ a ∈ traceDegFib B q.1, f.coeff a) *
        (∑ b ∈ traceDegFib B q.2, g.coeff b)
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    simp_rw [← Finset.sum_product']
    rw [Finset.sum_sigma' (traceDegFib B n) (fun ν ↦ posPairs M ν),
      Finset.sum_sigma' (Finset.antidiagonal n) (fun q ↦ traceDegFib B q.1 ×ˢ traceDegFib B q.2)]
    refine Finset.sum_nbij'
      (fun x ↦ ⟨(traceDeg B x.2.1, traceDeg B x.2.2), (x.2.1, x.2.2)⟩)
      (fun y ↦ ⟨PosSupport.add y.2.1 y.2.2, (y.2.1, y.2.2)⟩)
      (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma] at hx ⊢
      refine ⟨Finset.mem_antidiagonal.mpr ?_, Finset.mem_product.mpr ⟨(mem_traceDegFib B).mpr rfl,
        (mem_traceDegFib B).mpr rfl⟩⟩
      rw [← traceDeg_add B x.2.1 x.2.2, show PosSupport.add x.2.1 x.2.2 = x.1 from
        Subtype.ext (FormalQSeries.mem_posPairs.mp hx.2)]
      exact (mem_traceDegFib B).mp hx.1
    · rw [Finset.mem_sigma] at hy ⊢
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hy.2
      exact ⟨(mem_traceDegFib B).mpr ((traceDeg_add B y.2.1 y.2.2).trans
        (by rw [(mem_traceDegFib B).mp ha, (mem_traceDegFib B).mp hb, Finset.mem_antidiagonal.mp hy.1])),
        FormalQSeries.mem_posPairs.mpr rfl⟩
    · rw [Finset.mem_sigma] at hx
      exact Sigma.ext (Subtype.ext (FormalQSeries.mem_posPairs.mp hx.2)) (by simp)
    · rw [Finset.mem_sigma] at hy
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hy.2
      exact Sigma.ext (Prod.ext ((mem_traceDegFib B).mp ha) ((mem_traceDegFib B).mp hb)) (by simp)

private lemma toPowerSeriesHom_coeff {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (B : DualPosBasis M)
    {k : Type*} [CommRing k] (f : FormalQSeries F M k) (n : ℕ) :
    (toPowerSeriesHom B k f).coeff n = ∑ ν ∈ traceDegFib B n, f.coeff ν := by
  change (PowerSeries.mk fun m ↦ ∑ ν ∈ traceDegFib B m, f.coeff ν).coeff n = _
  exact PowerSeries.coeff_mk n _

private lemma exists_rat_indep_posSupport (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hg : 2 ≤ Module.finrank ℚ F) :
    ∃ x y : PosSupport M, x ≠ PosSupport.zero M ∧ y ≠ PosSupport.zero M ∧
      ∀ a b : ℕ, 0 < a → 0 < b → (a : F) * x.1 ≠ (b : F) * y.1 := by
  classical
  obtain ⟨d, hd0, hdmem⟩ := (M⁻¹).val.2
  have hd_ne : (d : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd0
  have hd_mem : (d : F) ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : (1 : F) ∈ ((M : FractionalIdeal (𝓞 F)⁰ F) *
        ((M⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)).coeToSubmodule := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, FractionalIdeal.coeToSubmodule_one]
      exact Submodule.mem_one.mpr ⟨1, map_one _⟩
    rw [FractionalIdeal.coeToSubmodule_mul] at h1
    have hmul : ∀ z ∈ (M : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule *
        ((M⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule,
        (d : F) * z ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := fun z hz ↦ by
      refine Submodule.mul_induction_on hz (fun m hm n hn ↦ ?_) (fun u v hu hv ↦ ?_)
      · obtain ⟨a, ha⟩ := hdmem n hn
        have ha' : (d : F) * n = (a : F) := by simpa [Algebra.smul_def] using ha.symm
        rw [show (d : F) * (m * n) = (a : F) * m by rw [← ha']; ring, ← Algebra.smul_def]
        exact Submodule.smul_mem _ a hm
      · rw [mul_add]; exact Submodule.add_mem _ hu hv
    simpa using hmul 1 h1
  let p0 : F := (d : F) ^ 2
  have hp0_mem : p0 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp [p0]; rw [sq, ← Algebra.smul_def]; exact Submodule.smul_mem _ d hd_mem
  have hp0_pos : NumberField.IsTotallyPositive p0 := NumberField.isTotallyPositive_sq hd_ne
  obtain ⟨α, hα⟩ : ∃ α : 𝓞 F, (α : F) ∉ Set.range (algebraMap ℚ F) := by
    by_contra! hall
    have hsurj : Function.Surjective (algebraMap ℚ F) := fun z ↦ by
      obtain ⟨a, b, hb0, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) z
      obtain ⟨qa, hqa⟩ := hall a
      obtain ⟨qb, hqb⟩ := hall b
      refine ⟨qa / qb, ?_⟩
      rw [map_div₀, hqa, hqb]
    have hbij : Function.Bijective (algebraMap ℚ F) :=
      ⟨(algebraMap ℚ F).injective, hsurj⟩
    let e : ℚ ≃ₗ[ℚ] F :=
      { RingEquiv.ofBijective (algebraMap ℚ F) hbij with
        map_smul' := fun q r ↦ by simp [Algebra.smul_def] }
    have h1 : Module.finrank ℚ F = 1 := by
      rw [← e.finrank_eq, Module.finrank_self]
    omega
  let N : ℕ := Nat.floor (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦
    |InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w) (α : F)|) + 1
  let β : 𝓞 F := (N : 𝓞 F) + α
  have hβ_pos : NumberField.IsTotallyPositive (β : F) := by
    rw [NumberField.isTotallyPositive_iff]
    intro w _
    let emb := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
    have hlt : |emb (α : F)| < (N : ℝ) := by
      have h1 := Finset.le_sup' (fun w' : InfinitePlace F ↦
        |InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w') (α : F)|) (Finset.mem_univ w)
      exact h1.trans_lt (by push_cast [N]; exact Nat.lt_floor_add_one _)
    have hadd : (emb (β : F)) = (N : ℝ) + emb (α : F) := by
      simp [β, map_add, map_natCast]
    linarith [abs_lt.mp hlt]
  let x : PosSupport M := ⟨p0, hp0_mem, Or.inr hp0_pos⟩
  let y : PosSupport M := ⟨(β : F) * p0,
    by simpa [Algebra.smul_def] using Submodule.smul_mem _ β hp0_mem,
    Or.inr (hβ_pos.mul hp0_pos)⟩
  have pos_ne0 {z : F} (hz : NumberField.IsTotallyPositive z) : z ≠ 0 := fun h0 ↦ by
    have h1 := NumberField.isTotallyPositive_iff.mp hz (Classical.arbitrary _) (IsTotallyReal.isReal _)
    simp [h0] at h1
  refine ⟨x, y, fun hx ↦ pos_ne0 hp0_pos (congrArg Subtype.val hx),
    fun hy ↦ pos_ne0 (hβ_pos.mul hp0_pos) (congrArg Subtype.val hy), fun a b ha hb heq ↦ ?_⟩
  have hmul : (a : F) = (b : F) * ((N : F) + (α : F)) :=
    mul_right_cancel₀ (pow_ne_zero 2 hd_ne) (by simpa [x, y, β, mul_assoc] using heq)
  have hbF : (b : F) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hα_eq : (α : F) = algebraMap ℚ F ((a : ℚ) / (b : ℚ) - (N : ℚ)) := by
    rw [map_sub, map_div₀, map_natCast, map_natCast, map_natCast]
    field_simp [hbF]; linear_combination -hmul
  exact hα ⟨_, hα_eq.symm⟩

theorem two_le_ringKrullDim_formalQSeries_of_two_le_finrank
    (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (k : Type) [Field k]
    (hg : 2 ≤ Module.finrank ℚ F) :
    (2 : WithBot ℕ∞) ≤ ringKrullDim (FormalQSeries F M k) := by
  classical
  have : IsDomain (FormalQSeries F M k) := isDomain_formalQSeries
  obtain ⟨B⟩ := exists_dualPosBasis M
  let φ := toPowerSeriesHom B k
  let P₀ : PrimeSpectrum (FormalQSeries F M k) := ⟨⊥, inferInstance⟩
  let P₁ : PrimeSpectrum (FormalQSeries F M k) := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  let P₂ : PrimeSpectrum (FormalQSeries F M k) := ⟨formalQSeriesAugIdeal M k, RingHom.ker_isPrime _⟩
  obtain ⟨x, y, hx0, hy0, hxy⟩ := exists_rat_indep_posSupport M hg
  let nx := traceDeg B x
  let ny := traceDeg B y
  have hnx : 0 < nx := Nat.pos_of_ne_zero fun h ↦ hx0 ((traceDeg_eq_zero_iff B x).mp h)
  have hny : 0 < ny := Nat.pos_of_ne_zero fun h ↦ hy0 ((traceDeg_eq_zero_iff B y).mp h)
  let scalePos (n : ℕ) (hn : 0 < n) (z : PosSupport M) (hz0 : z ≠ PosSupport.zero M) :
      PosSupport M :=
    ⟨(n : F) * z.1, by simpa [Algebra.smul_def] using Submodule.smul_mem _ (n : 𝓞 F) z.2.1,
      Or.inr (by
        have hn_pos : NumberField.IsTotallyPositive (n : F) := by
          rw [show (n : F) = ((n : ℚ) : F) by push_cast; rfl]
          exact NumberField.isTotallyPositive_ratCast (Nat.cast_pos.mpr hn)
        exact hn_pos.mul (z.2.2.resolve_left fun h ↦ hz0 (Subtype.ext h)))⟩
  let ν₁ := scalePos ny hny x hx0
  let ν₂ := scalePos nx hnx y hy0
  have hν_ne : ν₁ ≠ ν₂ := fun h ↦ hxy ny nx hny hnx (congrArg Subtype.val h)
  have hscale_deg (n : ℕ) (hn : 0 < n) (z : PosSupport M) (hz0 : z ≠ PosSupport.zero M) :
      traceDeg B (scalePos n hn z hz0) = n * traceDeg B z := by
    have hi (i) : B.natCoord (scalePos n hn z hz0).1 i = n * B.natCoord z.1 i :=
      Nat.cast_injective (R := ℚ) <| by
        rw [B.natCoord_eq_coord (scalePos n hn z hz0).2.1 (B.coord_nonneg_of_posSupport _) i,
          Nat.cast_mul, B.natCoord_eq_coord z.2.1 (B.coord_nonneg_of_posSupport _) i]
        simp only [DualPosBasis.coord, scalePos]
        rw [show (n : F) * z.1 * B.vec i = (n : ℚ) • (z.1 * B.vec i) by
          rw [Algebra.smul_def, map_natCast]; ring, map_smul, smul_eq_mul]
    simp only [traceDeg, hi, ← Finset.mul_sum]
  have hdeg_eq : traceDeg B ν₁ = traceDeg B ν₂ := by
    rw [hscale_deg ny hny x hx0, hscale_deg nx hnx y hy0]; exact mul_comm ny nx
  let mono (ν : PosSupport M) : FormalQSeries F M k := ⟨fun μ ↦ if μ = ν then 1 else 0⟩
  have hker_ne : (RingHom.ker φ) ≠ ⊥ := by
    intro hbot
    let f : FormalQSeries F M k := mono ν₁ - mono ν₂
    have hf_ker : f ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker]; ext n
      rw [toPowerSeriesHom_coeff, map_zero]
      change ∑ μ ∈ traceDegFib B n, ((if μ = ν₁ then (1 : k) else 0) -
        (if μ = ν₂ then (1 : k) else 0)) = 0
      rw [Finset.sum_sub_distrib]
      by_cases hn : traceDeg B ν₁ = n
      · have hm₁ : ν₁ ∈ traceDegFib B n := (mem_traceDegFib B).mpr hn
        have hm₂ : ν₂ ∈ traceDegFib B n := (mem_traceDegFib B).mpr (hdeg_eq.symm.trans hn)
        rw [Finset.sum_eq_single ν₁ (fun μ _ h ↦ by simp [h]) (fun h ↦ absurd hm₁ h),
          Finset.sum_eq_single ν₂ (fun μ _ h ↦ by simp [h]) (fun h ↦ absurd hm₂ h)]
        simp
      · have hm₁ : ν₁ ∉ traceDegFib B n := fun h ↦ hn ((mem_traceDegFib B).mp h)
        have hm₂ : ν₂ ∉ traceDegFib B n := fun h ↦ hn (hdeg_eq.trans ((mem_traceDegFib B).mp h))
        rw [Finset.sum_eq_zero (fun μ hμ ↦ by simp [show μ ≠ ν₁ from fun h ↦ hm₁ (h ▸ hμ)]),
          Finset.sum_eq_zero (fun μ hμ ↦ by simp [show μ ≠ ν₂ from fun h ↦ hm₂ (h ▸ hμ)]), sub_self]
    have hcoeff := congrArg (fun s : FormalQSeries F M k ↦ s.coeff ν₁)
      (Ideal.mem_bot.mp (hbot ▸ hf_ker))
    change (if ν₁ = ν₁ then (1 : k) else 0) - (if ν₁ = ν₂ then (1 : k) else 0) = 0 at hcoeff
    simp [hν_ne] at hcoeff
  have hle_aug : RingHom.ker φ ≤ formalQSeriesAugIdeal M k := fun f hf ↦ by
    rw [formalQSeriesAugIdeal, RingHom.mem_ker]
    have h0 := congrArg (PowerSeries.coeff 0) (RingHom.mem_ker.mp hf)
    rw [toPowerSeriesHom_coeff, map_zero] at h0
    have hfib0 : traceDegFib B 0 = {PosSupport.zero M} := by
      ext ν; simp [mem_traceDegFib, traceDeg_eq_zero_iff]
    rwa [hfib0, Finset.sum_singleton] at h0
  have hlt_aug : RingHom.ker φ < formalQSeriesAugIdeal M k := by
    refine lt_of_le_of_ne hle_aug fun heq ↦ ?_
    have hx_mem : mono x ∈ formalQSeriesAugIdeal M k := by
      rw [formalQSeriesAugIdeal, RingHom.mem_ker]
      change (if PosSupport.zero M = x then (1 : k) else 0) = 0
      simp [hx0.symm]
    have hcoeff := congrArg (PowerSeries.coeff nx) (RingHom.mem_ker.mp (heq ▸ hx_mem))
    rw [toPowerSeriesHom_coeff, map_zero] at hcoeff
    have hmx : x ∈ traceDegFib B nx := (mem_traceDegFib B).mpr rfl
    dsimp only [mono] at hcoeff
    rw [Finset.sum_eq_single x (fun μ _ h ↦ by simp [h]) (fun h ↦ absurd hmx h)] at hcoeff
    simp at hcoeff
  have h01 : P₀ < P₁ := lt_of_le_of_ne bot_le fun h ↦
    hker_ne (congrArg PrimeSpectrum.asIdeal h.symm)
  let s : LTSeries (PrimeSpectrum (FormalQSeries F M k)) :=
    { length := 2
      toFun := ![P₀, P₁, P₂]
      step := fun i ↦ by fin_cases i; exact h01; exact hlt_aug }
  exact le_iSup (fun q : LTSeries (PrimeSpectrum (FormalQSeries F M k)) ↦
    (q.length : WithBot ℕ∞)) s

theorem exists_cusp_finite_orbit_equiv_C_pkSpace (P : PolarizationData F) (p : ℕ) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) (R : Type) [CommRing R] :
    ∃ (I : Type) (_ : Fintype I) (e : C_pkSpace p k 𝔫 R →ₗ[R] (I → R)),
      Function.Injective e := by
  have : Finite (AdelicCusp F 𝔫) := finite_adelicCusp P 𝔫
  let : Fintype (AdelicCusp F 𝔫) := Fintype.ofFinite _
  let e : C_pkSpace p k 𝔫 R →ₗ[R] (AdelicCusp F 𝔫 → R) :=
    { toFun := fun φ C ↦ φ.1 C.out
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨AdelicCusp F 𝔫, inferInstance, e, fun φ₁ φ₂ h ↦ Subtype.ext <| funext fun g ↦ ?_⟩
  obtain ⟨b, hb, u, hu, hg⟩ := Quotient.exact (Quotient.out_eq (mkAdelicCusp 𝔫 g))
  have hout : φ₁.1 (mkAdelicCusp 𝔫 g).out = φ₂.1 (mkAdelicCusp 𝔫 g).out :=
    congrFun h (mkAdelicCusp 𝔫 g)
  rw [hg, φ₁.2.2.1 _ u hu, φ₂.2.2.1 _ u hu, φ₁.2.2.2 _ b hb, φ₂.2.2.2 _ b hb, hout]

end Lib.HilbertModularForms.Geometry.Engine
