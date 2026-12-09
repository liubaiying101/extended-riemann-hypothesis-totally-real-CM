module

public import Lib.HilbertGalois.Carayol.CarayolPELDatum
public import Lib.HilbertGalois.Carayol.ImaginaryQuadSplit
import Lib.ClassField.Places.ProfiniteGalois
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Real-archimedean matrix splitting `B ⊗_ℚ ℝ ≃ ∏_τ M₂(ℂ)`

Constructs the `4g`-dimensional complex matrix space `carayolComplexMatrix F = InfinitePlace F → M₂(ℂ)`,
a CM-type embedding `cmEmbAt F d τ : E_d →+* ℂ` sending `√-d ↦ i √d` at each real place `τ` of `F`,
and explicit matrix splittings of `B = D ⊗_F E_d` at both the split place `τ₀` (where `carayolStar`
becomes `J₀⁻¹ Xᴴ J₀`) and every ramified place `τ ≠ τ₀` (where `carayolStar` becomes `Xᴴ`).
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Lib.HilbertModularForms
open scoped Quaternion Matrix NumberField

namespace Lib.HilbertGalois.Carayol

/-- Standard `4g`-dimensional complex matrix space `∏_{τ : InfinitePlace F} M₂(ℂ)` modeling
`B ⊗_ℚ ℝ`. -/
abbrev carayolComplexMatrix (F : Type) [Field F] [NumberField F] : Type :=
  InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ

/-- Standard `2 × 2` real symplectic matrix `J₀ = [[0, -1], [1, 0]]`. -/
def sympJ0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 0]

/-- Standard `2 × 2` complex symplectic matrix `J₀ = [[0, -1], [1, 0]]`. -/
def sympJ0C : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1; 1, 0]

section CMTypeEmbeddings

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Canonical complex embedding `E_d = F(√-d) →+* ℂ` extending `τ.embedding : F →+* ℂ` and mapping
`√-d` into the upper half-plane (`+i √d`). -/
def cmEmbAt (d : ℕ) [Fact (d % 4 = 3)] (τ : InfinitePlace F) : cmCompositum F d →+* ℂ :=
  letI : Algebra F ℂ := τ.embedding.toAlgebra
  let φ : cmCompositum F d →ₐ[F] ℂ := IsAlgClosed.lift
  if 0 < (φ (sqrtNegDGen F d)).im then φ.toRingHom else (starRingEnd ℂ).comp φ.toRingHom

/-- Matrix splitting `B → M₂(ℂ)` at the split real place `τ₀` induced by an `ℝ`-splitting
`e₀ : D_{τ₀} ≃ₐ[ℝ] M₂(ℝ)` and `cmEmbAt F d τ₀`. -/
def splitQuatToMat {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (x : carayolAlg D (cmCompositum F d)) : Matrix (Fin 2) (Fin 2) ℂ :=
  cmEmbAt F d τ₀ x.re • (e₀ 1).map (algebraMap ℝ ℂ) +
  cmEmbAt F d τ₀ x.imI • (e₀ ⟨0, 1, 0, 0⟩).map (algebraMap ℝ ℂ) +
  cmEmbAt F d τ₀ x.imJ • (e₀ ⟨0, 0, 1, 0⟩).map (algebraMap ℝ ℂ) +
  cmEmbAt F d τ₀ x.imK • (e₀ ⟨0, 0, 0, 1⟩).map (algebraMap ℝ ℂ)

/-- Explicit Hamilton matrix splitting `B → M₂(ℂ)` at a ramified real place `τ` (where
`τ(a) < 0` and `τ(b) < 0`), turning `carayolStar` into conjugate transpose `Xᴴ`. -/
def ramQuatToMat {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)] (τ : InfinitePlace F)
    (x : carayolAlg D (cmCompositum F d)) : Matrix (Fin 2) (Fin 2) ℂ :=
  let sa : ℂ := Real.sqrt (-realEmb τ D.a)
  let sb : ℂ := Real.sqrt (-realEmb τ D.b)
  let z₀ := cmEmbAt F d τ x.re
  let z₁ := cmEmbAt F d τ x.imI
  let z₂ := cmEmbAt F d τ x.imJ
  let z₃ := cmEmbAt F d τ x.imK
  !![z₀ + Complex.I * sa * z₁, sb * (z₂ + Complex.I * sa * z₃);
    -sb * (z₂ - Complex.I * sa * z₃), z₀ - Complex.I * sa * z₁]

/-- Combined archimedean matrix embedding `B → carayolComplexMatrix F`. -/
def carayolRealEmb {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (x : carayolAlg D (cmCompositum F d)) : carayolComplexMatrix F :=
  fun τ ↦ open scoped Classical in
    if τ = τ₀ then splitQuatToMat F d e₀ x else ramQuatToMat F d τ x

end CMTypeEmbeddings

section SplittingProperties

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- `carayolComplexMatrix F` has complex dimension `4g = carayolAbelianDim F`. -/
theorem carayolComplexMatrix_finrank_complex :
    Module.finrank ℂ (carayolComplexMatrix F) = carayolAbelianDim F := by
  let _ := ‹Algebra F New.Ω›
  have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank]
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, carayolAbelianDim]
  ring

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma complex_eq_pm_I_sqrt {z : ℂ} {d : ℕ} (hd : 0 < (d : ℝ)) (hz : z ^ 2 = -(d : ℂ)) :
    z = Complex.I * (Real.sqrt d : ℂ) ∨ z = -(Complex.I * (Real.sqrt d : ℂ)) := by
  have him : 2 * z.re * z.im = 0 := by
    have h := congrArg Complex.im hz
    simp only [sq, Complex.mul_im, Complex.neg_im, Complex.natCast_im, neg_zero] at h; linarith
  have hre : z.re ^ 2 - z.im ^ 2 = -(d : ℝ) := by
    have h := congrArg Complex.re hz
    simp only [sq, Complex.mul_re, Complex.neg_re, Complex.natCast_re] at h; linarith
  have hre0 : z.re = 0 := by
    rcases mul_eq_zero.mp him with h1 | h2
    · linarith
    · nlinarith [sq_nonneg z.re]
  have him_sq : z.im ^ 2 = (Real.sqrt d) ^ 2 := by
    rw [hre0, zero_pow two_ne_zero, zero_sub] at hre; rw [Real.sq_sqrt hd.le]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with h | h
  · exact Or.inl (Complex.ext (by simp [hre0]) (by simp [h]))
  · exact Or.inr (Complex.ext (by simp [hre0]) (by simp [h]))

private lemma cmEmbAt_base_and_gen (d : ℕ) [Fact (d % 4 = 3)] (τ : InfinitePlace F) :
    (∀ c : F, cmEmbAt F d τ (algebraMap F (cmCompositum F d) c) = (realEmb τ c : ℂ)) ∧
    cmEmbAt F d τ (sqrtNegDGen F d) = Complex.I * (Real.sqrt d : ℂ) := by
  dsimp only [cmEmbAt]
  let : Algebra F ℂ := τ.embedding.toAlgebra
  set φ : cmCompositum F d →ₐ[F] ℂ := IsAlgClosed.lift
  have hbase_φ (c : F) : φ (algebraMap F (cmCompositum F d) c) = (realEmb τ c : ℂ) := by
    rw [φ.commutes c]; change τ.embedding c = (realEmb τ c : ℂ); rw [realEmb, InfinitePlace.embedding_of_isReal_apply]
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := Fact.out (p := d % 4 = 3); omega)
  have hsq : (φ (sqrtNegDGen F d)) ^ 2 = -(d : ℂ) := by rw [← map_pow, sqrtNegDGen_sq, map_neg, map_natCast]
  rcases complex_eq_pm_I_sqrt hd hsq with hpm | hpm <;> split_ifs with hpos
  · exact ⟨hbase_φ, hpm⟩
  · exfalso; have h1 := congrArg Complex.im hpm; simp at h1; exact hpos (by rw [h1]; exact Real.sqrt_pos.mpr hd)
  · exfalso; have h1 := congrArg Complex.im hpm; simp at h1; linarith [Real.sqrt_pos.mpr hd]
  · refine ⟨fun c ↦ ?_, ?_⟩
    · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hbase_φ c, Complex.conj_ofReal]
    · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hpm]; simp [Complex.conj_ofReal]

/-- Exact specification of `cmEmbAt F d τ` on `F`, `√-d`, and `star`. -/
theorem cmEmbAt_spec (d : ℕ) [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    (τ : InfinitePlace F) :
    (∀ c : F, cmEmbAt F d τ (algebraMap F (cmCompositum F d) c) = (realEmb τ c : ℂ)) ∧
    cmEmbAt F d τ (sqrtNegDGen F d) = Complex.I * (Real.sqrt d : ℂ) ∧
    (∀ y : cmCompositum F d, cmEmbAt F d τ (star y) = star (cmEmbAt F d τ y)) :=
  ⟨(cmEmbAt_base_and_gen d τ).1, (cmEmbAt_base_and_gen d τ).2, fun y ↦ New.map_star_complex (cmEmbAt F d τ) y⟩

omit [NumberField F] [Algebra F New.Ω] in
private lemma splitQuat_basis_trace {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    (e₀ 1).trace = 2 ∧ (e₀ ⟨0, 1, 0, 0⟩).trace = 0 ∧
    (e₀ ⟨0, 0, 1, 0⟩).trace = 0 ∧ (e₀ ⟨0, 0, 0, 1⟩).trace = 0 := by
  have ha₀ : realEmb τ₀ D.a ≠ 0 := (map_ne_zero_iff _ (realEmb τ₀).injective).mpr D.ha
  have hb₀ : realEmb τ₀ D.b ≠ 0 := (map_ne_zero_iff _ (realEmb τ₀).injective).mpr D.hb
  have htr_zero (c : ℝ) (u v w : D.atInfPlace τ₀) (hc : c ≠ 0)
      (huv : u * v = c • w) (hvu : v * u = -(c • w)) : (e₀ w).trace = 0 := by
    have ht : c * (e₀ w).trace = -(c * (e₀ w).trace) := by
      calc c * (e₀ w).trace = (e₀ (c • w)).trace := by rw [map_smul, Matrix.trace_smul, smul_eq_mul]
        _ = (e₀ u * e₀ v).trace := by rw [← huv, map_mul]
        _ = (e₀ v * e₀ u).trace := Matrix.trace_mul_comm _ _
        _ = (-(e₀ (c • w))).trace := by rw [← map_neg, ← hvu, map_mul]
        _ = -(c * (e₀ w).trace) := by rw [Matrix.trace_neg, map_smul, Matrix.trace_smul, smul_eq_mul]
    exact (mul_eq_zero.mp (by linarith)).resolve_left hc
  refine ⟨by simp [Matrix.trace_one],
    htr_zero (realEmb τ₀ D.b) ⟨0, 0, 0, 1⟩ ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ hb₀ (by ext <;> simp) (by ext <;> simp),
    htr_zero (realEmb τ₀ D.a) ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 1⟩ ⟨0, 0, 1, 0⟩ ha₀ (by ext <;> simp) (by ext <;> simp),
    htr_zero 1 ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 1⟩ one_ne_zero (by ext <;> simp) (by ext <;> simp)⟩

private def splitRealToComplexMat {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    ℍ[ℂ, (realEmb τ₀ D.a : ℂ), (realEmb τ₀ D.b : ℂ)] →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  let φ : Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ := (algebraMap ℝ ℂ).mapMatrix
  let M₁ := φ (e₀ ⟨0, 1, 0, 0⟩); let M₂ := φ (e₀ ⟨0, 0, 1, 0⟩); let M₃ := φ (e₀ ⟨0, 0, 0, 1⟩)
  let a₀ : ℂ := (realEmb τ₀ D.a : ℂ); let b₀ : ℂ := (realEmb τ₀ D.b : ℂ)
  have hmul (p q r : D.atInfPlace τ₀) (c : ℝ) (h : p * q = c • r) : φ (e₀ p) * φ (e₀ q) = (c : ℂ) • φ (e₀ r) := by
    simpa [φ, map_mul, map_smul, RingHom.mapMatrix_apply, Matrix.map_smul] using congrArg (fun z ↦ φ (e₀ z)) h
  have h11 : M₁ * M₁ = a₀ • 1 := by simpa [a₀] using hmul _ _ 1 (realEmb τ₀ D.a) (by ext <;> simp)
  have h22 : M₂ * M₂ = b₀ • 1 := by simpa [b₀] using hmul _ _ 1 (realEmb τ₀ D.b) (by ext <;> simp)
  have h33 : M₃ * M₃ = (-a₀ * b₀) • 1 := by
    simpa [a₀, b₀, neg_mul] using hmul ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 1⟩ 1 (-realEmb τ₀ D.a * realEmb τ₀ D.b) (by ext <;> simp [neg_mul])
  have h12 : M₁ * M₂ = M₃ := by simpa using hmul _ _ ⟨0, 0, 0, 1⟩ 1 (by ext <;> simp)
  have h21 : M₂ * M₁ = -M₃ := by simpa [neg_one_smul] using hmul _ _ ⟨0, 0, 0, 1⟩ (-1) (by ext <;> simp)
  have h13 : M₁ * M₃ = a₀ • M₂ := by simpa [a₀] using hmul _ _ ⟨0, 0, 1, 0⟩ (realEmb τ₀ D.a) (by ext <;> simp)
  have h31 : M₃ * M₁ = -a₀ • M₂ := by simpa [a₀] using hmul _ _ ⟨0, 0, 1, 0⟩ (-realEmb τ₀ D.a) (by ext <;> simp)
  have h23 : M₂ * M₃ = -b₀ • M₁ := by simpa [b₀] using hmul _ _ ⟨0, 1, 0, 0⟩ (-realEmb τ₀ D.b) (by ext <;> simp)
  have h32 : M₃ * M₂ = b₀ • M₁ := by simpa [b₀] using hmul _ _ ⟨0, 1, 0, 0⟩ (realEmb τ₀ D.b) (by ext <;> simp)
  { toFun x := x.re • 1 + x.imI • M₁ + x.imJ • M₂ + x.imK • M₃
    map_one' := by simp
    map_mul' x y := by
      rcases x with ⟨x₀, x₁, x₂, x₃⟩; rcases y with ⟨y₀, y₁, y₂, y₃⟩
      have hre : (⟨x₀, x₁, x₂, x₃⟩ * ⟨y₀, y₁, y₂, y₃⟩ : ℍ[ℂ, a₀, b₀]).re = x₀ * y₀ + a₀ * x₁ * y₁ + b₀ * x₂ * y₂ - a₀ * b₀ * x₃ * y₃ := by simp
      have hi : (⟨x₀, x₁, x₂, x₃⟩ * ⟨y₀, y₁, y₂, y₃⟩ : ℍ[ℂ, a₀, b₀]).imI = x₀ * y₁ + x₁ * y₀ - b₀ * x₂ * y₃ + b₀ * x₃ * y₂ := by simp
      have hj : (⟨x₀, x₁, x₂, x₃⟩ * ⟨y₀, y₁, y₂, y₃⟩ : ℍ[ℂ, a₀, b₀]).imJ = x₀ * y₂ + a₀ * x₁ * y₃ + x₂ * y₀ - a₀ * x₃ * y₁ := by simp
      have hk : (⟨x₀, x₁, x₂, x₃⟩ * ⟨y₀, y₁, y₂, y₃⟩ : ℍ[ℂ, a₀, b₀]).imK = x₀ * y₃ + x₁ * y₂ - x₂ * y₁ + x₃ * y₀ := by simp
      simp only [hre, hi, hj, hk, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        h11, h22, h33, h12, h21, h13, h31, h23, h32, smul_neg, smul_smul, add_smul, sub_smul]; module
    map_zero' := by simp
    map_add' x y := by simp [add_smul]; module
    commutes' r := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal] }

/-- `splitQuatToMat` is a ring homomorphism sending reduced trace `quatTrd` to `Matrix.trace`. -/
theorem splitQuatToMat_hom_and_trace {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    splitQuatToMat F d e₀ 1 = 1 ∧
    (∀ x y, splitQuatToMat F d e₀ (x + y) = splitQuatToMat F d e₀ x + splitQuatToMat F d e₀ y) ∧
    (∀ x y, splitQuatToMat F d e₀ (x * y) = splitQuatToMat F d e₀ x * splitQuatToMat F d e₀ y) ∧
    (∀ x, (splitQuatToMat F d e₀ x).trace = cmEmbAt F d τ₀ (quatTrd x)) := by
  have hbase := (cmEmbAt_base_and_gen d τ₀).1
  let emb : carayolAlg D (cmCompositum F d) →+* ℍ[ℂ, (realEmb τ₀ D.a : ℂ), (realEmb τ₀ D.b : ℂ)] :=
    { toFun x := ⟨cmEmbAt F d τ₀ x.re, cmEmbAt F d τ₀ x.imI, cmEmbAt F d τ₀ x.imJ, cmEmbAt F d τ₀ x.imK⟩
      map_one' := by ext <;> simp
      map_mul' x y := by ext <;> simp [hbase D.a, hbase D.b]
      map_zero' := by ext <;> simp
      map_add' x y := by ext <;> simp }
  have hcomp (x) : splitQuatToMat F d e₀ x = splitRealToComplexMat e₀ (emb x) := by
    simp [splitQuatToMat, splitRealToComplexMat, emb, RingHom.mapMatrix_apply]
  have htr := splitQuat_basis_trace e₀
  have htrC (M : Matrix (Fin 2) (Fin 2) ℝ) : (M.map (algebraMap ℝ ℂ)).trace = (M.trace : ℂ) := by
    simp [Matrix.trace, Fin.sum_univ_two]
  refine ⟨by rw [hcomp, map_one, map_one], fun x y ↦ by simp only [hcomp, map_add],
    fun x y ↦ by simp only [hcomp, map_mul], fun x ↦ ?_⟩
  simp only [splitQuatToMat, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htrC,
    htr.1, htr.2.1, htr.2.2.1, htr.2.2.2, Complex.ofReal_ofNat, Complex.ofReal_zero,
    mul_zero, add_zero, quatTrd, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_ofNat]; ring

/-- At the split place `τ₀`, `splitQuatToMat` sends `carayolStar x` to `J₀⁻¹ Xᴴ J₀`. -/
theorem splitQuatToMat_star {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (x : carayolAlg D (cmCompositum F d)) :
    splitQuatToMat F d e₀ (carayolStar x) =
      (-sympJ0C) * (splitQuatToMat F d e₀ x)ᴴ * sympJ0C := by
  have hmat (M : Matrix (Fin 2) (Fin 2) ℝ) : (-sympJ0) * Mᵀ * sympJ0 = M.trace • 1 - M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sympJ0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.vecMul, dotProduct]
  have hmatC (M : Matrix (Fin 2) (Fin 2) ℝ) :
      (-sympJ0C) * (M.map (algebraMap ℝ ℂ))ᴴ * sympJ0C =
        (M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M).map (algebraMap ℝ ℂ) := by
    let φ : Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ := (algebraMap ℝ ℂ).mapMatrix
    have hJ : sympJ0C = φ sympJ0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [φ, sympJ0C, sympJ0]
    have hconj : (M.map (algebraMap ℝ ℂ))ᴴ = φ Mᵀ := by ext i j; simp [φ, Matrix.conjTranspose_apply]
    change (-sympJ0C) * (M.map (algebraMap ℝ ℂ))ᴴ * sympJ0C = φ (M.trace • 1 - M)
    rw [hJ, hconj, ← map_neg φ, ← map_mul φ, ← map_mul φ, hmat M]
  have htr := splitQuat_basis_trace e₀
  have h0 : (-sympJ0C) * ((e₀ 1).map (algebraMap ℝ ℂ))ᴴ * sympJ0C = (e₀ 1).map (algebraMap ℝ ℂ) := by
    rw [hmatC, htr.1, map_one, two_smul, add_sub_cancel_right]
  have hneg (q : D.atInfPlace τ₀) (hq : (e₀ q).trace = 0) :
      (-sympJ0C) * ((e₀ q).map (algebraMap ℝ ℂ))ᴴ * sympJ0C = -((e₀ q).map (algebraMap ℝ ℂ)) := by
    rw [hmatC, hq]; ext i j; simp
  have hstar := (cmEmbAt_spec d τ₀).2.2
  simp only [splitQuatToMat, carayolStar, map_neg, hstar, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h0,
    hneg _ htr.2.1, hneg _ htr.2.2.1, hneg _ htr.2.2.2, smul_neg, neg_smul]

/-- At a ramified place `τ`, `ramQuatToMat` is a ring homomorphism preserving reduced trace. -/
theorem ramQuatToMat_hom_and_trace {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    {τ : InfinitePlace F} (hram : ¬ D.IsSplitAtInfPlace τ) :
    ramQuatToMat F (D := D) d τ 1 = 1 ∧
    (∀ x y : carayolAlg D (cmCompositum F d),
      ramQuatToMat F d τ (x + y) = ramQuatToMat F d τ x + ramQuatToMat F d τ y) ∧
    (∀ x y : carayolAlg D (cmCompositum F d),
      ramQuatToMat F d τ (x * y) = ramQuatToMat F d τ x * ramQuatToMat F d τ y) ∧
    (∀ x : carayolAlg D (cmCompositum F d),
      (ramQuatToMat F d τ x).trace = cmEmbAt F d τ (quatTrd x)) := by
  obtain ⟨ha, hb⟩ := realEmb_a_b_neg_of_not_split hram
  have hsa2 : (Real.sqrt (-realEmb τ D.a) : ℂ) ^ 2 = -(realEmb τ D.a : ℂ) := by exact_mod_cast Real.sq_sqrt (neg_pos.mpr ha).le
  have hsb2 : (Real.sqrt (-realEmb τ D.b) : ℂ) ^ 2 = -(realEmb τ D.b : ℂ) := by exact_mod_cast Real.sq_sqrt (neg_pos.mpr hb).le
  have hbase := (cmEmbAt_base_and_gen d τ).1
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat],
    fun x y ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat] <;> ring,
    fun x y ↦ ?_, fun x ↦ by simp [ramQuatToMat, Matrix.trace, Fin.sum_univ_two, quatTrd, map_ofNat]; ring⟩
  rcases x with ⟨x₀, x₁, x₂, x₃⟩; rcases y with ⟨y₀, y₁, y₂, y₃⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [ramQuatToMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp [hbase D.a, hbase D.b]; ring_nf; simp only [Complex.I_sq, hsa2, hsb2]; ring

/-- At a ramified place `τ`, `ramQuatToMat` turns `carayolStar` into conjugate transpose `Xᴴ`. -/
theorem ramQuatToMat_star {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    {τ : InfinitePlace F} (hram : ¬ D.IsSplitAtInfPlace τ)
    (x : carayolAlg D (cmCompositum F d)) :
    ramQuatToMat F d τ (carayolStar x) = (ramQuatToMat F d τ x)ᴴ := by
  have _ := hram; have hstar := (cmEmbAt_spec d τ).2.2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ramQuatToMat, carayolStar, hstar, Matrix.conjTranspose_apply, Complex.star_def] <;> ring

private lemma splitQuatToMat_injective {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    Function.Injective (splitQuatToMat F d e₀) := by
  have h1re (i j : Fin 2) : ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j).re = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by fin_cases i <;> fin_cases j <;> simp
  have h1im (i j : Fin 2) : ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j).im = 0 := by fin_cases i <;> fin_cases j <;> simp
  have hbasis (r₀ r₁ r₂ r₃ : ℝ)
      (h : r₀ • e₀ 1 + r₁ • e₀ ⟨0, 1, 0, 0⟩ + r₂ • e₀ ⟨0, 0, 1, 0⟩ + r₃ • e₀ ⟨0, 0, 0, 1⟩ = 0) :
      r₀ = 0 ∧ r₁ = 0 ∧ r₂ = 0 ∧ r₃ = 0 := by
    have hq : (⟨r₀, r₁, r₂, r₃⟩ : D.atInfPlace τ₀) = 0 := e₀.injective <| by
      rw [map_zero]
      have hd : (⟨r₀, r₁, r₂, r₃⟩ : D.atInfPlace τ₀) = r₀ • 1 + r₁ • ⟨0, 1, 0, 0⟩ + r₂ • ⟨0, 0, 1, 0⟩ + r₃ • ⟨0, 0, 0, 1⟩ := by ext <;> simp
      rw [hd, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]; exact h
    exact ⟨congrArg QuaternionAlgebra.re hq, congrArg QuaternionAlgebra.imI hq,
      congrArg QuaternionAlgebra.imJ hq, congrArg QuaternionAlgebra.imK hq⟩
  intro x y hxy
  have hsub : splitQuatToMat F d e₀ (x - y) = 0 :=
    add_eq_right.mp ((by rw [← (splitQuatToMat_hom_and_trace d e₀).2.1, sub_add_cancel] :
      splitQuatToMat F d e₀ (x - y) + splitQuatToMat F d e₀ y = splitQuatToMat F d e₀ x).trans hxy)
  set z₀ := cmEmbAt F d τ₀ (x - y).re; set z₁ := cmEmbAt F d τ₀ (x - y).imI
  set z₂ := cmEmbAt F d τ₀ (x - y).imJ; set z₃ := cmEmbAt F d τ₀ (x - y).imK
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hbasis z₀.re z₁.re z₂.re z₃.re (by
    ext i j; simpa [splitQuatToMat, z₀, z₁, z₂, z₃, h1re, h1im] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M i j).re) hsub)
  obtain ⟨hi0, hi1, hi2, hi3⟩ := hbasis z₀.im z₁.im z₂.im z₃.im (by
    ext i j; simpa [splitQuatToMat, z₀, z₁, z₂, z₃, h1re, h1im] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M i j).im) hsub)
  have hinj := (cmEmbAt F d τ₀).injective
  exact QuaternionAlgebra.ext
    (sub_eq_zero.mp (hinj (by simpa [z₀, map_sub] using (Complex.ext hr0 hi0 : z₀ = 0))))
    (sub_eq_zero.mp (hinj (by simpa [z₁, map_sub] using (Complex.ext hr1 hi1 : z₁ = 0))))
    (sub_eq_zero.mp (hinj (by simpa [z₂, map_sub] using (Complex.ext hr2 hi2 : z₂ = 0))))
    (sub_eq_zero.mp (hinj (by simpa [z₃, map_sub] using (Complex.ext hr3 hi3 : z₃ = 0))))

/-- `carayolRealEmb` is injective and recovers `Algebra.trace ℚ E_d (quatTrd x)` as
`2 ∑_τ Re(trace(carayolRealEmb x τ))`. -/
theorem carayolRealEmb_injective_and_trace {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    Function.Injective (carayolRealEmb F d e₀) ∧
    ∀ x : carayolAlg D (cmCompositum F d),
      (Algebra.trace ℚ (cmCompositum F d) (quatTrd x) : ℝ) =
        2 * ∑ τ : InfinitePlace F, (carayolRealEmb F d e₀ x τ).trace.re := by
  classical
  refine ⟨fun x y hxy ↦ splitQuatToMat_injective d e₀ (by simpa [carayolRealEmb] using congrFun hxy τ₀), fun x ↦ ?_⟩
  let E := cmCompositum F d
  have htr_eq (τ : InfinitePlace F) : (carayolRealEmb F d e₀ x τ).trace = cmEmbAt F d τ (quatTrd x) := by
    by_cases hτ : τ = τ₀
    · subst hτ; simpa [carayolRealEmb] using (splitQuatToMat_hom_and_trace d e₀).2.2.2 x
    · simpa [carayolRealEmb, hτ] using (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.2.2 x
  simp_rw [htr_eq]
  have hsum_emb : ((Algebra.trace ℚ E (quatTrd x) : ℚ) : ℝ) = ∑ φ : E →+* ℂ, (φ (quatTrd x)).re := by
    have h := congrArg Complex.re (_root_.trace_eq_sum_embeddings ℂ (K := ℚ) (L := E) (x := quatTrd x))
    rw [Complex.re_sum] at h
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom E ℂ) (fun φ ↦ (φ (quatTrd x)).re) (fun σ ↦ (σ (quatTrd x)).re) (fun _ ↦ rfl)]
    simpa using h
  let proj : (E →+* ℂ) → InfinitePlace F := fun φ ↦ InfinitePlace.mk (φ.comp (algebraMap F E))
  have hfib (τ : InfinitePlace F) :
      ∑ φ ∈ Finset.univ.filter (fun φ : E →+* ℂ ↦ proj φ = τ), (φ (quatTrd x)).re = 2 * (cmEmbAt F d τ (quatTrd x)).re := by
    let φ₁ : E →+* ℂ := cmEmbAt F d τ; let φ₂ : E →+* ℂ := (starRingEnd ℂ).comp (cmEmbAt F d τ)
    have hspec := cmEmbAt_base_and_gen d τ
    have hproj1 : proj φ₁ = τ := by
      change InfinitePlace.mk (φ₁.comp (algebraMap F E)) = τ; rw [← InfinitePlace.mk_embedding τ]; congr 1; ext1 c
      simpa [φ₁, realEmb, InfinitePlace.embedding_of_isReal_apply] using hspec.1 c
    have hproj2 : proj φ₂ = τ := by
      change InfinitePlace.mk (φ₂.comp (algebraMap F E)) = τ; rw [← InfinitePlace.mk_embedding τ]; congr 1; ext1 c
      dsimp only [φ₂]; rw [RingHom.comp_apply, RingHom.comp_apply, hspec.1 c, Complex.conj_ofReal,
        realEmb, InfinitePlace.embedding_of_isReal_apply]
    have hne : φ₁ ≠ φ₂ := fun h ↦ by
      have hv := congrArg (fun f : E →+* ℂ ↦ (f (sqrtNegDGen F d)).im) h
      have hd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := Fact.out (p := d % 4 = 3); omega))
      simp [φ₁, φ₂, hspec.2] at hv; linarith
    have hmem (φ : E →+* ℂ) (hφ : proj φ = τ) : φ = φ₁ ∨ φ = φ₂ := by
      dsimp only [proj] at hφ
      have hbase (c : F) : φ (algebraMap F E c) = (realEmb τ c : ℂ) := by
        rcases InfinitePlace.embedding_mk_eq (φ.comp (algebraMap F E)) with hm | hm
        · have hc := congrFun (congrArg DFunLike.coe hm) c; rw [hφ] at hc
          simpa [realEmb, InfinitePlace.embedding_of_isReal_apply] using hc.symm
        · have hc := congrFun (congrArg DFunLike.coe hm) c; rw [hφ] at hc
          have hc' : (starRingEnd ℂ) (φ (algebraMap F E c)) = (realEmb τ c : ℂ) := by
            simpa [ComplexEmbedding.conjugate_coe_eq, realEmb, InfinitePlace.embedding_of_isReal_apply] using hc.symm
          simpa [Complex.conj_ofReal] using congrArg (starRingEnd ℂ) hc'
      have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := Fact.out (p := d % 4 = 3); omega)
      have hsq : (φ (sqrtNegDGen F d)) ^ 2 = -(d : ℂ) := by rw [← map_pow, sqrtNegDGen_sq, map_neg, map_natCast]
      have heq_of (ψ : E →+* ℂ) (hψ1 : ∀ c : F, ψ (algebraMap F E c) = (realEmb τ c : ℂ))
          (hψ2 : ψ (sqrtNegDGen F d) = φ (sqrtNegDGen F d)) : φ = ψ := by
        ext y
        let S : IntermediateField F New.Ω :=
          { carrier := {z | ∃ hz : z ∈ E, φ ⟨z, hz⟩ = ψ ⟨z, hz⟩}
            add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦ ⟨E.add_mem ha1 hb1, by change φ (⟨_, ha1⟩ + ⟨_, hb1⟩) = ψ (⟨_, ha1⟩ + ⟨_, hb1⟩); rw [map_add, map_add, ha2, hb2]⟩
            zero_mem' := ⟨E.zero_mem, by change φ 0 = ψ 0; rw [map_zero, map_zero]⟩
            mul_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦ ⟨E.mul_mem ha1 hb1, by change φ (⟨_, ha1⟩ * ⟨_, hb1⟩) = ψ (⟨_, ha1⟩ * ⟨_, hb1⟩); rw [map_mul, map_mul, ha2, hb2]⟩
            one_mem' := ⟨E.one_mem, by change φ 1 = ψ 1; rw [map_one, map_one]⟩
            inv_mem' := fun _ ⟨ha1, ha2⟩ ↦ ⟨E.inv_mem ha1, by change φ ⟨_, ha1⟩⁻¹ = ψ ⟨_, ha1⟩⁻¹; rw [map_inv₀, map_inv₀, ha2]⟩
            algebraMap_mem' := fun c ↦ ⟨(algebraMap F E c).2, by change φ (algebraMap F E c) = ψ (algebraMap F E c); rw [hbase c, hψ1 c]⟩ }
        have hadj : IntermediateField.adjoin F {sqrtNegDOmega d} ≤ S :=
          IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by rw [Set.mem_singleton_iff] at hz; subst hz; exact ⟨(sqrtNegDGen F d).2, hψ2.symm⟩
        exact (hadj y.2).2
      rcases complex_eq_pm_I_sqrt hd hsq with hg | hg
      · exact Or.inl (heq_of φ₁ hspec.1 (by rw [hg, hspec.2]))
      · exact Or.inr (heq_of φ₂ (fun c ↦ by dsimp only [φ₂]; rw [RingHom.comp_apply, hspec.1 c, Complex.conj_ofReal])
          (by dsimp only [φ₂]; rw [RingHom.comp_apply, hspec.2, hg]; simp [Complex.conj_ofReal]))
    have hfilt : Finset.univ.filter (fun φ : E →+* ℂ ↦ proj φ = τ) = {φ₁, φ₂} := by
      ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hmem φ, fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
    rw [hfilt, Finset.sum_pair hne]; simp [φ₁, φ₂]; ring
  rw [hsum_emb, ← Finset.sum_fiberwise Finset.univ proj (fun φ ↦ (φ (quatTrd x)).re)]; simp_rw [hfib, ← Finset.mul_sum]

end SplittingProperties

end Lib.HilbertGalois.Carayol
