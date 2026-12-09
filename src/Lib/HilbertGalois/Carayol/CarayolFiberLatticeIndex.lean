module

public import Lib.HilbertGalois.Carayol.CarayolQuatActionProps
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.FieldTheory.Galois.Complex

/-!
# Carayol fiber lattice index `L.relIndex (L.comap (1 - 2 β · γ))`

Proves the Carayol quaternionic analogue of `New.Variety.relIndex_comap_one_sub_two_smul` on any
full-rank signed-frame period lattice `L = carayolBetaPeriodLattice 𝒪 d α Q b f z ⊆ ℂ^{4g}`:
1. `splitQuatToMat_det`, `ramQuatToMat_det`, `embQuatToMat_det`: determinants equal `quatNrd`.
2. `carayolQuatActionHom_det_mul_conj`: `|det_ℂ(carayolQuatActionHom ... x)|^2` equals
   `∏ σ : E_d →+* ℂ, (σ (quatNrd x)) ^ 2`.
3. `carayol_relIndex_comap_one_sub_two_smul` and `carayol_relIndex_comap_one_sub_two_smul_quat`:
   `1 - (2 β) • q` preserves `L`, is invertible, and has odd positive lattice index
   `∏ σ : E_d →+* ℂ, (σ (quatNrd (1 - 2 β q))) ^ 2`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule Lib.HilbertModularForms
open scoped Quaternion Matrix NumberField

namespace Lib.HilbertGalois.Carayol

section QuatDet

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma splitQuatToMat_smul (d : ℕ) [Fact (d % 4 = 3)] {D : QuatAlg F}
    {τ₀ : InfinitePlace F} (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (c : cmCompositum F d) (y : carayolAlg D (cmCompositum F d)) :
    splitQuatToMat F d e₀ (c • y) = cmEmbAt F d τ₀ c • splitQuatToMat F d e₀ y := by
  let _ := ‹Algebra F New.Ω›; rcases y with ⟨_, _, _, _⟩
  simp only [splitQuatToMat, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul, map_mul, ← smul_smul]; module

/-- Determinant of `splitQuatToMat F d e₀ x` equals `cmEmbAt F d τ₀ (quatNrd x)`. -/
theorem splitQuatToMat_det {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (x : carayolAlg D (cmCompositum F d)) :
    (splitQuatToMat F d e₀ x).det = cmEmbAt F d τ₀ (quatNrd x) := by
  let _ := ‹Algebra F New.Ω›; have hhom := splitQuatToMat_hom_and_trace d e₀
  let M := splitQuatToMat F d e₀ x
  have hquat_sq : x * x + quatNrd x • (1 : carayolAlg D (cmCompositum F d)) = quatTrd x • x := by
    rcases x with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatTrd, quatNrd, smul_eq_mul] <;> ring
  have hM_alg : M * M + cmEmbAt F d τ₀ (quatNrd x) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = M.trace • M := by
    have h0 := congrArg (splitQuatToMat F d e₀) hquat_sq
    rwa [hhom.2.1, hhom.2.2.1, splitQuatToMat_smul, splitQuatToMat_smul, hhom.1, ← hhom.2.2.2 x] at h0
  have hM_ch : M * M + M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) = M.trace • M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0) (hM_ch.trans hM_alg.symm)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
  exact add_left_cancel h00

/-- Determinant of `ramQuatToMat F d τ x` at a ramified place `τ` equals `cmEmbAt F d τ (quatNrd x)`. -/
theorem ramQuatToMat_det {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {τ : InfinitePlace F} (hram : ¬ D.IsSplitAtInfPlace τ)
    (x : carayolAlg D (cmCompositum F d)) :
    (ramQuatToMat F d τ x).det = cmEmbAt F d τ (quatNrd x) := by
  obtain ⟨ha, hb⟩ := realEmb_a_b_neg_of_not_split hram
  have hsa2 : (Real.sqrt (-realEmb τ D.a) : ℂ) ^ 2 = -(realEmb τ D.a : ℂ) := by exact_mod_cast Real.sq_sqrt (neg_pos.mpr ha).le
  have hsb2 : (Real.sqrt (-realEmb τ D.b) : ℂ) ^ 2 = -(realEmb τ D.b : ℂ) := by exact_mod_cast Real.sq_sqrt (neg_pos.mpr hb).le
  have hbase := (cmEmbAt_spec (F := F) d τ).1; dsimp only [quatNrd, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  simp only [ramQuatToMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
    QuaternionAlgebra.imK_star, map_sub, map_add, map_mul, map_neg, map_zero, hbase D.a, hbase D.b]
  ring_nf; simp only [Complex.I_sq, hsa2, hsb2]; ring

/-- `2 × 2` complex matrix splitting of `B = D ⊗_F E_d` at an embedding `σ : E_d →+* ℂ`. -/
def embQuatToMat {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    (σ : cmCompositum F d →+* ℂ) : carayolAlg D (cmCompositum F d) →+* Matrix (Fin 2) (Fin 2) ℂ :=
  (quatComplexSplit (σ (algebraMap F (cmCompositum F d) D.a)) (σ (algebraMap F (cmCompositum F d) D.b))
    ((map_ne_zero_iff _ σ.injective).mpr ((map_ne_zero_iff _ (algebraMap F _).injective).mpr D.ha))
    ((map_ne_zero_iff _ σ.injective).mpr ((map_ne_zero_iff _ (algebraMap F _).injective).mpr D.hb))).toRingHom.comp
    (quatMap σ)

omit [IsTotallyReal F] in
/-- Determinant of `embQuatToMat d σ x` equals `σ (quatNrd x)`. -/
theorem embQuatToMat_det {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    (σ : cmCompositum F d →+* ℂ) (x : carayolAlg D (cmCompositum F d)) :
    (embQuatToMat d σ x).det = σ (quatNrd x) := by
  dsimp only [embQuatToMat, RingHom.coe_comp, Function.comp_apply, AlgEquiv.toRingHom_toAlgHom,
    AlgEquiv.coe_toAlgHom, quatComplexSplit, AlgEquiv.coe_mk, RingEquiv.coe_mk, Equiv.coe_fn_mk,
    quatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  set s := (IsAlgClosed.exists_pow_nat_eq (σ (algebraMap F (cmCompositum F d) D.a)) two_pos).choose
  have hs2 : s ^ 2 = σ (algebraMap F (cmCompositum F d) D.a) := (IsAlgClosed.exists_pow_nat_eq _ two_pos).choose_spec
  rcases x with ⟨x₀, x₁, x₂, x₃⟩; dsimp only [quatNrd, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  simp only [Matrix.det_fin_two, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, map_sub, map_add, map_mul, map_neg, map_zero]
  calc (σ x₀ + s * σ x₁) * (σ x₀ - s * σ x₁) - σ (algebraMap F _ D.b) * (σ x₂ + s * σ x₃) * (σ x₂ - s * σ x₃)
      = σ x₀ ^ 2 - s ^ 2 * σ x₁ ^ 2 - σ (algebraMap F _ D.b) * (σ x₂ ^ 2 - s ^ 2 * σ x₃ ^ 2) := by ring
    _ = _ := by rw [hs2]; ring

end QuatDet

section ActionDeterminant

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private def colSplitEquiv : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ) where
  toFun W := (fun i ↦ W i 0, fun i ↦ W i 1)
  invFun p i j := if j = 0 then p.1 i else p.2 i
  left_inv W := by ext i j; fin_cases j <;> rfl
  right_inv p := by ext i <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def quatActionBlock {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (x : carayolAlg D (cmCompositum F d)) (τ : InfinitePlace F) :
    (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → Fin 2 → ℂ) :=
  open scoped Classical in
  (colSplitEquiv.symm : _ →ₗ[ℂ] _) ∘ₗ
    (if τ = τ₀ then LinearMap.prodMap (splitQuatToMat F d e₀ x).toLin' ((splitQuatToMat F d e₀ x).map star).toLin'
    else LinearMap.prodMap ((ramQuatToMat F d τ x).map star).toLin' ((ramQuatToMat F d τ x).map star).toLin') ∘ₗ
    (colSplitEquiv.symm.symm : _ →ₗ[ℂ] _)

private lemma carayolQuatActionHom_apply_eq_block {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (z : UpperHalfPlane) (x : carayolAlg D (cmCompositum F d))
    (u : carayolTangentSpace F) (τ : InfinitePlace F) :
    (carayolQuatActionHom hindef d e₀ z x u) τ = quatActionBlock d e₀ x τ (u τ) := by
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1; have hsgn_neg : ¬ (0 < (-1 : ℝ)) := by norm_num
  open scoped Classical in by_cases hτ : τ = τ₀
  · subst hτ
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i' j' ↦ if j' = 0 then u τ i' 0 else star (u τ i' 1)
    have hmul : splitQuatToMat F d e₀ x * (A * uhpDiagMatrixInv z) * uhpDiagMatrix z = splitQuatToMat F d e₀ x * A := by
      rw [mul_assoc, mul_assoc, (uhpDiagMatrix_spec z).2.2, mul_one]
    ext i j; change carayolTangentMap τ sgn z (fun τ' ↦ carayolRealEmb F d e₀ x τ' *
      carayolTangentInvMap τ sgn z (fun τ'' ↦ Matrix.of (u τ'')) τ') τ i j = _
    simp only [carayolTangentMap, ↓reduceIte, splitTangentFun, sgn, hsgn_neg, carayolTangentInvMap, splitTangentInv, carayolRealEmb]
    change (if j = 0 then (splitQuatToMat F d e₀ x * (A * uhpDiagMatrixInv z) * uhpDiagMatrix z) i 0
      else star ((splitQuatToMat F d e₀ x * (A * uhpDiagMatrixInv z) * uhpDiagMatrix z) i 1)) = _
    rw [hmul]; fin_cases i <;> fin_cases j <;> simp [A, quatActionBlock, colSplitEquiv, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; change carayolTangentMap τ₀ sgn z (fun τ' ↦ carayolRealEmb F d e₀ x τ' *
      carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (u τ'')) τ') τ i j = _
    simp only [carayolTangentMap, sgn, hτ, ↓reduceIte, hsgn_neg, carayolTangentInvMap, carayolRealEmb]
    change star ((ramQuatToMat F d τ x * Matrix.of (fun i j ↦ star (u τ i j))) i j) = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [Matrix.of_apply, star_add, star_mul', star_star]
    fin_cases i <;> fin_cases j <;> simp [quatActionBlock, hτ, colSplitEquiv]

private lemma det_map_star (M : Matrix (Fin 2) (Fin 2) ℂ) : (M.map star).det = star M.det := by
  simp [Matrix.det_fin_two]

/-- Complex determinant of `carayolQuatActionHom hindef d e₀ z x` on `carayolTangentSpace F`. -/
theorem carayolQuatActionHom_det {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (z : UpperHalfPlane) (x : carayolAlg D (cmCompositum F d)) :
    LinearMap.det (carayolQuatActionHom hindef d e₀ z x).toLinearMap =
      cmEmbAt F d τ₀ (quatNrd x) * star (cmEmbAt F d τ₀ (quatNrd x)) *
        ∏ τ ∈ Finset.univ.erase τ₀, (star (cmEmbAt F d τ (quatNrd x))) ^ 2 := by
  have hpi : (carayolQuatActionHom hindef d e₀ z x).toLinearMap =
      LinearMap.pi fun τ : InfinitePlace F ↦ (quatActionBlock d e₀ x τ).comp (LinearMap.proj τ) :=
    LinearMap.ext fun u ↦ funext fun τ ↦ by ext i j; exact congrFun (congrFun (carayolQuatActionHom_apply_eq_block hindef d e₀ z x u τ) i) j
  rw [hpi, LinearMap.det_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
  have hblock0 : LinearMap.det (quatActionBlock d e₀ x τ₀) = cmEmbAt F d τ₀ (quatNrd x) * star (cmEmbAt F d τ₀ (quatNrd x)) := by
    open scoped Classical in simp only [quatActionBlock, ↓reduceIte, LinearMap.det_conj,
      LinearMap.det_prodMap, LinearMap.det_toLin', det_map_star, splitQuatToMat_det]
  have hblock_ram : ∀ τ ∈ Finset.univ.erase τ₀, LinearMap.det (quatActionBlock d e₀ x τ) = (star (cmEmbAt F d τ (quatNrd x))) ^ 2 := fun τ hτ ↦ by
    have hne : τ ≠ τ₀ := (Finset.mem_erase.mp hτ).1
    open scoped Classical in simp only [quatActionBlock, hne, ↓reduceIte, LinearMap.det_conj,
      LinearMap.det_prodMap, LinearMap.det_toLin', det_map_star, ramQuatToMat_det d (hindef.2 τ hne), sq]
  rw [hblock0, Finset.prod_congr rfl hblock_ram]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma complex_eq_pm_I_sqrt_aux {z : ℂ} {d : ℕ} (hd : 0 < (d : ℝ)) (hz : z ^ 2 = -(d : ℂ)) :
    z = Complex.I * (Real.sqrt d : ℂ) ∨ z = -(Complex.I * (Real.sqrt d : ℂ)) := by
  have him : 2 * z.re * z.im = 0 := by have h := congrArg Complex.im hz; simp only [sq, Complex.mul_im, Complex.neg_im, Complex.natCast_im, neg_zero] at h; linarith
  have hre : z.re ^ 2 - z.im ^ 2 = -(d : ℝ) := by have h := congrArg Complex.re hz; simp only [sq, Complex.mul_re, Complex.neg_re, Complex.natCast_re] at h; linarith
  have hre0 : z.re = 0 := by rcases mul_eq_zero.mp him with h1 | h2; linarith; nlinarith [sq_nonneg z.re]
  have him_sq : z.im ^ 2 = (Real.sqrt d) ^ 2 := by rw [hre0, zero_pow two_ne_zero, zero_sub] at hre; rw [Real.sq_sqrt hd.le]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with h | h <;> [exact Or.inl (Complex.ext (by simp [hre0]) (by simp [h])); exact Or.inr (Complex.ext (by simp [hre0]) (by simp [h]))]

/-- Any `σ : cmCompositum F d →+* ℂ` equals `cmEmbAt F d τ` or `star (cmEmbAt F d τ)`. -/
theorem cmEmb_eq_cmEmbAt_or_star (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (σ : cmCompositum F d →+* ℂ) :
    let τ := InfinitePlace.mk (σ.comp (algebraMap F (cmCompositum F d)))
    σ = cmEmbAt F d τ ∨ σ = (starRingEnd ℂ).comp (cmEmbAt F d τ) := by
  intro τ; let E := cmCompositum F d; have hspec := cmEmbAt_spec (F := F) d τ
  have hbase (c : F) : σ (algebraMap F E c) = (realEmb τ c : ℂ) := by
    rcases InfinitePlace.embedding_mk_eq (σ.comp (algebraMap F E)) with hm | hm
    · simpa [realEmb, InfinitePlace.embedding_of_isReal_apply] using (congrFun (congrArg DFunLike.coe hm) c).symm
    · have hc' : (starRingEnd ℂ) (σ (algebraMap F E c)) = (realEmb τ c : ℂ) := by
        simpa [ComplexEmbedding.conjugate_coe_eq, realEmb, InfinitePlace.embedding_of_isReal_apply] using (congrFun (congrArg DFunLike.coe hm) c).symm
      simpa [Complex.conj_ofReal] using congrArg (starRingEnd ℂ) hc'
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := Fact.out (p := d % 4 = 3); omega))
  have hsq : (σ (sqrtNegDGen F d)) ^ 2 = -(d : ℂ) := by rw [← map_pow, sqrtNegDGen_sq, map_neg, map_natCast]
  have heq_of (ψ : E →+* ℂ) (hψ1 : ∀ c : F, ψ (algebraMap F E c) = (realEmb τ c : ℂ)) (hψ2 : ψ (sqrtNegDGen F d) = σ (sqrtNegDGen F d)) : σ = ψ := by
    ext y
    let S : IntermediateField F New.Ω :=
      { carrier := {z | ∃ hz : z ∈ E, σ ⟨z, hz⟩ = ψ ⟨z, hz⟩}
        add_mem' := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ↦ ⟨E.add_mem a1 b1, by change σ (⟨_, a1⟩ + ⟨_, b1⟩) = ψ (⟨_, a1⟩ + ⟨_, b1⟩); rw [map_add, map_add, a2, b2]⟩
        zero_mem' := ⟨E.zero_mem, by change σ 0 = ψ 0; rw [map_zero, map_zero]⟩
        mul_mem' := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ↦ ⟨E.mul_mem a1 b1, by change σ (⟨_, a1⟩ * ⟨_, b1⟩) = ψ (⟨_, a1⟩ * ⟨_, b1⟩); rw [map_mul, map_mul, a2, b2]⟩
        one_mem' := ⟨E.one_mem, by change σ 1 = ψ 1; rw [map_one, map_one]⟩
        inv_mem' := fun _ ⟨a1, a2⟩ ↦ ⟨E.inv_mem a1, by change σ ⟨_, a1⟩⁻¹ = ψ ⟨_, a1⟩⁻¹; rw [map_inv₀, map_inv₀, a2]⟩
        algebraMap_mem' := fun c ↦ ⟨(algebraMap F E c).2, by change σ (algebraMap F E c) = ψ (algebraMap F E c); rw [hbase c, hψ1 c]⟩ }
    exact ((IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
      rw [Set.mem_singleton_iff] at hz; subst hz; exact show ∃ hz : _ ∈ E, _ from ⟨(sqrtNegDGen F d).2, hψ2.symm⟩) y.2 : y.1 ∈ S).2
  rcases complex_eq_pm_I_sqrt_aux hd hsq with hg | hg
  · exact Or.inl (heq_of _ hspec.1 (by rw [hg, hspec.2.1]))
  · have hc (c : F) : cmEmbAt F d τ (algebraMap F E c) = (realEmb τ c : ℂ) := hspec.1 c
    exact Or.inr (heq_of _ (fun c ↦ by simp only [RingHom.comp_apply, hc c, Complex.conj_ofReal])
      (by simp only [RingHom.comp_apply, hspec.2.1, hg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]))

/-- Product over all `σ : E_d →+* ℂ` splits into pairs `{cmEmbAt τ, star (cmEmbAt τ)}` over `τ`. -/
theorem prod_cmEmbeddings_eq_prod_infPlaces {M : Type*} [CommMonoid M] (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (g : (cmCompositum F d →+* ℂ) → M) :
    ∏ σ : cmCompositum F d →+* ℂ, g σ =
      ∏ τ : InfinitePlace F, g (cmEmbAt F d τ) * g ((starRingEnd ℂ).comp (cmEmbAt F d τ)) := by
  classical
  let E := cmCompositum F d; let proj : (E →+* ℂ) → InfinitePlace F := fun σ ↦ InfinitePlace.mk (σ.comp (algebraMap F E))
  rw [← Finset.prod_fiberwise Finset.univ proj g]; refine Finset.prod_congr rfl fun τ _ ↦ ?_
  let φ₁ := cmEmbAt F d τ; let φ₂ := (starRingEnd ℂ).comp (cmEmbAt F d τ); have hspec := cmEmbAt_spec (F := F) d τ
  have hproj1 : proj φ₁ = τ := by
    change InfinitePlace.mk (φ₁.comp (algebraMap F E)) = τ; rw [← InfinitePlace.mk_embedding τ]; congr 1; ext1 c
    simpa [φ₁, realEmb, InfinitePlace.embedding_of_isReal_apply] using hspec.1 c
  have hproj2 : proj φ₂ = τ := by
    change InfinitePlace.mk (φ₂.comp (algebraMap F E)) = τ; rw [← InfinitePlace.mk_embedding τ]; congr 1; ext1 c
    have h1 := hspec.1 c; change (starRingEnd ℂ) (φ₁ (algebraMap F E c)) = τ.embedding c
    rw [h1, Complex.conj_ofReal]; simp [realEmb, InfinitePlace.embedding_of_isReal_apply]
  have hne : φ₁ ≠ φ₂ := fun h ↦ by
    have hv := congrArg (fun f : E →+* ℂ ↦ (f (sqrtNegDGen F d)).im) h
    have hd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := Fact.out (p := d % 4 = 3); omega)))
    simp [φ₁, φ₂, hspec.2.1] at hv; linarith
  have hfilt : Finset.univ.filter (fun σ : E →+* ℂ ↦ proj σ = τ) = {φ₁, φ₂} := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ by subst h; exact cmEmb_eq_cmEmbAt_or_star d σ, fun h ↦ h.elim (· ▸ hproj1) (· ▸ hproj2)⟩
  rw [hfilt, Finset.prod_pair hne]

/-- `|det_ℂ(carayolQuatActionHom hindef d e₀ z x)|^2 = ∏ σ : E_d →+* ℂ, (σ (quatNrd x)) ^ 2`. -/
theorem carayolQuatActionHom_det_mul_conj {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (z : UpperHalfPlane) (x : carayolAlg D (cmCompositum F d)) :
    let F_x := (carayolQuatActionHom hindef d e₀ z x).toLinearMap
    F_x.det * star F_x.det = ∏ σ : cmCompositum F d →+* ℂ, (σ (quatNrd x)) ^ 2 := by
  intro F_x; rw [carayolQuatActionHom_det]; simp only [star_mul', star_prod, star_pow, star_star]
  rw [prod_cmEmbeddings_eq_prod_infPlaces d fun σ ↦ (σ (quatNrd x)) ^ 2, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
  have hram : (∏ τ ∈ Finset.univ.erase τ₀, star (cmEmbAt F d τ (quatNrd x)) ^ 2) *
      ∏ τ ∈ Finset.univ.erase τ₀, cmEmbAt F d τ (quatNrd x) ^ 2 =
      ∏ τ ∈ Finset.univ.erase τ₀, cmEmbAt F d τ (quatNrd x) ^ 2 * star (cmEmbAt F d τ (quatNrd x)) ^ 2 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _
  calc (cmEmbAt F d τ₀ (quatNrd x) * star (cmEmbAt F d τ₀ (quatNrd x)) * ∏ τ ∈ Finset.univ.erase τ₀, star (cmEmbAt F d τ (quatNrd x)) ^ 2) *
      (star (cmEmbAt F d τ₀ (quatNrd x)) * cmEmbAt F d τ₀ (quatNrd x) * ∏ τ ∈ Finset.univ.erase τ₀, cmEmbAt F d τ (quatNrd x) ^ 2)
      = (cmEmbAt F d τ₀ (quatNrd x) ^ 2 * star (cmEmbAt F d τ₀ (quatNrd x)) ^ 2) *
          ((∏ τ ∈ Finset.univ.erase τ₀, star (cmEmbAt F d τ (quatNrd x)) ^ 2) * ∏ τ ∈ Finset.univ.erase τ₀, cmEmbAt F d τ (quatNrd x) ^ 2) := by ring
    _ = _ := by rw [hram]; rfl

end ActionDeterminant

section LatticeIndex

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Carayol analogue of `New.Variety.relIndex_comap_one_sub_two_smul`**:
`1 - (2 β) • q` preserves `L = carayolBetaPeriodLattice 𝒪 d α Q b f z`, is invertible, and has
odd positive lattice index `∏ σ : E_d →+* ℂ, (σ (quatNrd (1 - 2 β q))) ^ 2`. -/
theorem carayol_relIndex_comap_one_sub_two_smul {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane)
    (β : 𝓞 (cmCompositum F d)) (q : carayolAlg D (cmCompositum F d))
    (hq : ∀ a ∈ carayolSelfDualFrameLat 𝒪 d α Q b f.x,
      ((β : cmCompositum F d) • q) * a ∈ carayolSelfDualFrameLat 𝒪 d α Q b f.x) :
    let L := carayolBetaPeriodLattice 𝒪 d α Q b f z
    let B : carayolAlg D (cmCompositum F d) := 1 - ((2 * β : 𝓞 (cmCompositum F d)) : cmCompositum F d) • q
    let FB := carayolQuatActionHom hindef d e₀ z B
    L.toAddSubgroup ≤ L.toAddSubgroup.comap FB.toLinearMap.toAddMonoidHom ∧
    Function.Injective FB ∧ FB.toLinearMap.det ≠ 0 ∧ quatNrd B ≠ 0 ∧
    (L.toAddSubgroup.relIndex (L.toAddSubgroup.comap FB.toLinearMap.toAddMonoidHom) : ℂ) =
      ∏ σ : cmCompositum F d →+* ℂ, (σ (quatNrd B)) ^ 2 ∧
    Odd (L.toAddSubgroup.relIndex (L.toAddSubgroup.comap FB.toLinearMap.toAddMonoidHom)) ∧
    0 < L.toAddSubgroup.relIndex (L.toAddSubgroup.comap FB.toLinearMap.toAddMonoidHom) := by
  classical
  let L := carayolBetaPeriodLattice 𝒪 d α Q b f z
  have _ : New.IsFullRankLattice L := carayolBetaPeriodLattice_isFullRank hindef 𝒪 d α Q b f z
  let B := (1 : carayolAlg D (cmCompositum F d)) - ((2 * β : 𝓞 (cmCompositum F d)) : cmCompositum F d) • q
  let FB := carayolQuatActionHom hindef d e₀ z B; let FA := carayolQuatActionHom hindef d e₀ z ((β : cmCompositum F d) • q)
  have hL_stable_A : ∀ u ∈ L, FA u ∈ L := fun u hu ↦ Submodule.span_induction (by
      rintro _ ⟨a, ha, rfl⟩
      have hact : FA (carayolBetaPeriodMap f z a) = carayolBetaPeriodMap f z (((β : cmCompositum F d) • q) * a) := by
        have htw := carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z
        have hid : (fun τ'' ↦ Matrix.of (carayolBetaPeriodMap f z a τ'')) =
            carayolTangentMap τ₀ (fun _ ↦ -1) z (fun τ' ↦ carayolRealEmb F d e₀ a τ' * (carayolBetaRightMat f τ').val) := rfl
        ext τ i j; change carayolQuatActionFun d e₀ z ((β : cmCompositum F d) • q) (carayolBetaPeriodMap f z a) τ i j = _
        rw [carayolQuatActionFun, hid, htw.1]; simp only [carayolBetaPeriodMap, ← mul_assoc]; congr 1; funext τ'; congr 1
        open scoped Classical in by_cases hτ : τ' = τ₀
        · subst hτ; simp only [carayolRealEmb, ↓reduceIte, (splitQuatToMat_hom_and_trace d e₀).2.2.1]
        · simp only [carayolRealEmb, hτ, ↓reduceIte, (ramQuatToMat_hom_and_trace d (hindef.2 τ' hτ)).2.2.1]
      rw [hact]; exact Submodule.subset_span ⟨_, hq a ha, rfl⟩) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact L.add_mem hx hy) (fun k _ _ hx ↦ by rw [map_zsmul]; exact L.smul_mem k hx) hu
  have hFB_eq : FB = 1 - (2 : ℂ) • FA := by
    have hB_eq : B = 1 - (((β : cmCompositum F d) • q) + ((β : cmCompositum F d) • q)) := by
      dsimp only [B]; rw [show ((2 * β : 𝓞 (cmCompositum F d)) : cmCompositum F d) • q =
        (2 : cmCompositum F d) • ((β : cmCompositum F d) • q) by rw [smul_smul]; push_cast; rfl, two_smul]
    dsimp [FB, FA]; rw [hB_eq, map_sub, map_one, map_add, two_smul]
  let A_L : L →ₗ[ℤ] L := ((FA.toLinearMap).restrictScalars ℤ).restrict hL_stable_A
  let G_L : L →ₗ[ℤ] L := 1 + (-2 : ℤ) • A_L
  have hFG (y : L) : FB y.1 = (G_L y).1 := by
    rw [hFB_eq]; change y.1 - (2 : ℂ) • FA y.1 = y.1 + ((-2 : ℤ) • A_L y).1
    rw [AddSubgroupClass.coe_zsmul, neg_smul, ← sub_eq_add_neg, two_smul, two_smul]; rfl
  have h_maps : L.toAddSubgroup ≤ L.toAddSubgroup.comap FB.toLinearMap.toAddMonoidHom :=
    fun y hy ↦ by change FB y ∈ L; rw [hFG ⟨y, hy⟩]; exact (G_L ⟨y, hy⟩).2
  let c : Module.Basis (Fin (Module.finrank ℤ ↥L)) ℤ ↥L := Module.finBasis ℤ L
  have h_mat : LinearMap.toMatrix (c.ofZLatticeBasis ℝ L) (c.ofZLatticeBasis ℝ L) (FB.toLinearMap.restrictScalars ℝ) =
      (G_L.toMatrix c c).map (algebraMap ℤ ℝ) := by
    ext i j; simp only [LinearMap.toMatrix_apply, Matrix.map_apply, eq_intCast]
    have h1 : (FB.toLinearMap.restrictScalars ℝ) (c.ofZLatticeBasis ℝ L j) = ((G_L (c j) : L) : carayolTangentSpace F) := by
      simpa [Module.Basis.ofZLatticeBasis_apply] using hFG (c j)
    rw [h1, c.ofZLatticeBasis_repr_apply ℝ L]
  have h_real : (FB.toLinearMap.restrictScalars ℝ).det = (G_L.toMatrix c c).det := by
    rw [← LinearMap.det_toMatrix (c.ofZLatticeBasis ℝ L), h_mat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have h_det_odd : (G_L.toMatrix c c).det % 2 = 1 := by
    rw [map_add, LinearMap.toMatrix_one, map_smul, det_one_add_smul]; omega
  have h_G_ne : (G_L.toMatrix c c).det ≠ 0 := by omega
  have h_real_ne : (FB.toLinearMap.restrictScalars ℝ).det ≠ 0 := by rw [h_real]; exact Int.cast_ne_zero.mpr h_G_ne
  have h_inj : Function.Injective FB := (LinearMap.equivOfDetNeZero (FB.toLinearMap.restrictScalars ℝ) h_real_ne).injective
  have h_det_ne : FB.toLinearMap.det ≠ 0 := fun h0 ↦ h_real_ne (by simp [LinearMap.det_restrictScalars, h0])
  have h_idx_eq : L.toAddSubgroup.relIndex (L.toAddSubgroup.comap FB.toLinearMap.toAddMonoidHom) = (G_L.toMatrix c c).det.natAbs := by
    have hre := congrArg Complex.re (New.relIndex_comap_eq_det_mul_conj_det h_maps h_inj)
    change (L.toAddSubgroup.relIndex (L.toAddSubgroup.comap FB.toLinearMap.toAddMonoidHom) : ℝ) = _ at hre
    rw [Complex.mul_conj, Complex.ofReal_re, ← Algebra.norm_complex_apply, ← LinearMap.det_restrictScalars, h_real] at hre
    have hz : (L.toAddSubgroup.relIndex (L.toAddSubgroup.comap FB.toLinearMap.toAddMonoidHom) : ℤ) = (G_L.toMatrix c c).det :=
      Int.cast_injective (α := ℝ) (by rw [Int.cast_natCast]; exact hre)
    omega
  have hNrd_ne : quatNrd B ≠ 0 := fun h0 ↦ h_det_ne (by simpa [FB, h0] using carayolQuatActionHom_det hindef d e₀ z B)
  exact ⟨h_maps, h_inj, h_det_ne, hNrd_ne,
    (New.relIndex_comap_eq_det_mul_conj_det h_maps h_inj).trans (carayolQuatActionHom_det_mul_conj hindef d e₀ z B),
    by rw [h_idx_eq, Int.natAbs_odd]; exact Int.odd_iff.mpr h_det_odd, by rw [h_idx_eq]; exact Int.natAbs_pos.mpr h_G_ne⟩

/-- Specialization of `carayol_relIndex_comap_one_sub_two_smul` for `γ : D.Carrierˣ` stabilizing
`carayolSelfDualFrameLat`, expressing each factor as `det_M₂(1 - 2 σ(β) · σ_D(γ)) ^ 2`. -/
theorem carayol_relIndex_comap_one_sub_two_smul_quat {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    {α : (carayolAlg D (cmCompositum F d))ˣ} (hα_herm : carayolStar α.val = α.val)
    {Q : Finset ℕ} {b : ℕ → ℤ}
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane) (β : 𝓞 (cmCompositum F d)) (γ : D.Carrierˣ)
    (hγ : ∀ a ∈ carayolSelfDualFrameLat 𝒪 d α Q b f.x,
      quatMap (algebraMap F (cmCompositum F d)) γ.val * a ∈ carayolSelfDualFrameLat 𝒪 d α Q b f.x) :
    let L := carayolBetaPeriodLattice 𝒪 d α Q b f z
    let q := quatMap (algebraMap F (cmCompositum F d)) γ.val
    let FB := carayolQuatActionHom hindef d e₀ z (1 - ((2 * β : 𝓞 (cmCompositum F d)) : cmCompositum F d) • q)
    L.toAddSubgroup ≤ L.toAddSubgroup.comap FB.toLinearMap.toAddMonoidHom ∧
    Function.Injective FB ∧ FB.toLinearMap.det ≠ 0 ∧
    (L.toAddSubgroup.relIndex (L.toAddSubgroup.comap FB.toLinearMap.toAddMonoidHom) : ℂ) =
      ∏ σ : cmCompositum F d →+* ℂ, ((1 - ((2 * σ (β : cmCompositum F d) : ℂ)) • embQuatToMat d σ q).det) ^ 2 ∧
    Odd (L.toAddSubgroup.relIndex (L.toAddSubgroup.comap FB.toLinearMap.toAddMonoidHom)) ∧
    0 < L.toAddSubgroup.relIndex (L.toAddSubgroup.comap FB.toLinearMap.toAddMonoidHom) := by
  let q := quatMap (algebraMap F (cmCompositum F d)) γ.val
  have hβ_mem : (⟨(β : cmCompositum F d), 0, 0, 0⟩ : carayolAlg D (cmCompositum F d)) ∈ carayolOrder 𝒪 d :=
    Subring.subset_closure (Or.inl ⟨β, rfl⟩)
  have hβq : ∀ a ∈ carayolSelfDualFrameLat 𝒪 d α Q b f.x,
      ((β : cmCompositum F d) • q) * a ∈ carayolSelfDualFrameLat 𝒪 d α Q b f.x := fun a ha ↦ by
    have hsm : ∀ (c : cmCompositum F d) (y : carayolAlg D (cmCompositum F d)), c • y = ⟨c, 0, 0, 0⟩ * y := by
      intro c ⟨_, _, _, _⟩; ext <;> simp
    rw [smul_mul_assoc, hsm]; exact carayolSelfDualFrameLat_left_stable 𝒪 d hα_herm hα_unit f.x hβ_mem (hγ a ha)
  obtain ⟨h1, h2, h3, -, h5, h6, h7⟩ := carayol_relIndex_comap_one_sub_two_smul hindef 𝒪 d α Q b f z β q hβq
  refine ⟨h1, h2, h3, ?_, h6, h7⟩; rw [h5]; refine Finset.prod_congr rfl fun σ _ ↦ ?_
  have hsmul (c : cmCompositum F d) (y : carayolAlg D (cmCompositum F d)) : embQuatToMat d σ (c • y) = σ c • embQuatToMat d σ y := by
    have heq : (⟨σ (c • y).re, σ (c • y).imI, σ (c • y).imJ, σ (c • y).imK⟩ :
        ℍ[ℂ, σ (algebraMap F (cmCompositum F d) D.a), σ (algebraMap F (cmCompositum F d) D.b)]) =
        σ c • ⟨σ y.re, σ y.imI, σ y.imJ, σ y.imK⟩ := by rcases y with ⟨_, _, _, _⟩; ext <;> simp [smul_eq_mul]
    have ha := (map_ne_zero_iff _ σ.injective).mpr ((map_ne_zero_iff _ (algebraMap F _).injective).mpr D.ha)
    have hb := (map_ne_zero_iff _ σ.injective).mpr ((map_ne_zero_iff _ (algebraMap F _).injective).mpr D.hb)
    change (quatComplexSplit _ _ ha hb) ⟨σ (c • y).re, σ (c • y).imI, σ (c • y).imJ, σ (c • y).imK⟩ =
      σ c • (quatComplexSplit _ _ ha hb) ⟨σ y.re, σ y.imI, σ y.imJ, σ y.imK⟩
    rw [heq, map_smul]
  have hcast : ((2 * β : 𝓞 (cmCompositum F d)) : cmCompositum F d) = 2 * (β : cmCompositum F d) := by push_cast; rfl
  rw [← embQuatToMat_det d σ _, map_sub, map_one, hsmul, hcast, map_mul, map_ofNat]

end LatticeIndex

end Lib.HilbertGalois.Carayol
