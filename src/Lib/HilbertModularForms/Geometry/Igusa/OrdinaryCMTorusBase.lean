module

public import Lib.HilbertModularForms.Geometry.Igusa.OrdinaryCMTorusEmbeddings
public import Lib.Shimura.GoodReduction.GaussSums
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Base Definitions for Ordinary `𝒫`-Polarized CM Tori

Defines the diagonal embedding `cmEmbed`, `𝓞_K`-action `cmAction`, period lattice `periodLattice`,
Hermitian form `cmHermitianForm`, polarization structure `CMPolarizationData`, quotient torus
`Torus`, level-`m` structure `LevelMStructure`, and trace/norm helper lemmas.
-/

@[expose] public section

noncomputable section

open NumberField Complex NNReal Ideal Submodule
open scoped NumberField nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.Igusa

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable {p r m n a : ℕ} {u : (𝓞 F ⧸ pPowIdeal F p n)ˣ}

/-- The diagonal embedding `K →+* CMVec F` induced by `Φ_ord`. -/
def cmEmbed (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) : P.CMField →+* CMVec F :=
  RingHom.pi (ordinaryCMType P hv)

/-- The action of `𝓞 K` on `CMVec F` by continuous `ℂ`-linear endomorphisms via `Φ_ord`. -/
def cmAction (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) : 𝓞 P.CMField →+* (CMVec F →L[ℂ] CMVec F) where
  toFun a := LinearMap.toContinuousLinearMap
    { toFun := fun x w ↦ ordinaryCMType P hv w (a : P.CMField) * x w
      map_add' := fun x y ↦ by ext w; simp [mul_add]
      map_smul' := fun c x ↦ by ext w; simp; ring }
  map_one' := by ext x w; simp
  map_mul' a b := by ext x w; simp [mul_assoc]
  map_zero' := by ext x w; simp
  map_add' a b := by ext x w; simp [add_mul]

/-- The image lattice `Φ_ord(𝔞) ⊆ CMVec F` of a `ℤ`-submodule `𝔞 ⊆ K`. -/
def periodLattice (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (𝔞 : Submodule ℤ P.CMField) :
    Submodule ℤ (CMVec F) :=
  𝔞.map (cmEmbed P hv).toIntLinearMap

/-- The explicit Hermitian form on `CMVec F` attached to `ξ = α * (π - star π)` (`α ∈ F`):
`B(x, y) = ∑_w 2π Im(τ_w ξ) · conj(x_w) · y_w`, whose Riemann form on `K` is
`-Tr_{K/ℚ}(ξ · star a · b)`. -/
def cmHermitianForm (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (α : F) : New.RealComplexForm (CMVec F) :=
  let coeff : InfinitePlace F → ℂ := fun w ↦
    (((2 * Real.pi : ℝ) *
      (ordinaryCMType P hv w
        (AdjoinRoot.of P.weilPoly α * (P.frobRoot - star P.frobRoot))).im : ℝ) : ℂ)
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ LinearMap.toContinuousLinearMap
        { toFun := fun y ↦ ∑ w : InfinitePlace F, coeff w * star (x w) * y w
          map_add' := fun y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c y ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext y
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          _root_.smul_apply, Pi.smul_apply, Complex.real_smul,
          RingHom.id_apply, map_mul, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }

/-- `𝒫`-polarization and Hermitian action data for the ordinary CM torus `A_K = CMVec F ⧸ L`,
with prime-to-`p` dual lattice index (`¬ p ∣ polDeg`) even when `p ∣ d_F` or `p = 2`. -/
structure CMPolarizationData (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (cl : NarrowClassGroup F) where
  L : Submodule ℤ (CMVec F)
  α : F
  β : 𝓞 P.CMField
  polDeg : ℕ
  hp_ndvd : ¬ p ∣ polDeg
  dual_torsion : ∀ z ∈ New.RealComplexForm.dualLattice (L := L) (cmHermitianForm P hv α),
    polDeg • z ∈ L
  fullRank : New.IsFullRankLattice L
  isHermitian : New.ThetaTori.IsHermitianAction L (cmHermitianForm P hv α) (cmAction P hv) β

attribute [instance] CMPolarizationData.fullRank

/-- The complex CM abelian torus `A_K = CMVec F ⧸ D.L`. -/
abbrev CMPolarizationData.Torus {P : OrdinaryCMParams F p r m n a u}
    {v : Valuation ℂ ℝ≥0} {hv : v p < 1} {cl : NarrowClassGroup F}
    (D : CMPolarizationData P hv cl) : Type :=
  CMVec F ⧸ D.L

/-- The induced action of `a ∈ 𝓞 K` on the quotient torus `A_K = CMVec F ⧸ D.L`. -/
def CMPolarizationData.torusAction {P : OrdinaryCMParams F p r m n a u}
    {v : Valuation ℂ ℝ≥0} {hv : v p < 1} {cl : NarrowClassGroup F}
    (D : CMPolarizationData P hv cl) (x : 𝓞 P.CMField) : D.Torus →+ D.Torus :=
  QuotientAddGroup.map D.L.toAddSubgroup D.L.toAddSubgroup (cmAction P hv x).toAddMonoidHom
    (fun _ hl ↦ D.isHermitian.map_mem x _ hl)

/-- The `k`-torsion subgroup `A_K[k]` of the CM torus `A_K`. -/
def CMPolarizationData.torsionSubgroup {P : OrdinaryCMParams F p r m n a u}
    {v : Valuation ℂ ℝ≥0} {hv : v p < 1} {cl : NarrowClassGroup F}
    (D : CMPolarizationData P hv cl) (k : ℕ) : AddSubgroup D.Torus :=
  AddMonoidHom.ker ((k : ℕ) • AddMonoidHom.id D.Torus)

/-- Level-`m` structure on the CM torus `A_K` with symplectic determinant `ζ ∈ (𝓞 F / m 𝓞 F)ˣ`
(indexing the geometric connected components `M_𝒫(m, ζ)` per Blocker 4). -/
structure LevelMStructure {P : OrdinaryCMParams F p r m n a u}
    {v : Valuation ℂ ℝ≥0} {hv : v p < 1} {cl : NarrowClassGroup F}
    (D : CMPolarizationData P hv cl) (ζ : (𝓞 F ⧸ levelIdeal F m)ˣ) where
  basis : (Fin 2 → (𝓞 F ⧸ levelIdeal F m)) ≃+ D.torsionSubgroup m
  fixed_by_frob : ∀ x : D.torsionSubgroup m, D.torusAction P.frobRootInt x.1 = x.1

/-- Bijection between `InfinitePlace F × Bool` and all complex embeddings `K →+* ℂ`. -/
def cmEmbeddingsEquiv (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) :
    (InfinitePlace F × Bool) ≃ (P.CMField →+* ℂ) := by
  let f : (InfinitePlace F × Bool) → (P.CMField →+* ℂ) :=
    fun wb ↦ if wb.2 then (starRingEnd ℂ).comp (ordinaryCMType P hv wb.1) else ordinaryCMType P hv wb.1
  have hf_inj : Function.Injective f := by
    rintro ⟨w₁, b₁⟩ ⟨w₂, b₂⟩ heq
    have hF : w₁.embedding = w₂.embedding := RingHom.ext fun x ↦ by
      have h := DFunLike.congr_fun heq (AdjoinRoot.of P.weilPoly x)
      have him1 : star (w₁.embedding x) = w₁.embedding x :=
        Complex.ext rfl (by simp [embedding_im_eq_zero w₁ x])
      have him2 : star (w₂.embedding x) = w₂.embedding x :=
        Complex.ext rfl (by simp [embedding_im_eq_zero w₂ x])
      cases b₁ <;> cases b₂ <;>
        simp only [f, Bool.false_eq_true, ↓reduceIte, RingHom.comp_apply, starRingEnd_apply,
          ordinaryCMType_comp_of] at h
      · exact h
      · exact h.trans him2
      · exact him1.symm.trans h
      · exact (starRingEnd ℂ).injective h
    have hw : w₁ = w₂ := by
      rw [← NumberField.InfinitePlace.mk_embedding w₁, ← NumberField.InfinitePlace.mk_embedding w₂, hF]
    subst hw
    cases b₁ <;> cases b₂ <;> simp only [Prod.mk.injEq, true_and, f, Bool.false_eq_true,
      ↓reduceIte] at heq ⊢
    · have h := congrArg Complex.im (DFunLike.congr_fun heq P.frobRoot)
      simp only [RingHom.comp_apply, starRingEnd_apply] at h
      rw [Complex.star_def, Complex.conj_im] at h
      exact absurd (by linarith : (ordinaryCMType P hv w₁ P.frobRoot).im = 0)
        (ordinaryCMType_frobRoot_im_ne_zero P hv w₁)
    · have h := congrArg Complex.im (DFunLike.congr_fun heq P.frobRoot)
      simp only [RingHom.comp_apply, starRingEnd_apply] at h
      rw [Complex.star_def, Complex.conj_im] at h
      exact absurd (by linarith : (ordinaryCMType P hv w₁ P.frobRoot).im = 0)
        (ordinaryCMType_frobRoot_im_ne_zero P hv w₁)
  have hcard : Fintype.card (InfinitePlace F × Bool) = Fintype.card (P.CMField →+* ℂ) := by
    have hcardF : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
      rw [NumberField.IsTotallyReal.finrank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
    have hdeg : Module.finrank F P.CMField = 2 := by
      rw [(AdjoinRoot.powerBasis P.irreducible_weilPoly.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
        OrdinaryCMParams.weilPoly]
      compute_degree!
    rw [Fintype.card_prod, Fintype.card_bool, hcardF, NumberField.Embeddings.card,
      ← Module.finrank_mul_finrank ℚ F P.CMField, hdeg]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩)

/-- Trace from `K` to `ℚ` written via the ordinary CM type `Φ_ord`. -/
lemma trace_cmField_eq_sum (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (z : P.CMField) :
    (Algebra.trace ℚ P.CMField z : ℝ) = ∑ w : InfinitePlace F, 2 * (ordinaryCMType P hv w z).re := by
  have htr : algebraMap ℚ ℂ (Algebra.trace ℚ P.CMField z) = ∑ φ : P.CMField →+* ℂ, φ z := by
    rw [_root_.trace_eq_sum_embeddings ℂ]
    exact (Fintype.sum_equiv (RingHom.equivRatAlgHom P.CMField ℂ) _ _ fun _ ↦ rfl).symm
  have hre := congrArg Complex.re htr
  simp only [eq_ratCast, Complex.ratCast_re, Complex.re_sum] at hre
  rw [hre, ← (cmEmbeddingsEquiv P hv).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [cmEmbeddingsEquiv, two_mul]

/-- An ideal coprime to `(p)` has absolute norm coprime to `p`. -/
lemma not_dvd_absNorm_of_isCoprime {E : Type} [Field E] [NumberField E]
    (hp : p.Prime) {𝔍 : Ideal (𝓞 E)} (hcop : 𝔍 ⊔ Ideal.span {(p : 𝓞 E)} = ⊤) :
    ¬ p ∣ Ideal.absNorm 𝔍 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  have h𝔍0 : 𝔍 ≠ ⊥ := by
    rintro rfl
    rw [bot_sup_eq] at hcop
    have htop := congrArg Ideal.absNorm hcop
    rw [Ideal.absNorm_top] at htop
    have hp1 : 1 < Ideal.absNorm (Ideal.span {(p : 𝓞 E)}) := by
      rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast]
      exact one_lt_pow₀ hp.one_lt Module.finrank_pos.ne'
    omega
  have : Finite (𝓞 E ⧸ 𝔍) := Ideal.finiteQuotientOfFreeOfNeBot 𝔍 h𝔍0
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p (by simpa [Nat.card_eq_fintype_card] using hdvd)
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx; exact hp.ne_one hx.symm
  have hpx : p • x = 0 := by rw [← hx, addOrderOf_nsmul_eq_zero]
  have h1 : (1 : 𝓞 E) ∈ 𝔍 ⊔ Ideal.span {(p : 𝓞 E)} := by rw [hcop]; trivial
  obtain ⟨j, hj, k, hk, hjk⟩ := Submodule.mem_sup.mp h1
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hk
  have hq1 : (1 : 𝓞 E ⧸ 𝔍) = Ideal.Quotient.mk 𝔍 ((p : 𝓞 E) * y) := by
    rw [show (1 : 𝓞 E ⧸ 𝔍) = Ideal.Quotient.mk 𝔍 1 from rfl, ← hjk, map_add,
      (Ideal.Quotient.eq_zero_iff_mem).mpr hj, zero_add]
  have h0 : x = 0 := by
    calc x = (1 : 𝓞 E ⧸ 𝔍) * x := (one_mul x).symm
      _ = Ideal.Quotient.mk 𝔍 ((p : 𝓞 E) * y) * x := by rw [hq1]
      _ = Ideal.Quotient.mk 𝔍 y * ((p : 𝓞 E ⧸ 𝔍) * x) := by rw [map_mul, map_natCast]; ring
      _ = Ideal.Quotient.mk 𝔍 y * (p • x) := by rw [nsmul_eq_mul]
      _ = 0 := by rw [hpx, mul_zero]
  exact hx0 h0

end Lib.HilbertModularForms.Geometry.Igusa
