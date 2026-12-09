module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Quadratic Field Units for Hyperbolic Quaternion Elements

Proves reduced trace/det preservation for `D.toGL2Real`, irreducibility of the
reduced characteristic polynomial of a hyperbolic element, strict unit-rank jump
`rank F < rank (AdjoinRoot p)`, and existence of a unit in `𝓞 E` with no positive
power in `F`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix NumberField Polynomial

namespace Lib.HilbertGalois.Carayol

section HyperbolicField

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `D.toGL2Real τ₀ hsplit γ` preserves both reduced trace and reduced norm. -/
lemma toGL2Real_trace_and_det (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (γ : D.Carrierˣ) :
    (D.toGL2Real τ₀ hsplit γ).val.trace = realEmb τ₀ (D.trd γ.val) ∧
      ((D.toGL2Real τ₀ hsplit γ).det : ℝ) = realEmb τ₀ (D.nrd γ.val) := by
  let φ := Classical.choice hsplit
  let x := quatMap (realEmb τ₀) γ.val
  have hx : x ^ 2 - quatTrd x • x + quatNrd x • 1 = 0 := by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [quatTrd, quatNrd, pow_two] <;> ring
  have hM : (φ x) ^ 2 - quatTrd x • φ x + quatNrd x • 1 = 0 := by
    simpa [map_sub, map_add, map_pow, map_smul, map_one] using congrArg φ hx
  have hCH : (φ x) ^ 2 - (φ x).trace • φ x + (φ x).det • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have hlin : ((φ x).trace - quatTrd x) • φ x = ((φ x).det - quatNrd x) • 1 := sub_eq_zero.mp (by
    have hsub := congrArg₂ (· - ·) hM hCH; rw [sub_zero] at hsub; rw [← hsub, sub_smul, sub_smul]; abel)
  have htd : (φ x).trace = quatTrd x ∧ (φ x).det = quatNrd x := by
    by_cases h : (φ x).trace - quatTrd x = 0
    · have htr : (φ x).trace = quatTrd x := sub_eq_zero.mp h
      rw [h, zero_smul] at hlin
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hlin
      simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      exact ⟨htr, by linarith⟩
    · set r : ℝ := ((φ x).det - quatNrd x) / ((φ x).trace - quatTrd x)
      have hMr : φ x = r • 1 := by
        simpa [smul_smul, h, r, div_eq_inv_mul] using congrArg (((φ x).trace - quatTrd x)⁻¹ • ·) hlin
      have hxr : x = r • (1 : D.atInfPlace τ₀) :=
        φ.injective (by simpa [map_smul, map_one] using hMr)
      rw [hMr, hxr]
      exact ⟨by simp [quatTrd, Matrix.trace]; ring, by simp [quatNrd, pow_two]⟩
  refine ⟨?_, ?_⟩
  · change (φ x).trace = _; rw [htd.1]
    change quatTrd (quatMap (realEmb τ₀) γ.1) = realEmb τ₀ (2 * γ.1.re)
    simp [quatTrd, quatMap, map_ofNat]
  · change (φ x).det = _; rw [htd.2]; simp [x, quatNrd, quatMap, QuatAlg.nrd]

/-- The reduced characteristic polynomial of a hyperbolic quaternion element is irreducible. -/
lemma hyperbolic_irred_charpoly {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {δ : D.Carrierˣ}
    (hhyp : (D.toGL2Real τ₀ hsplit δ).IsHyperbolic) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (D.trd δ.1) * Polynomial.X +
      Polynomial.C (D.nrd δ.1)) := by
  let p := Polynomial.X ^ 2 - Polynomial.C (D.trd δ.1) * Polynomial.X + Polynomial.C (D.nrd δ.1)
  have hdeg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by change p.natDegree ∈ Finset.Icc 1 3; rw [hdeg]; decide) fun r hr ↦ ?_
  have hr' : r ^ 2 - D.trd δ.1 * r + D.nrd δ.1 = 0 := by
    simpa [p, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hr
  have hnrd0 : D.nrd (δ.1 - algebraMap F D.Carrier r) = 0 := by
    have hmul : (δ.1 - algebraMap F D.Carrier r) * (star δ.1 - algebraMap F D.Carrier r) =
        algebraMap F D.Carrier (r ^ 2 - D.trd δ.1 * r + D.nrd δ.1) := by
      have halg (u : F) : algebraMap F D.Carrier u = ⟨u, 0, 0, 0⟩ := rfl
      rcases δ.1 with ⟨a₀, a₁, a₂, a₃⟩
      rw [halg r, halg _]; ext <;> simp [QuatAlg.nrd, quatNrd, QuatAlg.trd, quatTrd] <;> ring
    have hn : D.nrd (δ.1 - algebraMap F D.Carrier r) =
        ((δ.1 - algebraMap F D.Carrier r) * star (δ.1 - algebraMap F D.Carrier r)).re := rfl
    have hstar : star (δ.1 - algebraMap F D.Carrier r) = star δ.1 - algebraMap F D.Carrier r := by
      ext <;> simp
    rw [hn, hstar, hmul, hr', map_zero]; rfl
  have hcent : δ.1 = algebraMap F D.Carrier r := sub_eq_zero.mp (by
    by_contra hne
    exact nrd_ne_zero_of_indefinite hF hindef hne hnrd0)
  obtain ⟨htr, hdet⟩ := toGL2Real_trace_and_det D τ₀ hsplit δ
  have htr_eq : D.trd δ.1 = 2 * r := by rw [hcent]; simp [QuatAlg.trd, quatTrd]
  have hdet_eq : D.nrd δ.1 = r ^ 2 := by rw [hcent]; simp [QuatAlg.nrd, quatNrd, pow_two]
  have hdiscr : (D.toGL2Real τ₀ hsplit δ).val.discr = 0 := by
    rw [Matrix.discr_fin_two, htr, ← (D.toGL2Real τ₀ hsplit δ).val_det_apply, hdet, htr_eq, hdet_eq]
    simp [map_ofNat]; ring
  have hpos : 0 < (D.toGL2Real τ₀ hsplit δ).val.discr := hhyp
  linarith

/-- Splitting at `τ₀` gives two real places of `F(δ)` lying over `τ₀`, hence `rank F < rank F(δ)`. -/
lemma hyperbolic_rank_lt {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hsplit : D.IsSplitAtInfPlace τ₀) {δ : D.Carrierˣ}
    (hhyp : (D.toGL2Real τ₀ hsplit δ).IsHyperbolic)
    {p : F[X]} (hp : p = Polynomial.X ^ 2 - Polynomial.C (D.trd δ.1) * Polynomial.X + Polynomial.C (D.nrd δ.1))
    [Fact (Irreducible p)] [NumberField (AdjoinRoot p)] :
    NumberField.Units.rank F < NumberField.Units.rank (AdjoinRoot p) := by
  let E := AdjoinRoot p
  have hsurj : Function.Surjective (fun w : InfinitePlace E ↦ w.comap (algebraMap F E)) :=
    NumberField.InfinitePlace.comap_surjective
  obtain ⟨htr, hdet⟩ := toGL2Real_trace_and_det D τ₀ hsplit δ
  have hdiscr_pos : 0 < (D.toGL2Real τ₀ hsplit δ).val.discr := hhyp
  let b : ℝ := realEmb τ₀ (D.trd δ.1)
  let c : ℝ := realEmb τ₀ (D.nrd δ.1)
  have hdiscr_eq : (D.toGL2Real τ₀ hsplit δ).val.discr = b ^ 2 - 4 * c := by
    rw [Matrix.discr_fin_two, htr, ← (D.toGL2Real τ₀ hsplit δ).val_det_apply, hdet]
  let s : ℝ := Real.sqrt (b ^ 2 - 4 * c)
  have hs_sq : s ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  let r₁ : ℝ := (b + s) / 2
  let r₂ : ℝ := (b - s) / 2
  have hr_ne : r₁ ≠ r₂ := by dsimp [r₁, r₂]; linarith
  have hp_map (r : ℝ) (hr : r ^ 2 - b * r + c = 0) :
      Polynomial.eval₂ τ₀.embedding (r : ℂ) p = 0 := by
    simp only [hp, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rw [← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ₀) (D.trd δ.1),
      ← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ₀) (D.nrd δ.1)]
    calc (r : ℂ) ^ 2 - (realEmb τ₀ (D.trd δ.1) : ℂ) * (r : ℂ) + (realEmb τ₀ (D.nrd δ.1) : ℂ)
        = ((r ^ 2 - b * r + c : ℝ) : ℂ) := by push_cast; rfl
      _ = 0 := by rw [hr, Complex.ofReal_zero]
  have hr₁ : r₁ ^ 2 - b * r₁ + c = 0 := by dsimp [r₁]; linear_combination hs_sq / 4
  have hr₂ : r₂ ^ 2 - b * r₂ + c = 0 := by dsimp [r₂]; linear_combination hs_sq / 4
  let φ₁ : E →+* ℂ := AdjoinRoot.lift τ₀.embedding (r₁ : ℂ) (hp_map r₁ hr₁)
  let φ₂ : E →+* ℂ := AdjoinRoot.lift τ₀.embedding (r₂ : ℂ) (hp_map r₂ hr₂)
  have hcomap₁ : (InfinitePlace.mk φ₁).comap (algebraMap F E) = τ₀ := by
    rw [InfinitePlace.comap_mk]
    have hcomp : φ₁.comp (algebraMap F E) = τ₀.embedding := by
      ext x; change AdjoinRoot.lift τ₀.embedding (r₁ : ℂ) (hp_map r₁ hr₁) (AdjoinRoot.of p x) = _
      exact AdjoinRoot.lift_of (f := p) (hp_map r₁ hr₁)
    rw [hcomp, InfinitePlace.mk_embedding]
  have hcomap₂ : (InfinitePlace.mk φ₂).comap (algebraMap F E) = τ₀ := by
    rw [InfinitePlace.comap_mk]
    have hcomp : φ₂.comp (algebraMap F E) = τ₀.embedding := by
      ext x; change AdjoinRoot.lift τ₀.embedding (r₂ : ℂ) (hp_map r₂ hr₂) (AdjoinRoot.of p x) = _
      exact AdjoinRoot.lift_of (f := p) (hp_map r₂ hr₂)
    rw [hcomp, InfinitePlace.mk_embedding]
  have hne_pl : InfinitePlace.mk φ₁ ≠ InfinitePlace.mk φ₂ := by
    intro heq
    rw [InfinitePlace.mk_eq_iff] at heq
    rcases heq with h | h
    · have h12 := congrArg (fun f : E →+* ℂ ↦ f (AdjoinRoot.root p)) h
      dsimp only [φ₁, φ₂] at h12; rw [AdjoinRoot.lift_root, AdjoinRoot.lift_root] at h12
      exact hr_ne (Complex.ofReal_injective h12)
    · have hconj : ComplexEmbedding.conjugate φ₁ = φ₁ := by
        apply AdjoinRoot.ringHom_ext
        · ext a; change starRingEnd ℂ (φ₁ (AdjoinRoot.of p a)) = φ₁ (AdjoinRoot.of p a)
          dsimp only [φ₁]
          rw [AdjoinRoot.lift_of, ← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ₀) a,
            Complex.conj_ofReal]
        · change starRingEnd ℂ (φ₁ (AdjoinRoot.root p)) = φ₁ (AdjoinRoot.root p)
          dsimp only [φ₁]; rw [AdjoinRoot.lift_root, Complex.conj_ofReal]
      rw [hconj] at h
      have h12 := congrArg (fun f : E →+* ℂ ↦ f (AdjoinRoot.root p)) h
      dsimp only [φ₁, φ₂] at h12; rw [AdjoinRoot.lift_root, AdjoinRoot.lift_root] at h12
      exact hr_ne (Complex.ofReal_injective h12)
  have hcard_lt : Fintype.card (InfinitePlace F) < Fintype.card (InfinitePlace (AdjoinRoot p)) := by
    let g := Function.surjInv hsurj
    have hg_inj : Function.Injective g := Function.injective_surjInv hsurj
    by_cases hmem : InfinitePlace.mk φ₁ ∈ Set.range g
    · obtain ⟨τ, hτ⟩ := hmem
      have hτ_eq : τ = τ₀ := (Function.surjInv_eq hsurj τ).symm.trans (by
        rw [show Function.surjInv hsurj τ = InfinitePlace.mk φ₁ from hτ, hcomap₁])
      refine Fintype.card_lt_of_injective_of_notMem g hg_inj (b := InfinitePlace.mk φ₂) fun ⟨τ', hτ'⟩ ↦ ?_
      have hτ'_eq : τ' = τ₀ := (Function.surjInv_eq hsurj τ').symm.trans (by
        rw [show Function.surjInv hsurj τ' = InfinitePlace.mk φ₂ from hτ', hcomap₂])
      exact hne_pl (hτ.symm.trans ((congrArg g (hτ_eq.trans hτ'_eq.symm)).trans hτ'))
    · exact Fintype.card_lt_of_injective_of_notMem g hg_inj hmem
  rw [NumberField.Units.rank, NumberField.Units.rank]
  exact Nat.sub_lt_sub_right Fintype.card_pos hcard_lt

/-- Some unit `u₀ ∈ (𝓞 E)ˣ` has no positive power in `F`. -/
lemma exists_unit_not_pow_in_base {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hsplit : D.IsSplitAtInfPlace τ₀) {δ : D.Carrierˣ}
    (hhyp : (D.toGL2Real τ₀ hsplit δ).IsHyperbolic)
    {p : F[X]} (hp : p = Polynomial.X ^ 2 - Polynomial.C (D.trd δ.1) * Polynomial.X + Polynomial.C (D.nrd δ.1))
    [Fact (Irreducible p)] [NumberField (AdjoinRoot p)] :
    ∃ u₀ : (𝓞 (AdjoinRoot p))ˣ,
      ∀ (m : ℕ), 0 < m → (u₀ ^ m : AdjoinRoot p) ∉ Set.range (algebraMap F (AdjoinRoot p)) := by
  let E := AdjoinRoot p
  by_contra h
  push Not at h
  choose m hm_pos hm_mem using fun i : Fin (NumberField.Units.rank E) ↦ h (NumberField.Units.fundSystem E i)
  let y_F (i : Fin (NumberField.Units.rank E)) : (𝓞 F)ˣ :=
    let r : F := (hm_mem i).choose
    have hr : algebraMap F E r = (NumberField.Units.fundSystem E i ^ m i : E) := (hm_mem i).choose_spec
    have hr_int : IsIntegral ℤ r := by
      have h1 : IsIntegral ℤ (algebraMap F E r) := by
        rw [hr]; exact IsIntegral.pow (RingOfIntegers.isIntegral_coe _) _
      exact isIntegral_algebraMap_iff.mp h1
    have hrinv_int : IsIntegral ℤ r⁻¹ := by
      have h1 : IsIntegral ℤ (algebraMap F E r⁻¹) := by
        rw [map_inv₀, hr, ← inv_pow, show ((NumberField.Units.fundSystem E i : 𝓞 E) : E)⁻¹ =
          (((NumberField.Units.fundSystem E i)⁻¹ : (𝓞 E)ˣ) : E) by simp]
        exact IsIntegral.pow (RingOfIntegers.isIntegral_coe _) _
      exact isIntegral_algebraMap_iff.mp h1
    ⟨⟨r, hr_int⟩, ⟨r⁻¹, hrinv_int⟩, Subtype.ext (mul_inv_cancel₀ fun h0 ↦ by
      have hz := congrArg (algebraMap F E) h0; rw [hr, map_zero] at hz; simp at hz),
     Subtype.ext (inv_mul_cancel₀ fun h0 ↦ by
      have hz := congrArg (algebraMap F E) h0; rw [hr, map_zero] at hz; simp at hz)⟩
  let ι_OE : (𝓞 F)ˣ →* (𝓞 E)ˣ :=
    Units.map (RingOfIntegers.mapRingHom (algebraMap F E)).toMonoidHom
  let f : Additive (𝓞 F)ˣ →ₗ[ℤ] Additive ((𝓞 E)ˣ ⧸ NumberField.Units.torsion E) :=
    ((MonoidHom.toAdditive (QuotientGroup.mk' (NumberField.Units.torsion E))).comp
      (MonoidHom.toAdditive ι_OE)).toIntLinearMap
  have hli : LinearIndependent ℤ (fun i : Fin (NumberField.Units.rank E) ↦ Additive.ofMul (y_F i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hfc := congrArg f hc
    rw [map_sum] at hfc
    have hfi (j : Fin (NumberField.Units.rank E)) :
        f (Additive.ofMul (y_F j)) = (m j : ℤ) • NumberField.Units.basisModTorsion E j := by
      have hι : ι_OE (y_F j) = NumberField.Units.fundSystem E j ^ m j := by
        ext; exact (hm_mem j).choose_spec
      change Additive.ofMul (QuotientGroup.mk (ι_OE (y_F j))) = _
      rw [hι, QuotientGroup.mk_pow, ← zpow_natCast, ← NumberField.Units.fundSystem_mk E j]
      simp
    simp_rw [map_smul, hfi, smul_smul] at hfc
    have h0 := (Fintype.linearIndependent_iff.mp
      (NumberField.Units.basisModTorsion E).linearIndependent)
      (fun j ↦ c j * (m j : ℤ)) hfc i
    exact (mul_eq_zero.mp h0).resolve_right (Int.natCast_ne_zero.mpr (hm_pos i).ne')
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, NumberField.Units.finrank_eq F] at hle
  exact absurd hle (not_le.mpr (hyperbolic_rank_lt hsplit hhyp hp))

end HyperbolicField

end Lib.HilbertGalois.Carayol
