module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.HolomorphicFracAction
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.HolomorphicMonicDiv
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitNoetherDim
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitNoetherAlg
import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.DimensionEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Modular Quotient, Monic Denominator, and Pointwise Relation Helpers (`OrbitSheetHelpers`)

Builds `OrbitSheetPackage M 𝔫 c₀` (`exists_orbitSheetPackage`) via
`exists_primitive_integral_poly_eval₂`, `isHolomorphic_div_of_monic_eq`, and
`exists_ratioStabilizer_sheet_lifts_le`, with `orbitΓ₁ ≤ Γ₀ ≤ Gamma P 𝔫 c₀` and primitive element
`α = A / f₀^m ∈ ℂ(range (orbitK1ToFracℂ M 𝔫 c₀))`.
-/

@[expose] public section

noncomputable section

open Complex Filter NumberField NumberField.InfinitePlace TauCeti TauCeti.GlobalNumberFields
  TauCeti.HilbertModular Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section Helpers

lemma gl2SmulFracℂ_div_of_slash_eq {k : ℤ} {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {a b : HolomorphicHalfSpaceRing F} (hb : b ≠ 0)
    (ha : slash k γ a.1 = a.1) (hbs : slash k γ b.1 = b.1) :
    let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
    gl2SmulFracℂ hγ (ιH a / ιH b) = ιH a / ιH b := by
  intro ιH
  rw [map_div₀, gl2SmulFracℂ_algebraMap, gl2SmulFracℂ_algebraMap]
  have hb' : ιH b ≠ 0 := (map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr hb
  have hgb' : ιH (gl2SmulHol hγ b) ≠ 0 :=
    (map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr
      ((map_ne_zero_iff _ (gl2SmulHol hγ).injective).mpr hb)
  rw [div_eq_div_iff hgb' hb', ← map_mul, ← map_mul]
  congr 1; apply Subtype.ext; funext τ
  refine mul_left_cancel₀ (automorphyFactor_ne_zero_of_gl k γ τ) ?_
  have ea := congrFun ha τ; have eb := congrFun hbs τ
  change automorphyFactor k γ τ * a.1 (γ • τ) = a.1 τ at ea
  change automorphyFactor k γ τ * b.1 (γ • τ) = b.1 τ at eb
  change automorphyFactor k γ τ * (a.1 (γ • τ) * b.1 τ) =
    automorphyFactor k γ τ * (a.1 τ * b.1 (γ • τ))
  calc automorphyFactor k γ τ * (a.1 (γ • τ) * b.1 τ)
      = (automorphyFactor k γ τ * a.1 (γ • τ)) * b.1 τ := by ring
    _ = a.1 τ * (automorphyFactor k γ τ * b.1 (γ • τ)) := by rw [ea, eb]
    _ = _ := by ring

lemma slash_eq_of_gl2SmulFracℂ_div_eq {k : ℤ} {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {a b : HolomorphicHalfSpaceRing F} (hb : b ≠ 0) (hbs : slash k γ b.1 = b.1)
    (heq : gl2SmulFracℂ hγ
      (algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) a /
        algebraMap _ _ b) = algebraMap _ _ a / algebraMap _ _ b) :
    slash k γ a.1 = a.1 := by
  let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
  rw [map_div₀, gl2SmulFracℂ_algebraMap, gl2SmulFracℂ_algebraMap] at heq
  have hb' : ιH b ≠ 0 := (map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr hb
  have hgb' : ιH (gl2SmulHol hγ b) ≠ 0 :=
    (map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr
      ((map_ne_zero_iff _ (gl2SmulHol hγ).injective).mpr hb)
  rw [div_eq_div_iff hgb' hb', ← map_mul, ← map_mul] at heq
  have hmul : gl2SmulHol hγ a * b = a * gl2SmulHol hγ b := IsFractionRing.injective _ _ heq
  have hring : gl2SlashHol k γ hγ a * b = a * b := by
    apply Subtype.ext; funext τ
    have hm := congrFun (congrArg Subtype.val hmul) τ
    have eb := congrFun hbs τ
    change a.1 (γ • τ) * b.1 τ = a.1 τ * b.1 (γ • τ) at hm
    change automorphyFactor k γ τ * b.1 (γ • τ) = b.1 τ at eb
    change automorphyFactor k γ τ * a.1 (γ • τ) * b.1 τ = a.1 τ * b.1 τ
    calc automorphyFactor k γ τ * a.1 (γ • τ) * b.1 τ
        = automorphyFactor k γ τ * (a.1 (γ • τ) * b.1 τ) := by ring
      _ = automorphyFactor k γ τ * (a.1 τ * b.1 (γ • τ)) := by rw [hm]
      _ = a.1 τ * (automorphyFactor k γ τ * b.1 (γ • τ)) := by ring
      _ = a.1 τ * b.1 τ := by rw [eb]
  exact congrArg Subtype.val (mul_right_cancel₀ hb hring)

omit [NumberField.IsTotallyReal F] in
lemma exists_hol_div_pow_of_monic {d : ℕ}
    {f₀ : HolomorphicHalfSpaceRing F} (hf₀ : f₀ ≠ 0)
    (fb : Fin d → HolomorphicHalfSpaceRing F)
    {α : FractionRing (HolomorphicHalfSpaceRing F)}
    {R : (MvPolynomial (Fin d) ℂ)[X]} (hR_monic : R.Monic) (hR_pos : 0 < R.natDegree)
    (hR_eval : R.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ _)
      (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) (fb k) /
        algebraMap _ _ f₀)) α = 0) :
    ∃ (m : ℕ) (A : HolomorphicHalfSpaceRing F), 0 < m ∧
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) A /
        algebraMap _ _ (f₀ ^ m) = α := by
  let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
  let e := R.natDegree
  let m := max 1 ((Finset.range e).sup fun j ↦ (R.coeff j).totalDegree)
  have hm_pos : 0 < m := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective (HolomorphicHalfSpaceRing F)⁰ α
  have hα : α = ιH a / ιH b.1 := by rw [← hab]; exact IsFractionRing.mk'_eq_div b
  have hb : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hH_ne : b.1 * f₀ ≠ 0 := mul_ne_zero hb hf₀
  obtain ⟨τ₀, hτ₀⟩ := exists_apply_ne_zero_of_ne_zero hH_ne
  let c (j : Fin e) : HolomorphicHalfSpaceRing F := homogEval (m * (e - j.1)) (R.coeff j.1) f₀ fb
  have hmonic (τ : HilbertHalfSpace F) (hτ : (b.1 * f₀).1 τ ≠ 0) :
      ((a * f₀ ^ (m + 1)).1 τ / (b.1 * f₀).1 τ) ^ e +
        ∑ j : Fin e, (c j).1 τ * ((a * f₀ ^ (m + 1)).1 τ / (b.1 * f₀).1 τ) ^ j.1 = 0 := by
    have hτb : b.1.1 τ ≠ 0 := (mul_ne_zero_iff.mp hτ).1
    have hτ0 : f₀.1 τ ≠ 0 := (mul_ne_zero_iff.mp hτ).2
    have hq : (a * f₀ ^ (m + 1)).1 τ / (b.1 * f₀).1 τ = (a.1 τ / b.1.1 τ) * f₀.1 τ ^ m := by
      change (a.1 τ * f₀.1 τ ^ (m + 1)) / (b.1.1 τ * f₀.1 τ) = _
      rw [pow_succ]; field_simp [hτb, hτ0]
    rw [hq]
    have hRτ := eval_algDep_div_at_halfSpace hf₀ hb fb (hα ▸ hR_eval) hτ0 hτb
    let xτ := fun k : Fin d ↦ (fb k).1 τ / f₀.1 τ
    have hterm (j : Fin e) :
        (c j).1 τ * ((a.1 τ / b.1.1 τ) * f₀.1 τ ^ m) ^ j.1 =
          f₀.1 τ ^ (m * e) * (MvPolynomial.eval xτ (R.coeff j.1) * (a.1 τ / b.1.1 τ) ^ j.1) := by
      have hdeg : (R.coeff j.1).totalDegree ≤ m * (e - j.1) := by
        have h1 : (R.coeff j.1).totalDegree ≤ m :=
          (Finset.le_sup (f := fun i ↦ (R.coeff i).totalDegree)
            (Finset.mem_range.mpr j.2)).trans (le_max_right _ _)
        exact h1.trans (Nat.le_mul_of_pos_right m (Nat.sub_pos_of_lt j.2))
      rw [homogEval_hol_apply, homogEval_eq_pow_mul_eval₂ hdeg hτ0, mul_pow, ← pow_mul]
      have hp : f₀.1 τ ^ (m * (e - j.1)) * f₀.1 τ ^ (m * j.1) = f₀.1 τ ^ (m * e) := by
        rw [← pow_add, ← mul_add, Nat.sub_add_cancel j.2.le]
      change f₀.1 τ ^ (m * (e - j.1)) * MvPolynomial.eval xτ (R.coeff j.1) *
        ((a.1 τ / b.1.1 τ) ^ j.1 * f₀.1 τ ^ (m * j.1)) = _
      rw [← hp]; ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), mul_pow, ← pow_mul, mul_comm ((a.1 τ / b.1.1 τ) ^ e),
      ← Finset.mul_sum, ← mul_add]
    have hexp : (a.1 τ / b.1.1 τ) ^ e +
        ∑ j : Fin e, MvPolynomial.eval xτ (R.coeff j.1) * (a.1 τ / b.1.1 τ) ^ j.1 =
        (R.map (MvPolynomial.eval xτ)).eval (a.1 τ / b.1.1 τ) := by
      rw [Polynomial.eval_eq_sum_range' (n := e + 1) (by rw [hR_monic.natDegree_map]; exact Nat.lt_succ_self e),
        Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
      simp only [Polynomial.coeff_map]
      rw [show R.coeff e = 1 from hR_monic.leadingCoeff, map_one, one_mul, add_comm]
    rw [hexp, hRτ, mul_zero]
  obtain ⟨Af, hAf_hol, hAf_eq⟩ := isHolomorphic_div_of_monic_eq
    (a * f₀ ^ (m + 1)).2 (b.1 * f₀).2 ⟨τ₀, hτ₀⟩ hR_pos (fun j ↦ (c j).2) hmonic
  let A : HolomorphicHalfSpaceRing F := ⟨Af, hAf_hol⟩
  have hAb : A * b.1 = a * f₀ ^ m := by
    refine mul_right_cancel₀ hf₀ ?_
    apply Subtype.ext; funext τ
    have := hAf_eq τ
    change Af τ * (b.1.1 τ * f₀.1 τ) = a.1 τ * f₀.1 τ ^ (m + 1) at this
    change Af τ * b.1.1 τ * f₀.1 τ = a.1 τ * f₀.1 τ ^ m * f₀.1 τ
    rw [pow_succ, ← mul_assoc, ← mul_assoc] at this; exact this
  refine ⟨m, A, hm_pos, ?_⟩
  rw [hα, div_eq_div_iff
    ((map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr (pow_ne_zero m hf₀))
    ((map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr hb), ← map_mul, ← map_mul, hAb]

omit [NumberField.IsTotallyReal F] in
lemma eval_rat_rel_at_halfSpace {d m : ℕ}
    {f₀ A a b : HolomorphicHalfSpaceRing F} (hf₀ : f₀ ≠ 0) (hb : b ≠ 0)
    (fb : Fin d → HolomorphicHalfSpaceRing F)
    (D : MvPolynomial (Fin d) ℂ) (N : (MvPolynomial (Fin d) ℂ)[X])
    (hrel : MvPolynomial.eval₂Hom (algebraMap ℂ _)
        (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) (fb k) /
          algebraMap _ _ f₀) D * (algebraMap _ _ a / algebraMap _ _ b) =
      N.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ _)
        (fun k ↦ algebraMap _ _ (fb k) / algebraMap _ _ f₀))
        (algebraMap _ _ A / algebraMap _ _ (f₀ ^ m)))
    {τ : HilbertHalfSpace F} (hτ0 : f₀.1 τ ≠ 0) (hτb : b.1 τ ≠ 0) :
    MvPolynomial.eval (fun k ↦ (fb k).1 τ / f₀.1 τ) D * (a.1 τ / b.1 τ) =
      (N.map (MvPolynomial.eval (fun k ↦ (fb k).1 τ / f₀.1 τ))).eval (A.1 τ / f₀.1 τ ^ m) := by
  let dC := max D.totalDegree (N.support.sup fun n ↦ (N.coeff n).totalDegree)
  let degN := N.natDegree
  let Lh : HolomorphicHalfSpaceRing F := homogEval dC D f₀ fb * a * f₀ ^ (m * degN)
  let Rh : HolomorphicHalfSpaceRing F :=
    b * ∑ n ∈ N.support, homogEval dC (N.coeff n) f₀ fb * A ^ n * f₀ ^ (m * (degN - n))
  have hfac_any {K : Type} [Field K] [Algebra ℂ K] (φ : HolomorphicHalfSpaceRing F →ₐ[ℂ] K)
      (hφ0 : φ f₀ ≠ 0) (hφb : φ b ≠ 0) :
      φ Lh - φ Rh = φ f₀ ^ (dC + m * degN) * φ b *
        (MvPolynomial.eval₂ (algebraMap ℂ K) (fun k ↦ φ (fb k) / φ f₀) D * (φ a / φ b) -
          N.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ K) (fun k ↦ φ (fb k) / φ f₀))
            (φ A / φ f₀ ^ m)) := by
    have hL : φ Lh = φ f₀ ^ (dC + m * degN) * φ b *
        (MvPolynomial.eval₂ (algebraMap ℂ K) (fun k ↦ φ (fb k) / φ f₀) D * (φ a / φ b)) := by
      simp only [Lh, map_mul, map_pow, map_homogEval, pow_add]
      rw [homogEval_eq_pow_mul_eval₂ (le_max_left _ _) hφ0]
      dsimp only [dC]; field_simp [hφb]
    have hR : φ Rh = φ f₀ ^ (dC + m * degN) * φ b *
        N.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ K) (fun k ↦ φ (fb k) / φ f₀))
          (φ A / φ f₀ ^ m) := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      simp only [Rh, map_mul, map_sum, map_pow, map_homogEval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hdC : (N.coeff n).totalDegree ≤ dC :=
        (Finset.le_sup (f := fun i ↦ (N.coeff i).totalDegree) hn).trans (le_max_right _ _)
      have hnN : n ≤ degN := Polynomial.le_natDegree_of_mem_supp n hn
      rw [homogEval_eq_pow_mul_eval₂ hdC hφ0, div_pow, ← pow_mul, pow_add]
      have hp : φ f₀ ^ (m * n) * φ f₀ ^ (m * (degN - n)) = φ f₀ ^ (m * degN) := by
        rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hnN]
      have hne : φ f₀ ^ (m * n) ≠ 0 := pow_ne_zero _ hφ0
      change _ = φ f₀ ^ dC * φ f₀ ^ (m * degN) * φ b *
        (MvPolynomial.eval₂ (algebraMap ℂ K) (fun k ↦ φ (fb k) / φ f₀) (N.coeff n) *
          (φ A ^ n / φ f₀ ^ (m * n)))
      field_simp [hne]; rw [← hp]; ring
    rw [hL, hR, mul_sub]
  let emb : HolomorphicHalfSpaceRing F →ₐ[ℂ] FractionRing (HolomorphicHalfSpaceRing F) :=
    IsScalarTower.toAlgHom ℂ _ _
  have hLR : Lh - Rh = 0 := by
    apply IsFractionRing.injective (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
    rw [map_zero]; change emb (Lh - Rh) = 0
    rw [map_sub, hfac_any emb
      ((map_ne_zero_iff emb (IsFractionRing.injective _ _)).mpr hf₀)
      ((map_ne_zero_iff emb (IsFractionRing.injective _ _)).mpr hb)]
    have hsub : MvPolynomial.eval₂ (algebraMap ℂ _) (fun k ↦ emb (fb k) / emb f₀) D * (emb a / emb b) -
        N.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ _) (fun k ↦ emb (fb k) / emb f₀))
          (emb A / emb f₀ ^ m) = 0 := by
      rw [sub_eq_zero, ← map_pow]; exact hrel
    rw [hsub, mul_zero]
  let ev : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ :=
    { toFun := fun f ↦ f.1 τ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have h0 : ev Lh - ev Rh = 0 := by rw [← map_sub, hLR, map_zero]
  rw [hfac_any ev hτ0 hτb] at h0
  have hsub := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (pow_ne_zero _ hτ0) hτb)
  rw [Polynomial.eval_map]; exact sub_eq_zero.mp hsub

end Helpers


end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
