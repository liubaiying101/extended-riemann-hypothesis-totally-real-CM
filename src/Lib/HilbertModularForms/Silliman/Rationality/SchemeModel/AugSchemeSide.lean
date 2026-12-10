module

public import Lib.HilbertModularForms.Silliman.Rationality.AugComplexModel
public import Lib.HilbertModularForms.Silliman.Rationality.AugSheetLifts
public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaForms
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.CoverSheetLifts
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.DimensionEq
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.LevelSepForms
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.NullFiberCount
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.NullFiberMatch
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.TorsionOddLevel
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.WronskianImmersion
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspSheets
import Lib.HilbertModularForms.Silliman.Rationality.AugThetaModularity
import Lib.HilbertModularForms.Silliman.Rationality.GammaPrincipalLevels
import Lib.HilbertModularForms.Silliman.Rationality.NoetherNormCover
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.LevelSepPoint
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.SheetLiftsLe
import Mathlib.Tactic.HaveI

/-!
# Scheme-Side Inputs for the Augmented Theta Model, Discharged (`SchemeModel.AugSchemeSide`)

Let `X` be a concrete RM family of level `i` for the parameters `(n, r)`, and consider the
augmented theta coordinates `rmAugNullForm` at the parameters `(n, r ^ i * r)` (weight `2 · 2^g`
forms for `Γ₁ = augThetaLevelGroup P cl e n (r ^ i * r) hM`).

* `countable_rmAugNullForm_fiber` (key input): the projective augmented theta-null point
  determines `τ` up to countably many choices.
* `exists_aug_noetherNorm_card` (item (a)): the augmented theta coordinates have a cone Noether
  normalization of **exact** dimension `g = [F : ℚ]`.
* `exists_aug_scheme_side_sheet_lifts` (items (a)–(e) for `Y₀`, unconditional): there are a
  sheared Noether normalization `Λ'` of dimension `g`, a primitive coordinate `α = A / f₀^m`
  with monic irreducible polynomial `R`, and a bad locus `B`, such that all sheet lifts exist for
  the exact invariance group `Γ₀` of `(x, α)`, and
  `Γ₁ ≤ Γ₀ ≤ GammaPrincipal P (natIdeal F hM₀) cl`, `M₀ = r ^ i * (r * r * n)`.
* `exists_aug_scheme_side_sheet_lifts_gamma`: hence `Γ₀ ≤ Gamma P 𝔫 cl` for every `𝔫 ∣ M₀`.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField NumberField.InfinitePlace Polynomial Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- `GammaPrincipal P 𝔪 cl` is antitone in the level: `𝔪 ≤ 𝔪'` gives
`GammaPrincipal P 𝔪 cl ≤ GammaPrincipal P 𝔪' cl`. -/
theorem gammaPrincipal_mono (P : PolarizationData F) {𝔪 𝔪' : (Ideal (𝓞 F))⁰} (h : 𝔪.1 ≤ 𝔪'.1)
    (cl : NarrowClassGroup F) : GammaPrincipal P 𝔪 cl ≤ GammaPrincipal P 𝔪' cl :=
  inf_le_inf_left _ (Subgroup.comap_mono (Subgroup.map_mono (IsDedekindDomain.FiniteAdeleRing.principalLevel_mono F (Fin 2) h)))

variable {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e : F}
  {he : IsOddPolChoice (P.t cl) p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)))]
  [Fintype (RMLevelIndex (P.t cl) e ((r ^ i * r) * (r ^ i * r) * n))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

/-- **Key input:** the projective point of the augmented theta coordinates at the parameters
`(n, r ^ i * r)` has countable fibres on `ℍ^F`. -/
theorem countable_rmAugNullForm_fiber (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (hr' : Odd (r ^ i * r)) (hr1' : 1 < r ^ i * r) (τ₀ : HilbertHalfSpace F) :
    {τ : HilbertHalfSpace F |
      ∀ a b : RMLevelIndex (P.t cl) e ((r ^ i * r) * (r ^ i * r) * n) ⊕ Unit,
        (rmAugNullForm P cl he hn hr' a).1 τ * (rmAugNullForm P cl he hn hr' b).1 τ₀ =
          (rmAugNullForm P cl he hn hr' b).1 τ * (rmAugNullForm P cl he hn hr' a).1 τ₀}.Countable :=
  countable_augNull_fiber_of_orbit P cl he hn hr' hr1' (fun τ₁ τ₂ h ↦ by
    obtain ⟨γ, -, hγ⟩ := exists_gammaPrincipal_one_smul_eq_of_levelCoord_proportional P cl X
      (levelCoord_proportional_of_null_proportional (P.t cl) he hn hr hr1 i h)
    exact ⟨γ, hγ⟩) τ₀

/-- **Exact dimension (item (a)):** the augmented theta coordinates at `(n, r ^ i * r)` have a
cone Noether normalization of dimension exactly `g = [F : ℚ]`. -/
theorem exists_aug_noetherNorm_card (hF : 2 ≤ Module.finrank ℚ F)
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (hr' : Odd (r ^ i * r)) (hr1' : 1 < r ^ i * r)
    (hM : 8 * ((r ^ i * r) * (r ^ i * r) * n) * polDegree (P.t cl) e ≠ 0) :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    ∃ Λ : Fin (Fintype.card (InfinitePlace F) + 1) →
        RMLevelIndex (P.t cl) e ((r ^ i * r) * (r ^ i * r) * n) ⊕ Unit → ℂ,
      (∑ a, Λ 0 a • rmAugNullForm P cl he hn hr' a) ≠ 0 ∧
      TauCeti.IsNoetherNormalization.{0} ℂ Λ
        (fun a ↦ algebraMap (HolomorphicHalfSpaceRing F)
          (FractionRing (HolomorphicHalfSpaceRing F)) (rmAugNullForm P cl he hn hr' a)) := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  have hθ_ne : ∃ a, rmAugNullForm P cl he hn hr' a ≠ 0 := by
    obtain ⟨a, ha⟩ := exists_rmAugNullForm_ne_zero P cl he hn hr' hr1'
      (fun _ ↦ ⟨Complex.I, by simp⟩)
    exact ⟨a, fun h0 ↦ ha (by rw [h0]; rfl)⟩
  obtain ⟨d, Λ, hd, hΛ0, hNN, -⟩ := exists_noetherNorm_classicalSubgroup
    (hasSubpolyGrowth_augThetaLevelGroup P cl e n (r ^ i * r) hM)
    (Nat.mul_pos two_pos (pow_pos two_pos (Module.finrank ℚ F)))
    (rmAugNullForm P cl he hn hr') (rmAugNullForm_mem P cl he hn hr' hF hr1' hM) hθ_ne
  have hge := card_infinitePlace_le_of_isNoetherNormalization (rmAugNullForm P cl he hn hr')
    hNN hΛ0 (countable_rmAugNullForm_fiber X hr' hr1')
  obtain rfl : d = Fintype.card (InfinitePlace F) := le_antisymm hd hge
  exact ⟨Λ, hΛ0, hNN⟩

/-- **Scheme-side inputs (a)–(e) for the augmented theta model, discharged.** For a concrete RM
family `X` of level `i`, the augmented theta coordinates `θ = rmAugNullForm` at `(n, r ^ i * r)`
have a sheared Noether normalization `Λ'` of dimension `g` (`f₀ = Λ'₀ · θ`,
`f_k = Λ'_{k+1} · θ` without common zero), a primitive coordinate `α = A / f₀^m` with monic
irreducible polynomial `R` (annihilating `α` on all of `{f₀ ≠ 0}`), and a bad locus `B` such that
all sheet lifts exist for the exact invariance group `Γ₀` of `(x, α)`, where
`augThetaLevelGroup ≤ Γ₀ ≤ GammaPrincipal P (natIdeal F hM₀) cl`. -/
theorem exists_aug_scheme_side_sheet_lifts (hF : 2 ≤ Module.finrank ℚ F)
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (hr' : Odd (r ^ i * r)) (hr1' : 1 < r ^ i * r)
    (hM : 8 * ((r ^ i * r) * (r ^ i * r) * n) * polDegree (P.t cl) e ≠ 0)
    (hM₀ : r ^ i * (r * r * n) ≠ 0) :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    ∃ (Λ' : Fin (Fintype.card (InfinitePlace F) + 1) →
        RMLevelIndex (P.t cl) e ((r ^ i * r) * (r ^ i * r) * n) ⊕ Unit → ℂ)
      (f₀ : HolomorphicHalfSpaceRing F)
      (f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F)
      (m : ℕ) (A : HolomorphicHalfSpaceRing F) (d : ℕ)
      (R : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X])
      (B : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
      (Γ₀ : Subgroup (GL (Fin 2) F)),
      TauCeti.IsNoetherNormalization.{0} ℂ Λ'
        (fun a ↦ algebraMap (HolomorphicHalfSpaceRing F)
          (FractionRing (HolomorphicHalfSpaceRing F)) (rmAugNullForm P cl he hn hr' a)) ∧
      f₀ = ∑ a, Λ' 0 a • rmAugNullForm P cl he hn hr' a ∧
      (∀ k, f_basis k = ∑ a, Λ' k.succ a • rmAugNullForm P cl he hn hr' a) ∧
      f₀ ≠ 0 ∧ (∀ τ, f₀.1 τ ≠ 0 ∨ ∃ k, (f_basis k).1 τ ≠ 0) ∧
      0 < m ∧ A ∈ classicalSubgroupSubmodule (augThetaLevelGroup P cl e n (r ^ i * r) hM)
        ((m * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ) ∧
      0 < d ∧ R.Monic ∧ R.natDegree = d ∧
      Irreducible (R.map (algebraMap (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
        (FractionRing (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)))) ∧
      (∀ τ, f₀.1 τ ≠ 0 →
        (R.map (MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ))).eval
          (A.1 τ / f₀.1 τ ^ m) = 0) ∧
      augThetaLevelGroup P cl e n (r ^ i * r) hM ≤ Γ₀ ∧
      Γ₀ ≤ GammaPrincipal P (natIdeal F hM₀) cl ∧
      (∀ γ ∈ Γ₀, ∀ τ, f₀.1 τ ≠ 0 → f₀.1 (γ • τ) ≠ 0 ∧
        (∀ k, (f_basis k).1 (γ • τ) / f₀.1 (γ • τ) = (f_basis k).1 τ / f₀.1 τ) ∧
        A.1 (γ • τ) / f₀.1 (γ • τ) ^ m = A.1 τ / f₀.1 τ ^ m) ∧
      HasSheetLifts Γ₀ f₀ f_basis (fun τ ↦ A.1 τ / f₀.1 τ ^ m) d R B := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  have hw : 0 < 2 * 2 ^ Module.finrank ℚ F := Nat.mul_pos two_pos (pow_pos two_pos _)
  have hθ_mem := rmAugNullForm_mem P cl he hn hr' hF hr1' hM
  have hfib := countable_rmAugNullForm_fiber X hr' hr1'
  -- (a): Noether normalization of exact dimension `g`, then cusp escape.
  obtain ⟨Λ, hΛ0, hNN⟩ := exists_aug_noetherNorm_card hF X hr' hr1' hM
  obtain ⟨Λ', B_cusp, hNN', hΛ'0, hno_common, hB_cusp, hcusp⟩ :=
    exists_aug_cusp_escape hF P cl he hn hr' hr1' hM Fintype.card_pos hNN hΛ0
  have hmem (a : RMLevelIndex (P.t cl) e ((r ^ i * r) * (r ^ i * r) * n) ⊕ Unit → ℂ) :
      ∑ j, a j • rmAugNullForm P cl he hn hr' j ∈
        classicalSubgroupSubmodule (augThetaLevelGroup P cl e n (r ^ i * r) hM)
          (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hθ_mem j)
  -- Algebraic independence of the Noether coordinates.
  let emb : HolomorphicHalfSpaceRing F →ₐ[ℂ] FractionRing (HolomorphicHalfSpaceRing F) :=
    IsScalarTower.toAlgHom ℂ _ _
  have hlin (j : Fin (Fintype.card (InfinitePlace F) + 1)) :
      ∑ a, Λ' j a • emb (rmAugNullForm P cl he hn hr' a) =
        emb (∑ a, Λ' j a • rmAugNullForm P cl he hn hr' a) := by
    simp [map_sum, map_smul]
  have hy0 : ∑ a, Λ' 0 a • emb (rmAugNullForm P cl he hn hr' a) ≠ 0 := by
    rw [hlin 0]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hΛ'0
  have hind : Function.Injective (MvPolynomial.eval₂Hom
      (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
      (fun k : Fin (Fintype.card (InfinitePlace F)) ↦
        algebraMap (HolomorphicHalfSpaceRing F) _
          (∑ a, Λ' k.succ a • rmAugNullForm P cl he hn hr' a) /
        algebraMap (HolomorphicHalfSpaceRing F) _
          (∑ a, Λ' 0 a • rmAugNullForm P cl he hn hr' a))) := by
    have hEq : (fun k : Fin (Fintype.card (InfinitePlace F)) ↦
        algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
          (∑ a, Λ' k.succ a • rmAugNullForm P cl he hn hr' a) /
        algebraMap (HolomorphicHalfSpaceRing F) _
          (∑ a, Λ' 0 a • rmAugNullForm P cl he hn hr' a)) =
        fun j : Fin (Fintype.card (InfinitePlace F)) ↦
          (∑ a, Λ' j.succ a • emb (rmAugNullForm P cl he hn hr' a)) /
            (∑ a, Λ' 0 a • emb (rmAugNullForm P cl he hn hr' a)) :=
      funext fun k ↦ (congrArg₂ (· / ·) (hlin k.succ) (hlin 0)).symm
    rw [hEq]
    exact algIndep_ratios_of_isNoetherNormalization hNN' hy0
  -- Slash invariance under the theta congruence group.
  have hinv (a : RMLevelIndex (P.t cl) e ((r ^ i * r) * (r ^ i * r) * n) ⊕ Unit → ℂ)
      (γ : GL (Fin 2) F) (hγ : γ ∈ rmThetaCongSubgroup (P.t cl) e n (r ^ i * r)) :
      slash (((2 * 2 ^ Module.finrank ℚ F : ℕ)) : ℤ) γ
        (∑ j, a j • rmAugNullForm P cl he hn hr' j).1 =
        (∑ j, a j • rmAugNullForm P cl he hn hr' j).1 := by
    funext τ
    simp only [slash]
    rw [holomorphic_sum_smul_apply, holomorphic_sum_smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h' : automorphyFactor (((2 * 2 ^ Module.finrank ℚ F : ℕ)) : ℤ) γ τ *
        (rmAugNullForm P cl he hn hr' j).1 (γ • τ) = (rmAugNullForm P cl he hn hr' j).1 τ :=
      congrFun (slash_rmAugNullCoords (P.t cl) he hn hr' hr1' hγ j) τ
    rw [mul_left_comm, h']
  -- (d): generic immersion and the Wronskian bad locus.
  have hJ := exists_hasFDerivAt_equiv_of_isNoetherNormalization (rmAugNullForm P cl he hn hr')
    hNN' hΛ'0 hfib
  obtain ⟨B_imm, hB_imm, himm⟩ := exists_immersion_badLocus_aug hF P cl hM hw
    (hinv (Λ' 0)) (fun k ↦ hinv (Λ' k.succ)) hΛ'0 hJ
  -- (e): the level groups.
  have hdvd : r ^ i * (r * r * n) ∣ 8 * ((r ^ i * r) * (r ^ i * r) * n) * polDegree (P.t cl) e :=
    ⟨8 * r ^ i * polDegree (P.t cl) e, by ring⟩
  have hlevel : (natIdeal F hM).1 ≤ (natIdeal F hM₀).1 :=
    Ideal.span_singleton_le_span_singleton.mpr (Nat.cast_dvd_cast hdvd)
  have hΓ₁G : augThetaLevelGroup P cl e n (r ^ i * r) hM ≤
      GammaPrincipal P (natIdeal F hM₀) cl :=
    inf_le_right.trans (gammaPrincipal_mono P hlevel cl)
  have hG : GammaPrincipal P (natIdeal F hM₀) cl ≤ GammaPrincipal P 1 cl :=
    gammaPrincipal_le_one P _ cl
  -- (b), (c): the level theta ratio forms separate orbits of the level-`M₀` group.
  have hfin : Finite (RMLevelIndex (P.t cl) e (r * r * n)) :=
    finite_rmLevelIndex (P.t cl) he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  obtain ⟨m, A, d, R, B, Γ₀, hm, hA, hd, hR_monic, hR_deg, hR_irred, hR_ann, hΓ₁Γ₀, hΓ₀G, hinvΓ₀,
    hlifts⟩ := exists_cover_sheet_lifts_le P cl
      (hasSubpolyGrowth_augThetaLevelGroup P cl e n (r ^ i * r) hM) hΓ₁G hG
      (fun g hg γ hγ ↦ conj_mem_augThetaLevelGroup P cl e n (r ^ i * r) hM (hG hg) hγ) hw
      (hmem (Λ' 0)) hΛ'0 (fun k ↦ hmem (Λ' k.succ)) hno_common hind
      (fun p : (RMLevelIndex (P.t cl) e (r * r * n) ×
          RMLevelIndex (P.t cl) e (r ^ i * (r * r * n))) ×
          (RMLevelIndex (P.t cl) e (r * r * n) ×
          RMLevelIndex (P.t cl) e (r ^ i * (r * r * n))) ↦
        rmLevelRatioForm (P.t cl) he hn r i p.1 p.2)
      (fun p ↦ rmLevelRatioForm_mem hF P cl he hn hr hr1 i hM p.1 p.2)
      (fun τ₁ τ₂ h₁ h₂ _ hrat ↦ by
        obtain ⟨hη, -⟩ := exists_gammaPrincipal_one_smul_eq_of_rmLevelRatioForm_eq P cl X h₁ h₂
          (fun c c' ↦ hrat (c, c'))
        obtain ⟨γ, hγ, hγτ⟩ := exists_gammaPrincipal_level_smul_eq_of_ηU_eq X hM₀ hη
        exact ⟨γ⁻¹, inv_mem hγ, by rw [← hγτ, inv_smul_smul]⟩)
      hB_imm himm hB_cusp hcusp
  exact ⟨Λ', _, _, m, A, d, R, B, Γ₀, hNN', rfl, fun _ ↦ rfl, hΛ'0, hno_common, hm, hA, hd,
    hR_monic, hR_deg, hR_irred, hR_ann, hΓ₁Γ₀, hΓ₀G, hinvΓ₀, hlifts⟩

/-- **Scheme-side inputs for the augmented theta model with `Γ₀ ≤ Gamma P 𝔫 cl`:** for every
nonzero integral ideal `𝔫` dividing `M₀ = r ^ i * (r * r * n)` (i.e. `(M₀) ≤ 𝔫`), the exact
invariance group `Γ₀` of `exists_aug_scheme_side_sheet_lifts` satisfies `Γ₀ ≤ Gamma P 𝔫 cl`. -/
theorem exists_aug_scheme_side_sheet_lifts_gamma (hF : 2 ≤ Module.finrank ℚ F)
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (hr' : Odd (r ^ i * r)) (hr1' : 1 < r ^ i * r)
    (hM : 8 * ((r ^ i * r) * (r ^ i * r) * n) * polDegree (P.t cl) e ≠ 0)
    (hM₀ : r ^ i * (r * r * n) ≠ 0) (𝔫 : (Ideal (𝓞 F))⁰)
    (h𝔫 : (natIdeal F hM₀).1 ≤ 𝔫.1) :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    ∃ (Λ' : Fin (Fintype.card (InfinitePlace F) + 1) →
        RMLevelIndex (P.t cl) e ((r ^ i * r) * (r ^ i * r) * n) ⊕ Unit → ℂ)
      (f₀ : HolomorphicHalfSpaceRing F)
      (f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F)
      (m : ℕ) (A : HolomorphicHalfSpaceRing F) (d : ℕ)
      (R : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X])
      (B : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
      (Γ₀ : Subgroup (GL (Fin 2) F)),
      TauCeti.IsNoetherNormalization.{0} ℂ Λ'
        (fun a ↦ algebraMap (HolomorphicHalfSpaceRing F)
          (FractionRing (HolomorphicHalfSpaceRing F)) (rmAugNullForm P cl he hn hr' a)) ∧
      f₀ = ∑ a, Λ' 0 a • rmAugNullForm P cl he hn hr' a ∧
      (∀ k, f_basis k = ∑ a, Λ' k.succ a • rmAugNullForm P cl he hn hr' a) ∧
      f₀ ≠ 0 ∧ (∀ τ, f₀.1 τ ≠ 0 ∨ ∃ k, (f_basis k).1 τ ≠ 0) ∧
      0 < m ∧ A ∈ classicalSubgroupSubmodule (augThetaLevelGroup P cl e n (r ^ i * r) hM)
        ((m * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ) ∧
      0 < d ∧ R.Monic ∧ R.natDegree = d ∧
      Irreducible (R.map (algebraMap (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
        (FractionRing (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)))) ∧
      (∀ τ, f₀.1 τ ≠ 0 →
        (R.map (MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ))).eval
          (A.1 τ / f₀.1 τ ^ m) = 0) ∧
      augThetaLevelGroup P cl e n (r ^ i * r) hM ≤ Γ₀ ∧
      Γ₀ ≤ Gamma P 𝔫 cl ∧
      (∀ γ ∈ Γ₀, ∀ τ, f₀.1 τ ≠ 0 → f₀.1 (γ • τ) ≠ 0 ∧
        (∀ k, (f_basis k).1 (γ • τ) / f₀.1 (γ • τ) = (f_basis k).1 τ / f₀.1 τ) ∧
        A.1 (γ • τ) / f₀.1 (γ • τ) ^ m = A.1 τ / f₀.1 τ ^ m) ∧
      HasSheetLifts Γ₀ f₀ f_basis (fun τ ↦ A.1 τ / f₀.1 τ ^ m) d R B := by
  obtain ⟨Λ', f₀, f_basis, m, A, d, R, B, Γ₀, hNN', hf₀, hfb, hΛ'0, hno_common, hm, hA, hd,
    hR_monic, hR_deg, hR_irred, hR_ann, hΓ₁Γ₀, hΓ₀G, hinvΓ₀, hlifts⟩ :=
    exists_aug_scheme_side_sheet_lifts hF X hr' hr1' hM hM₀
  exact ⟨Λ', f₀, f_basis, m, A, d, R, B, Γ₀, hNN', hf₀, hfb, hΛ'0, hno_common, hm, hA, hd,
    hR_monic, hR_deg, hR_irred, hR_ann, hΓ₁Γ₀, hΓ₀G.trans (gammaPrincipal_le_gamma P h𝔫 cl),
    hinvΓ₀, hlifts⟩

end Lib.HilbertModularForms.Silliman.Rationality
