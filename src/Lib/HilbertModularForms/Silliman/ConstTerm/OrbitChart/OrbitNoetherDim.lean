module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.HolomorphicFracAction
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitNoetherAlg
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSegreForms
public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspEscape
public import Lib.HilbertModularForms.Silliman.Rationality.ComplexSheetSurjectivity
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.DimensionEq
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.WronskianImmersion
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFracAct
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SubgroupKoecher
import Lib.HilbertModularForms.Silliman.Rationality.NoetherNormCover
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.HolomorphicRank
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.SheetLiftsLe
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.WronskianSlash
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# Exact Dimension, Cusp-Avoiding Shear, and Immersion Locus for `segreThetaForm` (`OrbitNoetherDim`)

Constructs `OrbitSegreNoether M 𝔫 c₀` (`exists_orbitSegreNoether`): a dimension-`g` cusp-avoiding
sheared Noether normalization of `segreThetaForm M 𝔫 c₀` with `hno_common`, `hL_f0`, `hcusp_zero`,
and `himm`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry Complex Filter NumberField NumberField.InfinitePlace
  TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular Topology UpperHalfPlane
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

section AlgDepAndCountableFibers

private lemma exists_open_countable_fiber_segre (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)] {d : ℕ}
    (Λ : Fin (d + 1) → OrbitBaseSegreCoord M 𝔫 c₀ → ℂ)
    (hNN : TauCeti.IsNoetherNormalization.{0} ℂ Λ
      (fun s ↦ algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (segreThetaForm M 𝔫 c₀ s)))
    (hΛ0 : (∑ s, Λ 0 s • segreThetaForm M 𝔫 c₀ s) ≠ 0) :
    let f₀ := ∑ s, Λ 0 s • segreThetaForm M 𝔫 c₀ s
    let fb := fun k : Fin d ↦ ∑ s, Λ k.succ s • segreThetaForm M 𝔫 c₀ s
    let φ : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin d → ℂ :=
      fun z k ↦ (fb k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z)
    ∃ U : Set (Fin (Fintype.card (InfinitePlace F)) → ℂ),
      IsOpen U ∧ U.Nonempty ∧
      (∀ z ∈ U, z ∈ halfSpaceFinSet F ∧ f₀.1 (halfSpaceOfFin z) ≠ 0) ∧
      DifferentiableOn ℂ φ U ∧ ∀ c : Fin d → ℂ, (U ∩ φ ⁻¹' {c}).Countable := by
  intro f₀ fb φ
  obtain ⟨q₀, hq₀_pt⟩ := orbitAbPairForm_nocommon M c₀ (fun _ ↦ UpperHalfPlane.I)
  have hq₀ : orbitAbPairForm M c₀ q₀ ≠ 0 := fun h0 ↦ hq₀_pt (by rw [h0]; rfl)
  choose Q hQ_ne hQ_ev using fun a : OrbitAbIdx M c₀ ↦
    exists_algDep_over_segre_noether M 𝔫 c₀ Λ hNN hΛ0
      (orbitAbPairForm_div_mem_adjoin_K1 M 𝔫 c₀ a q₀)
  let emb : HolomorphicHalfSpaceRing F →ₐ[ℂ] FractionRing (HolomorphicHalfSpaceRing F) :=
    IsScalarTower.toAlgHom ℂ _ _
  have hlin (j : Fin (d + 1)) :
      ∑ s, Λ j s • emb (segreThetaForm M 𝔫 c₀ s) = emb (∑ s, Λ j s • segreThetaForm M 𝔫 c₀ s) := by
    simp [map_sum, map_smul]
  have hy0 : ∑ s, Λ 0 s • emb (segreThetaForm M 𝔫 c₀ s) ≠ 0 := by
    rw [hlin 0]; exact (map_ne_zero_iff emb (IsFractionRing.injective _ _)).mpr hΛ0
  have hlin' (j : Fin (d + 1)) :
      ∑ s, Λ j s • algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (segreThetaForm M 𝔫 c₀ s) = emb (∑ s, Λ j s • segreThetaForm M 𝔫 c₀ s) := hlin j
  have hx_inj : Function.Injective (MvPolynomial.eval₂Hom (algebraMap ℂ _)
      (fun k : Fin d ↦ emb (fb k) / emb f₀)) := by
    have h1 := algIndep_ratios_of_isNoetherNormalization hNN hy0
    simp only [hlin', f₀, fb] at h1 ⊢
    exact h1
  let lc (a : OrbitAbIdx M c₀) : HolomorphicHalfSpaceRing F :=
    homogEval (Q a).leadingCoeff.totalDegree (Q a).leadingCoeff f₀ fb
  have hlc_ne (a : OrbitAbIdx M c₀) : lc a ≠ 0 := by
    intro h0
    have h1 := congrArg emb h0
    rw [map_zero, map_homogEval, homogEval_eq_pow_mul_eval₂ le_rfl
      ((map_ne_zero_iff emb (IsFractionRing.injective _ _)).mpr hΛ0)] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left
      (pow_ne_zero _ ((map_ne_zero_iff emb (IsFractionRing.injective _ _)).mpr hΛ0))
    exact Polynomial.leadingCoeff_ne_zero.mpr (hQ_ne a) (hx_inj (h2.trans (map_zero _).symm))
  let G : HolomorphicHalfSpaceRing F := f₀ * orbitAbPairForm M c₀ q₀ * ∏ a : OrbitAbIdx M c₀, lc a
  have hG_ne : G ≠ 0 := mul_ne_zero (mul_ne_zero hΛ0 hq₀)
    (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hlc_ne a)
  let U : Set (Fin (Fintype.card (InfinitePlace F)) → ℂ) :=
    {z | z ∈ halfSpaceFinSet F ∧ G.1 (halfSpaceOfFin z) ≠ 0}
  have hU_open : IsOpen U := (isOpen_and_differentiableOn_ratio G (d := 0) Fin.elim0).1
  obtain ⟨τ₀, hτ₀⟩ := exists_apply_ne_zero_of_ne_zero hG_ne
  have hU_ne : U.Nonempty :=
    ⟨finOfHalfSpace τ₀, finOfHalfSpace_mem τ₀, by rwa [halfSpaceOfFin_finOfHalfSpace]⟩
  have hG_split {z} (hz : z ∈ U) : f₀.1 (halfSpaceOfFin z) ≠ 0 ∧
      (orbitAbPairForm M c₀ q₀).1 (halfSpaceOfFin z) ≠ 0 ∧
      ∀ a, (lc a).1 (halfSpaceOfFin z) ≠ 0 := by
    let ev : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ :=
      { toFun := fun f ↦ f.1 (halfSpaceOfFin z), map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have hne : ev G ≠ 0 := hz.2
    simp only [G, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hne
    exact ⟨hne.1.1, hne.1.2, fun a ↦ hne.2 a (Finset.mem_univ a)⟩
  have hU_sub : ∀ z ∈ U, z ∈ halfSpaceFinSet F ∧ f₀.1 (halfSpaceOfFin z) ≠ 0 :=
    fun z hz ↦ ⟨hz.1, (hG_split hz).1⟩
  have hφ_diff : DifferentiableOn ℂ φ U :=
    (isOpen_and_differentiableOn_ratio f₀ fb).2.mono hU_sub
  refine ⟨U, hU_open, hU_ne, hU_sub, hφ_diff, fun c ↦ ?_⟩
  let V : Set (OrbitAbIdx M c₀ → ℂ) := Set.pi Set.univ fun a ↦
    {y : ℂ | MvPolynomial.eval c (Q a).leadingCoeff ≠ 0 ∧
      ((Q a).map (MvPolynomial.eval c)).IsRoot y}
  have hV : V.Finite := Set.Finite.pi fun a ↦ by
    by_cases hc : MvPolynomial.eval c (Q a).leadingCoeff = 0
    · simp [hc]
    · have hp_ne : (Q a).map (MvPolynomial.eval c) ≠ 0 := fun h0 ↦ hc (by
        have hcoeff := congrArg (fun q : ℂ[X] ↦ q.coeff (Q a).natDegree) h0
        rwa [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff)
      exact (Polynomial.finite_setOfPred_isRoot hp_ne).subset fun y hy ↦ hy.2
  let Sv (v : OrbitAbIdx M c₀ → ℂ) : Set (Fin (Fintype.card (InfinitePlace F)) → ℂ) :=
    {z ∈ U | ∀ a, (orbitAbPairForm M c₀ a).1 (halfSpaceOfFin z) /
      (orbitAbPairForm M c₀ q₀).1 (halfSpaceOfFin z) = v a}
  have hSv (v : OrbitAbIdx M c₀ → ℂ) : (Sv v).Countable := by
    by_cases hne : (Sv v).Nonempty
    · obtain ⟨z₀, hz₀U, hz₀v⟩ := hne
      refine ((countable_orbitAbPairForm_fiber M c₀ (halfSpaceOfFin z₀)).image finOfHalfSpace).mono ?_
      rintro z ⟨hzU, hzv⟩
      refine ⟨halfSpaceOfFin z, fun a b ↦ ?_, finOfHalfSpace_halfSpaceOfFin hzU.1⟩
      have e1 (x) := (div_eq_iff (hG_split hzU).2.1).mp (hzv x)
      have e2 (x) := (div_eq_iff (hG_split hz₀U).2.1).mp (hz₀v x)
      rw [e1 a, e1 b, e2 a, e2 b]; ring
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.countable_empty
  refine (hV.countable.biUnion fun v _ ↦ hSv v).mono ?_
  rintro z ⟨hzU, hzc⟩
  obtain ⟨hzf0, hzq0, hzlc⟩ := hG_split hzU
  refine Set.mem_biUnion (x := fun a ↦
    (orbitAbPairForm M c₀ a).1 (halfSpaceOfFin z) / (orbitAbPairForm M c₀ q₀).1 (halfSpaceOfFin z))
    (fun a _ ↦ ⟨?_, ?_⟩) ⟨hzU, fun _ ↦ rfl⟩
  · intro h0; apply hzlc a
    rw [homogEval_hol_apply, homogEval_eq_pow_mul_eval₂ le_rfl hzf0]
    change _ * MvPolynomial.eval (φ z) (Q a).leadingCoeff = 0
    rw [hzc, h0, mul_zero]
  · have hev := eval_algDep_div_at_halfSpace hΛ0 hq₀ fb (hQ_ev a) hzf0 hzq0
    change ((Q a).map (MvPolynomial.eval (φ z))).eval _ = 0 at hev
    rwa [hzc] at hev

end AlgDepAndCountableFibers

section ShearedNoether

/-- Dimension-`g` cusp-avoiding sheared Noether normalization of `segreThetaForm M 𝔫 c₀`. -/
structure OrbitSegreNoether (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)] where
  Λ : Fin (Fintype.card (InfinitePlace F) + 1) → OrbitBaseSegreCoord M 𝔫 c₀ → ℂ
  B_cusp : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ
  B_imm : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ
  K : ℕ
  L : Fin K → OrbitBaseSegreCoord M 𝔫 c₀ → ℂ
  hNN : TauCeti.IsNoetherNormalization.{0} ℂ Λ
    (fun s ↦ algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
      (segreThetaForm M 𝔫 c₀ s))
  hf₀_ne : (∑ s, Λ 0 s • segreThetaForm M 𝔫 c₀ s) ≠ 0
  hx_indep : Function.Injective (MvPolynomial.eval₂Hom
    (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
    (fun k : Fin (Fintype.card (InfinitePlace F)) ↦
      algebraMap (HolomorphicHalfSpaceRing F) _ (∑ s, Λ k.succ s • segreThetaForm M 𝔫 c₀ s) /
      algebraMap _ _ (∑ s, Λ 0 s • segreThetaForm M 𝔫 c₀ s)))
  hno_common : ∀ τ, (∑ s, Λ 0 s • segreThetaForm M 𝔫 c₀ s).1 τ ≠ 0 ∨
    ∃ k : Fin (Fintype.card (InfinitePlace F)), (∑ s, Λ k.succ s • segreThetaForm M 𝔫 c₀ s).1 τ ≠ 0
  hL_f0 : ∀ ν : Fin K, ∑ s, Λ 0 s * L ν s ≠ 0
  hL_rays : ∀ δ ∈ GL2Plus F, ∃ (ν : Fin K) (c : ℂ), c ≠ 0 ∧
    ∀ s, Tendsto (slash ((segreWeight M 𝔫 c₀ : ℕ) : ℤ) δ (segreThetaForm M 𝔫 c₀ s).1)
      (atImInfty (F := F)) (𝓝 (c * L ν s))
  hB_cusp : B_cusp ≠ 0
  hcusp_zero : ∀ ν : Fin K, MvPolynomial.eval
    (fun k : Fin (Fintype.card (InfinitePlace F)) ↦
      (∑ s, Λ k.succ s * L ν s) / (∑ s, Λ 0 s * L ν s)) B_cusp = 0
  hB_imm : B_imm ≠ 0
  himm : ∀ τ, (∑ s, Λ 0 s • segreThetaForm M 𝔫 c₀ s).1 τ ≠ 0 →
    MvPolynomial.eval (fun k : Fin (Fintype.card (InfinitePlace F)) ↦
      (∑ s, Λ k.succ s • segreThetaForm M 𝔫 c₀ s).1 τ /
      (∑ s, Λ 0 s • segreThetaForm M 𝔫 c₀ s).1 τ) B_imm ≠ 0 →
    AnalyticAt ℂ (fun z (k : Fin (Fintype.card (InfinitePlace F))) ↦
      (∑ s, Λ k.succ s • segreThetaForm M 𝔫 c₀ s).1 (halfSpaceOfFin z) /
      (∑ s, Λ 0 s • segreThetaForm M 𝔫 c₀ s).1 (halfSpaceOfFin z)) (finOfHalfSpace τ) ∧
    ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ]
        (Fin (Fintype.card (InfinitePlace F)) → ℂ),
      HasFDerivAt (fun z (k : Fin (Fintype.card (InfinitePlace F))) ↦
        (∑ s, Λ k.succ s • segreThetaForm M 𝔫 c₀ s).1 (halfSpaceOfFin z) /
        (∑ s, Λ 0 s • segreThetaForm M 𝔫 c₀ s).1 (halfSpaceOfFin z)) (D : _ →L[ℂ] _) (finOfHalfSpace τ)

def OrbitSegreNoether.f₀ {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)]
    (nn : OrbitSegreNoether M 𝔫 c₀) : HolomorphicHalfSpaceRing F :=
  ∑ s, nn.Λ 0 s • segreThetaForm M 𝔫 c₀ s

def OrbitSegreNoether.fb {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)]
    (nn : OrbitSegreNoether M 𝔫 c₀)
    (k : Fin (Fintype.card (InfinitePlace F))) : HolomorphicHalfSpaceRing F :=
  ∑ s, nn.Λ k.succ s • segreThetaForm M 𝔫 c₀ s

lemma OrbitSegreNoether.hf₀_mem (hF : 2 ≤ Module.finrank ℚ F)
    {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)] (nn : OrbitSegreNoether M 𝔫 c₀) :
    nn.f₀ ∈ classicalSubgroupSubmodule (orbitΓ₁ M 𝔫 c₀) ((segreWeight M 𝔫 c₀ : ℕ) : ℤ) :=
  Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (segreThetaForm_mem hF M 𝔫 c₀ s)

lemma OrbitSegreNoether.hfb_mem (hF : 2 ≤ Module.finrank ℚ F)
    {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)] (nn : OrbitSegreNoether M 𝔫 c₀)
    (k : Fin (Fintype.card (InfinitePlace F))) :
    nn.fb k ∈ classicalSubgroupSubmodule (orbitΓ₁ M 𝔫 c₀) ((segreWeight M 𝔫 c₀ : ℕ) : ℤ) :=
  Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (segreThetaForm_mem hF M 𝔫 c₀ s)

lemma OrbitSegreNoether.slash_lin_tendsto {M : S7CommonGlobalModels P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F} [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)]
    (nn : OrbitSegreNoether M 𝔫 c₀)
    {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F) :
    ∃ (ν : Fin nn.K) (c : ℂ), c ≠ 0 ∧ ∀ j : Fin (Fintype.card (InfinitePlace F) + 1),
      Tendsto (slash ((segreWeight M 𝔫 c₀ : ℕ) : ℤ) δ
        (∑ s, nn.Λ j s • segreThetaForm M 𝔫 c₀ s).1)
        (atImInfty (F := F)) (𝓝 (c * ∑ s, nn.Λ j s * nn.L ν s)) := by
  obtain ⟨ν, c, hc, hL⟩ := nn.hL_rays δ hδ
  refine ⟨ν, c, hc, fun j ↦ ?_⟩
  have hfn : slash ((segreWeight M 𝔫 c₀ : ℕ) : ℤ) δ (∑ s, nn.Λ j s • segreThetaForm M 𝔫 c₀ s).1 =
      fun τ ↦ ∑ s, nn.Λ j s * slash ((segreWeight M 𝔫 c₀ : ℕ) : ℤ) δ (segreThetaForm M 𝔫 c₀ s).1 τ := by
    funext τ; dsimp only [slash]
    have hsum : (∑ s, nn.Λ j s • segreThetaForm M 𝔫 c₀ s).1 (δ • τ) =
        ∑ s, nn.Λ j s * (segreThetaForm M 𝔫 c₀ s).1 (δ • τ) := by
      let ev : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ :=
        { toFun := fun f ↦ f.1 (δ • τ), map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
      change ev _ = _; simp only [map_sum, map_smul, smul_eq_mul]; rfl
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hfn, Finset.mul_sum]
  have hts : ∀ S : Finset (OrbitBaseSegreCoord M 𝔫 c₀),
      Tendsto (fun τ ↦ ∑ s ∈ S, nn.Λ j s *
        slash ((segreWeight M 𝔫 c₀ : ℕ) : ℤ) δ (segreThetaForm M 𝔫 c₀ s).1 τ)
        (atImInfty (F := F)) (𝓝 (∑ s ∈ S, c * (nn.Λ j s * nn.L ν s))) := by
    intro S; induction S using Finset.induction_on with
    | empty => simp [tendsto_const_nhds]
    | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact Tendsto.add (by simpa only [mul_left_comm] using (hL a).const_mul (nn.Λ j a)) ih
  exact hts Finset.univ

theorem exists_orbitSegreNoether (hF : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)] :
    Nonempty (OrbitSegreNoether M 𝔫 c₀) := by
  let θ := segreThetaForm M 𝔫 c₀
  let wS := segreWeight M 𝔫 c₀
  have hθ_ne : ∃ s, θ s ≠ 0 := by
    obtain ⟨s, hs⟩ := segreThetaForm_nocommon M 𝔫 c₀ (fun _ ↦ UpperHalfPlane.I)
    exact ⟨s, fun h0 ↦ hs (by change (θ s).1 _ = 0; rw [h0]; rfl)⟩
  obtain ⟨d, Λ₀, hd_le, hΛ₀_ne, hNN₀, _⟩ := exists_noetherNorm_classicalSubgroup
    (hasSubpolyGrowth_orbitΓ₁ M 𝔫 c₀) (segreWeight_pos M 𝔫 c₀) θ (segreThetaForm_mem hF M 𝔫 c₀) hθ_ne
  have hd_eq : d = Fintype.card (InfinitePlace F) := by
    refine le_antisymm hd_le ?_
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨U, hU, hne, -, hdiff, hfib⟩ := exists_open_countable_fiber_segre M 𝔫 c₀ Λ₀ hNN₀ hΛ₀_ne
    obtain ⟨c, hc⟩ := exists_not_countable_fiber_of_lt hlt hU hne hdiff
    exact hc (hfib c)
  subst hd_eq
  obtain ⟨K, L, hL_E0, hL_ex, hL_rays⟩ := segreThetaForm_finite_cusp_rays hF M 𝔫 c₀
  obtain ⟨Λ', B_cusp, hNN', hf₀_ne, hno_common, hL_f0, hB_cusp, hcusp_zero⟩ :=
    exists_sheared_noetherNorm_cusp_escape (Fintype.card_pos (α := InfinitePlace F))
      (segreThetaForm_nocommon M 𝔫 c₀) hNN₀ hΛ₀_ne (fun ν ↦ ⟨segreE0Coord M 𝔫 c₀, hL_E0 ν⟩)
      (fun ν ↦ by obtain ⟨δ, -, hδ⟩ := hL_ex ν; exact cuspLimit_liesOnCone θ hδ)
  let f₀ := ∑ s, Λ' 0 s • θ s
  let fb := fun k : Fin (Fintype.card (InfinitePlace F)) ↦ ∑ s, Λ' k.succ s • θ s
  have hf₀_mem : f₀ ∈ classicalSubgroupSubmodule (orbitΓ₁ M 𝔫 c₀) (wS : ℤ) :=
    Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (segreThetaForm_mem hF M 𝔫 c₀ s)
  have hfb_mem (k) : fb k ∈ classicalSubgroupSubmodule (orbitΓ₁ M 𝔫 c₀) (wS : ℤ) :=
    Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (segreThetaForm_mem hF M 𝔫 c₀ s)
  let emb : HolomorphicHalfSpaceRing F →ₐ[ℂ] FractionRing (HolomorphicHalfSpaceRing F) :=
    IsScalarTower.toAlgHom ℂ _ _
  have hlin (j) : ∑ s, Λ' j s • emb (θ s) = emb (∑ s, Λ' j s • θ s) := by simp [map_sum, map_smul]
  have hlin' (j) : ∑ s, Λ' j s • algebraMap (HolomorphicHalfSpaceRing F)
      (FractionRing (HolomorphicHalfSpaceRing F)) (segreThetaForm M 𝔫 c₀ s) =
      emb (∑ s, Λ' j s • θ s) := hlin j
  have hx_indep : Function.Injective (MvPolynomial.eval₂Hom (algebraMap ℂ _)
      (fun k ↦ emb (fb k) / emb f₀)) := by
    have hy0 : ∑ s, Λ' 0 s • emb (θ s) ≠ 0 := by
      rw [hlin 0]; exact (map_ne_zero_iff emb (IsFractionRing.injective _ _)).mpr hf₀_ne
    have h1 := algIndep_ratios_of_isNoetherNormalization hNN' hy0
    simp only [hlin', f₀, fb] at h1 ⊢
    exact h1
  obtain ⟨U, hU, hne, hU_sub, hdiff, hfib⟩ :=
    exists_open_countable_fiber_segre M 𝔫 c₀ Λ' hNN' hf₀_ne
  obtain ⟨q, hqU, D, hD⟩ := exists_hasFDerivAt_equiv_of_countable_fibers hU hne hdiff hfib
  have hJ : ∃ τ₁ : HilbertHalfSpace F, f₀.1 τ₁ ≠ 0 ∧
      ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ]
          (Fin (Fintype.card (InfinitePlace F)) → ℂ),
        HasFDerivAt (fun z k ↦ (fb k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
          (D : _ →L[ℂ] _) (finOfHalfSpace τ₁) :=
    ⟨halfSpaceOfFin q, (hU_sub q hqU).2, D, by rwa [finOfHalfSpace_halfSpaceOfFin (hU_sub q hqU).1]⟩
  have hW : ratioWronskian f₀ fb ∈ classicalSubgroupSubmodule (orbitΓ₁ M 𝔫 c₀)
      ((2 * Fintype.card (InfinitePlace F) * wS + 2 : ℕ) : ℤ) := by
    refine mem_classicalSubgroupSubmodule_iff.mpr <|
      koecher_mem_classicalSubgroupForms_of_finiteIndex hF P c₀
        ((orbitΓ₁_le_gamma M 𝔫 c₀).trans (gamma_le_gammaPrincipal_one P 𝔫 c₀))
        (finiteIndex_orbitΓ₁_in_one M 𝔫 c₀) (ratioWronskian f₀ fb).2 fun γ hγ ↦ ?_
    have hcast : ((2 * Fintype.card (InfinitePlace F) * wS + 2 : ℕ) : ℤ) =
        2 * (Fintype.card (InfinitePlace F) : ℤ) * (wS : ℤ) + 2 := by push_cast; ring
    rw [hcast]
    exact slash_ratioWronskian (wS : ℤ) (orbitΓ₁_le_gamma M 𝔫 c₀ hγ).1
      (mem_classicalSubgroupForms_iff.mp hf₀_mem |>.1 γ hγ)
      (fun k ↦ mem_classicalSubgroupForms_iff.mp (hfb_mem k) |>.1 γ hγ)
  obtain ⟨B_imm, hB_imm, himm⟩ := exists_immersion_badLocus_of_wronskian
    (hasSubpolyGrowth_orbitΓ₁ M 𝔫 c₀) (segreWeight_pos M 𝔫 c₀) hf₀_mem hf₀_ne hfb_mem hW hJ
  exact ⟨⟨Λ', B_cusp, B_imm, K, L, hNN', hf₀_ne, hx_indep, hno_common, hL_f0, hL_rays,
    hB_cusp, hcusp_zero, hB_imm, himm⟩⟩

end ShearedNoether

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
