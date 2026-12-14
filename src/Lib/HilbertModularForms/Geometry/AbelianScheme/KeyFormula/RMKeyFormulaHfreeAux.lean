module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GlobalBasisAnyChar
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHcovAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaInstDefs
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectGrp
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSpan
import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.CohenMacaulay.Ring

/-!
# RM Key Formula `hfree` Helpers: `H⁰` Equivalence and Fiber Linear Independence

* `lineBundleH0ToSections_surjective`, `lineBundleH0EquivSections`:
  `L.H0 R ≃ₗ[R] Γ(lineBundleToModule L, ⊤)`.
* `rm_fiber_theta_coord_linearIndependent`: over any field point `t : Spec K ⟶ X.U_ab`, the `d`
  coset-representative coordinate sections are `K`-linearly independent in `(X.fiberBundle t).H0 K`.
* `rm_fiber_theta_coord_span_eq_top`: when `RMHasSpanningCoords X t`, those `d` sections span.
* `rm_fiber_cohomology_equiv`: `K`-linear equivalence from `H⁰(A_K, M_K)` to `(X.fiberBundle (x ≫ f)).H0 K`
  identifying the pulled-back `rmThetaSections` with `coordSection hLfib (rep j)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  New New.LineBundle New.PointFn New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section H0Equiv

/-- `lineBundleH0ToSections L R` is surjective. -/
theorem lineBundleH0ToSections_surjective {X : Scheme.{0}} {κ : Type} (L : LineBundle X κ)
    (R : Type) [CommRing R] [X.Over (Spec (.of R))] :
    Function.Surjective (lineBundleH0ToSections L R) := by
  classical
  intro σ
  let σ' : lineBundleSectionsSubmodule L ⊤ := σ
  let s : κ → PointFn X := fun i ↦ ofSection (σ'.1 i)
  have hs_reg (i : κ) : (s i).IsRegularOn (L.opens i) :=
    (isRegularOn_ofSection (s := σ'.1 i)).mono (le_inf le_top le_rfl)
  have hs_sec : L.IsSection s := ⟨hs_reg, fun i j A t hi hj ↦ by
    have ht : LandsIn t (⊤ ⊓ (L.opens i ⊓ L.opens j)) :=
      landsIn_inf.2 ⟨landsIn_top, landsIn_inf.2 ⟨hi, hj⟩⟩
    have hcompat := congrArg
      (fun x : Γ(X, ⊤ ⊓ (L.opens i ⊓ L.opens j)) ↦ ofSection x A t) (σ'.2 i j)
    simp only [map_mul, Pi.mul_apply] at hcompat
    rw [ofSection_map _ _ ht, ofSection_map _ _ ht, ofSection_map _ _ ht,
      ofSection_lineBundleTransSection L i j A t (landsIn_inf.2 ⟨hi, hj⟩)] at hcompat
    exact hcompat⟩
  have hs_zero (i : κ) (A : CommRingCat.{0}) (t : Spec A ⟶ X) (ht : ¬ LandsIn t (L.opens i)) :
      s i A t = 0 := by
    have hnt : ¬ LandsIn t (⊤ ⊓ L.opens i) := fun h ↦ ht (landsIn_inf.1 h).2
    exact dite_eq_right_iff.mpr fun h ↦ (hnt h).elim
  refine ⟨⟨s, hs_sec, hs_zero⟩, ?_⟩
  refine Subtype.ext <| funext fun i ↦ ofSection_injective_on fun A t ht ↦ ?_
  change ofSection ((lineBundleSectionOfIsSection L hs_sec).1 i) A t = ofSection (σ'.1 i) A t
  have hspec := Classical.choose_spec
    ((hs_sec.1 i).mono (inf_le_right : ⊤ ⊓ L.opens i ≤ L.opens i)).exists_ofSection A t ht
  exact hspec

/-- For `X` over `Spec R`, `L.H0 R ≃ₗ[R] Γ(lineBundleToModule L, ⊤)`. -/
def lineBundleH0EquivSections {X : Scheme.{0}} {κ : Type} (L : LineBundle X κ)
    (R : Type) [CommRing R] [X.Over (Spec (.of R))] :
    L.H0 R ≃ₗ[R] Γ(lineBundleToModule L, ⊤) :=
  LinearEquiv.ofBijective (lineBundleH0ToSections L R)
    ⟨lineBundleH0ToSections_injective L R, lineBundleH0ToSections_surjective L R⟩

end H0Equiv

section FiberLinearIndep

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- Over any field point `t : Spec K ⟶ X.U_ab`, the `d` coset-representative coordinate sections
are `K`-linearly independent in `(X.fiberBundle t).H0 K`. -/
theorem rm_fiber_theta_coord_linearIndependent
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {K : Type} [Field K] (t : Spec (.of K) ⟶ X.U_ab.toScheme) :
    let hNt := X.embeds.isLinearSystem.pull (X.toFamily t).left
    LinearIndependent K (fun j : Fin (rmThetaSectionCount P he hn r) ↦
      coordSection hNt (rmThetaSectionRep P he hn r j)) := by
  classical
  intro hNt
  let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t
  obtain ⟨c, h_theta⟩ := exists_rm_isThetaStructure P he hn hr hr1 i ιO hT X t hbc
  choose U _ hU_coord using h_theta.theta_law 1
  have hU_eig {l : RMLevelIndex P e (r * r * n)} (hl : l ∈ rmLagrangian P he hn r)
      (m : RMLevelIndex P e (r * r * n)) :
      U l (coordSection hNt m) = ((c l m : K) ^ 2) • coordSection hNt m := by
    have h1 : U l (coordSection hNt m) = c l m • coordSection hNt (l + m) := by
      simpa using hU_coord l m
    have h2 : coordSection hNt (m + l) = c m (-l) • coordSection hNt m :=
      isThetaStructure_coordSection_add_of_mem h_theta hl m
    rw [h1, add_comm l m, h2, h_theta.neg_eq_swap m l, smul_smul, ← sq ((c l m : K))]
  have h_ne_zero (m : RMLevelIndex P e (r * r * n)) : coordSection hNt m ≠ 0 := by
    let z₀ : Spec (.of K) ⟶ (X.fiber t).left :=
      (0 : 𝟙_ (Over (Spec (.of K))) ⟶ X.fiber t).left
    obtain ⟨i₀, hi₀_mem⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((X.fiberBundle t).cover.ge (TopologicalSpace.Opens.mem_top (z₀ (IsLocalRing.closedPoint K))))
    have hi₀ : LandsIn z₀ ((X.fiberBundle t).opens i₀) := landsIn_iff_mem.mpr hi₀_mem
    have hi₀_ne : coordSection hNt i₀ ≠ 0 := by
      intro h0
      have hev := congrArg (fun σ : (X.fiberBundle t).H0 K ↦ σ.val i₀ (.of K) z₀) h0
      change (X.fiberBundle t).transition i₀ i₀ (.of K) z₀ = 0 at hev
      rw [(X.fiberBundle t).transition_self i₀ (.of K) z₀ hi₀] at hev
      exact one_ne_zero hev
    intro hm0
    have hU0 : U (i₀ - m) (coordSection hNt m) = 0 := by rw [hm0, map_zero]
    have hUm : U (i₀ - m) (coordSection hNt m) = c (i₀ - m) m • coordSection hNt i₀ := by
      simpa [sub_add_cancel] using hU_coord (i₀ - m) m
    rw [hUm] at hU0
    have hc_ne : (c (i₀ - m) m : K) ≠ 0 := ((c (i₀ - m)).val_isUnit m).ne_zero
    have hzero : coordSection hNt i₀ = 0 := by
      have h1 := congrArg ((c (i₀ - m) m : K)⁻¹ • ·) hU0
      simpa [smul_smul, inv_mul_cancel₀ hc_ne] using h1
    exact hi₀_ne hzero
  let rep := rmThetaSectionRep P he hn r
  have h_char_ne {j₁ j₂ : Fin (rmThetaSectionCount P he hn r)} (hne : j₁ ≠ j₂) :
      ∃ l : rmLagrangian P he hn r, (c l.1 (rep j₁) : K) ^ 2 ≠ (c l.1 (rep j₂) : K) ^ 2 := by
    by_contra! h_all
    have hnot : rep j₁ - rep j₂ ∉ rmLagrangian P he hn r :=
      rmThetaSectionRep_sub_not_mem P he hn r hne
    have hsq1 (l : rmLagrangian P he hn r) : (c (rep j₁ - rep j₂) l.1 : K) ^ 2 = 1 := by
      have hneg : (c (rep j₁ - rep j₂) l.1 : K)⁻¹ = c (rep j₁ - rep j₂) (-l.1) :=
        ((c (rep j₁ - rep j₂)).map_neg_eq_inv l.1).symm
      rw [h_theta.neg_eq_swap (rep j₁ - rep j₂) l.1, sub_eq_add_neg, AddChar.map_add_eq_mul,
        AddChar.map_neg_eq_inv, ← sub_eq_add_neg] at hneg
      have hsq : ((c (rep j₁ - rep j₂) l.1 : K) ^ 2)⁻¹ = 1 := by
        rw [← inv_pow, hneg, mul_pow, inv_pow, h_all l,
          mul_inv_cancel₀ (pow_ne_zero 2 ((c l.1).val_isUnit (rep j₂)).ne_zero)]
      exact inv_eq_one.mp hsq
    have hsum1 : ∑ l : rmLagrangian P he hn r, (c (rep j₁ - rep j₂) l.1 : K) ^ 2 =
        (Nat.card (rmLagrangian P he hn r) : K) := by
      simp only [hsq1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Nat.card_eq_fintype_card]
    rw [h_theta.sum_sq_eq_zero (rep j₁ - rep j₂) hnot] at hsum1
    have hu : IsUnit (Nat.card (rmLagrangian P he hn r) : K) :=
      isUnit_of_dvd_unit (rmLagrangian P he hn r).card_addSubgroup_dvd_card.natCast
        h_theta.isUnit_card
    exact hu.ne_zero hsum1.symm
  rw [linearIndependent_iff']
  suffices h : ∀ (N : ℕ) (s : Finset (Fin (rmThetaSectionCount P he hn r))), s.card ≤ N →
      ∀ g : Fin (rmThetaSectionCount P he hn r) → K,
        (∑ j ∈ s, g j • coordSection hNt (rep j)) = 0 → ∀ j ∈ s, g j = 0 from
    fun s g hg j hj ↦ h s.card s le_rfl g hg j hj
  intro N
  induction N with
  | zero =>
    intro s hs _ _ j hj
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hs)] at hj
    exact (Finset.notMem_empty j hj).elim
  | succ N ih =>
    intro s hs g hg j hj
    by_cases hcard : s.card ≤ 1
    · have hs_eq : s = {j} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hj, fun x hx ↦ Finset.card_le_one.mp hcard x hx j hj⟩
      subst hs_eq
      rw [Finset.sum_singleton] at hg
      by_contra hgj
      have hzero : coordSection hNt (rep j) = 0 := by
        have h1 := congrArg ((g j)⁻¹ • ·) hg
        simpa [smul_smul, inv_mul_cancel₀ hgj] using h1
      exact h_ne_zero (rep j) hzero
    · obtain ⟨j₁, hj₁, hj₁_ne⟩ := Finset.exists_mem_ne (lt_of_not_ge hcard) j
      obtain ⟨l, hlam_ne⟩ := h_char_ne hj₁_ne
      let lam (x : Fin (rmThetaSectionCount P he hn r)) : K := (c l.1 (rep x) : K) ^ 2
      have hT_sum : ∑ x ∈ s, (g x * lam x) • coordSection hNt (rep x) = 0 := by
        have h0 := congrArg (U l.1) hg
        rw [map_zero, map_sum] at h0
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).symm.trans h0
        rw [map_smul, hU_eig l.2 (rep x), smul_smul]
      have hL_sum : ∑ x ∈ s, (g x * lam j) • coordSection hNt (rep x) = 0 := by
        have h0 := congrArg (lam j • ·) hg
        rw [smul_zero, Finset.smul_sum] at h0
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).symm.trans h0
        rw [smul_smul, mul_comm (lam j)]
      let g' (x : Fin (rmThetaSectionCount P he hn r)) : K := g x * (lam x - lam j)
      have hdiff : ∑ x ∈ s.erase j, g' x • coordSection hNt (rep x) = 0 := by
        have hsum_s : ∑ x ∈ s, g' x • coordSection hNt (rep x) = 0 := by
          have h1 := congrArg₂ (· - ·) hT_sum hL_sum
          rw [sub_zero, ← Finset.sum_sub_distrib] at h1
          exact (Finset.sum_congr rfl fun x _ ↦ by simp only [g', mul_sub, sub_smul]).symm.trans h1
        rw [← Finset.add_sum_erase s _ hj] at hsum_s
        simpa [g'] using hsum_s
      have hgj₁ : g j₁ = 0 :=
        (mul_eq_zero.mp (ih (s.erase j) (by have := Finset.card_erase_lt_of_mem hj; omega)
          g' hdiff j₁ (Finset.mem_erase.mpr ⟨hj₁_ne, hj₁⟩))).resolve_right (sub_ne_zero.mpr hlam_ne)
      have hsum_ej₁ : ∑ x ∈ s.erase j₁, g x • coordSection hNt (rep x) = 0 := by
        rwa [← Finset.add_sum_erase s (fun x ↦ g x • coordSection hNt (rep x)) hj₁,
          hgj₁, zero_smul, zero_add] at hg
      exact ih (s.erase j₁) (by have := Finset.card_erase_lt_of_mem hj₁; omega)
        g hsum_ej₁ j (Finset.mem_erase.mpr ⟨hj₁_ne.symm, hj⟩)

omit [Fintype (RMLevelIndex P e (r * r * n))] in
private lemma rm_hasSpanningCoords_of_eq (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {k : Type} [Field k] {x₀ : Spec (.of k) ⟶ X.U_ab.toScheme} (hx : RMHasSpanningCoords X x₀)
    {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {b : Spec (.of B) ⟶ Spec (.of k)} {z₀ : Spec (.of B) ⟶ X.U_ab.toScheme} (hz : b ≫ x₀ = z₀) :
    HasConstFunctions (X.fiber z₀).hom ∧ Submodule.span B (Set.range (coordSection
      (X.embeds.of_isPullback
        (isGroupBaseChange_counit (O := 𝓞 F) z₀).isPullback).isLinearSystem)) = ⊤ := by
  subst hz; exact hx b

/-- When `RMHasSpanningCoords X t`, the `d` coset-representative coordinate sections span
`(X.fiberBundle t).H0 K`. -/
theorem rm_fiber_theta_coord_span_eq_top
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {K : Type} [Field K] (t : Spec (.of K) ⟶ X.U_ab.toScheme)
    (ht : RMHasSpanningCoords X t) :
    let hNt := X.embeds.isLinearSystem.pull (X.toFamily t).left
    Submodule.span K (Set.range (fun j : Fin (rmThetaSectionCount P he hn r) ↦
      coordSection hNt (rmThetaSectionRep P he hn r j))) = ⊤ := by
  intro hNt
  let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t
  obtain ⟨c, h_theta⟩ := exists_rm_isThetaStructure P he hn hr hr1 i ιO hT X t hbc
  have hspan_all : Submodule.span K (Set.range (coordSection hNt)) = ⊤ :=
    (rm_hasSpanningCoords_of_eq X ht (Category.id_comp t)).2
  refine eq_top_iff.mpr ?_
  rw [← hspan_all, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  obtain ⟨j, hj⟩ := exists_rmThetaSectionRep_sub_mem P he hn r s
  let rep := rmThetaSectionRep P he hn r j
  have h_sec : coordSection hNt s = (c rep (-(s - rep)) : K) • coordSection hNt rep := by
    have hadd := isThetaStructure_coordSection_add_of_mem h_theta hj rep
    rwa [add_sub_cancel] at hadd
  rw [h_sec]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end FiberLinearIndep

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
