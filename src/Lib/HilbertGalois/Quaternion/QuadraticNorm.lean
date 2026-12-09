module

public import Lib.ClassField.Places.DecompositionCompletion
public import Lib.HilbertModularForms.Analytic.HalfSpace
import Lib.ClassField.Global.AlbertBrauerHasseNoether
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Quadratic extension norm and complex-conjugation helpers

Constructs the quadratic extension `F(√a) ⊆ New.Ω` with explicit basis and norm formula, plus
complex-conjugation positivity and local norm-closure helpers for `Ramification.lean`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

lemma quadExt_facts {F : Type} [Field F] [New.EmbeddedNumberField F]
    {a : F} (hna : ¬ IsSquare a) :
    ∃ (L : IntermediateField F New.Ω) (α : L),
      (α : New.Ω) ^ 2 = algebraMap F New.Ω a ∧
      Module.finrank F L = 2 ∧ IsGalois F L ∧ IsCyclic Gal(L/F) ∧
      (∀ z : L, ∃ c d : F, z = algebraMap F L c + algebraMap F L d * α) ∧
      (∀ c d : F, Algebra.norm F (algebraMap F L c + algebraMap F L d * α) = c ^ 2 - a * d ^ 2) := by
  classical
  obtain ⟨α0, hα0⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F New.Ω a) two_pos
  let L : IntermediateField F New.Ω := IntermediateField.adjoin F {α0}
  let α : L := ⟨α0, IntermediateField.subset_adjoin F {α0} rfl⟩
  have hα_sq : α ^ 2 = algebraMap F L a := Subtype.ext (by simpa using hα0)
  let p : Polynomial F := Polynomial.X ^ 2 - Polynomial.C a
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C a two_ne_zero
  have hp_deg : p.natDegree = 2 :=
    show (Polynomial.X ^ 2 - Polynomial.C a).natDegree = 2 from Polynomial.natDegree_X_pow_sub_C a
  have hp_irr : Irreducible p := by
    rw [irreducible_iff]
    refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun f g hfg ↦ ?_⟩
    have hf0 : f ≠ 0 := fun h ↦ hp_monic.ne_zero (by rw [hfg, h, zero_mul])
    have hg0 : g ≠ 0 := fun h ↦ hp_monic.ne_zero (by rw [hfg, h, mul_zero])
    have hdeg_add : f.natDegree + g.natDegree = 2 := by rw [← hp_deg, hfg, Polynomial.natDegree_mul hf0 hg0]
    by_cases hfd : f.natDegree = 0
    · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hfd] at hf0 ⊢
      exact Polynomial.isUnit_C.mpr (Ne.isUnit fun h0 ↦ hf0 (by simp [h0]))
    · by_cases hgd : g.natDegree = 0
      · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hgd] at hg0 ⊢
        exact Polynomial.isUnit_C.mpr (Ne.isUnit fun h0 ↦ hg0 (by simp [h0]))
      · have hfd1 : f.natDegree = 1 := by omega
        have hc1 : f.coeff 1 ≠ 0 := fun h0 ↦
          hf0 (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, hfd1]; exact h0))
        have hfr : f.IsRoot (-f.coeff 0 / f.coeff 1) := by
          rw [Polynomial.IsRoot, Polynomial.eq_X_add_C_of_natDegree_le_one hfd1.le]
          simp; field_simp [hc1]; ring
        have hpr := show p.IsRoot _ by rw [hfg, Polynomial.IsRoot, Polynomial.eval_mul, hfr.eq_zero, zero_mul]
        rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hpr
        exact absurd ⟨_, by rw [← sq, hpr]⟩ hna
  have h_finrank : Module.finrank F L = 2 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic (R := F) α0).isIntegral,
      ← minpoly.eq_of_irreducible_of_monic hp_irr (by simp [p, hα0]) hp_monic, hp_deg]
  have h_adj_top : Algebra.adjoin F ({α} : Set L) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    have hz : (z : New.Ω) ∈ Algebra.adjoin F {α0} :=
      (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic (R := F) α0)) ▸ z.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz ⊢
    obtain ⟨q, hq⟩ := hz
    exact ⟨q, Subtype.ext (by rw [← hq]; exact (Polynomial.aeval_algebraMap_apply New.Ω α q).symm)⟩
  let _ : Algebra.IsQuadraticExtension F L := ⟨h_finrank⟩
  have h_gal : IsGalois F L := inferInstance
  have h_card : Nat.card Gal(L/F) = 2 := (IsGalois.card_aut_eq_finrank F L).trans h_finrank
  have h_span : ∀ z : L, ∃ c d : F, z = algebraMap F L c + algebraMap F L d * α := fun z ↦ by
    have hz : z ∈ Algebra.adjoin F ({α} : Set L) := h_adj_top ▸ Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz; obtain ⟨q, rfl⟩ := hz
    let r := q %ₘ p
    have hr_deg : r.natDegree ≤ 1 := by
      rcases eq_or_ne r 0 with hr0 | hr0
      · simp [hr0]
      · have := Polynomial.natDegree_lt_natDegree hr0 (Polynomial.degree_modByMonic_lt q hp_monic); omega
    have hq_eq : Polynomial.aeval α q = Polynomial.aeval α r := by
      have := congrArg (Polynomial.aeval α) (Polynomial.modByMonic_add_div q p)
      simpa [show Polynomial.aeval α p = 0 by simp [p, hα_sq]] using this.symm
    refine ⟨r.coeff 0, r.coeff 1, ?_⟩
    change (Polynomial.aeval α) q = _
    rw [hq_eq, Polynomial.eq_X_add_C_of_natDegree_le_one hr_deg]; simp; ring
  have h_norm : ∀ c d : F,
      Algebra.norm F (algebraMap F L c + algebraMap F L d * α) = c ^ 2 - a * d ^ 2 := fun c d ↦ by
    obtain ⟨σ, hσ⟩ := Fintype.exists_ne_of_one_lt_card
      (by rw [← Nat.card_eq_fintype_card, h_card]; norm_num) (1 : Gal(L/F))
    have h_univ : ({1, σ} : Finset Gal(L/F)) = Finset.univ :=
      Finset.eq_univ_of_card {1, σ} (by rw [Finset.card_pair hσ.symm, ← Nat.card_eq_fintype_card, h_card])
    have hσα : σ α = -α := by
      have hsq : (σ α) ^ 2 = α ^ 2 := by rw [← map_pow, hα_sq, AlgEquiv.commutes]
      rcases mul_eq_zero.mp (by linear_combination hsq : (σ α - α) * (σ α + α) = 0) with h1 | h2
      · exfalso; apply hσ; ext z; obtain ⟨c', d', rfl⟩ := h_span z; simp [map_add, map_mul, sub_eq_zero.mp h1]
      · exact eq_neg_of_add_eq_zero_left h2
    apply (algebraMap F L).injective
    rw [Algebra.norm_eq_prod_automorphisms, ← h_univ, Finset.prod_pair hσ.symm]
    simp only [AlgEquiv.one_apply, map_add, map_mul, AlgEquiv.commutes, hσα]
    rw [map_sub, map_pow, map_mul, map_pow, ← hα_sq]; ring
  exact ⟨L, α, hα0, h_finrank, h_gal, inferInstance, h_span, h_norm⟩

lemma nonneg_realEmb_of_conj_fix {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] {c : Gal(New.Ω/F)} {j : New.Ω →+* ℂ}
    (hj : ∀ x : New.Ω, j (c • x) = star (j x)) {α : New.Ω} {a : F}
    (hα : α ^ 2 = algebraMap F New.Ω a) (hfix : c • α = α) :
    0 ≤ realEmb (InfinitePlace.mk (j.comp (algebraMap F New.Ω))) a := by
  have hj_real : (j α).im = 0 := Complex.conj_eq_iff_im.mp (by simpa [hfix] using (hj α).symm)
  have hj_sq : 0 ≤ (j (algebraMap F New.Ω a)).re := by
    rw [← hα, map_pow, sq, Complex.mul_re, hj_real, mul_zero, sub_zero]; exact mul_self_nonneg _
  have h1 := RingHom.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal
    (New.Cohomology.isReal_comp_algebraMap hj)) a
  rw [← InfinitePlace.embedding_of_isReal_apply
    (NumberField.IsTotallyReal.isReal (InfinitePlace.mk (j.comp (algebraMap F New.Ω)))) a] at h1
  have hre := congrArg Complex.re h1
  change realEmb (InfinitePlace.mk (j.comp (algebraMap F New.Ω))) a = (j (algebraMap F New.Ω a)).re at hre
  rwa [hre]

lemma qz_sq_eq_one_mul_iff {x y : Multiplicative New.QZ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    x * y = 1 ↔ (x = 1 ↔ y = 1) := by
  have eq_inv {z : Multiplicative New.QZ} (hz : z ^ 2 = 1) (hz1 : z ≠ 1) :
      z = Multiplicative.ofAdd (New.QZ.ofZMod 2 1) := by
    have h2 : 2 • z.toAdd = 0 := by rw [← toAdd_pow, hz, toAdd_one]
    rcases Fin.exists_fin_two.mp (New.QZ.exists_ofZMod h2) with h0 | h1
    · exact absurd (Multiplicative.toAdd.injective (h0.symm.trans (map_zero _))) hz1
    · exact Multiplicative.toAdd.injective h1.symm
  by_cases hx1 : x = 1
  · simp [hx1]
  · by_cases hy1 : y = 1
    · simp [hy1, hx1]
    · rw [(eq_inv hy hy1).trans (eq_inv hx hx1).symm, ← sq, hx]; simp [hx1]

lemma norm_mem_closure_range {F : Type} [Field F] [NumberField F]
    [Algebra F New.Ω] {L : IntermediateField F New.Ω} {a : F} {α : L}
    (hL_norm : ∀ c d : F, Algebra.norm F (algebraMap F L c + algebraMap F L d * α) = c ^ 2 - a * d ^ 2)
    (w : New.FinPlace F) {b : F} (u v : New.LocField w)
    (huv : u ^ 2 - algebraMap F (New.LocField w) a * v ^ 2 = algebraMap F (New.LocField w) b) :
    algebraMap F (New.LocField w) b ∈
      closure (Set.range fun q : L ↦ algebraMap F (New.LocField w) (Algebra.norm F q)) := by
  let f : New.LocField w × New.LocField w → New.LocField w :=
    fun q ↦ q.1 ^ 2 - algebraMap F (New.LocField w) a * q.2 ^ 2
  have hmem := map_mem_closure
    (t := Set.range fun q : L ↦ algebraMap F (New.LocField w) (Algebra.norm F q))
    (by fun_prop : Continuous f)
    (((w.denseRange_algebraMap F).prodMap (w.denseRange_algebraMap F)) (u, v)) (by
      rintro _ ⟨⟨c, d⟩, rfl⟩
      exact ⟨algebraMap F L c + algebraMap F L d * α, by
        dsimp only; rw [hL_norm, map_sub, map_pow, map_mul, map_pow]; rfl⟩)
  simpa only [f, huv] using hmem

end Lib.HilbertGalois
