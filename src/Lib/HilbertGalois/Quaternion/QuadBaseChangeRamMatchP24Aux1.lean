module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP07
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP09
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP12
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section RecurrenceAndShift
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F]

lemma matBallFn_compact_support {K : Type} [Field K] [NumberField K] (u : New.FinPlace K) :
    ∀ k : ℕ, ∃ S : Set (GL (Fin 2) (New.LocField u)), IsCompact S ∧
      ∀ g, matBallFn u k g ≠ 0 → g ∈ S := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · refine ⟨(New.localIntGL (Fin 2) u : Set _), New.isCompact_localIntGL u, fun g hg ↦ ?_⟩
      rw [matBallFn_zero] at hg
      by_contra hnot
      simp at hg
      exact hnot hg
    · obtain ⟨-, S₁, hS1c, hS1s⟩ := localSphericalHeckeT_biinv_support u
      exact ⟨S₁, hS1c, fun g hg ↦ hS1s g (by rwa [← matBallFn_one u g])⟩
    · obtain ⟨-, S_T, hSTc, hSTs⟩ := localSphericalHeckeT_biinv_support u
      obtain ⟨S₁, hS1c, hS1s⟩ := ih (k + 1) (by omega)
      obtain ⟨S₀, hS0c, hS0s⟩ := ih k (by omega)
      let s_u : GL (Fin 2) (New.LocField u) := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer u)
      refine ⟨(S_T * S₁) ∪ (({s_u} : Set _) * S₀), (hSTc.mul hS1c).union (isCompact_singleton.mul hS0c),
        fun g hg ↦ ?_⟩
      have hrec := (matBallFn_recurrence u).2 (k + 1) (by omega) g
      rw [Nat.add_sub_cancel] at hrec
      have hsum_eq : matBallFn u (k + 2) g =
          localConv u (New.localIntGL (Fin 2) u) (localSphericalHeckeT u) (matBallFn u (k + 1)) g -
          (u.q : ℂ) * shiftOp u 1 (matBallFn u k) g := by
        linear_combination -hrec
      rw [hsum_eq] at hg
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      have h1 : localConv u (New.localIntGL (Fin 2) u) (localSphericalHeckeT u)
          (matBallFn u (k + 1)) g = 0 := by
        by_contra hne
        exact hnot.1 (localConv_support_mul u (New.localIntGL (Fin 2) u) _ _ hSTs hS1s hne)
      have h2 : shiftOp u 1 (matBallFn u k) g = 0 := by
        by_contra hne
        dsimp only [shiftOp] at hne
        have hne' : matBallFn u k (s_u⁻¹ * g) ≠ 0 := by simpa using hne
        exact hnot.2 ⟨s_u, Set.mem_singleton s_u, s_u⁻¹ * g, hS0s _ hne', by group⟩
      exact hg (by simp [h1, h2])

lemma shiftOp_iter_compact_support {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (c : ℂ) :
    ∀ (j : ℕ) (B : GL (Fin 2) (New.LocField u) → ℂ) {S : Set (GL (Fin 2) (New.LocField u))},
      IsCompact S → (∀ g, B g ≠ 0 → g ∈ S) →
      ∃ S', IsCompact S' ∧ ∀ g, ((shiftOp u c)^[j] B) g ≠ 0 → g ∈ S' := by
  intro j
  induction j with
  | zero => intro B S hSc hSs; exact ⟨S, hSc, hSs⟩
  | succ j ih =>
    intro B S hSc hSs
    obtain ⟨Sj, hSjc, hSjs⟩ := ih B hSc hSs
    let s_u : GL (Fin 2) (New.LocField u) := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer u)
    refine ⟨({s_u} : Set _) * Sj, isCompact_singleton.mul hSjc, fun g hg ↦ ?_⟩
    rw [Function.iterate_succ_apply'] at hg
    dsimp only [shiftOp] at hg
    have hne : ((shiftOp u c)^[j] B) (s_u⁻¹ * g) ≠ 0 := right_ne_zero_of_mul hg
    exact ⟨s_u, Set.mem_singleton s_u, s_u⁻¹ * g, hSjs _ hne, by group⟩

lemma finite_iwahori_doubleCoset_of_intGL (v : New.FinPlace F)
    (δ : GL (Fin 2) (New.LocField v))
    (hfin_δ : ∀ S : Set (GL (Fin 2) (New.LocField v)), IsCompact S →
      {q : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set _)
          (New.localIntGL (Fin 2) v : Set _) |
        q.out⁻¹ * δ * q.out ∈ S}.Finite)
    (S : Set (GL (Fin 2) (New.LocField v))) (hSc : IsCompact S) :
    {p : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set _) (localIwahori v : Set _) |
      p.out⁻¹ * δ * p.out ∈ S}.Finite := by
  let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
  let K_v := New.localIntGL (Fin 2) v
  let I_v := localIwahori v
  let e := doubleCosetIwahoriEquiv Z_δ K_v I_v (localIwahori_le_localIntGL v)
  let s₀ := (hfin_δ ((K_v : Set _) * S * (K_v : Set _))
    (((New.isCompact_localIntGL v).mul hSc).mul (New.isCompact_localIntGL v))).toFinset
  have : Finite (K_v ⧸ I_v.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [card_localIntGL_quot_localIwahori v]; omega)
  let _ : Fintype (K_v ⧸ I_v.subgroupOf K_v) := Fintype.ofFinite _
  let s₁ := (s₀.sigma fun _ ↦ (Finset.univ : Finset (Quotient (MulAction.orbitRel _ (K_v ⧸ I_v.subgroupOf K_v))))).map
    ⟨e.symm, e.symm.injective⟩
  refine s₁.finite_toSet.subset fun p hp ↦ ?_
  let q := (e p).1
  let orb := (e p).2
  have hp_eq : p = e.symm ⟨q, orb⟩ := (e.symm_apply_apply p).symm
  have hp_mem : p.out ∈ DoubleCoset.doubleCoset (q.out * orb.out.out.1) (Z_δ : Set _) I_v := by
    have hmk : DoubleCoset.mk Z_δ I_v p.out = DoubleCoset.mk Z_δ I_v (q.out * orb.out.out.1) := by
      conv_lhs => rw [DoubleCoset.out_eq', hp_eq, ← Quotient.out_eq' orb]
      rfl
    exact DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp hmk.symm)
  rcases DoubleCoset.mem_doubleCoset.mp hp_mem with ⟨z, hz, u, hu, hpeq⟩
  have hq_mem : q.out⁻¹ * δ * q.out ∈ (K_v : Set _) * S * (K_v : Set _) := by
    refine ⟨(orb.out.out.1 * u) * (p.out⁻¹ * δ * p.out),
      ⟨orb.out.out.1 * u, K_v.mul_mem orb.out.out.2 (localIwahori_le_localIntGL v hu), _, hp, rfl⟩,
      (orb.out.out.1 * u)⁻¹, K_v.inv_mem (K_v.mul_mem orb.out.out.2 (localIwahori_le_localIntGL v hu)), ?_⟩
    have hzd : z⁻¹ * δ * z = δ := by
      have hcomm : δ * z = z * δ := hz δ rfl
      calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
        _ = z⁻¹ * (z * δ) := by rw [hcomm]
        _ = δ := by group
    calc (orb.out.out.1 * u) * (p.out⁻¹ * δ * p.out) * (orb.out.out.1 * u)⁻¹
        = (orb.out.out.1 * u) * ((z * (q.out * orb.out.out.1) * u)⁻¹ * δ *
            (z * (q.out * orb.out.out.1) * u)) * (orb.out.out.1 * u)⁻¹ := by rw [hpeq]
      _ = q.out⁻¹ * (z⁻¹ * δ * z) * q.out := by group
      _ = q.out⁻¹ * δ * q.out := by rw [hzd]
  exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨q, orb⟩,
    Finset.mem_sigma.mpr ⟨(Set.Finite.mem_toFinset _).mpr hq_mem, Finset.mem_univ _⟩, hp_eq.symm⟩)

end RecurrenceAndShift

end Lib.HilbertGalois.QBCR
