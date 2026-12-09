module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.PID
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Commuting families on finite-dimensional `ℂ`-spaces: joint eigenvectors and traces

Pure linear algebra consumed by the cyclic base change elimination (`CyclicBaseChangeStep`):
* `exists_common_eigenvector`: a commuting family has a common eigenvector in every nonzero
  stable subspace;
* `iInf_maxGenEigenspace_eq_bot_of_no_joint_eigenvector`: without a joint eigenvector for the
  system `c`, the joint generalized eigenspace `⨅ i, maxGenEigenspace (X i) (c i)` is trivial;
* `exists_poly_range_le_maxGenEigenspace`, `exists_finset_polys_range_le_iInf_maxGenEigenspace`:
  polynomial "projectors" onto (joint) generalized eigenspaces not vanishing at the eigenvalue;
* `trace_eq_mul_finrank_of_forall_mem`: trace of an operator with range in `E` which is
  `s + (locally nilpotent)` on `E`.
-/

@[expose] public section

noncomputable section

open Module Polynomial

namespace Lib.HilbertGalois.BaseChange

section GenEigenspaceTrace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {κ : Type*}

/-- A pairwise commuting family `X` of endomorphisms of a finite-dimensional `ℂ`-space has a
common eigenvector inside every nonzero subspace `E` stable under all `X i`. -/
theorem exists_common_eigenvector (X : κ → Module.End ℂ V) (hX : ∀ i j, Commute (X i) (X j))
    (E : Submodule ℂ V) (hE : E ≠ ⊥) (hstab : ∀ i, ∀ v ∈ E, X i v ∈ E) :
    ∃ v ∈ E, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, X i v = c • v := by
  suffices ∀ n (E : Submodule ℂ V), Module.finrank ℂ E = n → E ≠ ⊥ →
      (∀ i, ∀ v ∈ E, X i v ∈ E) → ∃ v ∈ E, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, X i v = c • v from
    this (Module.finrank ℂ E) E rfl hE hstab
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E hdim hE' hstab'
    by_cases hscalar : ∀ i, ∃ c : ℂ, ∀ v ∈ E, X i v = c • v
    · obtain ⟨v, hvE, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE'
      exact ⟨v, hvE, hv0, fun i => let ⟨c, hc⟩ := hscalar i; ⟨c, hc v hvE⟩⟩
    · push Not at hscalar
      obtain ⟨i, hi⟩ := hscalar
      have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE'
      let Xi : Module.End ℂ E := (X i).restrict (hstab' i)
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue Xi
      let E₁ : Submodule ℂ V := E ⊓ (X i).eigenspace c
      have hE₁_ne_bot : E₁ ≠ ⊥ := by
        obtain ⟨⟨v, hvE⟩, hv_eig, hv_ne⟩ := hc.exists_hasEigenvector
        have hvc : X i v = c • v := by
          have := Module.End.mem_eigenspace_iff.mp hv_eig
          exact congr_arg Subtype.val this
        have hvE₁ : v ∈ E₁ := ⟨hvE, Module.End.mem_eigenspace_iff.mpr hvc⟩
        intro hbot
        rw [hbot, Submodule.mem_bot] at hvE₁
        exact hv_ne (Subtype.ext hvE₁)
      have hE₁_lt : E₁ < E := by
        refine lt_of_le_of_ne inf_le_left fun heq => ?_
        obtain ⟨v, hvE, hnv⟩ := hi c
        have hvE₁ : v ∈ E₁ := heq.symm ▸ hvE
        exact hnv (Module.End.mem_eigenspace_iff.mp hvE₁.2)
      have hstab₁ : ∀ j, ∀ v ∈ E₁, X j v ∈ E₁ := by
        intro j v hv
        refine ⟨hstab' j v hv.1, ?_⟩
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
        have hvc : X i v = c • v := Module.End.mem_eigenspace_iff.mp hv.2
        calc X i (X j v) = (X i * X j) v := rfl
          _ = (X j * X i) v := by rw [(hX i j).eq]
          _ = X j (X i v) := rfl
          _ = c • X j v := by rw [hvc, map_smul]
      obtain ⟨v, hvE₁, hv0, heig⟩ :=
        ih (Module.finrank ℂ E₁) (hdim ▸ Submodule.finrank_lt_finrank_of_lt hE₁_lt) E₁ rfl hE₁_ne_bot
          hstab₁
      exact ⟨v, hvE₁.1, hv0, heig⟩

/-- If a pairwise commuting family `X` has no nonzero joint eigenvector with eigenvalue system
`c`, then the joint generalized eigenspace `⨅ i, maxGenEigenspace (X i) (c i)` is trivial. -/
theorem iInf_maxGenEigenspace_eq_bot_of_no_joint_eigenvector (X : κ → Module.End ℂ V)
    (hX : ∀ i j, Commute (X i) (X j)) (c : κ → ℂ)
    (hno : ∀ v : V, (∀ i, X i v = c i • v) → v = 0) :
    ⨅ i, (X i).maxGenEigenspace (c i) = ⊥ := by
  by_contra hE
  set E := ⨅ i, (X i).maxGenEigenspace (c i)
  have hstab : ∀ j, ∀ v ∈ E, X j v ∈ E := by
    intro j v hv
    rw [Submodule.mem_iInf] at hv ⊢
    intro i
    exact (X i).mapsTo_maxGenEigenspace_of_comm (hX i j) (c i) (hv i)
  obtain ⟨v, hvE, hv0, heig⟩ := exists_common_eigenvector X hX E hE hstab
  apply hv0
  apply hno
  intro i
  obtain ⟨d, hd⟩ := heig i
  have hv_i : v ∈ (X i).maxGenEigenspace (c i) := (Submodule.mem_iInf _).mp hvE i
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv_i
  have hpow : ∀ m : ℕ, ((X i - c i • (1 : Module.End ℂ V)) ^ m) v = (d - c i) ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self, hd, ← sub_smul, smul_smul, pow_succ', mul_comm]
  rw [hpow k, smul_eq_zero] at hk
  rcases hk with hpow0 | rfl
  · have hdc : d = c i := by
      by_contra hne
      exact pow_ne_zero k (sub_ne_zero.mpr hne) hpow0
    rwa [hdc] at hd
  · exact absurd rfl hv0

/-- For every endomorphism `X` and scalar `c` there is a polynomial `g` with `g(c) ≠ 0` such that
`g(X)` maps `V` into the generalized eigenspace of `X` at `c` (cofactor of `(T - c) ^ m` in the
characteristic polynomial; `g = charpoly` when `c` is not an eigenvalue). -/
theorem exists_poly_range_le_maxGenEigenspace (X : Module.End ℂ V) (c : ℂ) :
    ∃ g : ℂ[X], g.eval c ≠ 0 ∧ ∀ v : V, aeval X g v ∈ X.maxGenEigenspace c := by
  let p := X.charpoly
  have hp0 : p ≠ 0 := X.charpoly_monic.ne_zero
  let m := p.rootMultiplicity c
  obtain ⟨g, hg⟩ := pow_rootMultiplicity_dvd p c
  refine ⟨g, ?_, ?_⟩
  · intro hgc
    have hdvd : Polynomial.X - C c ∣ g := dvd_iff_isRoot.mpr hgc
    have hdvd' : (Polynomial.X - C c) ^ (m + 1) ∣ p := by
      rw [hg, pow_succ]
      exact mul_dvd_mul_left _ hdvd
    exact pow_rootMultiplicity_not_dvd hp0 c hdvd'
  · intro v
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨m, ?_⟩
    have hch : aeval X p = 0 := LinearMap.aeval_self_charpoly X
    have hmul : ((X - c • (1 : Module.End ℂ V)) ^ m) * aeval X g = 0 := by
      have hpow : aeval X ((Polynomial.X - C c) ^ m) = (X - c • (1 : Module.End ℂ V)) ^ m := by
        simp [map_pow, map_sub, Algebra.algebraMap_eq_smul_one]
      rw [← hpow, ← map_mul, ← hg, hch]
    have := congr_arg (fun f : Module.End ℂ V => f v) hmul
    simpa [mul_apply_eq_comp] using this

/-- For an arbitrary family `X` and eigenvalue system `c` there are a finite set `s` of indices
and polynomials `g i` (`g i = 1` off `s`, `g i (c i) ≠ 0` on `s`) such that every vector lying in
the range of `g i (X i)` for all `i ∈ s` lies in the joint generalized eigenspace. -/
theorem exists_finset_polys_range_le_iInf_maxGenEigenspace (X : κ → Module.End ℂ V)
    (c : κ → ℂ) :
    ∃ (s : Finset κ) (g : κ → ℂ[X]),
      (∀ i ∈ s, (g i).eval (c i) ≠ 0) ∧ (∀ i, i ∉ s → g i = 1) ∧
      ∀ v : V, (∀ i ∈ s, ∃ v' : V, aeval (X i) (g i) v' = v) →
        v ∈ ⨅ i, (X i).maxGenEigenspace (c i) := by
  classical
  let E : κ → Submodule ℂ V := fun i => (X i).maxGenEigenspace (c i)
  have hex : ∃ m : ℕ, ∃ t : Finset κ, Module.finrank ℂ (t.inf E : Submodule ℂ V) = m :=
    ⟨_, ∅, rfl⟩
  let m := Nat.find hex
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  have hmin : ∀ t : Finset κ, m ≤ Module.finrank ℂ (t.inf E : Submodule ℂ V) :=
    fun t => Nat.find_min' hex ⟨t, rfl⟩
  have hs_le : s.inf E ≤ ⨅ i, E i := by
    refine le_iInf fun j => ?_
    have hle : (insert j s).inf E ≤ s.inf E := by
      rw [Finset.inf_insert]
      exact inf_le_right
    have heq_fin : Module.finrank ℂ ((insert j s).inf E : Submodule ℂ V) =
        Module.finrank ℂ (s.inf E : Submodule ℂ V) :=
      le_antisymm (Submodule.finrank_mono hle) (hs ▸ hmin (insert j s))
    have heq : (insert j s).inf E = s.inf E := Submodule.eq_of_le_of_finrank_eq hle heq_fin
    rw [Finset.inf_insert, inf_eq_right] at heq
    exact heq
  choose g₀ hg₀_eval hg₀_mem using fun i => exists_poly_range_le_maxGenEigenspace (X i) (c i)
  refine ⟨s, fun i => if i ∈ s then g₀ i else 1, ?_, ?_, ?_⟩
  · intro i hi
    simpa [hi] using hg₀_eval i
  · intro i hi
    simp [hi]
  · intro v hv
    apply hs_le
    have : Submodule.span ℂ {v} ≤ s.inf E := by
      rw [Finset.le_inf_iff]
      intro i hi
      rw [Submodule.span_singleton_le_iff_mem]
      obtain ⟨v', hv'⟩ := hv i hi
      simp only [hi, ↓reduceIte] at hv'
      rw [← hv']
      exact hg₀_mem i v'
    exact this (Submodule.subset_span (Set.mem_singleton v))

/-- If `Ω` maps `V` into a subspace `E` and `Ω - s` is locally nilpotent on `E`, then
`Tr Ω = s * dim E`. -/
theorem trace_eq_mul_finrank_of_forall_mem (E : Submodule ℂ V) (Ω : Module.End ℂ V) (s : ℂ)
    (hrange : ∀ v, Ω v ∈ E)
    (hnil : ∀ v ∈ E, ∃ n : ℕ, ((Ω - s • (1 : Module.End ℂ V)) ^ n) v = 0) :
    LinearMap.trace ℂ V Ω = s * (Module.finrank ℂ E : ℂ) := by
  have hstab : ∀ v ∈ E, Ω v ∈ E := fun v _ => hrange v
  rw [← LinearMap.trace_restrict_eq_of_forall_mem E Ω hrange hstab]
  let ΩE : Module.End ℂ E := Ω.restrict hstab
  let f : Module.End ℂ V := Ω - s • (1 : Module.End ℂ V)
  have hf : ∀ w ∈ E, f w ∈ E := fun w hw => E.sub_mem (hstab w hw) (E.smul_mem s hw)
  have hnilE : IsNilpotent (ΩE - algebraMap ℂ (Module.End ℂ E) s) := by
    rw [LinearMap.isNilpotent_iff_charpoly, LinearMap.charpoly_eq_X_pow_iff]
    rintro ⟨v, hv⟩
    obtain ⟨n, hn⟩ := hnil v hv
    refine ⟨n, Subtype.ext ?_⟩
    have heq : ΩE - algebraMap ℂ (Module.End ℂ E) s = f.restrict hf := by
      ext ⟨w, hw⟩
      rfl
    rw [heq, Module.End.pow_restrict, LinearMap.restrict_apply]
    exact hn
  have htr := LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent (f := (1 : Module.End ℂ E))
    (g := ΩE) s (Commute.one_left ΩE) hnilE
  rw [Module.End.one_eq_id, LinearMap.id_comp, LinearMap.trace_id] at htr
  exact htr

omit [FiniteDimensional ℂ V] in
private lemma commute_aeval_left {X Y : Module.End ℂ V} (h : Commute X Y) (p : ℂ[X]) :
    Commute (aeval X p) Y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one]
    exact ((Commute.one_left Y).smul_left a).mul_left (h.pow_left n)

/-- Polynomials in commuting endomorphisms commute. -/
theorem commute_aeval_of_commute {X Y : Module.End ℂ V} (h : Commute X Y) (p q : ℂ[X]) :
    Commute (aeval X p) (aeval Y q) := by
  let _ := ‹FiniteDimensional ℂ V›
  exact (commute_aeval_left (commute_aeval_left h p).symm q).symm

end GenEigenspaceTrace

end Lib.HilbertGalois.BaseChange
