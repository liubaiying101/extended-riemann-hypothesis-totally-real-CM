module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Trace
import Lib.General.LinearAlgebra.Eigenvalues
import Lib.HilbertGalois.Quaternion.TraceEigensystemTransfer
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower

/-!
# Linear-algebraic eigensystem extraction for twisted quadratic base change

1. `exists_jointGenEigenspace_ne_bot_of_twisted_trace_eq`: given finite-dim `V, V'`, commuting
   families `A, A'`, an involution `σ` on `V'` commuting with `A'`, `θ i₀ ≠ 0`, and
   `Tr(A i₀ · P(A) | V) = Tr(σ ∘ A' i₀ · P(A') | V')`, shows `V'[θ] ≠ ⊥` whenever `V` has a
   nonzero `θ`-eigenvector (zero sign cancellation!).
2. `exists_split_eigenvector_of_sym_gens`: given a nonzero finite-dim space `W` on which commuting
   pairs `(X_j, Y_j)` satisfy `X_j + Y_j = 2 a_j` and `X_j Y_j = a_j²`, extracts a nonzero common
   eigenvector with `X_j w = a_j w ∧ Y_j w = a_j w` for all `j`.
-/

@[expose] public section
noncomputable section

open Module

namespace Lib.HilbertGalois

/-- **Twisted trace nonvanishing transfer** (zero sign cancellation!): if `A i₀` acts by `θ i₀ ≠ 0`
on a nonzero `θ`-eigenvector of `V`, and `Tr(A i₀ · (L.map A).prod | V) = Tr(σ * (A' i₀ * (L.map A').prod) | V')`
for all words `L`, then there exists a nonzero vector in `V'` annihilated by `(A' i - θ i • 1)^n`
(in fact, a nonzero joint `A'`-eigenvector!). -/
theorem exists_joint_eigenvector_of_twisted_trace_eq
    {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
    {I : Type*} {A : I → End ℂ V} {A' : I → End ℂ V'}
    (hA : ∀ i j, Commute (A i) (A j)) (hA' : ∀ i j, Commute (A' i) (A' j))
    {σ : End ℂ V'} (hσA' : ∀ i, Commute σ (A' i))
    (θ : I → ℂ) (i₀ : I) (hμ : θ i₀ ≠ 0) (c : ℂ) (_hc : c ≠ 0)
    (h_tr : ∀ L : List I,
      LinearMap.trace ℂ V (A i₀ * (L.map A).prod) =
      c * LinearMap.trace ℂ V' (σ * (A' i₀ * (L.map A').prod)))
    (h_pos : ∃ v : V, v ≠ 0 ∧ ∀ i : I, A i v = θ i • v) :
    ∃ w : V', w ≠ 0 ∧ ∀ i : I, A' i w = θ i • w := by
  let W : Submodule ℂ V := ⨅ i : I, End.maxGenEigenspace (A i) (θ i)
  let W' : Submodule ℂ V' := ⨅ i : I, End.maxGenEigenspace (A' i) (θ i)
  have hBA' : ∀ i : I, Commute ((c • σ) * A' i₀) (A' i) := fun i ↦
    ((hσA' i).smul_left c).mul_left (hA' i₀ i)
  have hV : ∀ v ∈ W, A i₀ v ∈ W := New.apply_mem_iInf_maxGenEigenspace_of_commute (hA i₀) θ
  have hV' : ∀ v' ∈ W', ((c • σ) * A' i₀) v' ∈ W' :=
    New.apply_mem_iInf_maxGenEigenspace_of_commute hBA' θ
  have h_tr_eq := trace_jointGenEigenspace_eq_of_trace_word_eq (B := A i₀) (B' := (c • σ) * A' i₀)
    hA hA' (hA i₀) hBA' θ (fun L ↦ by
      rw [smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]; exact h_tr L) hV hV'
  have hW_ne : W ≠ ⊥ := by
    obtain ⟨v, hv_ne, hvA⟩ := h_pos
    have hvW : v ∈ W := (Submodule.mem_iInf _).2 fun i ↦
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (hvA i))
    intro hbot
    rw [hbot] at hvW
    exact hv_ne hvW
  have htr_ne : LinearMap.trace ℂ W ((A i₀).restrict hV) ≠ 0 :=
    New.trace_restrict_ne_zero hμ hW_ne (iInf_le _ i₀) hV
  have hW'_ne : W' ≠ ⊥ := by
    intro hbot
    have hzero : ((c • σ) * A' i₀).restrict hV' = 0 := LinearMap.ext fun x ↦ Subtype.ext (by
      have hx0 : (x : V') = 0 := by simpa [hbot] using x.2
      simp [hx0])
    exact htr_ne (h_tr_eq.trans (by rw [hzero, map_zero]))
  have : Nontrivial W' := Submodule.nontrivial_iff_ne_bot.2 hW'_ne
  obtain ⟨χ, -, w, hwW', hw_ne, hχ⟩ := New.exists_eigenvector_of_commute A'
    (fun i ↦ New.apply_mem_iInf_maxGenEigenspace_of_commute (hA' i) θ)
    (fun i j x _ ↦ LinearMap.congr_fun (hA' i j).eq x) (U := ⊥) bot_ne_top
  refine ⟨w, hw_ne, fun i ↦ ?_⟩
  have hχi : χ i = θ i := by_contra fun hne ↦ hw_ne (Submodule.disjoint_def.1
    (End.disjoint_genEigenspace (A' i) hne ⊤ ⊤) w
    (End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (hχ i)))
    ((Submodule.mem_iInf _).1 hwW' i))
  rw [← hχi]
  exact hχ i

/-- **Symmetric-pair splitting lemma**: on a nonzero finite-dimensional `ℂ`-vector space `W`, if
a commuting family `C : K → End ℂ W` acts by scalars `γ k` and commuting pairs `(X j, Y j)` (all
commuting with each other and with `C`) satisfy `X j + Y j = (2 * a j) • 1` and
`X j * Y j = (a j ^ 2) • 1`, then there is a nonzero common eigenvector `w ∈ W` with
`X j w = a j • w`, `Y j w = a j • w`, and `C k w = γ k • w` for all `j, k`. -/
theorem exists_split_eigenvector_of_sym_gens
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    {J K : Type*} (X Y : J → End ℂ W) (C : K → End ℂ W)
    (hXX : ∀ j₁ j₂, Commute (X j₁) (X j₂)) (hYY : ∀ j₁ j₂, Commute (Y j₁) (Y j₂))
    (hXY : ∀ j₁ j₂, Commute (X j₁) (Y j₂))
    (hXC : ∀ j k, Commute (X j) (C k)) (hYC : ∀ j k, Commute (Y j) (C k))
    (a : J → ℂ) (γ : K → ℂ)
    (hadd : ∀ j, X j + Y j = (2 * a j) • (1 : End ℂ W))
    (hmul : ∀ j, X j * Y j = (a j ^ 2) • (1 : End ℂ W))
    (hC : ∀ k, C k = γ k • (1 : End ℂ W)) :
    ∃ w : W, w ≠ 0 ∧
      (∀ j, X j w = a j • w) ∧ (∀ j, Y j w = a j • w) ∧ (∀ k, C k w = γ k • w) := by
  have _ := hXC
  have _ := hYC
  let φ : J ⊕ J → End ℂ W := Sum.elim X Y
  have hcomm : ∀ m n : J ⊕ J, ∀ x ∈ (⊤ : Submodule ℂ W), φ m (φ n x) = φ n (φ m x) := by
    rintro (j₁ | j₁) (j₂ | j₂) x _
    exacts [LinearMap.congr_fun (hXX j₁ j₂).eq x, LinearMap.congr_fun (hXY j₁ j₂).eq x,
      LinearMap.congr_fun (hXY j₂ j₁).symm.eq x, LinearMap.congr_fun (hYY j₁ j₂).eq x]
  have : Nontrivial (⊤ : Submodule ℂ W) := Submodule.nontrivial_iff_ne_bot.2 top_ne_bot
  obtain ⟨χ, -, w, -, hw_ne, hχ⟩ := New.exists_eigenvector_of_commute φ
    (fun _ _ _ ↦ trivial) hcomm (U := ⊥) bot_ne_top
  have hX (j : J) : X j w = χ (.inl j) • w := hχ (.inl j)
  have hY (j : J) : Y j w = χ (.inr j) • w := hχ (.inr j)
  have hxy : ∀ j : J, χ (.inl j) = a j ∧ χ (.inr j) = a j := fun j ↦ by
    have h1 : χ (.inl j) + χ (.inr j) = 2 * a j := (smul_left_inj hw_ne).1 <| by
      calc (χ (.inl j) + χ (.inr j)) • w = X j w + Y j w := by
            rw [add_smul, ← hX j, ← hY j]
        _ = (X j + Y j) w := rfl
        _ = (2 * a j) • w := by rw [hadd j]; rfl
    have h2 : χ (.inl j) * χ (.inr j) = a j ^ 2 := (smul_left_inj hw_ne).1 <| by
      calc (χ (.inl j) * χ (.inr j)) • w = X j (Y j w) := by
            rw [hY j, map_smul, hX j, smul_smul, mul_comm]
        _ = (X j * Y j) w := rfl
        _ = (a j ^ 2) • w := by rw [hmul j]; rfl
    have hx : χ (.inl j) = a j := sub_eq_zero.1 <| sq_eq_zero_iff.1 <| by
      linear_combination χ (.inl j) * h1 - h2
    exact ⟨hx, by linear_combination h1 - hx⟩
  exact ⟨w, hw_ne, fun j ↦ by rw [hX j, (hxy j).1], fun j ↦ by rw [hY j, (hxy j).2],
    fun k ↦ by rw [hC k]; rfl⟩

end Lib.HilbertGalois
