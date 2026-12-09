module

public import Lib.HilbertGalois.Carayol.CarayolGoodLocalization
public import Lib.HilbertGalois.Carayol.CarayolSignedFrame
public import Lib.HilbertGalois.Carayol.CarayolThetaClosure
import Lib.HilbertGalois.Carayol.CarayolArcGoodReduction
import Lib.HilbertGalois.Carayol.CarayolComplexCutOut
import Lib.HilbertGalois.Carayol.CarayolConcreteThetaData
import Lib.HilbertGalois.Carayol.CarayolSelfDualOrder
import Lib.HilbertGalois.Carayol.CarayolUnitAlpha

/-!
# Carayol base scheme and flat total theta closure

Combines `exists_carayolPELDatum_unit_at_primes`, `exists_carayolSelfDual_scale_and_coprime_dual`,
`exists_carayol_concrete_pointData`, `exists_carayol_base_closure`, `carayol_isCutOutAt_complex`,
`carayol_allSpecializeTo_isCutOutAt`, and `exists_carayol_total_flatClosure` to construct from
`(F, D, τ₀, hindef, 𝒪, d, Q, S_bad, r)`:
1. the reduced proper projective Carayol base scheme `M → Spec R`, and
2. for any finite dense subfamily `j` of complex points on `M`, the flat projective total family
   `A → M` satisfying `New.Variety.ThetaNull.IsFlatClosure`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Submodule
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section ConcreteFlatClosure

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Concrete `P1 + P2 + P3` Assembly**: from raw arithmetic data `(F, D, τ₀, hindef, 𝒪, d, Q, S_bad, r)`
with `2 ∈ Q`, `Q` splitting in `ℚ(√-d)`, odd `r ≥ 3` coprime to `Q`, and at least one good place
outside `S_bad`, unconditionally constructs:
* the good-reduction Dedekind localization ring `R ⊆ E_d` (mapping into every `ClosurePlace` over
  every good place),
* the concrete `G'`-indexed `CarayolComplexPointData F d R` (`κ ≃ CarayolSignedFrame × ℍ`),
* the reduced proper projective base closure `M → Spec R` with separating complex points `η` and
  linear systems `P`,
* cut degree `hdeg` (`IsCutDegree`) and complex fibre cut-outness `hfib` (`IsCutOutAt`) at every
  `η n`,
* AND for any finite dense subfamily `j : ι → C.κ` on `M`, the flat projective total family
  `A → M` with `N` and `e` satisfying `New.Variety.ThetaNull.IsFlatClosure C.fiberCoords N e`. -/
theorem exists_carayol_concrete_base_and_flatClosure {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)]
    (Q : Finset ℕ) (h2Q : 2 ∈ Q) (hQ : ∀ q ∈ Q, q.Prime ∧ New.chiK d q = 1)
    (S_bad : Finset (New.FinPlace F)) {r : ℕ} (hr3 : 3 ≤ r) (hr_odd : Odd r)
    (hQ_r : ∀ q ∈ Q, ¬ q ∣ r)
    (hw_ex : ∀ N_T : ℕ, (∀ q ∈ Q, ¬ q ∣ N_T) → ∃ w, CarayolGoodPlace D d S_bad r N_T w) :
    ∃ (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
      (N_T i_cut : ℕ) (σ : ℕ → ℕ)
      (hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w)
      (C : CarayolComplexPointData F d (carayolGoodLocRing D d S_bad r N_T hw))
      (_ : C.κ ≃ CarayolSignedFrame d e₀ × UpperHalfPlane)
      (M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw))))
      (_ : IsProper M.hom) (_ : AlgebraicGeometry.IsReduced M.left)
      (_ : New.Variety.HasProjEmbedding M.hom)
      (η : C.κ → (Spec (CommRingCat.of ℂ) ⟶ M.left))
      (P : C.I → New.LineBundle M.left C.J),
      (∀ q ∈ Q, ¬ q ∣ N_T) ∧
      New.IsSeparatingFamily η ∧
      (∀ n : C.κ, η n ≫ M.hom = Spec.map C.emb) ∧
      (∀ a : C.I, (P a).IsLinearSystem) ∧
      (∀ (n : C.κ) (a : C.I), (P a).IsHomogeneousCoords (η n) (C.levelCoords n a)) ∧
      New.Variety.ThetaNull.IsCutDegree C.J i_cut r σ ∧
      (∀ n : C.κ, New.Variety.ThetaNull.IsCutOutAt r i_cut σ P (η n) (Set.range (C.fiberCoords n))) ∧
      (∀ {ι : Type} [Finite ι] (j : ι → C.κ),
        New.IsDenseFamily (fun a : ι ↦ η (j a)) →
        ∃ (A : Over M.left) (N : New.LineBundle A.left C.J)
          (e : ∀ n : C.κ, carayolTangentSpace F → (Over.mk (η n) ⟶ A)),
          New.Variety.ThetaNull.IsFlatClosure C.fiberCoords N e) := by
  classical
  obtain ⟨e₀⟩ := hindef.1
  have hb_ex : ∀ q, ∃ bz : ℤ, q ∈ Q →
      ((q : 𝓞 (cmCompositum F d)) ∣
        (carayolHalfInt F d - (bz : 𝓞 (cmCompositum F d))) *
          (star (carayolHalfInt F d) - (bz : 𝓞 (cmCompositum F d)))) ∧
      IsCoprime (carayolHalfInt F d - (bz : 𝓞 (cmCompositum F d)))
        (star (carayolHalfInt F d) - (bz : 𝓞 (cmCompositum F d))) := fun q ↦ by
    by_cases hq : q ∈ Q
    · obtain ⟨bz, h1, h2⟩ := exists_carayol_split_root_at_prime (F := F) (hQ q hq).1 (hQ q hq).2
      exact ⟨bz, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hq⟩
  choose b hb using hb_ex
  obtain ⟨P, -, hP_0, hP_ram, hP_unit⟩ :=
    exists_carayolPELDatum_unit_at_primes hindef 𝒪 d e₀ Q hQ
  obtain ⟨N₀, hN₀_pos, -, hN₀_pair, hN₀_le, hfin₀, hQ₀⟩ :=
    exists_carayolSelfDual_scale_and_coprime_dual 𝒪 d P.α_herm hQ b hb
  have hodd₀ : Odd (Nat.card (carayolBaseDualQuot 𝒪 d P.α Q b N₀)) := by
    rcases Nat.even_or_odd (Nat.card (carayolBaseDualQuot 𝒪 d P.α Q b N₀)) with h | h
    · exact absurd (even_iff_two_dvd.mp h) (hQ₀ 2 h2Q)
    · exact h
  have hr1 : 1 < r := by omega
  have hr_pos : 0 < r := by omega
  obtain ⟨_, _, hQ₁⟩ :=
    finite_and_odd_dualQuot_r2 𝒪 d (fun q hq ↦ (hQ q hq).1) hN₀_pos hr_odd hr_pos hQ_r
      hN₀_le hfin₀ hodd₀ hQ₀
  let N_T : ℕ := Nat.card (carayolBaseDualQuot 𝒪 d P.α Q b (r ^ 2 * N₀))
  have hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w := hw_ex N_T hQ₁
  let R := carayolGoodLocRing D d S_bad r N_T hw
  obtain ⟨i_cut, C, eJ, eκ, hdeg, hemb, htheta_raw⟩ :=
    exists_carayol_concrete_pointData hindef 𝒪 d P hP_0 hP_ram (fun q hq ↦ (hQ q hq).1)
      hP_unit hN₀_pos hr3 hr_odd hQ_r hN₀_pair hN₀_le hfin₀ hodd₀ hQ₀ R
  let σ : ℕ → ℕ := carayolConcreteRanks 𝒪 d P.α Q b (r ^ 2 * N₀) r
  obtain ⟨M, hM_proper, hM_red, hM_proj, η, Plb, h_sep, hη_over, hP_lin, hcoords⟩ :=
    exists_carayol_base_closure C
  have hfib : ∀ n : C.κ,
      New.Variety.ThetaNull.IsCutOutAt r i_cut σ Plb (η n) (Set.range (C.fiberCoords n)) := by
    intro n
    have := carayolBetaPeriodLattice_isFullRank hindef 𝒪 d P.α Q b (eκ n).1 (eκ n).2
    obtain ⟨B, Fcm, hact, hodd, eT, Λ, θ₀, pt, _, -, hΛ, hL₀, hθ₀, hθ₀_ne, hpt, hσ,
      hfib_raw, hlev⟩ := htheta_raw n
    exact carayol_isCutOutAt_complex hr1 (hcoords n) hact hodd (eT.toEquiv.trans eJ.symm)
      hΛ hL₀ hθ₀ hθ₀_ne hpt hσ hfib_raw hlev
  refine ⟨e₀, N_T, i_cut, σ, hw, C, eκ, M, hM_proper, hM_red, hM_proj, η, Plb,
    hQ₁, h_sep, hη_over, hP_lin, hcoords, hdeg, hfib, fun {ι} _ j h_dense ↦ ?_⟩
  have hspec : New.Variety.AllSpecializeTo M.left fun {k : Type} [Field k]
      (t : Spec (CommRingCat.of k) ⟶ M.left) ↦
        ∃ Z : Set (C.J → k), New.Variety.ThetaNull.IsCutOutAt r i_cut σ Plb t Z := by
    refine carayol_allSpecializeTo_isCutOutAt hr1 j h_dense hη_over hemb hP_lin hcoords fun n ↦ ?_
    have hL_full := carayolBetaPeriodLattice_isFullRank hindef 𝒪 d P.α Q b (eκ n).1 (eκ n).2
    obtain ⟨B, Fcm, hact, hodd, eT, Λ, θ₀, pt, _, hFcm, hΛ, hL₀, hθ₀, hθ₀_ne, hpt, hσ,
      hfib_raw, hlev⟩ := htheta_raw n
    exact ⟨(eκ n).2, carayolBetaPeriodLattice 𝒪 d P.α Q b (eκ n).1 (eκ n).2, hL_full,
      B, Fcm, hact, hodd, eT.toEquiv.trans eJ.symm, Λ, θ₀, pt, hFcm, Nat.card_congr eT.toEquiv,
      hΛ, hL₀, hθ₀, hθ₀_ne, hpt, hσ, hfib_raw, hlev⟩
  exact exists_carayol_total_flatClosure C j h_dense hP_lin hr1 hdeg hfib hspec

end ConcreteFlatClosure

end Lib.HilbertGalois.Carayol
