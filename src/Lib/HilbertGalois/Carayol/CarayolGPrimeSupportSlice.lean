module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeConj
import Lib.HilbertGalois.Carayol.CarayolGPrimeSupportFix
import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift

/-!
# Native `G'` Support Slice Helper

Isolated lemma `gPrimeElliptic_support_slice`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms Matrix
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

open Classical in
lemma gPrimeElliptic_support_slice (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (_hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (_hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (c : G'CurveComponents D d K)
    (Kc' : Set UpperHalfPlane) (hKc' : IsCompact Kc') (h_i : carayolSimilAdelic D d) :
    ∃ S_i : Set (G'ConjOrbit D K c.out), S_i.Finite ∧
      ∀ (o : G'ConjOrbit D K c.out) (d₀ d_r : D.plusGroup τ₀) (e₀ : (cmCompositum F d)ˣ)
        (r_g : gPrimeGammaStab D d K c.out) (z₀ : UpperHalfPlane),
        (D.toGL2Real τ₀ hsplit d₀.1 • z₀ = z₀) →
        (o.out.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val) →
        (r_g.1.1.val = quatMap (algebraMap F (cmCompositum F d)) d_r.1.val) →
        (D.toGL2Real τ₀ hsplit d_r.1 • z₀ ∈ Kc') →
        (c.out⁻¹ * carayolSimilRatPosToAdelic (r_g.1 * o.out * r_g.1⁻¹) * (c.out * h_i) ∈ K) →
        o ∈ S_i := by
  let K_D := D.adelicOrderUnits 𝒪
  have hKoD : IsOpen (K_D : Set D.QuatAdelic) := isOpen_adelicOrderUnits D 𝒪
  let q_c := gPrimeQuatFactor c
  by_cases hi : ∃ γ : carayolSimilRatPos D d,
      c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h_i) ∈ K
  · obtain ⟨γ_i, hγ_i_mem⟩ := hi
    obtain ⟨d_i0, e_i, hd_i_pos, hγ_i_eq⟩ := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) γ_i.2
    let d_i : D.plusGroup τ₀ := ⟨d_i0, hd_i_pos⟩
    let M_i := D.toGL2Real τ₀ hsplit d_i.1
    let Q_i : Set (gPrimeGammaStab D d K c.out) :=
      {p_g | ∃ u ∈ (fun z : UpperHalfPlane ↦ M_i • z) '' Kc',
        barSmul D τ₀ hsplit K_D q_c (gPrimeToGammaBar τ₀ 𝒪 hNeat c p_g) u ∈ Kc'}
    have hQ_fin : Q_i.Finite :=
      (finite_gammaBar_inter_compact D τ₀ hindef hsplit 𝒪 hKoD le_rfl q_c
        (hKc'.image (continuous_const_smul _)) hKc').preimage
        (injective_gPrimeToGammaBar τ₀ 𝒪 hNeat c).injOn
    refine ⟨(fun p_g : gPrimeGammaStab D d K c.out ↦
        Quotient.mk (MulAction.orbitRel (G'ConjAct D K c.out) (carayolSimilRatPos D d))
          (p_g.1 * γ_i)) '' Q_i, hQ_fin.image _, ?_⟩
    intro o d₀ d_r e₀ r_g z₀ hz₀_fix hγ₀_eq hd_r hw_Kc' hq_mem
    let q : carayolSimilRatPos D d := r_g.1 * o.out * r_g.1⁻¹
    let p_g : gPrimeGammaStab D d K c.out := ⟨q * γ_i⁻¹, by
      change c.out⁻¹ * carayolSimilRatPosToAdelic (q * γ_i⁻¹) * c.out ∈ K
      have heq : c.out⁻¹ * carayolSimilRatPosToAdelic (q * γ_i⁻¹) * c.out =
          (c.out⁻¹ * carayolSimilRatPosToAdelic q * (c.out * h_i)) *
            (c.out⁻¹ * carayolSimilRatPosToAdelic γ_i * (c.out * h_i))⁻¹ := by
        rw [map_mul, map_inv]; group
      rw [heq]; exact K.mul_mem hq_mem (K.inv_mem hγ_i_mem)⟩
    obtain ⟨d_p, _, _, hd_p, hp_bar⟩ := gPrimeToGammaBar_apply_spec τ₀ 𝒪 hNeat c p_g
    have hp_fix := gPrimeElliptic_rep_fix D τ₀ hindef hsplit 𝒪 hNeat c o.out γ_i d₀ d_r d_p d_i e₀ e_i
      r_g p_g z₀ hz₀_fix hγ₀_eq hγ_i_eq hd_r hd_p hp_bar (inv_mul_cancel_right q γ_i)
    have hqo : Quotient.mk (MulAction.orbitRel (G'ConjAct D K c.out) (carayolSimilRatPos D d))
        (p_g.1 * γ_i) = o := by
      rw [show p_g.1 * γ_i = q from inv_mul_cancel_right q γ_i]
      conv_rhs => rw [← Quotient.out_eq o]
      exact Quotient.sound (⟨⟨r_g⟩, rfl⟩ :
        MulAction.orbitRel (G'ConjAct D K c.out) (carayolSimilRatPos D d)
          (r_g.1 * o.out * r_g.1⁻¹) o.out)
    exact ⟨p_g, ⟨M_i • (D.toGL2Real τ₀ hsplit d_r.1 • z₀), ⟨_, hw_Kc', rfl⟩,
      by rw [hp_fix]; exact hw_Kc'⟩, hqo⟩
  · exact ⟨∅, Set.finite_empty, fun o d₀ d_r e₀ r_g z₀ _ _ _ _ hq_mem ↦
      False.elim (hi ⟨r_g.1 * o.out * r_g.1⁻¹, hq_mem⟩)⟩

end Lib.HilbertGalois.Carayol
