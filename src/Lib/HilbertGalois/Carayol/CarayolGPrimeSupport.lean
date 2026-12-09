module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeSupportAux
import Lib.HilbertGalois.Carayol.CarayolGPrimeSupportSlice
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift

/-!
# Native `G'` Finite Elliptic Trace Support

Proves `finite_gPrimeEllipticConjOrbit_support`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms Matrix
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

open Classical in
lemma finite_gPrimeEllipticConjOrbit_support (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (hRight : ∀ u ∈ K, ∀ x : carayolSimilAdelic D d,
      gPrimeHeckeWeight D K I a h (x * u) = gPrimeHeckeWeight D K I a h x)
    (c : G'CurveComponents D d K) :
    {o : G'ConjOrbit D K c.out |
      IsEllipticGPrimeConjOrbit τ₀ hsplit K c.out o ∧
      gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out) ≠ 0}.Finite := by
  let K_D := D.adelicOrderUnits 𝒪
  have hKoD : IsOpen (K_D : Set D.QuatAdelic) := isOpen_adelicOrderUnits D 𝒪
  let q_c := gPrimeQuatFactor c
  let H_gp := gPrimeSubgroupH τ₀ 𝒪 hNeat c
  have := finite_quot_gPrimeSubgroupH τ₀ 𝒪 hKo hNeat c
  let _ := Fintype.ofFinite (GammaBar D τ₀ K_D q_c ⧸ H_gp)
  let Kc_D := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKoD le_rfl q_c).choose
  have hKc_D : IsCompact Kc_D :=
    (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKoD le_rfl q_c).choose_spec.1
  let Kc' : Set UpperHalfPlane :=
    ⋃ s : GammaBar D τ₀ K_D q_c ⧸ H_gp,
      (fun u : UpperHalfPlane ↦ barSmul D τ₀ hsplit K_D q_c s.out⁻¹ u) '' Kc_D
  have hKc' : IsCompact Kc' := isCompact_iUnion fun s ↦
    hKc_D.image (barSmulHomeo D τ₀ hsplit K_D q_c s.out⁻¹).continuous
  choose S_i hS_fin hS_mem using fun i : ι ↦
    gPrimeElliptic_support_slice D τ₀ hF hindef hsplit 𝒪 hKo hNeat c Kc' hKc' (h i)
  refine (I.finite_toSet.biUnion fun i _ ↦ hS_fin i).subset ?_
  rintro o ⟨hEll, ho_ne⟩
  let h90 := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) o.out.2
  let d₀ : D.plusGroup τ₀ := ⟨h90.choose, h90.choose_spec.choose_spec.1⟩
  let e₀ := h90.choose_spec.choose
  have hγ₀_eq : o.out.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val :=
    h90.choose_spec.choose_spec.2
  let M₀ := D.toGL2Real τ₀ hsplit d₀.1
  have hM₀_det : 0 < M₀.det.val := by rw [(toGL2Real_trace_and_det D τ₀ hsplit d₀.1).2]; exact d₀.2
  let z₀ := UpperHalfPlane.fixedPt M₀ hEll
  have hz₀_fix : M₀ • z₀ = z₀ := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hM₀_det hEll).mpr rfl
  obtain ⟨r_bar, hr_dom⟩ := exists_mem_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD le_rfl q_c z₀
  let s_cos : GammaBar D τ₀ K_D q_c ⧸ H_gp := QuotientGroup.mk r_bar
  obtain ⟨r_g, hr_g⟩ := QuotientGroup.eq.mp (QuotientGroup.out_eq' s_cos)
  obtain ⟨d_r, _, _, hd_r, hr_bar⟩ := gPrimeToGammaBar_apply_spec τ₀ 𝒪 hNeat c r_g
  have hw_Kc' : D.toGL2Real τ₀ hsplit d_r.1 • z₀ ∈ Kc' := by
    refine Set.mem_iUnion.mpr ⟨s_cos, ⟨barSmul D τ₀ hsplit K_D q_c r_bar z₀,
      quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKoD le_rfl q_c hr_dom, ?_⟩⟩
    have hsm : barSmul D τ₀ hsplit K_D q_c (s_cos.out⁻¹ * r_bar) z₀ =
        D.toGL2Real τ₀ hsplit d_r.1 • z₀ := by
      rw [← hr_g]; change barSmul D τ₀ hsplit K_D q_c (gPrimeToGammaBar τ₀ 𝒪 hNeat c r_g) z₀ = _
      rw [hr_bar, barSmul_mk]
    rw [← hsm, barSmul_mul]
  have hq_wt : gPrimeHeckeWeight D K I a h
      (c.out⁻¹ * carayolSimilRatPosToAdelic (r_g.1 * o.out * r_g.1⁻¹) * c.out) ≠ 0 := by
    let r_act : G'ConjAct D K c.out := ⟨r_g⟩
    have hwt : gPrimeHeckeWeight D K I a h
        (c.out⁻¹ * carayolSimilRatPosToAdelic (r_g.1 * o.out * r_g.1⁻¹) * c.out) =
        gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out) := by
      let k_r := c.out⁻¹ * carayolSimilRatPosToAdelic r_act.val.1 * c.out
      have hconj : c.out⁻¹ * carayolSimilRatPosToAdelic (r_g.1 * o.out * r_g.1⁻¹) * c.out =
          k_r * (c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out) * k_r⁻¹ := by
        simp only [k_r, r_act, map_mul, map_inv]; group
      rw [hconj, hRight k_r⁻¹ (K.inv_mem r_act.val.2), gPrimeHeckeWeight_left_mul D K I a h r_act.val.2]
    exact hwt ▸ ho_ne
  obtain ⟨i, hi, hi_mem⟩ : ∃ i ∈ I,
      c.out⁻¹ * carayolSimilRatPosToAdelic (r_g.1 * o.out * r_g.1⁻¹) * (c.out * h i) ∈ K := by
    by_contra h0; push Not at h0
    exact hq_wt (Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun hm ↦
      False.elim (h0 i hi (by simpa [mul_assoc] using hm)))
  exact Set.mem_biUnion hi (hS_mem i o d₀ d_r e₀ r_g z₀ hz₀_fix hγ₀_eq hd_r hw_Kc' hi_mem)

end Lib.HilbertGalois.Carayol
