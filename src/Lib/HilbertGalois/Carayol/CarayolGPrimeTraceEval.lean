module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeSupportAux
import Lib.HilbertGalois.Carayol.CarayolGPrimeHyperbolic
import Lib.HilbertGalois.Carayol.CarayolGPrimeOrbital
import Lib.HilbertGalois.Carayol.CarayolGPrimeSupport
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.HilbertGalois.Carayol.CarayolOrbitalAux
import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Native `G'` Bergman Elliptic Trace Formula and Similitude Norm = 1

1. `gPrime_bergman_trace_elliptic_sum`: collapses the `G'` Bergman trace to the finite sum of
   elliptic orbital terms `gPrimeEllipticOrbitTerm`.
2. `gPrime_similNorm_one_of_mem`: any `γ` contributing to a neat `gPrimeHeckeWeight` with
   scale-1 shifts satisfies global similitude norm `1`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms Matrix
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section EllipticTraceEval

open Classical in
theorem gPrime_bergman_trace_elliptic_sum (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (hRight : ∀ u ∈ K, ∀ x : carayolSimilAdelic D d,
      gPrimeHeckeWeight D K I a h (x * u) = gPrimeHeckeWeight D K I a h x)
    (hT : ∀ f ∈ IndefGPrimeForms D τ₀ hsplit d w χ K,
      gPrimeHeckeSum D τ₀ d w I a h f ∈ IndefGPrimeForms D τ₀ hsplit d w χ K)
    (hcent_zero : ∀ (c : G'CurveComponents D d K) (γ : carayolSimilRatPos D d)
      (zF : Fˣ) (e : (cmCompositum F d)ˣ),
      γ.1.val = e.val • quatMap (algebraMap F (cmCompositum F d)) (centralUnit D zF).val →
      gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out) = 0)
    (hfin_J : {j : {j : Σ c : G'CurveComponents D d K, G'ConjOrbit D K c.out //
        IsEllipticGPrimeConjOrbit τ₀ hsplit K j.1.out j.2} |
      gPrimeHeckeWeight D K I a h (j.1.1.out⁻¹ * carayolSimilRatPosToAdelic j.1.2.out * j.1.1.out) ≠ 0}.Finite) :
    LinearMap.trace ℂ (IndefGPrimeForms D τ₀ hsplit d w χ K)
        ((gPrimeHeckeSum D τ₀ d w I a h).restrict hT) =
      ∑ j ∈ hfin_J.toFinset,
        gPrimeEllipticOrbitTerm D τ₀ hsplit w c_w χ K I a h j.1.1 j.1.2 j.2 := by
  have := finite_gPrimeCurveComponents hF hindef 𝒪 d hKo
  let _ := Fintype.ofFinite (G'CurveComponents D d K)
  rw [gPrime_petersson_trace_eq_tsum_ratPos D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hKo
    hNeat I a h hT, finsum_eq_sum_of_fintype]
  have hc_sum (c : G'CurveComponents D d K) :
      (∑' γ : carayolSimilRatPos D d,
        ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
          gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out) *
            gPrimeOrbitalTerm D τ₀ hsplit w χ γ z) =
      ∑ j ∈ hfin_J.toFinset.filter (fun j ↦ j.1.1 = c),
        gPrimeEllipticOrbitTerm D τ₀ hsplit w c_w χ K I a h j.1.1 j.1.2 j.2 := by
    have hsum_norm := gPrime_orbital_summable_norm D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen
      hKo hNeat I a h c
    have hsum_sig := (gPrimeRatEquivSigmaOrbit D K c.out).summable_iff.mpr hsum_norm
    have hsum_norm_val : Summable fun p : Σ o : G'ConjOrbit D K c.out,
        G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) o.out ↦
        ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
          gPrimeHeckeWeight D K I a h
              (c.out⁻¹ * carayolSimilRatPosToAdelic (p.2.out • p.1.out) * c.out) *
            gPrimeOrbitalTerm D τ₀ hsplit w χ (p.2.out • p.1.out) z :=
      (Summable.of_norm_bounded (hsum_sig.congr fun p ↦ by
          dsimp only [Function.comp_apply]
          rw [show gPrimeRatEquivSigmaOrbit D K c.out p = p.2.out • p.1.out from
            sigmaOrbitToGPrimeRatPos_apply D K c.out p.1 p.2])
        fun p ↦ norm_integral_le_integral_norm _)
    rw [← (gPrimeRatEquivSigmaOrbit D K c.out).tsum_eq]
    have hsig_eq : (∑' p : Σ o : G'ConjOrbit D K c.out,
          G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) o.out,
          ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
            gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic
              (gPrimeRatEquivSigmaOrbit D K c.out p) * c.out) *
            gPrimeOrbitalTerm D τ₀ hsplit w χ (gPrimeRatEquivSigmaOrbit D K c.out p) z) =
        ∑' o : G'ConjOrbit D K c.out,
          ∑' r : G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) o.out,
            ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
              gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (r.out • o.out) * c.out) *
                gPrimeOrbitalTerm D τ₀ hsplit w χ (r.out • o.out) z := by
      refine (tsum_congr fun p ↦ ?_).trans hsum_norm_val.tsum_sigma
      rw [show gPrimeRatEquivSigmaOrbit D K c.out p = p.2.out • p.1.out from
        sigmaOrbitToGPrimeRatPos_apply D K c.out p.1 p.2]
    rw [hsig_eq]
    have hfin_c := finite_gPrimeEllipticConjOrbit_support D τ₀ hF hindef hsplit 𝒪 hKo hNeat I a h hRight c
    let g₁ : G'ConjOrbit D K c.out → ℂ := fun o ↦
      if hEll : IsEllipticGPrimeConjOrbit τ₀ hsplit K c.out o then
        gPrimeEllipticOrbitTerm D τ₀ hsplit w c_w χ K I a h c o hEll
      else 0
    have hlhs : (∑' o : G'ConjOrbit D K c.out,
          ∑' r : G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) o.out,
            ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
              gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (r.out • o.out) * c.out) *
                gPrimeOrbitalTerm D τ₀ hsplit w χ (r.out • o.out) z) =
        ∑ o ∈ hfin_c.toFinset, g₁ o := by
      have ho_eq (o : G'ConjOrbit D K c.out) :
          (∑' r : G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) o.out,
            ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
              gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (r.out • o.out) * c.out) *
                gPrimeOrbitalTerm D τ₀ hsplit w χ (r.out • o.out) z) = g₁ o := by
        let h90 := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) o.out.2
        let d₀ : D.plusGroup τ₀ := ⟨h90.choose, h90.choose_spec.choose_spec.1⟩
        let e₀ := h90.choose_spec.choose
        have hγ₀_eq : o.out.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val :=
          h90.choose_spec.choose_spec.2
        have hsum_o : Summable fun r : G'ConjAct D K c.out ⧸
            MulAction.stabilizer (G'ConjAct D K c.out) o.out ↦
            ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
              ‖gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (r.out • o.out) * c.out) *
                gPrimeOrbitalTerm D τ₀ hsplit w χ (r.out • o.out) z‖ :=
          (hsum_sig.sigma_factor o).congr fun r ↦ by
            dsimp only [Function.comp_apply]
            rw [show gPrimeRatEquivSigmaOrbit D K c.out ⟨o, r⟩ = r.out • o.out from
              sigmaOrbitToGPrimeRatPos_apply D K c.out o r]
        by_cases hEll : IsEllipticGPrimeConjOrbit τ₀ hsplit K c.out o
        · simp only [g₁, hEll, ↓reduceDIte]
          exact gPrime_elliptic_orbital_eq D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat
            I a h hRight c o.out d₀ e₀ hγ₀_eq hEll
        · simp only [g₁, hEll, ↓reduceDIte]
          rcases lt_or_ge (D.toGL2Real τ₀ hsplit d₀.1).val.discr 0 with hlt | hge
          · exact False.elim (hEll hlt)
          · rcases eq_or_lt_of_le hge with heq | hgt
            · obtain ⟨htr, hdet⟩ := toGL2Real_trace_and_det D τ₀ hsplit d₀.1
              have htr_sq : D.trd d₀.1.val ^ 2 = 4 * D.nrd d₀.1.val := (realEmb τ₀).injective (by
                have hd : realEmb τ₀ (D.trd d₀.1.val ^ 2 - 4 * D.nrd d₀.1.val) = 0 := by
                  rw [map_sub, map_pow, map_mul, map_ofNat, ← htr, ← hdet,
                    (D.toGL2Real τ₀ hsplit d₀.1).val_det_apply, ← Matrix.discr_fin_two]; exact heq.symm
                exact sub_eq_zero.mp (by simpa [map_sub, map_pow, map_mul, map_ofNat] using hd))
              have hc_eq := eq_algebraMap_of_trd_sq_eq_four_mul_nrd hF hindef htr_sq
              have hne : D.trd d₀.1.val / 2 ≠ 0 := fun h0 ↦
                Units.ne_zero d₀.1 (by rw [hc_eq, h0, map_zero])
              let zF : Fˣ := Units.mk0 (D.trd d₀.1.val / 2) hne
              have hd₀z : d₀.1 = centralUnit D zF := Units.ext hc_eq
              exact gPrime_central_orbital_eq_zero D τ₀ hF hindef hsplit 𝒪 hw_ge hw_par χ hχ_cen
                hNeat I a h hRight c o.out (hcent_zero c o.out zF e₀ (hd₀z ▸ hγ₀_eq))
            · exact gPrime_hyperbolic_orbital_eq_zero D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par
                χ hχ_cen hKo hNeat I a h hRight c o.out d₀ e₀ hγ₀_eq hgt hsum_o
      rw [tsum_congr ho_eq]
      exact tsum_eq_sum fun o ho ↦ by
        by_cases hEll : IsEllipticGPrimeConjOrbit τ₀ hsplit K c.out o
        · have h0 : gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out) = 0 := by
            by_contra hne; exact ho (hfin_c.mem_toFinset.mpr ⟨hEll, hne⟩)
          simp [g₁, hEll, gPrimeEllipticOrbitTerm, h0]
        · simp [g₁, hEll]
    have hs_eq : hfin_J.toFinset.filter (fun j ↦ j.1.1 = c) =
        hfin_c.toFinset.attach.image (fun o ↦ ⟨⟨c, o.1⟩, (hfin_c.mem_toFinset.mp o.2).1⟩) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and,
        Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨hj, hc⟩; rcases j with ⟨⟨c', o⟩, hEll⟩; dsimp only at hc hj; subst hc
        exact ⟨⟨o, hfin_c.mem_toFinset.mpr ⟨hEll, hj⟩⟩, rfl⟩
      · rintro ⟨⟨o, ho⟩, rfl⟩; exact ⟨(hfin_c.mem_toFinset.mp ho).2, rfl⟩
    rw [hlhs, hs_eq, Finset.sum_image (fun ⟨o₁, _⟩ _ ⟨o₂, _⟩ _ h ↦
        Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp (Subtype.mk.inj h)).2)),
      ← Finset.sum_attach hfin_c.toFinset g₁]
    exact Finset.sum_congr rfl fun ⟨o, ho⟩ _ ↦ by simp [g₁, (hfin_c.mem_toFinset.mp ho).1]
  simp_rw [hc_sum]
  exact (Finset.sum_fiberwise_eq_sum_filter hfin_J.toFinset Finset.univ (fun j ↦ j.1.1) _).trans
    (Finset.sum_filter_of_ne fun _ _ _ ↦ Finset.mem_univ _)

/-- Relates the rational similitude scale of `γ` to `nrd(d₀) * (e₀ * star e₀)`. -/
lemma gPrime_similNorm_eq_scale {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {γ : carayolSimilRatPos D d}
    {d₀ : D.Carrierˣ} {e₀ : (cmCompositum F d)ˣ}
    (hγ : γ.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) d₀.val) :
    algebraMap F (cmCompositum F d) (D.nrd d₀.val) * (e₀.val * star e₀.val) =
      ((carayolSimilScaleVal (carayolSimilRatPosToAdelic γ) : ℚ) : cmCompositum F d) := by
  let E := cmCompositum F d
  obtain ⟨q_γ, hqγ_pos, hqγ_star⟩ := γ.property
  have hγ_scale : carayolSimilScaleVal (carayolSimilRatPosToAdelic γ) = q_γ := by
    have h₁ := (carayolSimilRatPosToAdelic γ).property.choose_spec.choose_spec.2
    have h₂ : (carayolSimilRatPosToAdelic γ).val.val *
          carayolStarAdelic (carayolSimilRatPosToAdelic γ).val.val =
        carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((q_γ : New.𝔸f ℚ) * ((1 : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by
      change carayolDiagEmbE D E γ.1.val * carayolStarAdelic (carayolDiagEmbE D E γ.1.val) = _
      have hst : carayolStarAdelic (carayolDiagEmbE D E γ.1.val) = carayolDiagEmbE D E (carayolStar γ.1.val) := by
        rcases γ.1.val with ⟨_, _, _, _⟩
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          simp [carayolStarAdelic, carayolDiagEmbE, carayolStar, quatMap, New.star_algebraMap_finAdele]
      rw [hst, ← map_mul, hqγ_star]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [carayolDiagEmbE, quatMap, carayolCMInclAdelic, New.adeleMap_algebraMap]
    exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos _) hqγ_pos
      (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re (h₁.symm.trans h₂)))
  have hmul : γ.1.val * carayolStar γ.1.val =
      ⟨algebraMap F E (D.nrd d₀.val) * (e₀.val * star e₀.val), 0, 0, 0⟩ := by
    rw [hγ]
    have hsm (c : E) (x : carayolAlg D E) : c • x = ⟨c, 0, 0, 0⟩ * x := by
      rcases x with ⟨_, _, _, _⟩; ext <;> simp [Algebra.smul_def]
    have hst_e : carayolStar (⟨e₀.val, 0, 0, 0⟩ : carayolAlg D E) = ⟨star e₀.val, 0, 0, 0⟩ := by
      ext <;> simp [carayolStar]
    have hst_ι : carayolStar (quatMap (algebraMap F E) d₀.val) = quatMap (algebraMap F E) (star d₀.val) := by
      have hsf (x : F) : star (algebraMap F E x) = algebraMap F E x := by
        simpa using cmCompositum_star_algebraMap F d x
      ext <;> simp [carayolStar, quatMap, hsf]
    rw [hsm, carayolStar_mul (cmCompositum_star_algebraMap F d D.a)
      (cmCompositum_star_algebraMap F d D.b), hst_e, mul_assoc,
      ← mul_assoc (quatMap (algebraMap F E) d₀.val), hst_ι, ← map_mul, QuaternionAlgebra.mul_star_eq_coe]
    have hnrd : quatMap (algebraMap F E) (algebraMap F D.Carrier (d₀.val * star d₀.val).re) =
        ⟨algebraMap F E (D.nrd d₀.val), 0, 0, 0⟩ := by
      change quatMap (algebraMap F E) (algebraMap F D.Carrier (D.nrd d₀.val)) = _; ext <;> simp [quatMap]
    change { re := e₀.val, imI := 0, imJ := 0, imK := 0 } *
        (quatMap (algebraMap F E) (algebraMap F D.Carrier (d₀.val * star d₀.val).re) *
          { re := star e₀.val, imI := 0, imJ := 0, imK := 0 }) = _
    rw [hnrd]; ext <;> simp [mul_comm, mul_assoc]
  rw [hγ_scale]
  exact (congrArg QuaternionAlgebra.re (hqγ_star.symm.trans hmul)).symm

lemma gPrime_similNorm_one_of_mem {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {c_rep h_i : carayolSimilAdelic D d} (hh_scale : carayolSimilScaleVal h_i = 1)
    {γ : carayolSimilRatPos D d} (hmem : c_rep⁻¹ * carayolSimilRatPosToAdelic γ * (c_rep * h_i) ∈ K)
    {d₀ : D.Carrierˣ} {e₀ : (cmCompositum F d)ˣ}
    (hγ : γ.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) d₀.val) :
    algebraMap F (cmCompositum F d) (D.nrd d₀.val) * (e₀.val * star e₀.val) = 1 := by
  have h := hNeat.hK_scale _ hmem
  rw [carayolSimilScaleVal_mul, carayolSimilScaleVal_mul, carayolSimilScaleVal_mul,
    carayolSimilScaleVal_inv, hh_scale, mul_one, mul_assoc,
    mul_comm (carayolSimilScaleVal (carayolSimilRatPosToAdelic γ)), ← mul_assoc,
    inv_mul_cancel₀ (carayolSimilScaleVal_pos c_rep).ne', one_mul] at h
  simpa [h] using gPrime_similNorm_eq_scale hγ

end EllipticTraceEval

end Lib.HilbertGalois.Carayol
