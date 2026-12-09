module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeConj
import Lib.HilbertGalois.Carayol.CarayolGPrimeTrace
import Lib.HilbertGalois.Carayol.CarayolHyperbolicEval
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.HilbertGalois.Carayol.CarayolHyperbolicTile
import Lib.HilbertGalois.Carayol.CarayolOrbitalTile
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Native `G'` Hyperbolic Orbital Vanishing

Proves `gPrime_hyperbolic_orbital_eq_zero`: every hyperbolic `G'`-conjugacy class contributes `0`
to the Bergman trace formula on `S_{w, χ}(G', K)`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal Pointwise

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section GPrimeHyperbolicVanish

omit [NumberField F] [Algebra F New.Ω] in
private lemma toGL2Real_centralUnit_inv_scalar {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (u : Fˣ) :
    ∃ c : ℝˣ, D.toGL2Real τ₀ hsplit (centralUnit D u)⁻¹ =
      Units.map (Matrix.scalar (Fin 2)).toMonoidHom c := by
  refine ⟨Units.map (realEmb τ₀).toMonoidHom u⁻¹, Units.ext ?_⟩
  let φ := Classical.choice hsplit
  have hinv : (centralUnit D u)⁻¹ = centralUnit D u⁻¹ :=
    (eq_inv_of_mul_eq_one_right <| Units.ext <| by
      change algebraMap F D.Carrier u.1 * algebraMap F D.Carrier u⁻¹.1 = 1
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]).symm
  have hc : quatMap (realEmb τ₀) ((centralUnit D u)⁻¹ : D.Carrierˣ).val =
      algebraMap ℝ (D.atInfPlace τ₀) (realEmb τ₀ u⁻¹.1) := by
    rw [hinv]; ext <;> simp [centralUnit, quatMap]
  change φ (quatMap (realEmb τ₀) ((centralUnit D u)⁻¹ : D.Carrierˣ).val) = _
  rw [hc, φ.commutes]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]

omit [NumberField F] [Algebra F New.Ω] in
private lemma commute_gl2Real_scalar (c : ℝˣ) (X : GL (Fin 2) ℝ) :
    Commute X (Units.map (Matrix.scalar (Fin 2)).toMonoidHom c) :=
  Units.ext (Matrix.scalar_commute c.val (fun _ ↦ mul_comm _ _) X.val).symm

open Classical in
lemma gPrime_hyperbolic_orbital_eq_zero (D : QuatAlg F) (τ₀ : InfinitePlace F)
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
    (c : G'CurveComponents D d K) (γ₀ : carayolSimilRatPos D d)
    (d₀ : D.plusGroup τ₀) (e₀ : (cmCompositum F d)ˣ)
    (hγ₀ : γ₀.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val)
    (hhyp : (D.toGL2Real τ₀ hsplit d₀.1).IsHyperbolic)
    (hsum_norm : Summable fun r : G'ConjAct D K c.out ⧸
        MulAction.stabilizer (G'ConjAct D K c.out) γ₀ ↦
      ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
        ‖gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (r.out • γ₀) * c.out) *
          gPrimeOrbitalTerm D τ₀ hsplit w χ (r.out • γ₀) z‖) :
    ∑' r : G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) γ₀,
      ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
        gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (r.out • γ₀) * c.out) *
          gPrimeOrbitalTerm D τ₀ hsplit w χ (r.out • γ₀) z = 0 := by
  let K_D := D.adelicOrderUnits 𝒪
  let hKoD := isOpen_adelicOrderUnits D 𝒪
  let q_c := gPrimeQuatFactor c
  let G_bar := GammaBar D τ₀ K_D q_c
  let H_gp := gPrimeSubgroupH τ₀ 𝒪 hNeat c
  let H_sub : Subgroup G_bar :=
    (MulAction.stabilizer (G'ConjAct D K c.out) γ₀).map (gPrimeConjToGammaBar τ₀ 𝒪 hNeat c)
  let G : UpperHalfPlane → ℂ := fun z ↦
    gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * c.out) *
      gPrimeOrbitalTerm D τ₀ hsplit w χ γ₀ z
  let F_D := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD le_rfl q_c
  let q₀ : PlusBar D τ₀ K_D := QuotientGroup.mk d₀
  let H_D := MulAction.stabilizer G_bar q₀
  obtain ⟨hH_sub_le, hH_sub_D, hG_cont, hG_inv_sub, hsum_Gbar, hsum_eq_conj⟩ :=
    gPrime_hyperbolic_unfold_to_conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hw_ge hw_par
      χ hχ_cen hKo hNeat I a h hRight c γ₀ d₀ e₀ hγ₀ hsum_norm
  rw [hsum_eq_conj]
  change ∫ u in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD le_rfl q_c H_sub, G u = 0
  let H₀ := hyperbolicCentralizerSubgroup D τ₀ hsplit K_D q_c q₀
  let H₀' : Subgroup G_bar := H₀ ⊓ H_gp
  have hH₀'_le_sub : H₀' ≤ H_sub := by
    rintro r ⟨hr0, ⟨η_raw, hη⟩⟩
    let η : G'ConjAct D K c.out := ⟨η_raw⟩
    refine ⟨η, ?_, hη⟩
    change η.val.1 * γ₀ * η.val.1⁻¹ = γ₀
    obtain ⟨d_η, hd_η, _, hη_d, hη_bar⟩ := gPrimeToGammaBar_apply_spec τ₀ 𝒪 hNeat c η.val
    have hq_r : r = gPrimeToGammaBar τ₀ 𝒪 hNeat c η.val := hη.symm
    have hr_eq_mk : r = QuotientGroup.mk (⟨d_η, hd_η⟩ : gammaStab D τ₀ K_D q_c) :=
      hq_r.trans hη_bar
    have hr_comm : Commute (D.toGL2Real τ₀ hsplit r.out.1.1) (D.toGL2Real τ₀ hsplit q₀.out.1) :=
      hr0.2
    obtain ⟨u, _, heq_u⟩ := QuotientGroup.eq.mp ((QuotientGroup.out_eq' r).trans hr_eq_mk)
    have hrout : r.out.1.1 = d_η.1 * (centralUnit D u)⁻¹ := by
      have h1 : r.out.1.1⁻¹ * d_η.1 = centralUnit D u := heq_u
      calc r.out.1.1 = d_η.1 * (r.out.1.1⁻¹ * d_η.1)⁻¹ := by group
        _ = d_η.1 * (centralUnit D u)⁻¹ := by rw [h1]
    obtain ⟨cu, hcu⟩ := toGL2Real_centralUnit_inv_scalar τ₀ hsplit u
    have hM_eta : Commute (D.toGL2Real τ₀ hsplit d_η.1) (D.toGL2Real τ₀ hsplit d₀.1) := by
      have hcomm0 : Commute (D.toGL2Real τ₀ hsplit d_η.1 * D.toGL2Real τ₀ hsplit (centralUnit D u)⁻¹)
          (D.toGL2Real τ₀ hsplit q₀.out.1) := by
        simpa [hrout, map_mul] using hr_comm
      obtain ⟨v, _, hq0_eq⟩ := QuotientGroup.eq.mp (QuotientGroup.out_eq' q₀)
      have hq0_out : q₀.out.1 = d₀.1 * (centralUnit D v)⁻¹ := by
        have h1 : q₀.out.1⁻¹ * d₀.1 = centralUnit D v := hq0_eq
        calc q₀.out.1 = d₀.1 * (q₀.out.1⁻¹ * d₀.1)⁻¹ := by group
          _ = d₀.1 * (centralUnit D v)⁻¹ := by rw [h1]
      obtain ⟨cv, hcv⟩ := toGL2Real_centralUnit_inv_scalar τ₀ hsplit v
      have h0 := hcomm0
      rw [hq0_out, map_mul, hcu, hcv] at h0
      have hL : (D.toGL2Real τ₀ hsplit d_η.1 * Units.map (Matrix.scalar (Fin 2)).toMonoidHom cu) *
          (D.toGL2Real τ₀ hsplit d₀.1 * Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv) =
          (D.toGL2Real τ₀ hsplit d_η.1 * D.toGL2Real τ₀ hsplit d₀.1) *
            (Units.map (Matrix.scalar (Fin 2)).toMonoidHom cu *
              Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv) := by
        calc _ = D.toGL2Real τ₀ hsplit d_η.1 *
              (Units.map (Matrix.scalar (Fin 2)).toMonoidHom cu * D.toGL2Real τ₀ hsplit d₀.1) *
              Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv := by simp only [mul_assoc]
          _ = D.toGL2Real τ₀ hsplit d_η.1 *
              (D.toGL2Real τ₀ hsplit d₀.1 * Units.map (Matrix.scalar (Fin 2)).toMonoidHom cu) *
              Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv := by
              rw [(commute_gl2Real_scalar cu _).eq]
          _ = _ := by simp only [mul_assoc]
      have hR : (D.toGL2Real τ₀ hsplit d₀.1 * Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv) *
          (D.toGL2Real τ₀ hsplit d_η.1 * Units.map (Matrix.scalar (Fin 2)).toMonoidHom cu) =
          (D.toGL2Real τ₀ hsplit d₀.1 * D.toGL2Real τ₀ hsplit d_η.1) *
            (Units.map (Matrix.scalar (Fin 2)).toMonoidHom cu *
              Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv) := by
        calc _ = D.toGL2Real τ₀ hsplit d₀.1 *
              (Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv * D.toGL2Real τ₀ hsplit d_η.1) *
              Units.map (Matrix.scalar (Fin 2)).toMonoidHom cu := by simp only [mul_assoc]
          _ = D.toGL2Real τ₀ hsplit d₀.1 *
              (D.toGL2Real τ₀ hsplit d_η.1 * Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv) *
              Units.map (Matrix.scalar (Fin 2)).toMonoidHom cu := by
              rw [(commute_gl2Real_scalar cv _).eq]
          _ = D.toGL2Real τ₀ hsplit d₀.1 * D.toGL2Real τ₀ hsplit d_η.1 *
              (Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv *
                Units.map (Matrix.scalar (Fin 2)).toMonoidHom cu) := by simp only [mul_assoc]
          _ = _ := by
              rw [(commute_gl2Real_scalar cu _).eq]
      exact mul_right_cancel (hL.symm.trans (h0.eq.trans hR))
    have hd_comm : d_η.1 * d₀.1 = d₀.1 * d_η.1 :=
      gPrime_toGL2Real_injective hsplit (by simpa [map_mul] using hM_eta.eq)
    have hη_comm : η.val.1 * γ₀ = γ₀ * η.val.1 := by
      ext1; ext1
      change η.val.1.1.val * γ₀.1.val = γ₀.1.val * η.val.1.1.val
      have h1 : η.val.1.1.val * γ₀.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) (d_η.1 * d₀.1).1 := by
        rw [hη_d, hγ₀, mul_smul_comm, ← map_mul]; rfl
      have h2 : γ₀.1.val * η.val.1.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) (d₀.1 * d_η.1).1 := by
        rw [hη_d, hγ₀, smul_mul_assoc, ← map_mul]; rfl
      rw [h1, h2, hd_comm]
    rw [hη_comm]; group
  have _ : Finite (H_sub ⧸ H₀'.subgroupOf H_sub) := by
    have hinj : Function.Injective (fun x : H_sub ⧸ H₀'.subgroupOf H_sub ↦
        QuotientGroup.mk ⟨x.out.1, hH_sub_D x.out.2⟩ : _ → H_D ⧸ H₀.subgroupOf H_D) := by
      intro x y h
      have hrel := QuotientGroup.eq.mp h
      rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq]
      exact Subgroup.mem_subgroupOf.mpr ⟨(Subgroup.mem_subgroupOf.mp hrel),
        H_gp.mul_mem (H_gp.inv_mem (hH_sub_le x.out.2)) (hH_sub_le y.out.2)⟩
    have := finite_hyperbolic_stab_quot_centralizer D τ₀ hsplit K_D q_c q₀
    exact Finite.of_injective _ hinj
  have := finite_quot_gPrimeSubgroupH τ₀ 𝒪 hKo hNeat c
  have _ : Finite (H₀ ⧸ H₀'.subgroupOf H₀) := by
    have hinj : Function.Injective (fun x : H₀ ⧸ H₀'.subgroupOf H₀ ↦
        (QuotientGroup.mk x.out.1 : G_bar ⧸ H_gp)) := by
      intro x y h
      rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq]
      exact Subgroup.mem_subgroupOf.mpr ⟨H₀.mul_mem (H₀.inv_mem x.out.2) y.out.2,
        QuotientGroup.eq.mp h⟩
    exact Finite.of_injective _ hinj
  let M₀ := D.toGL2Real τ₀ hsplit d₀.1
  obtain ⟨v₀, _, hq0_eq⟩ := QuotientGroup.eq.mp (QuotientGroup.out_eq' q₀)
  have hq0_out : q₀.out.1 = d₀.1 * (centralUnit D v₀)⁻¹ := by
    have h1 : q₀.out.1⁻¹ * d₀.1 = centralUnit D v₀ := hq0_eq
    calc q₀.out.1 = d₀.1 * (q₀.out.1⁻¹ * d₀.1)⁻¹ := by group
      _ = d₀.1 * (centralUnit D v₀)⁻¹ := by rw [h1]
  obtain ⟨cv₀, hcv₀⟩ := toGL2Real_centralUnit_inv_scalar τ₀ hsplit v₀
  have hMq_eq : D.toGL2Real τ₀ hsplit q₀.out.1 =
      M₀ * Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv₀ := by
    rw [hq0_out, map_mul, hcv₀]
  have hMq_val : (D.toGL2Real τ₀ hsplit q₀.out.1).val = cv₀.val • M₀.val := by
    rw [hMq_eq, Units.val_mul]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hhyp_q : (D.toGL2Real τ₀ hsplit q₀.out.1).IsHyperbolic := by
    change 0 < (D.toGL2Real τ₀ hsplit q₀.out.1).val.discr
    have hd_hyp : 0 < M₀.val.discr := hhyp
    rw [hMq_val, Matrix.discr_fin_two, Matrix.trace_smul, Matrix.det_smul, Fintype.card_fin,
      smul_eq_mul]
    rw [Matrix.discr_fin_two] at hd_hyp
    rw [show (cv₀.val * M₀.val.trace) ^ 2 - 4 * (cv₀.val ^ 2 * M₀.val.det) =
        cv₀.val ^ 2 * (M₀.val.trace ^ 2 - 4 * M₀.val.det) by ring]
    exact mul_pos (sq_pos_of_ne_zero cv₀.ne_zero) hd_hyp
  have hG_inv_H₀ (x : H₀) (z : UpperHalfPlane) :
      G (barSmul D τ₀ hsplit K_D q_c x.1 z) = G z := by
    dsimp only [G]; congr 1
    have hM_comm : Commute (D.toGL2Real τ₀ hsplit x.1.out.1.1) M₀ := by
      have h0 : Commute (D.toGL2Real τ₀ hsplit x.1.out.1.1) (D.toGL2Real τ₀ hsplit q₀.out.1) := x.2.2
      rw [hMq_eq] at h0
      have hs : Commute (D.toGL2Real τ₀ hsplit x.1.out.1.1)
          (Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv₀) :=
        commute_gl2Real_scalar cv₀ _
      have h1 : D.toGL2Real τ₀ hsplit x.1.out.1.1 * M₀ *
          Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv₀ =
          M₀ * D.toGL2Real τ₀ hsplit x.1.out.1.1 *
          Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv₀ := by
        calc _ = D.toGL2Real τ₀ hsplit x.1.out.1.1 * (M₀ * Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv₀) :=
              mul_assoc _ _ _
          _ = M₀ * Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv₀ * D.toGL2Real τ₀ hsplit x.1.out.1.1 := h0.eq
          _ = M₀ * (Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv₀ * D.toGL2Real τ₀ hsplit x.1.out.1.1) :=
              mul_assoc _ _ _
          _ = M₀ * (D.toGL2Real τ₀ hsplit x.1.out.1.1 * Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv₀) := by
              rw [← hs.eq]
          _ = _ := (mul_assoc _ _ _).symm
      exact mul_right_cancel h1
    have hx_det : 0 < (D.toGL2Real τ₀ hsplit x.1.out.1.1).det.val := by
      rw [(toGL2Real_trace_and_det D τ₀ hsplit x.1.out.1.1).2]; exact x.1.out.1.2
    have hd₀_det : 0 < M₀.det.val := by
      rw [(toGL2Real_trace_and_det D τ₀ hsplit d₀.1).2]; exact d₀.2
    have hM_conj : D.toGL2Real τ₀ hsplit x.1.out.1.1 * M₀ *
        (D.toGL2Real τ₀ hsplit x.1.out.1.1)⁻¹ = M₀ := by
      rw [hM_comm.eq]; group
    rw [gPrimeOrbitalTerm_eq D τ₀ hsplit hw_ge hw_par χ hχ_cen d₀ e₀ hγ₀,
      gPrimeOrbitalTerm_eq D τ₀ hsplit hw_ge hw_par χ hχ_cen d₀ e₀ hγ₀]
    congr 1
    have hsm : barSmul D τ₀ hsplit K_D q_c x.1 z =
        D.toGL2Real τ₀ hsplit x.1.out.1.1 • z := by
      conv_lhs => rw [← QuotientGroup.out_eq' x.1]
      rfl
    rw [hsm, show D.toGL2Real τ₀ hsplit d₀.1 = M₀ from rfl]; conv_lhs => rw [← hM_conj]
    exact orbitalIntegrand_conj hx_det hd₀_det (w.k τ₀) z
  have hH₀'_le_H₀ : H₀' ≤ H₀ := inf_le_left
  obtain ⟨hsum₀', hmul_sub⟩ := conjOrbitFundDomain_subgroup_index_mul D τ₀ hF hindef hsplit 𝒪 hKoD
    le_rfl q_c hH₀'_le_sub hG_cont hG_inv_sub hsum_Gbar
  have hsum₀ : Summable fun r : G_bar ⧸ H₀ ↦
      ∫ z in F_D, ‖G (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ z)‖ := by
    let σ : (G_bar ⧸ H₀) → (G_bar ⧸ H₀') := fun s ↦ QuotientGroup.mk s.out
    have hσ_inj : Function.Injective σ := by
      intro s₁ s₂ h
      have hrel := QuotientGroup.eq.mp h
      rw [← QuotientGroup.out_eq' s₁, ← QuotientGroup.out_eq' s₂, QuotientGroup.eq]
      exact hH₀'_le_H₀ hrel
    have hbd (s : G_bar ⧸ H₀) :
        ∫ z in F_D, ‖G (barSmul D τ₀ hsplit K_D q_c (σ s).out⁻¹ z)‖ =
          ∫ z in F_D, ‖G (barSmul D τ₀ hsplit K_D q_c s.out⁻¹ z)‖ := by
      have hrel : (σ s).out⁻¹ * s.out ∈ H₀ :=
        hH₀'_le_H₀ (QuotientGroup.eq.mp (QuotientGroup.out_eq' (σ s)))
      let x : H₀ := ⟨(σ s).out⁻¹ * s.out, hrel⟩
      have hx : (σ s).out⁻¹ = x.1 * s.out⁻¹ := by dsimp [x]; group
      refine setIntegral_congr_fun (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD le_rfl q_c) fun z _ ↦ ?_
      rw [hx, barSmul_mul]; exact congrArg (‖·‖) (hG_inv_H₀ x _)
    exact (hsum₀'.comp_injective hσ_inj).congr (fun s ↦ hbd s)
  obtain ⟨_, hmul_H₀⟩ := conjOrbitFundDomain_subgroup_index_mul D τ₀ hF hindef hsplit 𝒪 hKoD
    le_rfl q_c hH₀'_le_H₀ hG_cont hG_inv_H₀ hsum₀
  obtain ⟨hInt₀, _⟩ := conjOrbitFundDomain_integral_iff D τ₀ hF hindef hsplit 𝒪 hKoD le_rfl q_c H₀
    hG_cont hsum₀
  obtain ⟨g, a₀, d₀_val, lam₀, ha₀, hd₀_val, hg, hda, hlam, hconj, hS_meas, hS_disj, hS_cov⟩ :=
    hyperbolic_centralizer_cyclic_tiling D τ₀ hF hindef hsplit 𝒪 hKoD le_rfl q_c q₀ hhyp_q
  let S₀ : Set UpperHalfPlane := {u : UpperHalfPlane | 1 ≤ ‖(u : ℂ)‖ ∧ ‖(u : ℂ)‖ < lam₀}
  let S_hyp : Set UpperHalfPlane := (fun u : UpperHalfPlane ↦ g • u) '' S₀
  have htile := integral_conjOrbitFundDomain_eq_tile D τ₀ hF hindef hsplit 𝒪 hKoD le_rfl q_c H₀ hG_cont
    hG_inv_H₀ hInt₀ hS_meas hS_disj hS_cov
  have hS_zero : ∫ z in S_hyp, G z = 0 := by
    let C_q : ℂ := gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * c.out) *
      ((χ (New.principalIdele e₀) : ℂ)⁻¹ *
        ((Real.sqrt M₀.det.val : ℂ) ^ (2 - c_w) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w d₀.1⁻¹)))
    have hG_eq (z : UpperHalfPlane) : G z = C_q * orbitalIntegrand (w.k τ₀) M₀ z := by
      dsimp only [G, C_q]
      rw [gPrimeOrbitalTerm_eq D τ₀ hsplit hw_ge hw_par χ hχ_cen d₀ e₀ hγ₀ z]; ring
    simp_rw [hG_eq, integral_const_mul]
    let e : UpperHalfPlane ≃ᵐ UpperHalfPlane :=
      ⟨⟨(g • ·), (g⁻¹ • ·), inv_smul_smul g, smul_inv_smul g⟩,
        (continuous_const_smul g).measurable, (continuous_const_smul g⁻¹).measurable⟩
    have hpre : e ⁻¹' S_hyp = S₀ := e.preimage_image S₀
    have himg : ∫ z in S_hyp, orbitalIntegrand (w.k τ₀) M₀ z =
        ∫ u in S₀, orbitalIntegrand (w.k τ₀) M₀ (g • u) := by
      have hmp := (MeasureTheory.measurePreserving_smul g volume).setIntegral_preimage_emb
        e.measurableEmbedding (orbitalIntegrand (w.k τ₀) M₀) S_hyp
      rw [show (fun x ↦ g • x) ⁻¹' S_hyp = S₀ from hpre] at hmp
      exact hmp.symm
    rw [himg]
    let r : ℝ := cv₀.val⁻¹
    have hr_pos_or : 0 < r ∨ 0 < -r := (inv_ne_zero cv₀.ne_zero).lt_or_gt.symm.imp id neg_pos.mpr
    let M_q := D.toGL2Real τ₀ hsplit q₀.out.1
    have hM₀_q : M₀ = M_q * Units.map (Matrix.scalar (Fin 2)).toMonoidHom cv₀⁻¹ := by
      apply Units.ext; simp [M_q, hMq_eq, mul_assoc]
    have hs_q : (if 0 < M_q.val.trace then M_q else -M_q) = g * diagGL a₀ d₀_val ha₀.ne' hd₀_val.ne' * g⁻¹ := by
      have hc : g⁻¹ * (if 0 < M_q.val.trace then M_q else -M_q) * g = diagGL a₀ d₀_val ha₀.ne' hd₀_val.ne' := hconj
      rw [← hc]; group
    have hdiag_sc (s : ℝ) (hs : 0 < s) :
        diagGL a₀ d₀_val ha₀.ne' hd₀_val.ne' * Units.map (Matrix.scalar (Fin 2)).toMonoidHom (Units.mk0 s hs.ne') =
          diagGL (a₀ * s) (d₀_val * s) (mul_pos ha₀ hs).ne' (mul_pos hd₀_val hs).ne' := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, mkGL2, Matrix.mul_apply, Fin.sum_univ_two]
    have hconj_sc (M_a : GL (Fin 2) ℝ) (s : ℝˣ) (hMa : M_a = g * diagGL a₀ d₀_val ha₀.ne' hd₀_val.ne' * g⁻¹) :
        M_a * Units.map (Matrix.scalar (Fin 2)).toMonoidHom s =
          g * (diagGL a₀ d₀_val ha₀.ne' hd₀_val.ne' * Units.map (Matrix.scalar (Fin 2)).toMonoidHom s) * g⁻¹ := by
      rw [hMa]; calc (g * diagGL a₀ d₀_val ha₀.ne' hd₀_val.ne' * g⁻¹) * Units.map (Matrix.scalar (Fin 2)).toMonoidHom s
          = g * diagGL a₀ d₀_val ha₀.ne' hd₀_val.ne' * (g⁻¹ * Units.map (Matrix.scalar (Fin 2)).toMonoidHom s) := by simp only [mul_assoc]
        _ = g * diagGL a₀ d₀_val ha₀.ne' hd₀_val.ne' * (Units.map (Matrix.scalar (Fin 2)).toMonoidHom s * g⁻¹) := by
            rw [(commute_gl2Real_scalar s g⁻¹).eq]
        _ = _ := by simp only [mul_assoc]
    have h_vanish (s : ℝ) (hs : 0 < s) (ε : ℂ) (hM_case :
        (∀ u, orbitalIntegrand (w.k τ₀) M₀ (g • u) =
          ε * orbitalIntegrand (w.k τ₀) (diagGL (a₀ * s) (d₀_val * s) (mul_pos ha₀ hs).ne' (mul_pos hd₀_val hs).ne') u)) :
        C_q * ∫ u in S₀, orbitalIntegrand (w.k τ₀) M₀ (g • u) = 0 := by
      simp_rw [hM_case, integral_const_mul]
      rw [hyperbolic_diag_orbital_integral_Ico_eq_zero hk₀ (mul_pos ha₀ hs) (mul_pos hd₀_val hs)
        (mul_lt_mul_of_pos_right hda hs) hlam, mul_zero, mul_zero]
    rcases hr_pos_or with hr_pos | hr_neg
    · have hcv_eq : cv₀⁻¹ = Units.mk0 r hr_pos.ne' := Units.ext (by simp [r])
      by_cases ht : 0 < M_q.val.trace
      · have hM_pos : M₀ = g * diagGL (a₀ * r) (d₀_val * r) (mul_pos ha₀ hr_pos).ne' (mul_pos hd₀_val hr_pos).ne' * g⁻¹ := by
          have hs' : M_q = g * diagGL a₀ d₀_val ha₀.ne' hd₀_val.ne' * g⁻¹ := by simpa [ht] using hs_q
          rw [hM₀_q, hcv_eq, hconj_sc M_q _ hs', hdiag_sc r hr_pos]
        exact h_vanish r hr_pos 1 fun u ↦ by
          rw [one_mul, hM_pos]; exact orbitalIntegrand_conj hg (by rw [diagGL_det]; positivity) (w.k τ₀) u
      · have hM_neg : M₀ = -(g * diagGL (a₀ * r) (d₀_val * r) (mul_pos ha₀ hr_pos).ne' (mul_pos hd₀_val hr_pos).ne' * g⁻¹) := by
          have hs' : -M_q = g * diagGL a₀ d₀_val ha₀.ne' hd₀_val.ne' * g⁻¹ := by simpa [ht] using hs_q
          have h1 : (-M_q) * Units.map (Matrix.scalar (Fin 2)).toMonoidHom (Units.mk0 r hr_pos.ne') =
              g * diagGL (a₀ * r) (d₀_val * r) (mul_pos ha₀ hr_pos).ne' (mul_pos hd₀_val hr_pos).ne' * g⁻¹ := by
            rw [hconj_sc (-M_q) _ hs', hdiag_sc r hr_pos]
          rw [hM₀_q, hcv_eq, ← h1]; apply Units.ext; simp
        exact h_vanish r hr_pos ((-1 : ℂ) ^ (w.k τ₀)) fun u ↦ by
          rw [hM_neg, orbitalIntegrand_neg]; exact congrArg (_ * ·) (orbitalIntegrand_conj hg (by rw [diagGL_det]; positivity) (w.k τ₀) u)
    · have hcv_eq : cv₀⁻¹ = -(Units.mk0 (-r) hr_neg.ne') := Units.ext (by simp [r])
      by_cases ht : 0 < M_q.val.trace
      · have hM_neg : M₀ = -(g * diagGL (a₀ * -r) (d₀_val * -r) (mul_pos ha₀ hr_neg).ne' (mul_pos hd₀_val hr_neg).ne' * g⁻¹) := by
          have hs' : M_q = g * diagGL a₀ d₀_val ha₀.ne' hd₀_val.ne' * g⁻¹ := by simpa [ht] using hs_q
          have h1 : M_q * Units.map (Matrix.scalar (Fin 2)).toMonoidHom (Units.mk0 (-r) hr_neg.ne') =
              g * diagGL (a₀ * -r) (d₀_val * -r) (mul_pos ha₀ hr_neg).ne' (mul_pos hd₀_val hr_neg).ne' * g⁻¹ := by
            rw [hconj_sc M_q _ hs', hdiag_sc (-r) hr_neg]
          rw [hM₀_q, hcv_eq, ← h1]; apply Units.ext; simp
        exact h_vanish (-r) hr_neg ((-1 : ℂ) ^ (w.k τ₀)) fun u ↦ by
          rw [hM_neg, orbitalIntegrand_neg]; exact congrArg (_ * ·) (orbitalIntegrand_conj hg (by rw [diagGL_det]; positivity) (w.k τ₀) u)
      · have hM_pos : M₀ = g * diagGL (a₀ * -r) (d₀_val * -r) (mul_pos ha₀ hr_neg).ne' (mul_pos hd₀_val hr_neg).ne' * g⁻¹ := by
          have hs' : -M_q = g * diagGL a₀ d₀_val ha₀.ne' hd₀_val.ne' * g⁻¹ := by simpa [ht] using hs_q
          have h1 : (-M_q) * Units.map (Matrix.scalar (Fin 2)).toMonoidHom (Units.mk0 (-r) hr_neg.ne') =
              g * diagGL (a₀ * -r) (d₀_val * -r) (mul_pos ha₀ hr_neg).ne' (mul_pos hd₀_val hr_neg).ne' * g⁻¹ := by
            rw [hconj_sc (-M_q) _ hs', hdiag_sc (-r) hr_neg]
          rw [hM₀_q, hcv_eq, ← h1]; apply Units.ext; simp
        exact h_vanish (-r) hr_neg 1 fun u ↦ by
          rw [one_mul, hM_pos]; exact orbitalIntegrand_conj hg (by rw [diagGL_det]; positivity) (w.k τ₀) u
  rw [htile, hS_zero] at hmul_H₀
  have hcard0' : (Nat.card (H₀ ⧸ H₀'.subgroupOf H₀) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h₀'_zero : ∫ w in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKoD le_rfl q_c H₀', G w = 0 := by
    simpa [hcard0'] using hmul_H₀
  rw [h₀'_zero] at hmul_sub
  have hcard_sub : (Nat.card (H_sub ⧸ H₀'.subgroupOf H_sub) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact (mul_eq_zero.mp hmul_sub.symm).resolve_left hcard_sub

end GPrimeHyperbolicVanish

end Lib.HilbertGalois.Carayol
