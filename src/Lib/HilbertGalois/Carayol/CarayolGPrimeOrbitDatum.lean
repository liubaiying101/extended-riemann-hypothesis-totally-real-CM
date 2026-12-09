module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeDatumAux
import Lib.HilbertGalois.Carayol.CarayolGPrimeOrbitTermMatch
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceEval
import Lib.HilbertGalois.Carayol.CarayolHyperbolicCyclic
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.HilbertGalois.Carayol.CarayolSimilEllipticScale
import Mathlib.Algebra.Order.Star.Int

/-!
# Native `G'` Elliptic Orbit Datum and Bergman Trace Match

Constructs `CarayolEllipticOrbitDatumE F d w` for `G'` with uniform `N_glob > 0`, uniform
`C_geom ≠ 0`, `g₀_pt = 1`, exact `(ε j : E) • ι(γ_pt j) = N_glob^2 • (orb j).out.1⁻¹`, and proves
`gPrime_bergman_trace_to_datum_gen`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Quaternion NumberField Matrix UpperHalfPlane ComplexConjugate

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section OrbitDatum

private lemma gPrime_cpt_prod_id {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F) (τ₀ : InfinitePlace F)
    (isDual : Bool) (N_glob : ℕ) (expN : ℤ) (wt : ℂ) (o_out : carayolSimilRatPos D d)
    (γ_pt : D.Carrierˣ) :
    let γ_rep := if isDual then o_out⁻¹ else o_out
    let expQ : ℤ := if isDual then ∑ τ : InfinitePlace F, w.detPow τ else -∑ τ : InfinitePlace F, w.detPow τ
    (-wt * ((carayolSimilScaleVal (carayolSimilRatPosToAdelic γ_rep) : ℚ) : ℂ) ^ expQ *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 γ_pt).det.val ^ (-w.detPow τ.1)) *
        (N_glob : ℂ) ^ (-expN) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 γ_pt).det.val ^ w.detPow τ.1 =
      -(N_glob : ℂ) ^ (-expN) * wt *
        ((carayolSimilScaleVal (carayolSimilRatPosToAdelic o_out) : ℚ) : ℂ) ^
          (-∑ τ : InfinitePlace F, w.detPow τ) := by
  intro γ_rep expQ
  have hdet_one : (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
      (D.toGL2Complex τ.1 γ_pt).det.val ^ (-w.detPow τ.1)) *
        (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
          (D.toGL2Complex τ.1 γ_pt).det.val ^ w.detPow τ.1) = 1 :=
    (Finset.prod_mul_distrib).symm.trans (Finset.prod_eq_one fun τ _ ↦ by
      rw [← zpow_add₀ (Units.ne_zero _), neg_add_cancel, zpow_zero])
  have hq_sc_eq : ((carayolSimilScaleVal (carayolSimilRatPosToAdelic γ_rep) : ℚ) : ℂ) ^ expQ =
      ((carayolSimilScaleVal (carayolSimilRatPosToAdelic o_out) : ℚ) : ℂ) ^
        (-∑ τ : InfinitePlace F, w.detPow τ) := by
    cases isDual
    · rfl
    · simp only [γ_rep, expQ, ↓reduceIte, carayolSimilScaleVal_ratPos_inv,
        Rat.cast_inv, inv_zpow, zpow_neg]
  rw [hq_sc_eq]
  calc (-wt * ((carayolSimilScaleVal (carayolSimilRatPosToAdelic o_out) : ℚ) : ℂ) ^
          (-∑ τ : InfinitePlace F, w.detPow τ) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 γ_pt).det.val ^ (-w.detPow τ.1)) *
        (N_glob : ℂ) ^ (-expN) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 γ_pt).det.val ^ w.detPow τ.1
      = (-(N_glob : ℂ) ^ (-expN) * wt *
          ((carayolSimilScaleVal (carayolSimilRatPosToAdelic o_out) : ℚ) : ℂ) ^
            (-∑ τ : InfinitePlace F, w.detPow τ)) *
          ((∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 γ_pt).det.val ^ (-w.detPow τ.1)) *
           (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 γ_pt).det.val ^ w.detPow τ.1)) := by ring
    _ = _ := by rw [hdet_one, mul_one]

open Classical in
/-- Explicit `CarayolEllipticOrbitDatumE` matching the `G'` Bergman trace formula with uniform
`N_glob > 0`, `C_geom ≠ 0`, `g₀_pt = 1`, `E_dat.J₀ = S_J`, joint-injective `(comp, orb)`,
and exact `(ε j) • ι(γ_pt j) = N_glob^2 • (orb j).out.1⁻¹` scaling for both `isDual = false`
and `isDual = true`. -/
theorem gPrime_bergman_trace_to_datum_gen (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} {k : ℕ} (hw_ge : ∀ τ, 2 ≤ w.k τ) (hw3 : 3 ≤ w.k τ₀)
    (hw_wt : ∀ τ, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (𝒪 : D.QuatOrder) {K' : Subgroup (carayolSimilAdelic D d)}
    (hKo' : IsOpen (K' : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K') (isDual : Bool) {c_w : ℤ}
    (hc_w : c_w = if isDual then 4 - (k : ℤ) else (k : ℤ))
    (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (hn₁ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ)
    (hn₂ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (hRight : ∀ u ∈ K', ∀ x : carayolSimilAdelic D d,
      gPrimeHeckeWeight D K' I a h (x * u) = gPrimeHeckeWeight D K' I a h x)
    (hT : ∀ b : carayolCauchyIdx w τ₀,
      ∀ f ∈ IndefGPrimeForms D τ₀ hsplit d
          (if isDual then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k
           else carayolCauchyWeight w τ₀ b.1)
          (if isDual then χ_base.val.1⁻¹ else χ_base.val.1) K',
        gPrimeHeckeSum D τ₀ d _ I a h f ∈ IndefGPrimeForms D τ₀ hsplit d
          (if isDual then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k
           else carayolCauchyWeight w τ₀ b.1)
          (if isDual then χ_base.val.1⁻¹ else χ_base.val.1) K')
    (hcent_zero : ∀ (c : G'CurveComponents D d K') (γ : carayolSimilRatPos D d)
      (zF : Fˣ) (e : (cmCompositum F d)ˣ),
      γ.1.val = e.val • quatMap (algebraMap F (cmCompositum F d)) (centralUnit D zF).val →
      gPrimeHeckeWeight D K' I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out) = 0)
    (S_J : Finset (gPrimeEllipticJ D τ₀ hsplit d K'))
    (hS_J : ∀ j : gPrimeEllipticJ D τ₀ hsplit d K',
      gPrimeHeckeWeight D K' I a h
        (j.1.1.out⁻¹ * carayolSimilRatPosToAdelic j.1.2.out * j.1.1.out) ≠ 0 → j ∈ S_J) :
    let χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ := if isDual then χ_base.val.1⁻¹ else χ_base.val.1
    ∃ (E_dat : CarayolEllipticOrbitDatumE F d w) (hD : E_dat.D_q = D) (hτ : E_dat.τ₀ = τ₀)
      (N_glob : ℕ) (C_geom : ℂ) (comp : E_dat.J → G'CurveComponents D d K')
      (orb : ∀ j : E_dat.J, G'ConjOrbit D K' (comp j).out),
      0 < N_glob ∧ C_geom ≠ 0 ∧ (hD ▸ E_dat.𝒪) = 𝒪 ∧ HEq E_dat.e₀ (Classical.choice hsplit) ∧
      (∀ j, E_dat.g₀_pt j = 1) ∧
      (∀ j_raw ∈ S_J, ∃ j ∈ E_dat.J₀, comp j = j_raw.1.1 ∧
        HEq (orb j) (if isDual then gPrimeConjOrbitInv D K' j_raw.1.1.out j_raw.1.2 else j_raw.1.2)) ∧
      (∀ j₁ j₂ : E_dat.J, comp j₁ = comp j₂ → HEq (orb j₁) (orb j₂) → j₁ = j₂) ∧
      (∀ j ∈ E_dat.J₀,
        (hD ▸ ((E_dat.ε j : cmCompositum F d) •
          quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val)) =
          ((N_glob : cmCompositum F d) ^ 2) • (orb j).out.1⁻¹.val ∧
        E_dat.c_pt j * (∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
            (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) =
          C_geom * gPrimeHeckeWeight D K' I a h
            ((comp j).out⁻¹ * carayolSimilRatPosToAdelic
              (if isDual then (orb j).out⁻¹ else (orb j).out) * (comp j).out) *
            ((carayolSimilScaleVal (carayolSimilRatPosToAdelic (orb j).out) : ℚ) : ℂ) ^
              (-∑ τ : InfinitePlace F, w.detPow τ)) ∧
      ∀ b : carayolCauchyIdx w τ₀,
        (if isDual then E_dat.ellipticSumZeroE (carayolCauchyRecast hτ b.1)
         else E_dat.ellipticSumTopE (carayolCauchyRecast hτ b.1)) =
          LinearMap.trace ℂ (IndefGPrimeForms D τ₀ hsplit d
            (if isDual then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k
             else carayolCauchyWeight w τ₀ b.1) χ K')
            ((gPrimeHeckeSum D τ₀ d _ I a h).restrict (hT b)) := by
  intro χ
  let E := cmCompositum F d
  let e₀ := Classical.choice hsplit
  let J := gPrimeEllipticJ D τ₀ hsplit d K'
  have hfin_J := finite_gPrimeEllipticJ_support D τ₀ hF hindef hsplit 𝒪 hKo' hNeat I a h hRight
  obtain ⟨N_glob, N_j, hN_glob_pos, hN_pos, hN_eq_glob, hN_stab⟩ :=
    exists_gPrime_uniform_datum_params D τ₀ hsplit 𝒪 K' isDual S_J
  let o_use (j : J) : G'ConjOrbit D K' j.1.1.out :=
    if isDual then gPrimeConjOrbitInv D K' j.1.1.out j.1.2 else j.1.2
  have ho_use_ell (j : J) : IsEllipticGPrimeConjOrbit τ₀ hsplit K' j.1.1.out (o_use j) := by
    cases isDual
    · exact j.2
    · let h90' := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) j.1.2.out.2
      let d' : D.plusGroup τ₀ := ⟨h90'.choose, h90'.choose_spec.choose_spec.1⟩
      exact isElliptic_of_conj_gPrime D τ₀ hsplit K' j.1.1 (o_use j) (γ₀ := j.1.2.out⁻¹)
        (by dsimp only [o_use]; simp only [↓reduceIte]; unfold gPrimeConjOrbitInv
            conv_rhs => rw [← Quotient.out_eq j.1.2]
            exact (Quotient.lift_mk (fun γ : carayolSimilRatPos D d ↦
              Quotient.mk (MulAction.orbitRel (G'ConjAct D K' j.1.1.out) (carayolSimilRatPos D d)) γ⁻¹)
              _ j.1.2.out).symm)
        (d₀ := ⟨d'.1⁻¹, plusGroup_inv_det_pos hsplit d'⟩) (e₀ := h90'.choose_spec.choose⁻¹)
        (gPrime_ratPos_inv_hilbert90 h90'.choose_spec.choose_spec.2) (by
          change (D.toGL2Real τ₀ hsplit d'.1⁻¹).IsElliptic; rw [map_inv]
          exact isElliptic_inv (by rw [(toGL2Real_trace_and_det D τ₀ hsplit d'.1).2]; exact d'.2) j.2)
  let h90 (j : J) := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) (o_use j).out.2
  let d_use (j : J) : D.plusGroup τ₀ := ⟨(h90 j).choose, (h90 j).choose_spec.choose_spec.1⟩
  let e_use (j : J) : Eˣ := (h90 j).choose_spec.choose
  let γ_rep (j : J) : carayolSimilRatPos D d := if isDual then (o_use j).out⁻¹ else (o_use j).out
  let d₀ (j : J) : D.plusGroup τ₀ :=
    if isDual then ⟨(d_use j).1⁻¹, plusGroup_inv_det_pos hsplit (d_use j)⟩ else d_use j
  let e₀_j (j : J) : Eˣ := if isDual then (e_use j)⁻¹ else e_use j
  have hγ_rep_eq (j : J) :
      (γ_rep j).1.val = (e₀_j j).val • quatMap (algebraMap F E) (d₀ j).1.val := by
    cases isDual
    · exact (h90 j).choose_spec.choose_spec.2
    · exact gPrime_ratPos_inv_hilbert90 (h90 j).choose_spec.choose_spec.2
  have hd₀_ell (j : J) : (D.toGL2Real τ₀ hsplit (d₀ j).1).IsElliptic := by
    cases isDual
    · exact ho_use_ell j
    · dsimp only [d₀]; simp only [↓reduceIte]; rw [map_inv]
      exact isElliptic_inv (by rw [(toGL2Real_trace_and_det D τ₀ hsplit (d_use j).1).2]; exact (d_use j).2)
        (ho_use_ell j)
  let δ₀ (j : J) : D.Carrierˣ := (d_use j).1⁻¹
  let e_adj (j : J) : Eˣ := (e_use j)⁻¹
  let uN (j : J) : Fˣ := Units.mk0 (N_j j : F) (Nat.cast_ne_zero.mpr (hN_pos j).ne')
  let γ_pt (j : J) : D.Carrierˣ := centralUnit D (uN j) * δ₀ j
  let ε_pt (j : J) : 𝓞 E := ⟨(N_j j : E) * (e_adj j).val, (hN_stab j).2⟩
  let M_j (j : J) : GL (Fin 2) ℝ := D.toGL2Real τ₀ hsplit (d₀ j).1
  have hM_pos (j : J) : 0 < (M_j j).det.val := by
    rw [(toGL2Real_trace_and_det D τ₀ hsplit (d₀ j).1).2]; exact (d₀ j).2
  let M₀_j (j : J) : GL (Fin 2) ℝ := D.toGL2Real τ₀ hsplit (δ₀ j)
  have hM₀_pos (j : J) : 0 < (M₀_j j).det.val := by
    rw [(toGL2Real_trace_and_det D τ₀ hsplit (δ₀ j)).2]
    exact plusGroup_inv_det_pos hsplit (d_use j)
  have hM₀_ell (j : J) : (M₀_j j).IsElliptic := by
    dsimp only [M₀_j, δ₀]; rw [map_inv]
    exact isElliptic_inv
      (by rw [(toGL2Real_trace_and_det D τ₀ hsplit (d_use j).1).2]; exact (d_use j).2)
      (ho_use_ell j)
  let gℝ_pt (j : J) : GL (Fin 2) ℝ :=
    realScalarGL (N_j j : ℝ) (Nat.cast_pos.mpr (hN_pos j)).ne' * M₀_j j
  have hg_pos (j : J) : 0 < (gℝ_pt j).det.val :=
    realScalarGL_mul_det_pos (Nat.cast_pos.mpr (hN_pos j)).ne' (hM₀_pos j)
  have hell_pt (j : J) : (gℝ_pt j).IsElliptic :=
    realScalarGL_mul_isElliptic (Nat.cast_pos.mpr (hN_pos j)).ne' (hM₀_ell j)
  let μ₁₀ (j : J) : ℂ := UpperHalfPlane.denom (gℝ_pt j) (UpperHalfPlane.fixedPt (gℝ_pt j) (hell_pt j))
  choose r₁ r₂ htr_ram hdet_ram using fun (j : J) (τ : {τ : InfinitePlace F // τ ≠ τ₀}) ↦
    complex_quadratic_roots (D.toGL2Complex τ.1 (γ_pt j)).val.trace (D.toGL2Complex τ.1 (γ_pt j)).val.det
  let μ₁ (j : J) (τ : InfinitePlace F) : ℂ := if hτ : τ = τ₀ then μ₁₀ j else r₁ j ⟨τ, hτ⟩
  let μ₂ (j : J) (τ : InfinitePlace F) : ℂ :=
    if hτ : τ = τ₀ then starRingEnd ℂ (μ₁₀ j) else r₂ j ⟨τ, hτ⟩
  let expN : ℤ := (∑ τ : InfinitePlace F, ((w.k τ : ℤ) - 2)) + ((w.k τ₀ : ℤ) - 2) +
    (∑ _τ : {τ : InfinitePlace F // τ ≠ τ₀}, ((k : ℤ) - 2)) -
    2 * ∑ _τ : {τ : InfinitePlace F // τ ≠ τ₀}, w.detPow _τ.1
  let q_sc (j : J) : ℂ := ((carayolSimilScaleVal (carayolSimilRatPosToAdelic (γ_rep j)) : ℚ) : ℂ)
  let expQ : ℤ := if isDual then ∑ τ : InfinitePlace F, w.detPow τ else -∑ τ : InfinitePlace F, w.detPow τ
  let c_pt (j : J) : ℂ :=
    -gPrimeHeckeWeight D K' I a h (j.1.1.out⁻¹ * carayolSimilRatPosToAdelic (γ_rep j) * j.1.1.out) *
      q_sc j ^ expQ *
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ (-w.detPow τ.1)) *
      (N_j j : ℂ) ^ (-expN)
  let E_dat : CarayolEllipticOrbitDatumE F d w :=
    ⟨⟨D, τ₀, hindef, 𝒪, e₀, J, S_J, c_pt, μ₁, μ₂, γ_pt, gℝ_pt, fun _ ↦ 1, hg_pos,
      hell_pt, fun j ↦ by
        have hq₀ : (D.toGL2Real τ₀ hsplit (γ_pt j)).val = (gℝ_pt j).val := by
          rw [show γ_pt j = centralUnit D (uN j) * δ₀ j from rfl, map_mul, Units.val_mul,
            toGL2Real_centralUnit_val]
          have hsc : Matrix.scalar (Fin 2) (realEmb τ₀ (uN j).val) =
              (realScalarGL (N_j j : ℝ) (Nat.cast_pos.mpr (hN_pos j)).ne').val := by
            ext a b; fin_cases a <;> fin_cases b <;> simp [uN, realScalarGL, Matrix.scalar_apply]
          rw [hsc]; rfl
        rw [splitQuatToMat_quatMap_real, ← hq₀]; rfl,
      fun j x hx ↦ by
        convert (hN_stab j).1 x hx using 2
        change quatMap (algebraMap F E) ((algebraMap F D.Carrier (uN j).val) * (δ₀ j).val) = _
        rw [map_mul, show quatMap (algebraMap F E) (algebraMap F D.Carrier (uN j).val) =
            ⟨(N_j j : E), 0, 0, 0⟩ from by ext <;> simp [uN, quatMap]]
        have hsm : (⟨(N_j j : E), 0, 0, 0⟩ : carayolAlg D E) * quatMap (algebraMap F E) (δ₀ j).val =
            (N_j j : E) • quatMap (algebraMap F E) (δ₀ j).val := by
          change algebraMap E (carayolAlg D E) (N_j j : E) * _ = _; rw [← Algebra.smul_def]
        rw [hsm],
      fun j ↦ by simp [μ₁, μ₁₀],
      fun j ↦ by simp [μ₂, μ₁],
      fun j τ hτ ↦ by
        dsimp only [μ₁, μ₂]; simp only [hτ, ↓reduceDIte]
        have hrd := carayolRealEmb_quat_trace_det hindef d e₀ (γ_pt j) τ
        have hr : carayolRealEmb F d e₀ (quatMap (algebraMap F E) (γ_pt j).val) τ =
            ramQuatToMat F d τ (quatMap (algebraMap F E) (γ_pt j).val) := by
          simp [carayolRealEmb, hτ]
        rw [← hr, hrd.1, hrd.2]; exact ⟨htr_ram j ⟨τ, hτ⟩, hdet_ram j ⟨τ, hτ⟩⟩,
      fun j τ ↦ by dsimp only [μ₁, μ₂]; simp [τ.2]; exact htr_ram j τ,
      fun j τ ↦ by dsimp only [μ₁, μ₂]; simp [τ.2]; exact hdet_ram j τ⟩, ε_pt⟩
  refine ⟨E_dat, rfl, rfl, N_glob, -(N_glob : ℂ) ^ (-expN), fun j ↦ j.1.1, o_use, hN_glob_pos,
    neg_ne_zero.mpr (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hN_glob_pos.ne')), rfl, HEq.rfl, fun _ ↦ rfl,
    fun j_raw hj_raw ↦ ⟨j_raw, hj_raw, rfl, HEq.rfl⟩, fun j₁ j₂ hc ho ↦ ?_, fun j hj ↦ ?_, fun b ↦ ?_⟩
  · rcases j₁ with ⟨⟨c₁, o₁⟩, h₁⟩; rcases j₂ with ⟨⟨c₂, o₂⟩, h₂⟩
    dsimp only at hc ho; subst hc
    have hoe : o_use ⟨⟨c₁, o₁⟩, h₁⟩ = o_use ⟨⟨c₁, o₂⟩, h₂⟩ := eq_of_heq ho
    cases isDual
    · dsimp only [o_use] at hoe; subst hoe; rfl
    · have hinv := congrArg (gPrimeConjOrbitInv D K' c₁.out) hoe
      dsimp only [o_use] at hinv
      simp only [↓reduceIte] at hinv
      rw [gPrimeConjOrbitInv_involutive, gPrimeConjOrbitInv_involutive] at hinv
      subst hinv; rfl
  · have hNj_eq : N_j j = N_glob := hN_eq_glob j hj
    refine ⟨?_, ?_⟩
    · change ((N_j j : E) * (e_adj j).val) •
          quatMap (algebraMap F E) ((algebraMap F D.Carrier (uN j).val) * (δ₀ j).val) =
        ((N_glob : E) ^ 2) • (o_use j).out.1⁻¹.val
      rw [hNj_eq, map_mul, show quatMap (algebraMap F E) (algebraMap F D.Carrier (uN j).val) =
          ⟨(N_glob : E), 0, 0, 0⟩ from by ext <;> simp [uN, hNj_eq, quatMap]]
      have hsm (c : E) (q : carayolAlg D E) : ⟨c, 0, 0, 0⟩ * q = c • q := by
        rcases q with ⟨_, _, _, _⟩; ext <;> simp [Algebra.smul_def]
      rw [hsm, smul_smul,
        show ((N_glob : E) * (e_adj j).val) * (N_glob : E) = (N_glob : E) ^ 2 * (e_adj j).val by ring,
        ← smul_smul]
      congr 1
      exact (gPrime_ratPos_inv_hilbert90 (h90 j).choose_spec.choose_spec.2).symm
    · dsimp only [E_dat, c_pt]
      rw [hNj_eq]
      exact gPrime_cpt_prod_id w τ₀ isDual N_glob expN _ (o_use j).out (γ_pt j)
  · have hχ_cen : ∀ u : Fˣ,
        (χ (New.principalIdele (Units.map (algebraMap F E).toMonoidHom u)) : ℂ) = centralSign c_w u := by
      rw [hc_w]; exact carayolAlgHeckeChar_centralSign hw_wt χ_base hn₁ hn₂ isDual
    let w_top := carayolCauchyWeight w τ₀ b.1
    have hw_top_ge := carayolCauchyWeight_ge_two hw_ge b.2
    have hw_top_par := carayolCauchyWeight_par hw_wt b.2
    let w' := if isDual then carayolDualWeight w_top k else w_top
    have hw'_ge : ∀ τ, 2 ≤ w'.k τ := fun τ ↦ by cases isDual <;> exact hw_top_ge τ
    have hw'_par : ∀ τ, 2 * w'.detPow τ + (w'.k τ : ℤ) = c_w := fun τ ↦ by
      cases isDual
      · simpa [w', hc_w] using hw_top_par τ
      · simpa [w', hc_w] using
          (show 2 * (carayolDualWeight w_top k).detPow τ + ((carayolDualWeight w_top k).k τ : ℤ) =
            4 - (k : ℤ) by linarith [carayolDualWeight_par hw_top_par (k := (k : ℤ)) τ])
    have hk₀' : 3 ≤ w'.k τ₀ := by
      cases isDual <;> simpa [w', w_top, carayolCauchyWeight, carayolDualWeight] using hw3
    have htr_eq : LinearMap.trace ℂ (IndefGPrimeForms D τ₀ hsplit d
          (if isDual then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k
           else carayolCauchyWeight w τ₀ b.1) χ K')
          ((gPrimeHeckeSum D τ₀ d _ I a h).restrict (hT b)) =
        LinearMap.trace ℂ (IndefGPrimeForms D τ₀ hsplit d w' χ K')
          ((gPrimeHeckeSum D τ₀ d w' I a h).restrict (by cases isDual <;> exact hT b)) := by
      cases isDual <;> rfl
    rw [htr_eq, gPrime_bergman_trace_elliptic_sum D τ₀ hF hindef hsplit 𝒪 hk₀' hw'_ge hw'_par χ hχ_cen
      hKo' hNeat I a h hRight _ hcent_zero hfin_J]
    have hrecast : carayolCauchyRecast (rfl : τ₀ = τ₀) b.1 = b.1 := rfl
    rw [show (if isDual then CarayolEllipticOrbitDatumE.ellipticSumZeroE E_dat (carayolCauchyRecast rfl b.1)
          else CarayolEllipticOrbitDatumE.ellipticSumTopE E_dat (carayolCauchyRecast rfl b.1)) =
        ∑ j ∈ S_J, c_pt j *
          (∏ τ : InfinitePlace F, cmEmbAt F d τ (ε_pt j : E) ^ (w.k τ - 2)) *
          (if isDual then starRingEnd ℂ (μ₁₀ j) ^ (w.k τ₀ - 1) / (starRingEnd ℂ (μ₁₀ j) - μ₁₀ j)
           else μ₁₀ j ^ (w.k τ₀ - 1) / (μ₁₀ j - starRingEnd ℂ (μ₁₀ j))) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w_top) (D.indefWeightRep τ₀ w_top (γ_pt j)) by
        cases isDual <;>
        · dsimp only [CarayolEllipticOrbitDatumE.ellipticSumZeroE, CarayolEllipticOrbitDatumE.ellipticSumTopE]
          rw [hrecast]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [E_dat, μ₁, μ₂, w_top, ↓reduceDIte, ↓reduceIte]; rfl]
    rw [← Finset.sum_subset (fun j hj ↦ hS_J j (hfin_J.mem_toFinset.mp hj)) (fun j _ hj_not ↦ by
      have hj0 : gPrimeHeckeWeight D K' I a h
          (j.1.1.out⁻¹ * carayolSimilRatPosToAdelic j.1.2.out * j.1.1.out) = 0 := by
        by_contra hne; exact hj_not (hfin_J.mem_toFinset.mpr hne)
      have hγ0 : gPrimeHeckeWeight D K' I a h
          (j.1.1.out⁻¹ * carayolSimilRatPosToAdelic (γ_rep j) * j.1.1.out) = 0 := by
        cases isDual
        · exact hj0
        · rw [show γ_rep j = (gPrimeConjOrbitInv D K' j.1.1.out j.1.2).out⁻¹ by
              dsimp only [γ_rep, o_use]; simp only [↓reduceIte],
            gPrimeHeckeWeight_conj_orbit K' I a h hRight j.1.1.out
              ((gPrimeConjOrbitInv_out_inv_mk D K' j.1.1.out j.1.2).trans
                (Quotient.out_eq j.1.2).symm),
            hj0]
      simp [c_pt, hγ0])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact gPrime_orbit_term_match D τ₀ hF hindef hsplit hw_ge hw3 hw_wt 𝒪 hNeat isDual hc_w
      χ_base hn₁ hn₂ I a h hRight b j.1.1 j.1.2 j.2 (N_j j) (hN_pos j) (d_use j) (e_use j)
      (h90 j).choose_spec.choose_spec.2 (ho_use_ell j) (ho_use_ell j) (hell_pt j)

end OrbitDatum

end Lib.HilbertGalois.Carayol
