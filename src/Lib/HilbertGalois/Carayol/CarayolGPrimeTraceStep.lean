module

public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceAux
public import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceMatchAux
import Lib.HilbertGalois.Carayol.CarayolGPrimeCompat
import Lib.HilbertGalois.Carayol.CarayolGPrimeOrbitDatum
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceCore
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceStepAssemble
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceStepHelpers

/-!
# Parameterized Step Helper for `G'` Elliptic Trace Match (`isDual` uniform)

Isolates `gPrime_trace_match_step`: given any balanced integral step kernel `(stepRaw, stepPos)`
that acts by `α_Ut • U_t_D` on `span {g_D, g_D''}` and satisfies `W_{step^m}(x) = W_{stepT^m}(x^{±1})`,
assembles `(ι_b, I_b, a_b, h_b)` and `E_dat` with non-nilpotency, integrality, right-`K'`-invariance,
right-`K'`-stability, parabolic vanishing, `(comp, orb)` injectivity, elliptic coverage,
orbital weight cancellation, and exact trace identity.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma gPrime_step_not_nil {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w_base : QuatWeight F}
    {K_base : Subgroup D.QuatAdelic} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hmax₁ : IsMaximalCompactAt D K_base (w₁.below F) φ₁) (isDual : Bool)
    {g_D : IndefQuatFn D τ₀ w_base} (hg_mem : g_D ∈ IndefQuatForms D τ₀ hsplit w_base K_base)
    (hg_ne : g_D ≠ 0) {aT₁ aS₁ : ℂ}
    (ha₁T : indefQuatHeckeT D (w₁.below F) φ₁ K_base g_D = aT₁ • g_D)
    (ha₁S : ∀ z, quatRightTranslate (D.diagAtPlace (w₁.below F) φ₁
      (New.uniformizer (w₁.below F)) (New.uniformizer (w₁.below F))) (g_D z) = aS₁ • g_D z)
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, g_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • g_D z g)
    (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (hχ_ext : ∀ a : (New.𝔸f F)ˣ,
      (if isDual then χ_base.val.1⁻¹ else χ_base.val.1)
        (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (h_ext_ne : carayolSimilExtend g_D (if isDual then χ_base.val.1⁻¹ else χ_base.val.1) ≠ 0)
    {K₀ : Subgroup (carayolSimilAdelic D d)}
    (hK₀_compat : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
      (if isDual then χ_base.val.1⁻¹ else χ_base.val.1) e_u = 1 ∧ q_u ∈ K_base ∧
      Valued.v (e_u.val w₁ - 1) < 1)
    {ι_step : Type} (stepSc : Finset ι_step × (ι_step → ℂ) × (ι_step → carayolSimilAdelic D d))
    (hb_sc : IsHeckeRightBalancedG' (carayolSimilProIwahoriAt w₁ φ₁ K₀) stepSc.1 stepSc.2.1 stepSc.2.2)
    (α_Ut : ℂ) (hα_ne : α_Ut ≠ 0)
    (hA_span : ∀ c₁ c₂ : ℂ,
      gPrimeHeckeSum D τ₀ d w_base stepSc.1 stepSc.2.1 stepSc.2.2
          (carayolSimilExtend (c₁ • g_D + c₂ •
            indefQuatRightTranslate (D.diagAtPlace (w₁.below F) φ₁ 1 (New.uniformizer (w₁.below F))) g_D)
            (if isDual then χ_base.val.1⁻¹ else χ_base.val.1)) =
        α_Ut • carayolSimilExtend ((if isDual
          then indefQuatHeckeUtInv D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_base)
          else indefQuatHeckeUt D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_base))
          (c₁ • g_D + c₂ • indefQuatRightTranslate (D.diagAtPlace (w₁.below F) φ₁ 1
            (New.uniformizer (w₁.below F))) g_D))
          (if isDual then χ_base.val.1⁻¹ else χ_base.val.1)) :
    let χ := if isDual then χ_base.val.1⁻¹ else χ_base.val.1
    let K' := carayolSimilProIwahoriAt w₁ φ₁ K₀
    let Aop0 : Module.End ℂ (IndefGPrimeForms D τ₀ hsplit d
        (carayolCauchyWeight w_base τ₀ (0 : {τ : InfinitePlace F // τ ≠ τ₀} → ℕ)) χ K') :=
      (gPrimeHeckeSum D τ₀ d (carayolCauchyWeight w_base τ₀ (0 : {τ : InfinitePlace F // τ ≠ τ₀} → ℕ))
        stepSc.1 stepSc.2.1 stepSc.2.2).restrict
        (fun _ hf ↦ gPrimeHeckeSum_mem_indefGPrimeForms D τ₀ hsplit _ χ K' _ _ _ hb_sc hf)
    ¬ IsNilpotent Aop0 := by
  classical
  intro χ K' Aop0
  have hg_K'_D : ∀ u ∈ carayolProIwahoriAt D (w₁.below F) φ₁ K_base, ∀ z g, g_D z (g * u) = g_D z g :=
    fun u hu ↦ hg_mem.2.1 u (carayolProIwahoriAt_le _ _ _ _ hu)
  have hnot_nil := gPrime_not_isNilpotent_of_ut_quad w₁ φ₁ hmax₁ hg_mem hg_ne ha₁T ha₁S h_ext_ne isDual
    (gPrimeHeckeSum D τ₀ d w_base stepSc.1 stepSc.2.1 stepSc.2.2) α_Ut hα_ne hA_span
  have hw0 : w_base = carayolCauchyWeight w_base τ₀ (0 : {τ : InfinitePlace F // τ ≠ τ₀} → ℕ) := by
    cases w_base; simp only [carayolCauchyWeight, QuatWeight.mk.injEq]
    constructor <;> (funext τ; by_cases h : τ = τ₀ <;> simp [h])
  have hF₁_mem : carayolSimilExtend g_D χ ∈ IndefGPrimeForms D τ₀ hsplit d w_base χ K' :=
    carayolSimilExtend_mem_indefGPrimeForms hg_mem hω hχ_ext
      (carayolSimilExtend_right_inv_proIwahori w₁ hstar₁ φ₁ hg_K'_D hω hχ_ext hK₀_compat)
  exact not_isNilpotent_indefGPrimeFormsEquivOfEq hw0 χ K' stepSc.1 stepSc.2.1 stepSc.2.2 hb_sc hF₁_mem
    fun N hN0 ↦ hnot_nil N (by simpa [restrict_pow_val_gPrime] using congrArg Subtype.val hN0)

/-- Restricted `G'` Hecke operator on `IndefGPrimeForms` with determinant-power scaling `e_exp`. -/
noncomputable def gPrimeStepOp (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w_base : QuatWeight F) (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (K' : Subgroup (carayolSimilAdelic D d)) (𝒪 : D.QuatOrder) (hNeat' : CarayolGPrimeNeatLevel D 𝒪 d K')
    {ι_step : Type} (stepRaw : Finset ι_step × (ι_step → ℂ) × (ι_step → carayolSimilAdelic D d))
    (hb_raw : IsHeckeRightBalancedG' K' stepRaw.1 stepRaw.2.1 stepRaw.2.2) (e_exp : ℤ) :
    Module.End ℂ (IndefGPrimeForms D τ₀ hsplit d w_base χ K') :=
  (gPrimeHeckeSum D τ₀ d w_base stepRaw.1 (gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2 e_exp)
    stepRaw.2.2).restrict (fun _ hf ↦ gPrimeHeckeSum_mem_indefGPrimeForms D τ₀ hsplit _ χ K' _ _ _
      (isHeckeRightBalancedG'_scale_pow 𝒪 hNeat' hb_raw e_exp) hf)

lemma gPrime_trace_match_step (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w w_base : QuatWeight F} {k : ℕ}
    (hw_ge : ∀ τ, 2 ≤ w.k τ) (hw3 : 3 ≤ w.k τ₀)
    (hw_wt : ∀ τ, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (𝒪 : D.QuatOrder) {K K_base : Subgroup D.QuatAdelic} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hmax₁ : IsMaximalCompactAt D K_base (w₁.below F) φ₁) (isDual : Bool)
    (hw_b : ∀ b : carayolCauchyIdx w τ₀,
      (if isDual then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k
       else carayolCauchyWeight w τ₀ b.1) = carayolCauchyWeight w_base τ₀ b.1)
    {g_D : IndefQuatFn D τ₀ w_base} (hg_mem : g_D ∈ IndefQuatForms D τ₀ hsplit w_base K_base)
    (hg_ne : g_D ≠ 0) {aT₁ aS₁ : ℂ}
    (ha₁T : indefQuatHeckeT D (w₁.below F) φ₁ K_base g_D = aT₁ • g_D)
    (ha₁S : ∀ z, quatRightTranslate (D.diagAtPlace (w₁.below F) φ₁
      (New.uniformizer (w₁.below F)) (New.uniformizer (w₁.below F))) (g_D z) = aS₁ • g_D z)
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, g_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • g_D z g)
    (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (hn₁ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ)
    (hn₂ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ)
    (hχ_ext : ∀ a : (New.𝔸f F)ˣ,
      (if isDual then χ_base.val.1⁻¹ else χ_base.val.1)
        (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (h_ext_ne : carayolSimilExtend g_D (if isDual then χ_base.val.1⁻¹ else χ_base.val.1) ≠ 0)
    {K₀ : Subgroup (carayolSimilAdelic D d)} (K' : Subgroup (carayolSimilAdelic D d))
    (hK' : K' = carayolSimilProIwahoriAt w₁ φ₁ K₀)
    (hKo₀ : IsOpen (K₀ : Set (carayolSimilAdelic D d)))
    (hNeat₀ : CarayolGPrimeNeatLevel D 𝒪 d K₀)
    (hK₀_v₁ : ∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)),
      M.val.det = 1 → ∀ hdet,
      carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈ K₀)
    (hK₀_compat : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
      (if isDual then χ_base.val.1⁻¹ else χ_base.val.1) e_u = 1 ∧ q_u ∈ K_base ∧
      Valued.v (e_u.val w₁ - 1) < 1)
    {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ_base.val.1 a_T a_S)
    (hK₀_split : ∀ s, ∀ M ∈ New.localIntGL (Fin 2) ((gen s).w.below F),
      carayolSplitUnitElem (gen s).w (gen s).hstar (Units.map (gen s).φ_v.symm.toMonoidHom M) ∈ K₀)
    (c_s : σ → carayolSimilAdelic D d) (e_c : σ → (New.𝔸f (cmCompositum F d))ˣ)
    (hc_fac : ∀ s, (c_s s).1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (e_c s))
    (hc_int : ∀ s, (e_c s).val ∈ New.Ô (cmCompositum F d))
    (hc_star : ∀ s, Valued.v ((e_c s).val (star (gen s).w) * (carayolLocFieldIncl d (star (gen s).w)
      (carayolLocCast (star_place_below_eq (gen s).w) (New.uniformizer ((gen s).w.below F)).1))⁻¹) ≤ 1)
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ isDual))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (hb0_false : ∀ s, IsHeckeRightBalancedG' K'
      (gPrimeSplitGenFinset gen s) (fun _ ↦ (1 : ℂ)) (gPrimeSplitGenElem false gen c_s s))
    (hUt_hb_false : IsHeckeRightBalancedG' K' Finset.univ
      (fun _ : DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false) ↦ (1 : ℂ))
      (fun v ↦ (v.out : carayolSimilAdelic D d) *
        (carayolUtShift D (w₁.below F) d * carayolSimilUtElem w₁ φ₁ false)))
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ)
    {ι_step : Type}
    (stepRaw stepPos : Finset ι_step × (ι_step → ℂ) × (ι_step → carayolSimilAdelic D d))
    (hb_raw : IsHeckeRightBalancedG' K' stepRaw.1 stepRaw.2.1 stepRaw.2.2)
    (hb_pos : IsHeckeRightBalancedG' K' stepPos.1 stepPos.2.1 stepPos.2.2)
    (hpos_eq : stepPos.1 = stepRaw.1 ∧ stepPos.2.2 = stepRaw.2.2 ∧
      ∀ i ∈ stepRaw.1, stepPos.2.1 i = if stepRaw.2.1 i ≠ 0 then 1 else 0)
    (hstep_loc : ∃ s_u : ι_step → (New.LocField w₁)ˣ, ∀ q, ∃ P₁ P₂ : GL (Fin 2) (New.LocField w₁),
      P₁ ∈ New.proIwahori ∧ P₂ ∈ New.proIwahori ∧
      (carayolSimilLocalMatrixAt w₁ φ₁ (stepRaw.2.2 q)).val = (s_u q).val •
        (P₁ * (let u_ϖ := Units.map (carayolLocFieldIncl d w₁).toMonoidHom (New.uniformizer (w₁.below F))
               if isDual then TauCeti.diagGL ![u_ϖ⁻¹, u_ϖ] else TauCeti.diagGL ![u_ϖ, u_ϖ⁻¹]) * P₂).val)
    (α_Ut : ℂ) (hα_ne : α_Ut ≠ 0)
    (hA_span : ∀ c₁ c₂ : ℂ,
      gPrimeHeckeSum D τ₀ d w_base stepRaw.1
          (gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2 (if isDual then ∑ τ, w.detPow τ else -∑ τ, w.detPow τ))
          stepRaw.2.2
          (carayolSimilExtend (c₁ • g_D + c₂ •
            indefQuatRightTranslate (D.diagAtPlace (w₁.below F) φ₁ 1 (New.uniformizer (w₁.below F))) g_D)
            (if isDual then χ_base.val.1⁻¹ else χ_base.val.1)) =
        α_Ut • carayolSimilExtend ((if isDual
          then indefQuatHeckeUtInv D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_base)
          else indefQuatHeckeUt D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_base))
          (c₁ • g_D + c₂ • indefQuatRightTranslate (D.diagAtPlace (w₁.below F) φ₁ 1
            (New.uniformizer (w₁.below F))) g_D))
          (if isDual then χ_base.val.1⁻¹ else χ_base.val.1))
    (hm_raw : ∀ m x,
      let stepT := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op
      gPrimeHeckeWeight D K'
          (powKernelG' stepRaw.1 stepRaw.2.1 stepRaw.2.2 m).1
          (powKernelG' stepRaw.1 stepRaw.2.1 stepRaw.2.2 m).2.1
          (powKernelG' stepRaw.1 stepRaw.2.1 stepRaw.2.2 m).2.2 x =
        gPrimeHeckeWeight D K'
          (powKernelG' stepT.1 stepT.2.1 stepT.2.2 m).1
          (powKernelG' stepT.1 stepT.2.1 stepT.2.2 m).2.1
          (powKernelG' stepT.1 stepT.2.1 stepT.2.2 m).2.2 (if isDual then x⁻¹ else x))
    (hm_pos : ∀ m x,
      let c_w_pos := fun L ↦ if c_w_op L ≠ 0 then (1 : ℂ) else 0
      let stepT_pos := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_pos
      gPrimeHeckeWeight D K'
          (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 m).1
          (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 m).2.1
          (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 m).2.2 x =
        gPrimeHeckeWeight D K'
          (powKernelG' stepT_pos.1 stepT_pos.2.1 stepT_pos.2.2 m).1
          (powKernelG' stepT_pos.1 stepT_pos.2.1 stepT_pos.2.2 m).2.1
          (powKernelG' stepT_pos.1 stepT_pos.2.1 stepT_pos.2.2 m).2.2 (if isDual then x⁻¹ else x)) :
    let χ := if isDual then χ_base.val.1⁻¹ else χ_base.val.1
    let e_exp := if isDual then ∑ τ : InfinitePlace F, w.detPow τ else -∑ τ : InfinitePlace F, w.detPow τ
    let Aop_step : ∀ b : carayolCauchyIdx w τ₀,
        Module.End ℂ (IndefGPrimeForms D τ₀ hsplit d (carayolCauchyWeight w_base τ₀ b.1) χ K') :=
      fun b ↦ gPrimeStepOp D τ₀ hsplit (carayolCauchyWeight w_base τ₀ b.1) χ K' 𝒪
        (carayolGPrimeNeatLevel_of_le (hK' ▸ inf_le_left) hNeat₀) stepRaw hb_raw e_exp
    ¬ IsNilpotent (Aop_step ⟨0, zero_mem_carayolCauchyIdx w τ₀⟩) ∧
    ∀ m : ℕ, 1 ≤ m →
      ∃ (ι_b : Type) (I_b : Finset ι_b) (a_b : ι_b → ℂ) (h_b : ι_b → carayolSimilAdelic D d)
        (E_dat : CarayolEllipticOrbitDatumE F d w) (hD : E_dat.D_q = D) (hτ : E_dat.τ₀ = τ₀)
        (N_glob : ℕ) (C_geom : ℂ) (comp : E_dat.J → G'CurveComponents D d K')
        (orb : ∀ j : E_dat.J, G'ConjOrbit D K' (comp j).out),
        0 < N_glob ∧ C_geom ≠ 0 ∧ (hD ▸ E_dat.𝒪) = 𝒪 ∧
        HEq E_dat.e₀ (Classical.choice hsplit) ∧ (∀ j, E_dat.g₀_pt j = 1) ∧
        (∀ i ∈ I_b, (h_b i).val.val ∈ adelicCarayolOrder 𝒪 d) ∧
        letI : ∀ L : List σ, Fintype (WordIdxG' (SplitGenIdxG' gen) L) := fun _ ↦ Fintype.ofFinite _
        let I_pk := I_b ×ˢ (S_words.sigma fun L ↦ (Finset.univ : Finset (WordIdxG' (SplitGenIdxG' gen) L)))
        let a_pk := fun q : ι_b × Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L ↦ a_b q.1 * c_w_op q.2.1
        let h_pk := fun q : ι_b × Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L ↦
          h_b q.1 * (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
            (gPrimeSplitGenElem false gen c_s) q.2.1).2.2 q.2.2
        (∀ x, ∀ u ∈ K', gPrimeHeckeWeight D K' I_pk a_pk h_pk (x * u) =
          gPrimeHeckeWeight D K' I_pk a_pk h_pk x) ∧
        (∀ u ∈ K', ∀ q ∈ I_pk, a_pk q ≠ 0 → ∃ q' ∈ I_pk, a_pk q' ≠ 0 ∧ (h_pk q')⁻¹ * u * h_pk q ∈ K') ∧
        (∀ (c : G'CurveComponents D d K') (γ : carayolSimilRatPos D d) (d₀ : D.plusGroup τ₀)
          (e_γ : (cmCompositum F d)ˣ),
          γ.1.val = e_γ.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val →
          (D.toGL2Real τ₀ hsplit d₀.1).val.discr = 0 →
          ∀ q ∈ I_pk, c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out * h_pk q ∉ K') ∧
        (∀ j₁ ∈ E_dat.J₀, ∀ j₂ ∈ E_dat.J₀, comp j₁ = comp j₂ → HEq (orb j₁) (orb j₂) → j₁ = j₂) ∧
        (∀ (c : G'CurveComponents D d K') (o : G'ConjOrbit D K' c.out),
          (∃ z₀ : UpperHalfPlane, carayolSimilActUHP τ₀ hsplit o.out z₀ = z₀) →
          (∃ q ∈ I_pk, a_pk q ≠ 0 ∧ c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out * h_pk q ∈ K') →
          ∃ j ∈ E_dat.J₀, comp j = c ∧ HEq (orb j) o) ∧
        (∀ j ∈ E_dat.J₀,
          (hD ▸ ((E_dat.ε j : cmCompositum F d) •
            quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val)) =
            ((N_glob : cmCompositum F d) ^ 2) • (orb j).out.1⁻¹.val ∧
          E_dat.c_pt j * (∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
              (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) =
            C_geom * gPrimeHeckeWeight D K' I_pk a_pk h_pk
              ((comp j).out⁻¹ * carayolSimilRatPosToAdelic (orb j).out * (comp j).out)) ∧
        ∀ b : carayolCauchyIdx w τ₀,
          (if isDual then E_dat.ellipticSumZeroE (carayolCauchyRecast hτ b.1)
           else E_dat.ellipticSumTopE (carayolCauchyRecast hτ b.1)) =
            LinearMap.trace ℂ _ (Aop_step b ^ m) := by
  classical
  intro χ e_exp Aop_step
  subst hK'
  let stepSc := (stepRaw.1, gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2 e_exp, stepRaw.2.2)
  have hNeat' : CarayolGPrimeNeatLevel D 𝒪 d (carayolSimilProIwahoriAt w₁ φ₁ K₀) :=
    carayolGPrimeNeatLevel_of_le inf_le_left hNeat₀
  let hb_sc := isHeckeRightBalancedG'_scale_pow 𝒪 hNeat' hb_raw e_exp
  have hKo' : IsOpen (carayolSimilProIwahoriAt w₁ φ₁ K₀ : Set (carayolSimilAdelic D d)) :=
    isOpen_carayolSimilProIwahoriAt w₁ φ₁ hKo₀
  refine ⟨gPrime_step_not_nil τ₀ hsplit w₁ hstar₁ φ₁ hmax₁ isDual hg_mem hg_ne ha₁T ha₁S hω χ_base hχ_ext
      h_ext_ne hK₀_compat stepSc hb_sc α_Ut hα_ne hA_span, fun m hm ↦ ?_⟩
  cases m with | zero => omega | succ m' =>
  let pk := powKernelG' stepSc.1 stepSc.2.1 stepSc.2.2 (m' + 1)
  let pkPos := powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)
  have hpk_props := powKernelG'_props (τ₀ := τ₀) stepSc.1 stepSc.2.1 stepSc.2.2 hb_sc w (m' + 1)
  have hRight_pos : ∀ u ∈ carayolSimilProIwahoriAt w₁ φ₁ K₀, ∀ x,
      gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀) pkPos.1 pkPos.2.1 pkPos.2.2 (x * u) =
        gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀) pkPos.1 pkPos.2.1 pkPos.2.2 x := fun u hu x ↦
    (powKernelG'_props (τ₀ := τ₀) stepPos.1 stepPos.2.1 stepPos.2.2 hb_pos w (m' + 1)).1.right_mul hu x
  let S_J : Finset (gPrimeEllipticJ D τ₀ hsplit d (carayolSimilProIwahoriAt w₁ φ₁ K₀)) :=
    (finite_gPrimeEllipticJ_support D τ₀ hF hindef hsplit 𝒪 hKo' hNeat'
      pkPos.1 pkPos.2.1 pkPos.2.2 hRight_pos).toFinset
  have hS_J := gPrime_step_S_J_mem stepRaw stepPos hpos_eq e_exp m' S_J
    (fun j ↦ Set.Finite.mem_toFinset _)
  have hcent_zero : ∀ (c : G'CurveComponents D d (carayolSimilProIwahoriAt w₁ φ₁ K₀))
      (γ : carayolSimilRatPos D d) (zF : Fˣ) (e : (cmCompositum F d)ˣ),
      γ.1.val = e.val • quatMap (algebraMap F (cmCompositum F d)) (centralUnit D zF).val →
      gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀) pk.1 pk.2.1 pk.2.2
        (c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out) = 0 :=
    fun c γ zF e hγ ↦ heckeWeight_pow_central_eq_zero_gPrime (K' := carayolSimilProIwahoriAt w₁ φ₁ K₀)
      w₁ φ₁ inf_le_right stepSc.1 stepSc.2.1 stepSc.2.2 isDual hstep_loc.choose
      (fun i _ ↦ hstep_loc.choose_spec i) (Nat.succ_pos m') c.out γ zF e hγ
  have hT_pk : ∀ b : carayolCauchyIdx w τ₀, ∀ f ∈ IndefGPrimeForms D τ₀ hsplit d
        (if isDual then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k
         else carayolCauchyWeight w τ₀ b.1) χ (carayolSimilProIwahoriAt w₁ φ₁ K₀),
      gPrimeHeckeSum D τ₀ d _ pk.1 pk.2.1 pk.2.2 f ∈ IndefGPrimeForms D τ₀ hsplit d
        (if isDual then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k
         else carayolCauchyWeight w τ₀ b.1) χ (carayolSimilProIwahoriAt w₁ φ₁ K₀) := fun b f hf ↦
    gPrimeHeckeSum_mem_indefGPrimeForms D τ₀ hsplit _ χ (carayolSimilProIwahoriAt w₁ φ₁ K₀) _ _ _
      hpk_props.1 hf
  obtain ⟨E_dat, hD, hτ, N_glob, C_geom, comp, orb, hN_pos, hC_ne, h𝒪, he0, hg0, hcov_raw, hinj_raw,
      horb_raw, htr⟩ := gPrime_bergman_trace_to_datum_gen D τ₀ hF hindef hsplit hw_ge hw3 hw_wt 𝒪 hKo'
    hNeat' isDual rfl χ_base hn₁ hn₂ pk.1 pk.2.1 pk.2.2 (fun u hu x ↦ hpk_props.1.right_mul hu x)
    hT_pk hcent_zero S_J hS_J
  exact gPrime_step_succ_assemble hF hindef hsplit 𝒪 w₁ φ₁ isDual hw_b χ_base hNeat₀ hNeat' hK₀_v₁ gen
    hK₀_split c_s e_c hc_fac hc_int hc_star hb0_false hUt_hb_false S_words c_w_op stepRaw stepPos e_exp rfl
    hb_sc m' hRight_pos S_J (fun j hj ↦ (Set.Finite.mem_toFinset _).mpr hj) (hm_raw (m' + 1)) (hm_pos (m' + 1))
    E_dat hD hτ N_glob C_geom comp orb hN_pos hC_ne h𝒪 he0 hg0 hcov_raw hinj_raw horb_raw htr

lemma gPrime_stepTop_balanced {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d))
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S) (c_s : σ → carayolSimilAdelic D d)
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (hb0 : ∀ s, IsHeckeRightBalancedG' K' (gPrimeSplitGenFinset gen s)
      (fun _ ↦ (1 : ℂ)) (gPrimeSplitGenElem false gen c_s s))
    (hUt_hb : IsHeckeRightBalancedG' K' Finset.univ
      (fun _ : DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false) ↦ (1 : ℂ))
      (fun v ↦ (v.out : carayolSimilAdelic D d) *
        (carayolUtShift D (w₁.below F) d * carayolSimilUtElem w₁ φ₁ false)))
    (S_words : Finset (List σ)) (cw : List σ → ℂ) :
    IsHeckeRightBalancedG' K' (gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words cw).1
      (gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words cw).2.1
      (gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words cw).2.2 := by
  dsimp only [gPrimeStepKernelTop, gPrimeWordsKernel]
  exact isHeckeRightBalancedG'_comp hUt_hb
    (isHeckeRightBalancedG'_sigma S_words cw _ _ _ fun L _ ↦
      wordSumKernelG'_rightBalanced (gPrimeSplitGenFinset gen) (fun _ _ ↦ 1)
        (gPrimeSplitGenElem false gen c_s) hb0 L)

open Classical in
lemma gPrime_stepDual_balanced {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d))
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S) (c_s : σ → carayolSimilAdelic D d)
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ true))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (hb0 : ∀ s, IsHeckeRightBalancedG' K' (gPrimeSplitGenFinset gen s)
      (fun _ ↦ (1 : ℂ)) (gPrimeSplitGenElem true gen c_s s))
    (hUt_hb : IsHeckeRightBalancedG' K' Finset.univ
      (fun _ : DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ true) ↦ (1 : ℂ))
      (fun v ↦ (v.out : carayolSimilAdelic D d) *
        ((carayolUtShift D (w₁.below F) d)⁻¹ * carayolSimilUtElem w₁ φ₁ true)))
    (S_words : Finset (List σ)) (cw : List σ → ℂ) :
    IsHeckeRightBalancedG' K' (gPrimeStepKernelDual gen c_s w₁ φ₁ K' S_words cw).1
      (gPrimeStepKernelDual gen c_s w₁ φ₁ K' S_words cw).2.1
      (gPrimeStepKernelDual gen c_s w₁ φ₁ K' S_words cw).2.2 := by
  dsimp only [gPrimeStepKernelDual, gPrimeWordsKernel]
  exact isHeckeRightBalancedG'_comp
    (isHeckeRightBalancedG'_sigma (S_words.image List.reverse) (fun L ↦ cw L.reverse) _ _ _
      fun L _ ↦ wordSumKernelG'_rightBalanced (gPrimeSplitGenFinset gen) (fun _ _ ↦ 1)
        (gPrimeSplitGenElem true gen c_s) hb0 L)
    hUt_hb

end Lib.HilbertGalois.Carayol
