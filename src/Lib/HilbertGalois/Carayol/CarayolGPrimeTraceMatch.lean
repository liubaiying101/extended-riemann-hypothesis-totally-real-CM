module

public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceMatchAux
import Lib.HilbertGalois.Carayol.CarayolGPrimeStepLoc
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceMatchDual
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceMatchSetup
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceStep
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceStepAssemble

/-!
# Core `G'` Hecke/Bergman–Woods Hole Elliptic Trace Transfer (`isDual` uniform)

Proves `gPrime_trace_match_core`, dispatching `isDual = false` (`gPrimeStepKernelTop`) and
`isDual = true` (`gPrimeStepKernelDual`) through `gPrime_trace_match_top` and
`gPrime_trace_match_dual` on top of `gPrime_trace_match_setup`.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma gPrime_trace_match_top (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w w_base : QuatWeight F} {k : ℕ}
    (hw_ge : ∀ τ, 2 ≤ w.k τ) (hw3 : 3 ≤ w.k τ₀)
    (hw_wt : ∀ τ, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (𝒪 : D.QuatOrder) {K K_base : Subgroup D.QuatAdelic} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hmax₁ : IsMaximalCompactAt D K_base (w₁.below F) φ₁)
    (hw_b : ∀ b : carayolCauchyIdx w τ₀,
      (if false then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k
       else carayolCauchyWeight w τ₀ b.1) = carayolCauchyWeight w_base τ₀ b.1)
    {g_D : IndefQuatFn D τ₀ w_base} (hg_mem : g_D ∈ IndefQuatForms D τ₀ hsplit w_base K_base)
    (hg_ne : g_D ≠ 0) {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, g_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • g_D z g)
    (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (hn₁ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ)
    (hn₂ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ)
    (hχ_ext : ∀ a : (New.𝔸f F)ˣ,
      (if false then χ_base.val.1⁻¹ else χ_base.val.1)
        (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (h_ext_ne : carayolSimilExtend g_D (if false then χ_base.val.1⁻¹ else χ_base.val.1) ≠ 0)
    {K₀ : Subgroup (carayolSimilAdelic D d)}
    (hKo₀ : IsOpen (K₀ : Set (carayolSimilAdelic D d)))
    (hNeat₀ : CarayolGPrimeNeatLevel D 𝒪 d K₀)
    (hK₀_v₁ : ∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)),
      M.val.det = 1 → ∀ hdet,
      carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈ K₀)
    (hK₀_compat : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
      (if false then χ_base.val.1⁻¹ else χ_base.val.1) e_u = 1 ∧ q_u ∈ K_base ∧
      Valued.v (e_u.val w₁ - 1) < 1)
    {a_T a_S aT_b aS_b : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ_base.val.1 a_T a_S)
    (hK₀_split : ∀ s, ∀ M ∈ New.localIntGL (Fin 2) ((gen s).w.below F),
      carayolSplitUnitElem (gen s).w (gen s).hstar (Units.map (gen s).φ_v.symm.toMonoidHom M) ∈ K₀)
    (c_s : σ → carayolSimilAdelic D d) (e_c : σ → (New.𝔸f (cmCompositum F d))ˣ)
    (hc_fac : ∀ s, (c_s s).1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (e_c s))
    (hc_int : ∀ s, (e_c s).val ∈ New.Ô (cmCompositum F d))
    (hc_star : ∀ s, Valued.v ((e_c s).val (star (gen s).w) * (carayolLocFieldIncl d (star (gen s).w)
      (carayolLocCast (star_place_below_eq (gen s).w) (New.uniformizer ((gen s).w.below F)).1))⁻¹) ≤ 1)
    (eig : σ → ℂ)
    (ha₁T : indefQuatHeckeT D (w₁.below F) φ₁ K_base g_D = aT_b (w₁.below F) • g_D)
    (ha₁S : ∀ z, quatRightTranslate (D.diagAtPlace (w₁.below F) φ₁
      (New.uniformizer (w₁.below F)) (New.uniformizer (w₁.below F))) (g_D z) = aS_b (w₁.below F) • g_D z)
    (hgen_b : ∀ s, IsMaximalCompactAt D K_base ((gen s).w.below F) (gen s).φ_v ∧
      indefQuatHeckeT D ((gen s).w.below F) (gen s).φ_v K_base g_D = aT_b ((gen s).w.below F) • g_D ∧
      (∀ z g, g_D z (g * D.diagAtPlace ((gen s).w.below F) (gen s).φ_v
        (New.uniformizer ((gen s).w.below F)) (New.uniformizer ((gen s).w.below F))) =
        aS_b ((gen s).w.below F) • g_D z g) ∧
      (let χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ := if false then χ_base.val.1⁻¹ else χ_base.val.1
       let lam : ℂ := (((χ (New.locIdele (star (gen s).w) (New.uniformizer (star (gen s).w))))⁻¹ : ℂˣ) : ℂ)
       let tw_s : ℂ := ((carayolSimilScaleVal (c_s s) : ℚ) : ℂ) ^ (-∑ τ : InfinitePlace F, w.detPow τ)
       let ec : ℂ := (χ (if false then (e_c s)⁻¹ else e_c s) : ℂ)
       (if (gen s).isT then
         if false then tw_s * ec * ((lam ^ 2 * aS_b ((gen s).w.below F))⁻¹ * (lam * aT_b ((gen s).w.below F)))
         else tw_s * ec * (lam * aT_b ((gen s).w.below F))
        else
         if false then (tw_s * ec) ^ 2 * (lam ^ 2 * aS_b ((gen s).w.below F))⁻¹
         else (tw_s * ec) ^ 2 * (lam ^ 2 * aS_b ((gen s).w.below F))) = eig s)) :
    let χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ := if false then χ_base.val.1⁻¹ else χ_base.val.1
    let K' := carayolSimilProIwahoriAt w₁ φ₁ K₀
    let X := fun b : carayolCauchyIdx w τ₀ ↦
      IndefGPrimeForms D τ₀ hsplit d (carayolCauchyWeight w_base τ₀ b.1) χ K'
    ∃ Aop : Finset (List σ) → (List σ → ℂ) → ∀ b, Module.End ℂ (X b),
      ∀ (S_words : Finset (List σ)) (c_w_op : List σ → ℂ),
        ∑ L ∈ S_words, c_w_op L * (L.map eig).prod = 1 →
        ¬ IsNilpotent (Aop S_words c_w_op ⟨0, zero_mem_carayolCauchyIdx w τ₀⟩) ∧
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
              (if false then E_dat.ellipticSumZeroE (carayolCauchyRecast hτ b.1)
               else E_dat.ellipticSumTopE (carayolCauchyRecast hτ b.1)) =
                LinearMap.trace ℂ (X b) ((Aop S_words c_w_op b) ^ m) := by
  classical
  intro χ K' X
  have hNeat' : CarayolGPrimeNeatLevel D 𝒪 d K' := carayolGPrimeNeatLevel_of_le inf_le_left hNeat₀
  let (b : Bool) : Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ b)) :=
    gPrimeDecompFintype w₁ φ₁ 𝒪 K₀ b hKo₀ hNeat₀
  let v₁ := w₁.below F; let ϖ₁ := New.uniformizer v₁
  let K'_D := carayolProIwahoriAt D v₁ φ₁ K_base
  let g₁ := D.diagAtPlace v₁ φ₁ 1 ϖ₁; let g_D'' := indefQuatRightTranslate g₁ g_D
  let M_det : ℤ := ∑ τ : InfinitePlace F, w.detPow τ
  let e_exp : ℤ := if false then M_det else -M_det
  let tw : σ → ℂ := fun s ↦ ((carayolSimilScaleVal (c_s s) : ℚ) : ℂ) ^ (-M_det)
  let I0 := gPrimeSplitGenFinset gen; let a0 := gPrimeSplitGenCoeff gen tw
  let h0 := gPrimeSplitGenElem false gen c_s
  let g_Ut := carayolSimilUtElem w₁ φ₁ false; let c_Ut := carayolUtShift D v₁ d
  let c_Ut_s := if false then c_Ut⁻¹ else c_Ut
  let α_Ut : ℂ := (((ringChar (New.ResField v₁) ^ 4 : ℕ) : ℚ) : ℂ) ^ (-M_det) *
    ((if false then (ω_D (carayolUtShiftIdeleF v₁))⁻¹ else ω_D (carayolUtShiftIdeleF v₁) : ℂˣ) : ℂ)
  obtain ⟨hb0_of, hUt_hb_of, hω_span, hfK_span, hfG'_K'_span, hP_action, hUt_op, hα_ne⟩ :=
    gPrime_trace_match_setup D τ₀ hsplit 𝒪 w₁ hstar₁ φ₁ hmax₁ false hg_mem hg_ne hω χ_base hχ_ext
      hKo₀ hNeat₀ hK₀_v₁ hK₀_compat gen hK₀_split c_s e_c hc_fac eig hgen_b
  have hUt_hb_f : IsHeckeRightBalancedG' K' Finset.univ
      (fun _ : DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false) ↦ (1 : ℂ))
      (fun v ↦ (v.out : carayolSimilAdelic D d) *
        (carayolUtShift D (w₁.below F) d * carayolSimilUtElem w₁ φ₁ false)) := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using hUt_hb_of false
  have hb_T (S_words : Finset (List σ)) (cw : List σ → ℂ) :
      IsHeckeRightBalancedG' K' (gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words cw).1
        (gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words cw).2.1
        (gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words cw).2.2 :=
    gPrime_stepTop_balanced w₁ φ₁ K' gen c_s (hb0_of false) hUt_hb_f S_words cw
  let stepT_fn := fun (S_words : Finset (List σ)) (cw : List σ → ℂ) ↦
    gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words cw
  refine ⟨fun S_words c_w_op b ↦
    gPrimeStepOp D τ₀ hsplit (carayolCauchyWeight w_base τ₀ b.1) χ K' 𝒪
      (carayolGPrimeNeatLevel_of_le inf_le_left hNeat₀) (stepT_fn S_words c_w_op) (hb_T S_words c_w_op) e_exp,
    fun S_words c_w_op hc_one ↦ ?_⟩
  let c_w_pos := fun L ↦ if c_w_op L ≠ 0 then (1 : ℂ) else 0
  let stepT := stepT_fn S_words c_w_op
  let stepT_pos := stepT_fn S_words c_w_pos
  have hstep := gPrime_trace_match_step D τ₀ hF hindef hsplit hw_ge hw3 hw_wt 𝒪 w₁ hstar₁ φ₁ hmax₁ false hw_b
    hg_mem hg_ne ha₁T ha₁S hω χ_base hn₁ hn₂ hχ_ext h_ext_ne K' rfl hKo₀ hNeat₀ hK₀_v₁ hK₀_compat gen
    hK₀_split c_s e_c hc_fac hc_int hc_star (hb0_of false) hUt_hb_f S_words c_w_op
    stepT stepT_pos (hb_T S_words c_w_op) (hb_T S_words c_w_pos)
    ⟨rfl, rfl, fun q _ ↦ by
      by_cases h : c_w_op q.2.1 = 0 <;>
        simp [stepT, stepT_pos, stepT_fn, gPrimeStepKernelTop, gPrimeWordsKernel, c_w_pos,
          wordSumKernelG'_snd_one_eq_one, h]⟩
    (gPrimeStepKernelTop_local_step gen c_s e_c hc_fac w₁ rfl φ₁ K₀ S_words c_w_op) α_Ut hα_ne
    (fun c₁ c₂ ↦ by
      have hcomp := gPrime_stepTop_comp (w_base := w_base) τ₀ 𝒪 M_det w₁ φ₁ K' hNeat' gen c_s S_words c_w_op
      have hUt_false := hUt_op _ (hω_span c₁ c₂) (hfK_span c₁ c₂) (hfG'_K'_span c₁ c₂)
      have hP := hP_action S_words c_w_op hc_one c₁ c₂
      dsimp only [M_det, v₁, ϖ₁, g₁, g_D'', K'_D, χ, e_exp, g_Ut, c_Ut_s, c_Ut] at hcomp hUt_false
      dsimp only [stepT, stepT_fn]
      simp only [Bool.false_eq_true, ↓reduceIte] at hUt_false hP ⊢
      rw [hcomp, LinearMap.comp_apply, hP, hUt_false]
      simp only [α_Ut, v₁, M_det, Bool.false_eq_true, ↓reduceIte])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hA_eq (b : carayolCauchyIdx w τ₀) :
      gPrimeStepOp D τ₀ hsplit (carayolCauchyWeight w_base τ₀ b.1) (if false then χ_base.val.1⁻¹ else χ_base.val.1) K' 𝒪
        (carayolGPrimeNeatLevel_of_le ((rfl : K' = carayolSimilProIwahoriAt w₁ φ₁ K₀) ▸
          (inf_le_left : carayolSimilProIwahoriAt w₁ φ₁ K₀ ≤ K₀)) hNeat₀) stepT (hb_T S_words c_w_op)
        (if false then ∑ τ : InfinitePlace F, w.detPow τ else -∑ τ : InfinitePlace F, w.detPow τ) =
      gPrimeStepOp D τ₀ hsplit (carayolCauchyWeight w_base τ₀ b.1) χ K' 𝒪
        (carayolGPrimeNeatLevel_of_le inf_le_left hNeat₀) (stepT_fn S_words c_w_op) (hb_T S_words c_w_op) e_exp := by
    dsimp only [χ, stepT, stepT_fn, e_exp, M_det]
  rcases hstep with ⟨h1, h2⟩
  dsimp only at h1
  refine ⟨by rw [hA_eq ⟨0, zero_mem_carayolCauchyIdx w τ₀⟩] at h1; exact h1, fun m hm ↦ ?_⟩
  obtain ⟨ι_b, I_b, a_b, h_b, E_dat, hD, hτ, N_glob, C_geom, comp, orb, hN, hC, h𝒪, he0, hg0,
    hb_ord, hw_inv, h_stab, hpar, hinj, hcov, horb, htr⟩ := h2 m hm
  exact ⟨ι_b, I_b, a_b, h_b, E_dat, hD, hτ, N_glob, C_geom, comp, orb, hN, hC, h𝒪, he0, hg0,
    hb_ord, hw_inv, h_stab, hpar, hinj, hcov, horb, fun b ↦ by
      have hb := htr b; dsimp only at hb; rw [hb, hA_eq b]⟩

theorem gPrime_trace_match_core (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w w_base : QuatWeight F} {k : ℕ}
    (hw_ge : ∀ τ, 2 ≤ w.k τ) (hw3 : 3 ≤ w.k τ₀)
    (hw_wt : ∀ τ, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (𝒪 : D.QuatOrder) {K K_base : Subgroup D.QuatAdelic}
    (_hKo_b : IsOpen (K_base : Set D.QuatAdelic))
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hmax₁ : IsMaximalCompactAt D K_base (w₁.below F) φ₁)
    (isDual : Bool) {c_w : ℤ} (_hc_w : c_w = if isDual then 4 - (k : ℤ) else (k : ℤ))
    (hw_b : ∀ b : carayolCauchyIdx w τ₀,
      (if isDual then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k
       else carayolCauchyWeight w τ₀ b.1) = carayolCauchyWeight w_base τ₀ b.1)
    {g_D : IndefQuatFn D τ₀ w_base} (hg_mem : g_D ∈ IndefQuatForms D τ₀ hsplit w_base K_base)
    (hg_ne : g_D ≠ 0) {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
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
    {K₀ : Subgroup (carayolSimilAdelic D d)}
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
    {a_T a_S aT_b aS_b : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ_base.val.1 a_T a_S)
    (hK₀_split : ∀ s, ∀ M ∈ New.localIntGL (Fin 2) ((gen s).w.below F),
      carayolSplitUnitElem (gen s).w (gen s).hstar (Units.map (gen s).φ_v.symm.toMonoidHom M) ∈ K₀)
    (c_s : σ → carayolSimilAdelic D d) (e_c : σ → (New.𝔸f (cmCompositum F d))ˣ)
    (hc_fac : ∀ s, (c_s s).1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (e_c s))
    (hc_int : ∀ s, (e_c s).val ∈ New.Ô (cmCompositum F d))
    (hc_star : ∀ s, Valued.v ((e_c s).val (star (gen s).w) * (carayolLocFieldIncl d (star (gen s).w)
      (carayolLocCast (star_place_below_eq (gen s).w) (New.uniformizer ((gen s).w.below F)).1))⁻¹) ≤ 1)
    (eig : σ → ℂ)
    (ha₁T : indefQuatHeckeT D (w₁.below F) φ₁ K_base g_D = aT_b (w₁.below F) • g_D)
    (ha₁S : ∀ z, quatRightTranslate (D.diagAtPlace (w₁.below F) φ₁
      (New.uniformizer (w₁.below F)) (New.uniformizer (w₁.below F))) (g_D z) = aS_b (w₁.below F) • g_D z)
    (hgen_b : ∀ s, IsMaximalCompactAt D K_base ((gen s).w.below F) (gen s).φ_v ∧
      indefQuatHeckeT D ((gen s).w.below F) (gen s).φ_v K_base g_D = aT_b ((gen s).w.below F) • g_D ∧
      (∀ z g, g_D z (g * D.diagAtPlace ((gen s).w.below F) (gen s).φ_v
        (New.uniformizer ((gen s).w.below F)) (New.uniformizer ((gen s).w.below F))) =
        aS_b ((gen s).w.below F) • g_D z g) ∧
      (let χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ := if isDual then χ_base.val.1⁻¹ else χ_base.val.1
       let lam : ℂ := (((χ (New.locIdele (star (gen s).w) (New.uniformizer (star (gen s).w))))⁻¹ : ℂˣ) : ℂ)
       let tw_s : ℂ := ((carayolSimilScaleVal (c_s s) : ℚ) : ℂ) ^ (-∑ τ : InfinitePlace F, w.detPow τ)
       let ec : ℂ := (χ (if isDual then (e_c s)⁻¹ else e_c s) : ℂ)
       (if (gen s).isT then
         if isDual then tw_s * ec * ((lam ^ 2 * aS_b ((gen s).w.below F))⁻¹ * (lam * aT_b ((gen s).w.below F)))
         else tw_s * ec * (lam * aT_b ((gen s).w.below F))
        else
         if isDual then (tw_s * ec) ^ 2 * (lam ^ 2 * aS_b ((gen s).w.below F))⁻¹
         else (tw_s * ec) ^ 2 * (lam ^ 2 * aS_b ((gen s).w.below F))) = eig s)) :
    let χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ := if isDual then χ_base.val.1⁻¹ else χ_base.val.1
    let K' := carayolSimilProIwahoriAt w₁ φ₁ K₀
    let X := fun b : carayolCauchyIdx w τ₀ ↦
      IndefGPrimeForms D τ₀ hsplit d (carayolCauchyWeight w_base τ₀ b.1) χ K'
    ∃ Aop : Finset (List σ) → (List σ → ℂ) → ∀ b, Module.End ℂ (X b),
      ∀ (S_words : Finset (List σ)) (c_w_op : List σ → ℂ),
        ∑ L ∈ S_words, c_w_op L * (L.map eig).prod = 1 →
        ¬ IsNilpotent (Aop S_words c_w_op ⟨0, zero_mem_carayolCauchyIdx w τ₀⟩) ∧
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
                LinearMap.trace ℂ (X b) ((Aop S_words c_w_op b) ^ m) := by
  cases isDual
  · exact gPrime_trace_match_top D τ₀ hF hindef hsplit hw_ge hw3 hw_wt 𝒪 w₁ hstar₁ φ₁ hmax₁
      hw_b hg_mem hg_ne hω χ_base hn₁ hn₂ hχ_ext h_ext_ne hKo₀ hNeat₀ hK₀_v₁ hK₀_compat gen hK₀_split
      c_s e_c hc_fac hc_int hc_star eig ha₁T ha₁S hgen_b
  · exact gPrime_trace_match_dual D τ₀ hF hindef hsplit hw_ge hw3 hw_wt 𝒪 w₁ hstar₁ φ₁ hmax₁
      hw_b hg_mem hg_ne hω χ_base hn₁ hn₂ hχ_ext h_ext_ne hKo₀ hNeat₀ hK₀_v₁ hK₀_compat gen hK₀_split
      c_s e_c hc_fac hc_int hc_star eig ha₁T ha₁S hgen_b

end Lib.HilbertGalois.Carayol
