module

public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolGPrimeScaleShift
public import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceAux
import Lib.HilbertGalois.Carayol.CarayolGPrimeCompat
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceCore
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceStepAssemble
import Lib.HilbertGalois.Carayol.CarayolGPrimeUtIntertwine
import Lib.HilbertGalois.Carayol.CarayolLocalHeckeCosets

/-!
# Setup Bundle for `G'` Hecke/Bergman–Woods Hole Trace Transfer

Packages the common representation-theoretic setup (`heig`, `hP_action`, `hUt_op`,
`hUt_hb_of`, `hb0_of`, `hω_span`, `hfK_span`, `hfG'_K'_span`, `α_Ut ≠ 0`) shared
between the `isDual = false` and `isDual = true` branches of `gPrime_trace_match_core`.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

lemma gPrime_trace_match_setup (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w w_base : QuatWeight F}
    (𝒪 : D.QuatOrder) {K K_base : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hmax₁ : IsMaximalCompactAt D K_base (w₁.below F) φ₁)
    (isDual : Bool)
    {g_D : IndefQuatFn D τ₀ w_base} (hg_mem : g_D ∈ IndefQuatForms D τ₀ hsplit w_base K_base)
    (hg_ne : g_D ≠ 0) {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, g_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • g_D z g)
    (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (hχ_ext : ∀ a : (New.𝔸f F)ˣ,
      (if isDual then χ_base.val.1⁻¹ else χ_base.val.1)
        (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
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
    (eig : σ → ℂ)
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
    let _inst_decomp : ∀ b : Bool, Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ b)) :=
      fun b ↦ gPrimeDecompFintype w₁ φ₁ 𝒪 K₀ b hKo₀ hNeat₀
    let v₁ := w₁.below F
    let ϖ₁ := New.uniformizer v₁
    let K'_D := carayolProIwahoriAt D v₁ φ₁ K_base
    let g₁ := D.diagAtPlace v₁ φ₁ 1 ϖ₁
    let g_D'' := indefQuatRightTranslate g₁ g_D
    let M_det : ℤ := ∑ τ : InfinitePlace F, w.detPow τ
    let e_exp : ℤ := if isDual then M_det else -M_det
    let tw : σ → ℂ := fun s ↦ ((carayolSimilScaleVal (c_s s) : ℚ) : ℂ) ^ (-M_det)
    let I0 := gPrimeSplitGenFinset gen
    let a0 := gPrimeSplitGenCoeff gen tw
    let h0 := gPrimeSplitGenElem isDual gen c_s
    let g_Ut := carayolSimilUtElem w₁ φ₁ isDual
    let c_Ut := carayolUtShift D v₁ d
    let c_Ut_s := if isDual then c_Ut⁻¹ else c_Ut
    let α_Ut : ℂ := (((ringChar (New.ResField v₁) ^ 4 : ℕ) : ℚ) : ℂ) ^ (-M_det) *
      ((if isDual then (ω_D (carayolUtShiftIdeleF v₁))⁻¹ else ω_D (carayolUtShiftIdeleF v₁) : ℂˣ) : ℂ)
    (∀ (b : Bool) (s : σ), IsHeckeRightBalancedG' K' (I0 s) (fun _ ↦ (1 : ℂ))
      (gPrimeSplitGenElem b gen c_s s)) ∧
    (∀ b : Bool, IsHeckeRightBalancedG' K' Finset.univ
      (fun _ : DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ b) ↦ (1 : ℂ))
      (fun v ↦ (v.out : carayolSimilAdelic D d) *
        ((if b then c_Ut⁻¹ else c_Ut) * carayolSimilUtElem w₁ φ₁ b))) ∧
    (∀ (c₁ c₂ : ℂ) (c : (New.𝔸f F)ˣ) z g,
      (c₁ • g_D + c₂ • g_D'') z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • (c₁ • g_D + c₂ • g_D'') z g) ∧
    (∀ c₁ c₂ : ℂ, ∀ u ∈ K'_D, ∀ z g,
      (c₁ • g_D + c₂ • g_D'') z (g * u) = (c₁ • g_D + c₂ • g_D'') z g) ∧
    (∀ c₁ c₂ : ℂ, ∀ u ∈ K', ∀ z g,
      carayolSimilExtend (c₁ • g_D + c₂ • g_D'') χ z (g * u) =
        carayolSimilExtend (c₁ • g_D + c₂ • g_D'') χ z g) ∧
    (∀ (S_p : Finset (List σ)) (cw_p : List σ → ℂ),
      ∑ L ∈ S_p, cw_p L * (L.map eig).prod = 1 →
      ∀ d₁ d₂ : ℂ, gPrimeHeckeSum D τ₀ d w_base (S_p.sigma fun L ↦ (wordSumKernelG' I0 a0 h0 L).1)
        (fun p ↦ cw_p p.1 * (wordSumKernelG' I0 a0 h0 p.1).2.1 p.2)
        (fun p ↦ (wordSumKernelG' I0 a0 h0 p.1).2.2 p.2) (carayolSimilExtend (d₁ • g_D + d₂ • g_D'') χ) =
        carayolSimilExtend (d₁ • g_D + d₂ • g_D'') χ) ∧
    (∀ (f₁ : IndefQuatFn D τ₀ w_base),
      (∀ (c : (New.𝔸f F)ˣ) z g, f₁ z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f₁ z g) →
      (∀ u ∈ K'_D, ∀ z g, f₁ z (g * u) = f₁ z g) →
      (∀ u ∈ K', ∀ z g, carayolSimilExtend f₁ χ z (g * u) = carayolSimilExtend f₁ χ z g) →
      gPrimeHeckeSum D τ₀ d w_base Finset.univ
          (fun _ : DecompQuotient K' K' g_Ut ↦ ((carayolSimilScaleVal (c_Ut_s * g_Ut) : ℚ) : ℂ) ^ e_exp)
          (fun v ↦ (v.out : carayolSimilAdelic D d) * (c_Ut_s * g_Ut)) (carayolSimilExtend f₁ χ) =
        α_Ut • carayolSimilExtend ((if isDual then indefQuatHeckeUtInv D v₁ φ₁ K'_D
          else indefQuatHeckeUt D v₁ φ₁ K'_D) f₁) χ) ∧
    α_Ut ≠ 0 := by
  classical
  intro χ K' _ v₁ ϖ₁ K'_D g₁ g_D'' M_det e_exp tw I0 a0 h0 g_Ut c_Ut c_Ut_s α_Ut
  have hb0_of (b : Bool) (s : σ) : IsHeckeRightBalancedG' K' (I0 s) (fun _ ↦ (1 : ℂ))
      (gPrimeSplitGenElem b gen c_s s) := by
    rw [show (fun _ : SplitGenIdxG' gen s ↦ (1 : ℂ)) = gPrimeSplitGenCoeff gen (fun _ ↦ (1 : ℂ)) s from
      funext fun _ ↦ by dsimp only [gPrimeSplitGenCoeff]; split_ifs <;> simp]
    exact gPrime_split_right_balanced b w₁ φ₁ hK₀_compat gen hK₀_split (fun s ↦ (hgen_b s).1) c_s e_c
      hc_fac (fun _ ↦ 1) s
  have hg_K'_D : ∀ u ∈ K'_D, ∀ z g, g_D z (g * u) = g_D z g := fun u hu ↦
    hg_mem.2.1 u (carayolProIwahoriAt_le _ _ _ _ hu)
  have hg''_mem := diagAtPlace_one_varpi_mem_proIwahori_forms v₁ φ₁ hmax₁ hg_mem
  have hg''_K'_D : ∀ u ∈ K'_D, ∀ z g, g_D'' z (g * u) = g_D'' z g := hg''_mem.2.1
  have hω_gD'' (c : (New.𝔸f F)ˣ) (z : UpperHalfPlane) (g : D.QuatAdelic) :
      g_D'' z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • g_D'' z g := by
    have hcomm : g₁ * carayolQuatScalarUnit D c = carayolQuatScalarUnit D c * g₁ := Units.ext <| by
      rcases g₁.val with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [carayolQuatScalarUnit, mul_comm]
    change g_D z (g * carayolQuatScalarUnit D c * g₁) = (ω_D c : ℂ) • g_D z (g * g₁)
    rw [mul_assoc, ← hcomm, ← mul_assoc, hω c z (g * g₁)]
  have heig (s : σ) :
      gPrimeHeckeSum D τ₀ d w_base (I0 s) (a0 s) (h0 s) (carayolSimilExtend g_D χ) =
        eig s • carayolSimilExtend g_D χ ∧
      gPrimeHeckeSum D τ₀ d w_base (I0 s) (a0 s) (h0 s) (carayolSimilExtend g_D'' χ) =
        eig s • carayolSimilExtend g_D'' χ := by
    let v := (gen s).w.below F; let φ_v := (gen s).φ_v
    have hmax_k := isMaximalCompactAt_proIwahori_of_ne D (gen s).hne_v₁ φ₁ φ_v (hgen_b s).1
    have hcomm_g (x : D.QuatAdelic) (hx : ∀ w ≠ v, D.evalAt w x = 1) : x * g₁ = g₁ * x :=
      quatAdelic_ext_gPrime fun w' ↦ by
        rw [map_mul, map_mul]
        by_cases hw : w' = v
        · rw [hw, show D.evalAt v g₁ = 1 from evalAt_singleQuat_ne_gPrime (gen s).hne_v₁ _,
            mul_one, one_mul]
        · rw [hx w' hw, one_mul, mul_one]
    have hunr_s : ∀ u : (New.LocField (star (gen s).w))ˣ, Valued.v u.val = 1 →
        χ (New.locIdele (star (gen s).w) u) = 1 := fun u hu ↦ by
      cases isDual <;> [exact (gen s).hunr u hu; (dsimp only [χ]; simp [(gen s).hunr u hu])]
    have haS_ne : aS_b v ≠ 0 :=
      carayol_aS_ne_zero v φ_v hg_ne (fun z ↦ funext fun g ↦ (hgen_b s).2.2.1 z g)
    have haS_gD'' : ∀ z g, g_D'' z (g * D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)) =
        aS_b v • g_D'' z g := fun z g ↦ by
      change g_D z (g * D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v) * g₁) = aS_b v • g_D z (g * g₁)
      unfold QuatAlg.diagAtPlace
      rw [mul_assoc, hcomm_g _ (fun _ hw ↦ evalAt_singleQuat_ne_gPrime hw _), ← mul_assoc]
      exact (hgen_b s).2.2.1 z (g * g₁)
    have hT1 : indefQuatHeckeT D v φ_v K'_D g_D = aT_b v • g_D := funext fun z ↦ funext fun g ↦ by
      rw [indefQuatHeckeT_eq_sum_carayolDim1Subspace D v φ_v hmax_k g_D hg_K'_D z g,
        ← indefQuatHeckeT_eq_sum_carayolDim1Subspace D v φ_v (hgen_b s).1 g_D hg_mem.2.1 z g, (hgen_b s).2.1]
    have hT2 : indefQuatHeckeT D v φ_v K'_D g_D'' = aT_b v • g_D'' := funext fun z ↦ funext fun g ↦ by
      rw [indefQuatHeckeT_eq_sum_carayolDim1Subspace D v φ_v hmax_k g_D'' hg''_K'_D z g]
      change (∑ L : CarayolDim1Subspace v, g_D z (g * carayolCosetElem D v φ_v L.1 * g₁)) = _
      rw [Finset.sum_congr rfl fun L _ ↦ congrArg (g_D z)
        (by rw [mul_assoc, hcomm_g _ (carayolCosetElem_local_props D v φ_v L.1).1, ← mul_assoc]),
        ← indefQuatHeckeT_eq_sum_carayolDim1Subspace D v φ_v (hgen_b s).1 g_D hg_mem.2.1 z (g * g₁),
        (hgen_b s).2.1]; rfl
    exact ⟨gPrimeSplitGenSum_eigen_eq isDual gen c_s e_c hc_fac tw eig hg_K'_D hω hχ_ext s
        hmax_k hunr_s haS_ne hT1 (hgen_b s).2.2.1 (hgen_b s).2.2.2,
      gPrimeSplitGenSum_eigen_eq isDual gen c_s e_c hc_fac tw eig hg''_K'_D hω_gD'' hχ_ext s
        hmax_k hunr_s haS_ne hT2 haS_gD'' (hgen_b s).2.2.2⟩
  refine ⟨hb0_of, fun b ↦ ?_, fun c₁ c₂ c z g ↦ ?_, fun c₁ c₂ u hu z g ↦ ?_, fun c₁ c₂ u hu z g ↦ ?_,
    fun S_p cw_p hsum d₁ d₂ ↦ ?_, fun f₁ hf₁_ω hf₁_K hf₁_G ↦ ?_,
    (gPrime_utShift_op_span w₁ φ₁ hχ_ext K₀ isDual M_det g_D hω).1⟩
  · have hfac_b : (if b then c_Ut⁻¹ else c_Ut).1 =
        Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom
          (if b then (carayolUtShiftIdele v₁ d)⁻¹ else carayolUtShiftIdele v₁ d) := by
      cases b <;> [exact carayolUtShift_fac D v₁ d; (simp only [c_Ut, ↓reduceIte, Subgroup.coe_inv, map_inv]; rfl)]
    rw [show (fun v : DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ b) ↦
          (v.out : carayolSimilAdelic D d) * ((if b then c_Ut⁻¹ else c_Ut) * carayolSimilUtElem w₁ φ₁ b)) =
        (fun v ↦ (if b then c_Ut⁻¹ else c_Ut) *
          ((v.out : carayolSimilAdelic D d) * carayolSimilUtElem w₁ φ₁ b)) from
      funext fun v ↦ by rw [← mul_assoc, carayolCMIncl_central hfac_b, mul_assoc]]
    exact isHeckeRightBalancedG'_mul_central (carayolCMIncl_central hfac_b)
      (isHeckeRightBalancedG'_heckeOp D K' (carayolSimilUtElem w₁ φ₁ b))
  · dsimp only [Pi.add_apply, Pi.smul_apply]; rw [hω c z g, hω_gD'' c z g, smul_add, smul_comm c₁, smul_comm c₂]
  · dsimp only [Pi.add_apply, Pi.smul_apply]; rw [hg_K'_D u hu z g, hg''_K'_D u hu z g]
  · rw [carayolSimilExtend_linear_comb]; dsimp only [Pi.add_apply, Pi.smul_apply]
    rw [carayolSimilExtend_right_inv_proIwahori w₁ hstar₁ φ₁ hg_K'_D hω hχ_ext hK₀_compat u hu z g,
      carayolSimilExtend_right_inv_proIwahori w₁ hstar₁ φ₁ hg''_K'_D hω_gD'' hχ_ext hK₀_compat u hu z g]
  · have hfix (f : IndefGPrimeFn D τ₀ d w_base)
        (hf : ∀ L ∈ S_p, gPrimeHeckeSum D τ₀ d w_base (wordSumKernelG' I0 a0 h0 L).1
          (wordSumKernelG' I0 a0 h0 L).2.1 (wordSumKernelG' I0 a0 h0 L).2.2 f = (L.map eig).prod • f) :
        gPrimeHeckeSum D τ₀ d w_base (S_p.sigma fun L ↦ (wordSumKernelG' I0 a0 h0 L).1)
          (fun p ↦ cw_p p.1 * (wordSumKernelG' I0 a0 h0 p.1).2.1 p.2)
          (fun p ↦ (wordSumKernelG' I0 a0 h0 p.1).2.2 p.2) f = f := by
      rw [← gPrimeHeckeSum_sigma D τ₀ d w_base S_p cw_p (fun L ↦ (wordSumKernelG' I0 a0 h0 L).1)
          (fun L ↦ (wordSumKernelG' I0 a0 h0 L).2.1) (fun L ↦ (wordSumKernelG' I0 a0 h0 L).2.2),
        LinearMap.sum_apply, Finset.sum_congr rfl fun L hL ↦ by rw [LinearMap.smul_apply, hf L hL, smul_smul],
        ← Finset.sum_smul, hsum, one_smul]
    rw [carayolSimilExtend_linear_comb, map_add, map_smul, map_smul,
      hfix _ (fun L _ ↦ wordSumKernelG'_eigen_eq I0 a0 h0 eig (fun s ↦ (heig s).1) L),
      hfix _ (fun L _ ↦ wordSumKernelG'_eigen_eq I0 a0 h0 eig (fun s ↦ (heig s).2) L)]
  · rw [(gPrime_utShift_op_span w₁ φ₁ hχ_ext K₀ isDual M_det f₁ hf₁_ω).2]
    ext z g τ'; change α_Ut * gPrimeHeckeOp g_Ut K' (carayolSimilExtend f₁ χ z) g τ' = _
    rw [carayolSimilExtend_gPrimeUt_eq 𝒪 w₁ hstar₁ φ₁ hKo₀ hNeat₀ hK₀_v₁ hmax₁ hf₁_K hf₁_ω hχ_ext hf₁_G isDual z g]; rfl

end Lib.HilbertGalois.Carayol
