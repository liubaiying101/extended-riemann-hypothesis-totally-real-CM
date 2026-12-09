module

public import Lib.HilbertGalois.Carayol.CarayolBergmanWoodsHoleEllipticDual
public import Lib.HilbertGalois.Carayol.CarayolGPrimeForms
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit

/-!
# Core `G'` Quadratic Non-Nilpotence for Shifted `U_t`/`U_t⁻` Operators

Proves `gPrime_not_isNilpotent_of_ut_quad`: any endomorphism `A_full` acting on the
2-dimensional span `carayolSimilExtend (span {g_D, g_D''}) χ` as `α_Ut • U_t_D` (with
`α_Ut ≠ 0`) satisfies the quadratic recurrence `A² = (α_Ut * c_ut) A - (α_Ut² q²) I`,
hence is non-nilpotent at `carayolSimilExtend g_D χ`.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section LocalAux

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma evalAt_singleQuat_ne_gPrime {D : QuatAlg F} {v w : New.FinPlace F} (hw : w ≠ v)
    (u : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v u) = 1 :=
  Units.ext <| QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) w = 1; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) w = 0; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imJ) w = 0; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imK) w = 0; simp [hw])

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma quatAdelic_ext_gPrime {D : QuatAlg F} {x y : D.QuatAdelic}
    (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y :=
  Units.ext <| QuaternionAlgebra.ext
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w))

omit [Algebra F New.Ω] in
lemma restrict_pow_val_gPrime {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Submodule ℂ V} (T : Module.End ℂ V) (hS : ∀ v ∈ S, T v ∈ S) (n : ℕ) (x : S) :
    ((T.restrict hS ^ n) x).1 = (T ^ n) x.1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ', ih]

lemma carayolSimilExtend_linear_comb {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {w_base : QuatWeight F}
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) (a b : ℂ) (f₁ f₂ : IndefQuatFn D τ₀ w_base) :
    carayolSimilExtend (a • f₁ + b • f₂) χ =
      a • carayolSimilExtend f₁ χ + b • carayolSimilExtend f₂ χ := by
  ext z g τ'; dsimp only [carayolSimilExtend, Pi.add_apply, Pi.smul_apply]
  rw [smul_add, smul_comm _ a, smul_comm _ b]

lemma gPrime_ut_span_step {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} {d : ℕ} {w_base : QuatWeight F} {K_base : Subgroup D.QuatAdelic}
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hmax₁ : IsMaximalCompactAt D K_base (w₁.below F) φ₁)
    {g_D : IndefQuatFn D τ₀ w_base} (hg_mem : g_D ∈ IndefQuatForms D τ₀ hsplit w_base K_base)
    (hg_ne : g_D ≠ 0) {aT₁ aS₁ : ℂ}
    (ha₁T : indefQuatHeckeT D (w₁.below F) φ₁ K_base g_D = aT₁ • g_D)
    (ha₁S : ∀ z, quatRightTranslate (D.diagAtPlace (w₁.below F) φ₁
        (New.uniformizer (w₁.below F)) (New.uniformizer (w₁.below F))) (g_D z) = aS₁ • g_D z)
    (isDual : Bool) (c₁ c₂ : ℂ) :
    let v₁ := w₁.below F
    let ϖ := New.uniformizer v₁
    let K'_D := carayolProIwahoriAt D v₁ φ₁ K_base
    let g_D'' := indefQuatRightTranslate (D.diagAtPlace v₁ φ₁ 1 ϖ) g_D
    let U_t_D := if isDual
      then indefQuatHeckeUtInv D v₁ φ₁ K'_D (V := IndefWeightSpace F τ₀ w_base)
      else indefQuatHeckeUt D v₁ φ₁ K'_D (V := IndefWeightSpace F τ₀ w_base)
    ∃ d₁ d₂ : ℂ, U_t_D (c₁ • g_D + c₂ • g_D'') = d₁ • g_D + d₂ • g_D'' := by
  let v₁ := w₁.below F; let ϖ := New.uniformizer v₁
  let K'_D := carayolProIwahoriAt D v₁ φ₁ K_base
  let g₁ := D.diagAtPlace v₁ φ₁ 1 ϖ
  let g_D'' := indefQuatRightTranslate g₁ g_D
  let U₁_D := if isDual
    then indefQuatHeckeOp g₁ K'_D (V := IndefWeightSpace F τ₀ w_base)
    else indefQuatHeckeT D v₁ φ₁ K'_D (V := IndefWeightSpace F τ₀ w_base)
  let U_t_D := if isDual
    then indefQuatHeckeUtInv D v₁ φ₁ K'_D (V := IndefWeightSpace F τ₀ w_base)
    else indefQuatHeckeUt D v₁ φ₁ K'_D (V := IndefWeightSpace F τ₀ w_base)
  have hg_K' : ∀ u ∈ K'_D, ∀ z g, g_D z (g * u) = g_D z g := fun u hu ↦
    hg_mem.2.1 u (carayolProIwahoriAt_le _ _ _ _ hu)
  have hg''_mem := diagAtPlace_one_varpi_mem_proIwahori_forms v₁ φ₁ hmax₁ hg_mem
  have hg''_K' : ∀ u ∈ K'_D, ∀ z g, g_D'' z (g * u) = g_D'' z g := hg''_mem.2.1
  have haS_ne : aS₁ ≠ 0 := carayol_aS_ne_zero v₁ φ₁ hg_ne ha₁S
  have hS_inj : Function.Injective (quatSphericalS D v₁ φ₁ (V := IndefWeightSpace F τ₀ w_base)) :=
    fun x y hxy ↦ funext fun z ↦ funext fun g ↦ by
      simpa [quatSphericalS, quatRightTranslate, mul_assoc, ϖ] using
        congrFun (congrArg (fun φ ↦ φ z) hxy) (g * (D.diagAtPlace v₁ φ₁ ϖ ϖ)⁻¹)
  have hS_gD'' : quatSphericalS D v₁ φ₁ g_D'' = aS₁ • g_D'' := funext fun z ↦ funext fun g ↦ by
    change g_D z (g * D.diagAtPlace v₁ φ₁ ϖ ϖ * g₁) = aS₁ • g_D z (g * g₁)
    rw [mul_assoc, (diagAtPlace_diag_comm D v₁ φ₁ ϖ _).eq, ← mul_assoc]
    exact congrFun (ha₁S z) _
  have hS_span {e₁ e₂ : ℂ} :
      quatSphericalS D v₁ φ₁ (e₁ • g_D + e₂ • g_D'') = aS₁ • (e₁ • g_D + e₂ • g_D'') := by
    rw [map_add, map_smul, map_smul, show quatSphericalS D v₁ φ₁ g_D = aS₁ • g_D from funext fun z ↦ ha₁S z,
      hS_gD'']
    module
  have hU1_sq : ∃ d₁ d₂ : ℂ, U₁_D (U₁_D (c₁ • g_D + c₂ • g_D'')) = d₁ • g_D + d₂ • g_D'' := by
    cases isDual
    · obtain ⟨h1, h2, _⟩ := carayol_not_isNilpotent_ut_comp v₁ φ₁ hmax₁ hg_mem hg_ne ha₁T ha₁S
      have hU1_f : U₁_D (c₁ • g_D + c₂ • g_D'') =
          (c₁ * aT₁ + c₂ * ((v₁.q : ℂ) * aS₁)) • g_D - c₁ • g_D'' := by
        dsimp only [U₁_D, K'_D, g_D'']; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [map_add, map_smul, map_smul, h1, h2]; module
      refine ⟨(c₁ * aT₁ + c₂ * ((v₁.q : ℂ) * aS₁)) * aT₁ - c₁ * ((v₁.q : ℂ) * aS₁),
        -(c₁ * aT₁ + c₂ * ((v₁.q : ℂ) * aS₁)), ?_⟩
      rw [hU1_f]; dsimp only [U₁_D, K'_D, g_D'']; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [map_sub, map_smul, map_smul, h1, h2]; module
    · obtain ⟨h1, h2, _⟩ := carayol_not_isNilpotent_utInv_comp v₁ φ₁ hmax₁ hg_mem hg_ne ha₁T ha₁S
      have hU1_f : U₁_D (c₁ • g_D + c₂ • g_D'') =
          (-(c₂ * aS₁)) • g_D + (c₁ * (v₁.q : ℂ) + c₂ * aT₁) • g_D'' := by
        dsimp only [U₁_D, K'_D, g_D'', g₁]; simp only [↓reduceIte]
        rw [map_add, map_smul, map_smul, h1, h2]; module
      refine ⟨-(c₁ * (v₁.q : ℂ) * aS₁ + c₂ * aT₁ * aS₁),
        c₁ * (v₁.q : ℂ) * aT₁ + c₂ * (aT₁ * aT₁ - (v₁.q : ℂ) * aS₁), ?_⟩
      rw [hU1_f]; dsimp only [U₁_D, K'_D, g_D'', g₁]; simp only [↓reduceIte]
      rw [map_add, map_smul, map_smul, h1, h2]; module
  obtain ⟨d₁', d₂', hU2_span⟩ := hU1_sq
  have hfK : ∀ u ∈ K'_D, ∀ z g, (c₁ • g_D + c₂ • g_D'') z (g * u) = (c₁ • g_D + c₂ • g_D'') z g :=
    fun u hu z g ↦ by dsimp only [Pi.add_apply, Pi.smul_apply]; rw [hg_K' u hu z g, hg''_K' u hu z g]
  have hUt_eq : U_t_D (c₁ • g_D + c₂ • g_D'') = aS₁⁻¹ • U₁_D (U₁_D (c₁ • g_D + c₂ • g_D'')) := hS_inj <| by
    have hrel : quatSphericalS D v₁ φ₁ (U_t_D (c₁ • g_D + c₂ • g_D'')) =
        U₁_D (U₁_D (c₁ • g_D + c₂ • g_D'')) := by
      cases isDual
      · exact (carayol_not_isNilpotent_ut_comp v₁ φ₁ hmax₁ hg_mem hg_ne ha₁T ha₁S).2.2.1 _ hfK
      · exact (carayol_not_isNilpotent_utInv_comp v₁ φ₁ hmax₁ hg_mem hg_ne ha₁T ha₁S).2.2.1 _ hfK
    rw [hrel, map_smul, hU2_span, hS_span, ← hU2_span, smul_smul, inv_mul_cancel₀ haS_ne, one_smul]
  exact ⟨aS₁⁻¹ * d₁', aS₁⁻¹ * d₂', by rw [hUt_eq, hU2_span, smul_add, smul_smul, smul_smul]⟩

lemma gPrime_not_isNilpotent_of_ut_quad {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w_base : QuatWeight F} {K_base : Subgroup D.QuatAdelic}
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hmax₁ : IsMaximalCompactAt D K_base (w₁.below F) φ₁)
    {g_D : IndefQuatFn D τ₀ w_base} (hg_mem : g_D ∈ IndefQuatForms D τ₀ hsplit w_base K_base)
    (hg_ne : g_D ≠ 0) {aT₁ aS₁ : ℂ}
    (ha₁T : indefQuatHeckeT D (w₁.below F) φ₁ K_base g_D = aT₁ • g_D)
    (ha₁S : ∀ z, quatRightTranslate (D.diagAtPlace (w₁.below F) φ₁
        (New.uniformizer (w₁.below F)) (New.uniformizer (w₁.below F))) (g_D z) = aS₁ • g_D z)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (h_ext_ne : carayolSimilExtend g_D χ ≠ 0)
    (isDual : Bool) (A_full : Module.End ℂ (IndefGPrimeFn D τ₀ d w_base))
    (α_Ut : ℂ) (hα : α_Ut ≠ 0)
    (hA_span : ∀ c₁ c₂ : ℂ,
      A_full (carayolSimilExtend (c₁ • g_D + c₂ •
        indefQuatRightTranslate (D.diagAtPlace (w₁.below F) φ₁ 1 (New.uniformizer (w₁.below F))) g_D) χ) =
      α_Ut • carayolSimilExtend ((if isDual
        then indefQuatHeckeUtInv D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_base)
        else indefQuatHeckeUt D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_base))
        (c₁ • g_D + c₂ • indefQuatRightTranslate (D.diagAtPlace (w₁.below F) φ₁ 1
          (New.uniformizer (w₁.below F))) g_D)) χ) :
    ∀ m : ℕ, (A_full ^ m) (carayolSimilExtend g_D χ) ≠ 0 := by
  let v₁ := w₁.below F; let ϖ := New.uniformizer v₁
  let K'_D := carayolProIwahoriAt D v₁ φ₁ K_base
  let g₁ := D.diagAtPlace v₁ φ₁ 1 ϖ
  let g_D'' := indefQuatRightTranslate g₁ g_D
  let U₁_D := if isDual
    then indefQuatHeckeOp g₁ K'_D (V := IndefWeightSpace F τ₀ w_base)
    else indefQuatHeckeT D v₁ φ₁ K'_D (V := IndefWeightSpace F τ₀ w_base)
  let U_t_D := if isDual
    then indefQuatHeckeUtInv D v₁ φ₁ K'_D (V := IndefWeightSpace F τ₀ w_base)
    else indefQuatHeckeUt D v₁ φ₁ K'_D (V := IndefWeightSpace F τ₀ w_base)
  have hg_K' : ∀ u ∈ K'_D, ∀ z g, g_D z (g * u) = g_D z g := fun u hu ↦
    hg_mem.2.1 u (carayolProIwahoriAt_le _ _ _ _ hu)
  have hg''_mem := diagAtPlace_one_varpi_mem_proIwahori_forms v₁ φ₁ hmax₁ hg_mem
  have hg''_K' : ∀ u ∈ K'_D, ∀ z g, g_D'' z (g * u) = g_D'' z g := hg''_mem.2.1
  have haS_ne : aS₁ ≠ 0 := carayol_aS_ne_zero v₁ φ₁ hg_ne ha₁S
  have hS_inj : Function.Injective (quatSphericalS D v₁ φ₁ (V := IndefWeightSpace F τ₀ w_base)) :=
    fun x y hxy ↦ funext fun z ↦ funext fun g ↦ by
      simpa [quatSphericalS, quatRightTranslate, mul_assoc, ϖ] using
        congrFun (congrArg (fun φ ↦ φ z) hxy) (g * (D.diagAtPlace v₁ φ₁ ϖ ϖ)⁻¹)
  have hS_gD'' : quatSphericalS D v₁ φ₁ g_D'' = aS₁ • g_D'' := funext fun z ↦ funext fun g ↦ by
    change g_D z (g * D.diagAtPlace v₁ φ₁ ϖ ϖ * g₁) = aS₁ • g_D z (g * g₁)
    rw [mul_assoc, (diagAtPlace_diag_comm D v₁ φ₁ ϖ _).eq, ← mul_assoc]
    exact congrFun (ha₁S z) _
  have hS_span {c₁ c₂ : ℂ} :
      quatSphericalS D v₁ φ₁ (c₁ • g_D + c₂ • g_D'') = aS₁ • (c₁ • g_D + c₂ • g_D'') := by
    rw [map_add, map_smul, map_smul, show quatSphericalS D v₁ φ₁ g_D = aS₁ • g_D from funext fun z ↦ ha₁S z,
      hS_gD'']
    module
  have hUt_rel (f : IndefQuatFn D τ₀ w_base) (hfK : ∀ u ∈ K'_D, ∀ z g, f z (g * u) = f z g) :
      quatSphericalS D v₁ φ₁ (U_t_D f) = U₁_D (U₁_D f) := by
    cases isDual
    · exact (carayol_not_isNilpotent_ut_comp v₁ φ₁ hmax₁ hg_mem hg_ne ha₁T ha₁S).2.2.1 f hfK
    · exact (carayol_not_isNilpotent_utInv_comp v₁ φ₁ hmax₁ hg_mem hg_ne ha₁T ha₁S).2.2.1 f hfK
  have hU1_quad (c₁ c₂ : ℂ) :
      ∃ d₁ d₂ : ℂ, U₁_D (U₁_D (c₁ • g_D + c₂ • g_D'')) = d₁ • g_D + d₂ • g_D'' ∧
        U₁_D (U₁_D (c₁ • g_D + c₂ • g_D'')) =
          aT₁ • U₁_D (c₁ • g_D + c₂ • g_D'') - ((v₁.q : ℂ) * aS₁) • (c₁ • g_D + c₂ • g_D'') := by
    cases isDual
    · obtain ⟨h1, h2, _⟩ := carayol_not_isNilpotent_ut_comp v₁ φ₁ hmax₁ hg_mem hg_ne ha₁T ha₁S
      have hU1_f : U₁_D (c₁ • g_D + c₂ • g_D'') =
          (c₁ * aT₁ + c₂ * ((v₁.q : ℂ) * aS₁)) • g_D - c₁ • g_D'' := by
        dsimp only [U₁_D, K'_D, g_D'']; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [map_add, map_smul, map_smul, h1, h2]; module
      refine ⟨(c₁ * aT₁ + c₂ * ((v₁.q : ℂ) * aS₁)) * aT₁ - c₁ * ((v₁.q : ℂ) * aS₁),
        -(c₁ * aT₁ + c₂ * ((v₁.q : ℂ) * aS₁)), ?_, ?_⟩ <;>
        · rw [hU1_f]; dsimp only [U₁_D, K'_D, g_D'']; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [map_sub, map_smul, map_smul, h1, h2]; module
    · obtain ⟨h1, h2, _⟩ := carayol_not_isNilpotent_utInv_comp v₁ φ₁ hmax₁ hg_mem hg_ne ha₁T ha₁S
      have hU1_f : U₁_D (c₁ • g_D + c₂ • g_D'') =
          (-(c₂ * aS₁)) • g_D + (c₁ * (v₁.q : ℂ) + c₂ * aT₁) • g_D'' := by
        dsimp only [U₁_D, K'_D, g_D'', g₁]; simp only [↓reduceIte]
        rw [map_add, map_smul, map_smul, h1, h2]; module
      refine ⟨-(c₁ * (v₁.q : ℂ) * aS₁ + c₂ * aT₁ * aS₁),
        c₁ * (v₁.q : ℂ) * aT₁ + c₂ * (aT₁ * aT₁ - (v₁.q : ℂ) * aS₁), ?_, ?_⟩ <;>
        · rw [hU1_f]; dsimp only [U₁_D, K'_D, g_D'', g₁]; simp only [↓reduceIte]
          rw [map_add, map_smul, map_smul, h1, h2]; module
  let c_ut : ℂ := aS₁⁻¹ * (aT₁ ^ 2 - 2 * (v₁.q : ℂ) * aS₁)
  have hUt_step (c₁ c₂ : ℂ) : ∃ d₁ d₂ : ℂ,
      U_t_D (c₁ • g_D + c₂ • g_D'') = d₁ • g_D + d₂ • g_D'' ∧
      U_t_D (U_t_D (c₁ • g_D + c₂ • g_D'')) =
        c_ut • U_t_D (c₁ • g_D + c₂ • g_D'') - ((v₁.q : ℂ) ^ 2) • (c₁ • g_D + c₂ • g_D'') := by
    let f := c₁ • g_D + c₂ • g_D''
    have hfK : ∀ u ∈ K'_D, ∀ z g, f z (g * u) = f z g := fun u hu z g ↦ by
      dsimp only [f, Pi.add_apply, Pi.smul_apply]; rw [hg_K' u hu z g, hg''_K' u hu z g]
    obtain ⟨d₁', d₂', hU2_span, hU2_eq⟩ := hU1_quad c₁ c₂
    have hUt_eq : U_t_D f = aS₁⁻¹ • U₁_D (U₁_D f) := hS_inj <| by
      rw [hUt_rel f hfK, map_smul, hU2_span, hS_span, ← hU2_span, smul_smul,
        inv_mul_cancel₀ haS_ne, one_smul]
    refine ⟨aS₁⁻¹ * d₁', aS₁⁻¹ * d₂', by rw [hUt_eq, hU2_span, smul_add, smul_smul, smul_smul], ?_⟩
    have hf2K : ∀ u ∈ K'_D, ∀ z g, U_t_D f z (g * u) = U_t_D f z g := fun u hu z g ↦ by
      rw [hUt_eq, hU2_span]; dsimp only [Pi.add_apply, Pi.smul_apply]
      rw [hg_K' u hu z g, hg''_K' u hu z g]
    have hU2_Ut : U_t_D (U_t_D f) = aS₁⁻¹ • U₁_D (U₁_D (U_t_D f)) := by
      obtain ⟨e₁, e₂, h_sp, _⟩ := hU1_quad (aS₁⁻¹ * d₁') (aS₁⁻¹ * d₂')
      have h_sp' : U₁_D (U₁_D (U_t_D f)) = e₁ • g_D + e₂ • g_D'' := by
        rwa [hUt_eq, hU2_span, smul_add, smul_smul, smul_smul]
      exact hS_inj <| by
        rw [hUt_rel _ hf2K, map_smul, h_sp', hS_span, ← h_sp', smul_smul,
          inv_mul_cancel₀ haS_ne, one_smul]
    have h_u2_u1 : U₁_D (U₁_D (U₁_D f)) = aT₁ • U₁_D (U₁_D f) - ((v₁.q : ℂ) * aS₁) • U₁_D f := by
      simpa only [map_sub, map_smul] using congrArg U₁_D hU2_eq
    have h_u4 : U₁_D (U₁_D (U₁_D (U₁_D f))) =
        (aT₁ ^ 2 - 2 * (v₁.q : ℂ) * aS₁) • U₁_D (U₁_D f) - (((v₁.q : ℂ) * aS₁) ^ 2) • f := by
      have h_aTU : aT₁ • U₁_D f = U₁_D (U₁_D f) + ((v₁.q : ℂ) * aS₁) • f := by rw [hU2_eq]; module
      calc U₁_D (U₁_D (U₁_D (U₁_D f)))
          = aT₁ • U₁_D (U₁_D (U₁_D f)) - ((v₁.q : ℂ) * aS₁) • U₁_D (U₁_D f) := by
              simpa only [map_sub, map_smul] using congrArg U₁_D h_u2_u1
        _ = aT₁ • (aT₁ • U₁_D (U₁_D f) - ((v₁.q : ℂ) * aS₁) • U₁_D f) -
              ((v₁.q : ℂ) * aS₁) • U₁_D (U₁_D f) := by rw [h_u2_u1]
        _ = (aT₁ ^ 2 - (v₁.q : ℂ) * aS₁) • U₁_D (U₁_D f) -
              ((v₁.q : ℂ) * aS₁) • (aT₁ • U₁_D f) := by module
        _ = (aT₁ ^ 2 - 2 * (v₁.q : ℂ) * aS₁) • U₁_D (U₁_D f) -
              (((v₁.q : ℂ) * aS₁) ^ 2) • f := by rw [h_aTU]; module
    rw [hU2_Ut, hUt_eq, map_smul, map_smul, h_u4, smul_sub, smul_sub,
      smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2
    · dsimp only [c_ut]; ring
    · field_simp [haS_ne]
  have hExt_lin := carayolSimilExtend_linear_comb (D := D) (τ₀ := τ₀) (w_base := w_base) χ
  have hExt_sub (a b : ℂ) (f₁ f₂ : IndefQuatFn D τ₀ w_base) :
      carayolSimilExtend (a • f₁ - b • f₂) χ =
        a • carayolSimilExtend f₁ χ - b • carayolSimilExtend f₂ χ := by
    ext z g τ'; dsimp only [carayolSimilExtend, Pi.sub_apply, Pi.smul_apply]
    rw [smul_sub, smul_comm _ a, smul_comm _ b]
  have hpow_span (m : ℕ) : ∃ c₁ c₂ : ℂ,
      (A_full ^ m) (carayolSimilExtend g_D χ) = carayolSimilExtend (c₁ • g_D + c₂ • g_D'') χ ∧
      (A_full ^ (m + 2)) (carayolSimilExtend g_D χ) =
        (α_Ut * c_ut) • (A_full ^ (m + 1)) (carayolSimilExtend g_D χ) -
          (α_Ut ^ 2 * (v₁.q : ℂ) ^ 2) • (A_full ^ m) (carayolSimilExtend g_D χ) := by
    have hgen (n : ℕ) : ∃ c₁ c₂ : ℂ,
        (A_full ^ n) (carayolSimilExtend g_D χ) = carayolSimilExtend (c₁ • g_D + c₂ • g_D'') χ := by
      induction n with
      | zero => exact ⟨1, 0, by simp⟩
      | succ n ih =>
        obtain ⟨c₁, c₂, hn⟩ := ih
        obtain ⟨d₁, d₂, hd, _⟩ := hUt_step c₁ c₂
        refine ⟨α_Ut * d₁, α_Ut * d₂, ?_⟩
        rw [pow_succ', mul_apply_eq_comp, hn, hA_span, hd, hExt_lin, hExt_lin, smul_add,
          smul_smul, smul_smul]
    obtain ⟨c₁, c₂, hm⟩ := hgen m
    obtain ⟨d₁, d₂, hd, hquad⟩ := hUt_step c₁ c₂
    refine ⟨c₁, c₂, hm, ?_⟩
    have hm1 : (A_full ^ (m + 1)) (carayolSimilExtend g_D χ) =
        α_Ut • carayolSimilExtend (U_t_D (c₁ • g_D + c₂ • g_D'')) χ := by
      rw [pow_succ', mul_apply_eq_comp, hm, hA_span]
    have hm2 : (A_full ^ (m + 2)) (carayolSimilExtend g_D χ) =
        (α_Ut ^ 2) • carayolSimilExtend (U_t_D (U_t_D (c₁ • g_D + c₂ • g_D''))) χ := by
      rw [pow_succ', mul_apply_eq_comp, hm1, map_smul, hd, hA_span, ← hd, smul_smul, ← sq]
    rw [hm2, hquad, hExt_sub, smul_sub, smul_smul, smul_smul, hm1, smul_smul, hm]
    congr 2; ring
  intro m hm0
  induction m with
  | zero => exact h_ext_ne (by simpa using hm0)
  | succ m ih =>
    apply ih
    have hm2 : (A_full ^ (m + 2)) (carayolSimilExtend g_D χ) = 0 := by
      rw [pow_succ', mul_apply_eq_comp, hm0, map_zero]
    obtain ⟨_, _, _, hquad⟩ := hpow_span m
    rw [hm2, hm0, smul_zero, zero_sub] at hquad
    have hq_ne : α_Ut ^ 2 * ((v₁.q : ℂ) ^ 2) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hα)
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (zero_lt_one.trans v₁.one_lt_q).ne'))
    exact (smul_eq_zero.mp (neg_eq_zero.mp hquad.symm)).resolve_left hq_ne

end LocalAux

end Lib.HilbertGalois.Carayol