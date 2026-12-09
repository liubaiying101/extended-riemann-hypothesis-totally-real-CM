module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeKernelInv
public import Lib.HilbertGalois.Carayol.CarayolGPrimeScaleShift
public import Lib.HilbertGalois.Carayol.CarayolGPrimeUtMat
import Lib.HilbertGalois.Carayol.CarayolGPrimeCompat
import Lib.HilbertGalois.Carayol.CarayolGPrimeInv

/-!
# Concrete `G'` Integral Step Kernels, Dual Power Inversion, and Parabolic Vanishing

Provides:
1. `gPrimeSplitGen_weight_inv` and `gPrimeHeckeWeight_utShift_inv`: local dual weight inversions.
2. `gPrimeStepKernelTop` (`U_pos * P_words`), `gPrimeStepKernelDual` (`P_words_rev^∨ * U_neg`),
   and `gPrimeStepKernelDual_pow_inv`: full `m`-fold dual power inversion
   `W_{stepDual^m}(x) = W_{stepTop^m}(x⁻¹)`.
3. `gPrimeStepKernelTop_local_step` & `gPrimeStepKernelDual_local_step`: per-index scalar-shifted
   `U_t`/`U_t⁻` local matrix factorizations for `heckeWeight_pow_central_not_mem_gPrime`.
4. `gPrime_parabolic_eq_central`: `discr = 0` forces central `d₀` for parabolic vanishing.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Matrix Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField Pointwise

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SplitAndUtInv

open Classical in
private lemma splitGen_weight_inv_bool {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K' : Subgroup (carayolSimilAdelic D d))
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (c : carayolSimilAdelic D d) [Fintype (CarayolDim1Subspace (w.below F))]
    (hSinv : ∀ x, gPrimeHeckeWeight D K' (Finset.univ : Finset Unit) (fun _ ↦ 1)
      (fun _ ↦ (c ^ 2)⁻¹ * (carayolSimilS w hstar φ_v)⁻¹) x =
      gPrimeHeckeWeight D K' (Finset.univ : Finset Unit) (fun _ ↦ 1)
      (fun _ ↦ c ^ 2 * carayolSimilS w hstar φ_v) x⁻¹)
    (hTinv : ∀ x, gPrimeHeckeWeight D K' Finset.univ (fun _ : CarayolDim1Subspace (w.below F) ↦ 1)
      (fun L ↦ c⁻¹ * ((carayolSimilS w hstar φ_v)⁻¹ * carayolSimilCosetElem w hstar φ_v L)) x =
      gPrimeHeckeWeight D K' Finset.univ (fun _ : CarayolDim1Subspace (w.below F) ↦ 1)
      (fun L ↦ c * carayolSimilCosetElem w hstar φ_v L) x⁻¹)
    (b : Bool) (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D K' (condCosetFinset (C := CarayolDim1Subspace (w.below F)) b) (fun _ ↦ 1)
      (condCosetElem (fun L ↦ c⁻¹ * ((carayolSimilS w hstar φ_v)⁻¹ * carayolSimilCosetElem w hstar φ_v L))
        ((c⁻¹) ^ 2 * (carayolSimilS w hstar φ_v)⁻¹) b) x =
      gPrimeHeckeWeight D K' (condCosetFinset (C := CarayolDim1Subspace (w.below F)) b) (fun _ ↦ 1)
        (condCosetElem (fun L ↦ c * carayolSimilCosetElem w hstar φ_v L)
          (c ^ 2 * carayolSimilS w hstar φ_v) b) x⁻¹ := by
  cases b
  · simp only [condCosetFinset, condCosetElem, inv_pow]
    exact (congrArg (fun S ↦ gPrimeHeckeWeight D K' S _ _ x)
      (congrArg (@Finset.univ Unit) (Subsingleton.elim _ _))).trans
      ((hSinv x).trans (congrArg (fun S ↦ gPrimeHeckeWeight D K' S _ _ x⁻¹)
        (congrArg (@Finset.univ Unit) (Subsingleton.elim _ _))))
  · simp only [condCosetFinset, condCosetElem]
    exact (congrArg (fun S ↦ gPrimeHeckeWeight D K' S _ _ x)
      (congrArg (@Finset.univ (CarayolDim1Subspace (w.below F))) (Subsingleton.elim _ _))).trans
      ((hTinv x).trans (congrArg (fun S ↦ gPrimeHeckeWeight D K' S _ _ x⁻¹)
        (congrArg (@Finset.univ (CarayolDim1Subspace (w.below F))) (Subsingleton.elim _ _))))

open Classical in
lemma gPrimeSplitGen_weight_inv {D : QuatAlg F} {K_base K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d)) (hw₁ : w₁.below F = v₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)}
    (hK₀_compat : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧ q_u ∈ K_base)
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    (hK_max : ∀ s, IsMaximalCompactAt D K_base ((gen s).w.below F) (gen s).φ_v)
    (hK₀_split : ∀ s, ∀ M ∈ New.localIntGL (Fin 2) ((gen s).w.below F),
      carayolSplitUnitElem (gen s).w (gen s).hstar (Units.map (gen s).φ_v.symm.toMonoidHom M) ∈ K₀)
    (c_s : σ → carayolSimilAdelic D d) (hc_z : ∀ s y, y * c_s s = c_s s * y)
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))] (s : σ) (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀)
        (gPrimeSplitGenFinset gen s) (fun _ ↦ (1 : ℂ)) (gPrimeSplitGenElem true gen c_s s) x =
      gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀)
        (gPrimeSplitGenFinset gen s) (fun _ ↦ (1 : ℂ)) (gPrimeSplitGenElem false gen c_s s) x⁻¹ := by
  simpa only [gPrimeSplitGenFinset, gPrimeSplitGenElem, ite_true, Bool.false_eq_true, ↓reduceIte] using
    splitGen_weight_inv_bool (carayolSimilProIwahoriAt w₁ φ₁ K₀) (gen s).w (gen s).hstar (gen s).φ_v
      (c_s s)
      (fun x ↦ by
        rw [Finset.univ_unique]
        exact gPrimeHeckeWeight_splitS_inv (carayolSimilProIwahoriAt w₁ φ₁ K₀)
          (gen s).w (gen s).hstar (gen s).φ_v ((c_s s) ^ 2)
          (fun y ↦ by rw [sq, ← mul_assoc, hc_z s, mul_assoc, hc_z s, ← mul_assoc]) x)
      (fun x ↦ gPrimeHeckeWeight_splitT_inv w₁ φ₁ (gen s).w (gen s).hstar (hw₁ ▸ (gen s).hne_v₁)
        (gen s).φ_v (fun u hu ↦ let ⟨e_u, q_u, he, hu_eq, hq⟩ := hK₀_compat u hu
          ⟨e_u, q_u, he, hu_eq, (hK_max s).2 q_u hq⟩)
        (hK₀_split s) (c_s s) (hc_z s) x)
      (gen s).isT x

open Classical in
lemma gPrimeHeckeWeight_utShift_inv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K' : Subgroup (carayolSimilAdelic D d))
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ true))]
    (x : carayolSimilAdelic D d) :
    let c_Ut := carayolUtShift D (w₁.below F) d
    gPrimeHeckeWeight D K' Finset.univ (fun _ : DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ true) ↦ 1)
        (fun v ↦ (v.out : carayolSimilAdelic D d) * (c_Ut⁻¹ * carayolSimilUtElem w₁ φ₁ true)) x =
      gPrimeHeckeWeight D K' Finset.univ (fun _ : DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false) ↦ 1)
        (fun u ↦ (u.out : carayolSimilAdelic D d) * (c_Ut * carayolSimilUtElem w₁ φ₁ false)) x⁻¹ := by
  let c_Ut := carayolUtShift D (w₁.below F) d
  have aux : ∀ (g₂ : carayolSimilAdelic D d) (_ : g₂ = (carayolSimilUtElem w₁ φ₁ false)⁻¹)
      [Fintype (DecompQuotient K' K' g₂)],
      gPrimeHeckeWeight D K' Finset.univ (fun _ : DecompQuotient K' K' g₂ ↦ 1)
          (fun v ↦ (v.out : carayolSimilAdelic D d) * (c_Ut⁻¹ * g₂)) x =
        gPrimeHeckeWeight D K' Finset.univ (fun _ : DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false) ↦ 1)
          (fun u ↦ (u.out : carayolSimilAdelic D d) * (c_Ut * carayolSimilUtElem w₁ φ₁ false)) x⁻¹ := by
    rintro _ rfl _
    exact gPrimeHeckeWeight_heckeOp_inv K' (carayolSimilUtElem w₁ φ₁ false) c_Ut
      (fun y ↦ carayolUtShift_central D (w₁.below F) d y) x
  exact aux (carayolSimilUtElem w₁ φ₁ true) (carayolSimilUtElem_true_eq_inv w₁ φ₁)

end SplitAndUtInv

section StepKernelsAndPowInv

def gPrimeWordsKernel {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (isDual : Bool) (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d)
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) :
    Finset (Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L) ×
      ((Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L) → ℂ) ×
      ((Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L) → carayolSimilAdelic D d) :=
  let I0 := gPrimeSplitGenFinset gen
  let a0 := fun (_ : σ) (_ : _) ↦ (1 : ℂ)
  let h0 := gPrimeSplitGenElem isDual gen c_s
  (S_words.sigma fun L ↦ (wordSumKernelG' I0 a0 h0 L).1,
   fun p ↦ c_w_op p.1 * (wordSumKernelG' I0 a0 h0 p.1).2.1 p.2,
   fun p ↦ (wordSumKernelG' I0 a0 h0 p.1).2.2 p.2)

abbrev StepIdxTop' {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d)) : Type :=
  DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false) ×
    Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L

abbrev StepIdxDual' {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d)) : Type :=
  (Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L) ×
    DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ true)

/-- Top-weight integral step kernel `U_pos * P_words` (`c_Ut * g_Ut_pos` LEFT, `S_words` RIGHT). -/
def gPrimeStepKernelTop {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S) (c_s : σ → carayolSimilAdelic D d)
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d))
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) :
    Finset (StepIdxTop' gen w₁ φ₁ K') × (StepIdxTop' gen w₁ φ₁ K' → ℂ) ×
      (StepIdxTop' gen w₁ φ₁ K' → carayolSimilAdelic D d) :=
  let c_Ut := carayolUtShift D (w₁.below F) d
  let pk := gPrimeWordsKernel false gen c_s S_words c_w_op
  ((Finset.univ : Finset (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))) ×ˢ pk.1,
   fun q ↦ (1 : ℂ) * pk.2.1 q.2,
   fun q ↦ ((q.1.out : carayolSimilAdelic D d) * (c_Ut * carayolSimilUtElem w₁ φ₁ false)) * pk.2.2 q.2)

open Classical in
/-- Dual-weight reversed inverse step kernel `P_words_rev^∨ * U_neg`. -/
def gPrimeStepKernelDual {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S) (c_s : σ → carayolSimilAdelic D d)
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d))
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ true))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) :
    Finset (StepIdxDual' gen w₁ φ₁ K') × (StepIdxDual' gen w₁ φ₁ K' → ℂ) ×
      (StepIdxDual' gen w₁ φ₁ K' → carayolSimilAdelic D d) :=
  let c_Ut := carayolUtShift D (w₁.below F) d
  let pk := gPrimeWordsKernel true gen c_s (S_words.image List.reverse) (fun L ↦ c_w_op L.reverse)
  (pk.1 ×ˢ (Finset.univ : Finset (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ true))),
   fun q ↦ pk.2.1 q.1 * (1 : ℂ),
   fun q ↦ pk.2.2 q.1 * ((q.2.out : carayolSimilAdelic D d) * (c_Ut⁻¹ * carayolSimilUtElem w₁ φ₁ true)))

open Classical in
private lemma gPrimeWordsKernel_eval {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (isDual : Bool) (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d)
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (K' : Subgroup (carayolSimilAdelic D d)) (S : Finset (List σ)) (cw : List σ → ℂ)
    (y : carayolSimilAdelic D d) :
    let kd := gPrimeWordsKernel isDual gen c_s S cw
    gPrimeHeckeWeight D K' kd.1 kd.2.1 kd.2.2 y =
      ∑ L ∈ S, cw L * gPrimeHeckeWeight D K'
        (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ 1) (gPrimeSplitGenElem isDual gen c_s) L).1
        (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ 1) (gPrimeSplitGenElem isDual gen c_s) L).2.1
        (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ 1) (gPrimeSplitGenElem isDual gen c_s) L).2.2 y := by
  simp only [gPrimeWordsKernel, gPrimeHeckeWeight, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hmem : y * (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ 1)
    (gPrimeSplitGenElem isDual gen c_s) L).2.2 p ∈ K'
  · simp [hmem]
  · simp [hmem]

open Classical in
lemma gPrimeWordsKernel_inv {D : QuatAlg F} {K_base K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d)) (hw₁ : w₁.below F = v₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)}
    (hK₀_compat : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧ q_u ∈ K_base)
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    (hK_max : ∀ s, IsMaximalCompactAt D K_base ((gen s).w.below F) (gen s).φ_v)
    (hK₀_split : ∀ s, ∀ M ∈ New.localIntGL (Fin 2) ((gen s).w.below F),
      carayolSplitUnitElem (gen s).w (gen s).hstar (Units.map (gen s).φ_v.symm.toMonoidHom M) ∈ K₀)
    (c_s : σ → carayolSimilAdelic D d) (hc_z : ∀ s y, y * c_s s = c_s s * y)
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) (x : carayolSimilAdelic D d) :
    let K' := carayolSimilProIwahoriAt w₁ φ₁ K₀
    let kd := gPrimeWordsKernel true gen c_s (S_words.image List.reverse) (fun L ↦ c_w_op L.reverse)
    let kt := gPrimeWordsKernel false gen c_s S_words c_w_op
    gPrimeHeckeWeight D K' kd.1 kd.2.1 kd.2.2 x =
      gPrimeHeckeWeight D K' kt.1 kt.2.1 kt.2.2 x⁻¹ := by
  intro K' kd kt
  rw [gPrimeWordsKernel_eval true gen c_s K' (S_words.image List.reverse) (fun L ↦ c_w_op L.reverse) x,
    gPrimeWordsKernel_eval false gen c_s K' S_words c_w_op x⁻¹,
    Finset.sum_image (fun _ _ _ _ h ↦ List.reverse_injective h)]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rw [List.reverse_reverse]
  exact congrArg (c_w_op L * ·) (gPrimeHeckeWeight_word_reverse_inv K' (gPrimeSplitGenFinset gen)
    (gPrimeSplitGenElem false gen c_s) (gPrimeSplitGenElem true gen c_s)
    (fun s y ↦ gPrimeSplitGen_weight_inv w₁ hw₁ φ₁ hK₀_compat gen hK_max hK₀_split c_s hc_z s y) L x)

open Classical in
lemma gPrimeStepKernelDual_pow_inv {D : QuatAlg F} {K_base K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d)) (hw₁ : w₁.below F = v₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)}
    (hK₀_compat : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧ q_u ∈ K_base)
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    (hK_max : ∀ s, IsMaximalCompactAt D K_base ((gen s).w.below F) (gen s).φ_v)
    (hK₀_split : ∀ s, ∀ M ∈ New.localIntGL (Fin 2) ((gen s).w.below F),
      carayolSplitUnitElem (gen s).w (gen s).hstar (Units.map (gen s).φ_v.symm.toMonoidHom M) ∈ K₀)
    (c_s : σ → carayolSimilAdelic D d) (hc_z : ∀ s y, y * c_s s = c_s s * y)
    [Fintype (DecompQuotient (carayolSimilProIwahoriAt w₁ φ₁ K₀) (carayolSimilProIwahoriAt w₁ φ₁ K₀)
      (carayolSimilUtElem w₁ φ₁ false))]
    [Fintype (DecompQuotient (carayolSimilProIwahoriAt w₁ φ₁ K₀) (carayolSimilProIwahoriAt w₁ φ₁ K₀)
      (carayolSimilUtElem w₁ φ₁ true))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) (m : ℕ) (x : carayolSimilAdelic D d) :
    let K' := carayolSimilProIwahoriAt w₁ φ₁ K₀
    let stepD := gPrimeStepKernelDual gen c_s w₁ φ₁ K' S_words c_w_op
    let stepT := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op
    gPrimeHeckeWeight D K' (powKernelG' stepD.1 stepD.2.1 stepD.2.2 m).1
        (powKernelG' stepD.1 stepD.2.1 stepD.2.2 m).2.1
        (powKernelG' stepD.1 stepD.2.1 stepD.2.2 m).2.2 x =
      gPrimeHeckeWeight D K' (powKernelG' stepT.1 stepT.2.1 stepT.2.2 m).1
        (powKernelG' stepT.1 stepT.2.1 stepT.2.2 m).2.1
        (powKernelG' stepT.1 stepT.2.1 stepT.2.2 m).2.2 x⁻¹ := by
  intro K' stepD stepT
  let c_Ut := carayolUtShift D (w₁.below F) d
  let pD := gPrimeWordsKernel true gen c_s (S_words.image List.reverse) (fun L ↦ c_w_op L.reverse)
  let pT := gPrimeWordsKernel false gen c_s S_words c_w_op
  let I_uD : Finset (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ true)) := Finset.univ
  let I_uT : Finset (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false)) := Finset.univ
  let h_uD : DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ true) → carayolSimilAdelic D d :=
    fun v ↦ (v.out : carayolSimilAdelic D d) * (c_Ut⁻¹ * carayolSimilUtElem w₁ φ₁ true)
  let h_uT : DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false) → carayolSimilAdelic D d :=
    fun u ↦ (u.out : carayolSimilAdelic D d) * (c_Ut * carayolSimilUtElem w₁ φ₁ false)
  have h1 : ∀ y, gPrimeHeckeWeight D K' stepD.1 stepD.2.1 stepD.2.2 y =
      gPrimeHeckeWeight D K' stepT.1 stepT.2.1 stepT.2.2 y⁻¹ := fun y ↦
    gPrimeHeckeWeight_comp_inv K' I_uT pT.1 I_uD pD.1 (fun _ ↦ (1 : ℂ)) pT.2.1
      (fun _ ↦ (1 : ℂ)) pD.2.1 h_uT pT.2.2 h_uD pD.2.2
      (fun z ↦ gPrimeHeckeWeight_utShift_inv K' w₁ φ₁ z)
      (gPrimeWordsKernel_inv w₁ hw₁ φ₁ hK₀_compat gen hK_max hK₀_split c_s hc_z S_words c_w_op) y
  induction m generalizing x with
  | zero =>
    simp only [powKernelG', gPrimeHeckeWeight, mul_one]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    by_cases hmem : x ∈ K' <;> simp [hmem, K'.inv_mem_iff]
  | succ m ih =>
    rw [← gPrimeHeckeWeight_powRG'_eq_powG' K' stepT.1 stepT.2.1 stepT.2.2 (m + 1) x⁻¹]
    exact gPrimeHeckeWeight_comp_inv K'
      (powKernelRG' stepT.1 stepT.2.1 stepT.2.2 m).1 stepT.1
      (powKernelG' stepD.1 stepD.2.1 stepD.2.2 m).1 stepD.1
      (powKernelRG' stepT.1 stepT.2.1 stepT.2.2 m).2.1 stepT.2.1
      (powKernelG' stepD.1 stepD.2.1 stepD.2.2 m).2.1 stepD.2.1
      (powKernelRG' stepT.1 stepT.2.1 stepT.2.2 m).2.2 stepT.2.2
      (powKernelG' stepD.1 stepD.2.1 stepD.2.2 m).2.2 stepD.2.2
      (fun y ↦ (ih y).trans (gPrimeHeckeWeight_powRG'_eq_powG' K' stepT.1 stepT.2.1 stepT.2.2 m y⁻¹).symm)
      h1 x

end StepKernelsAndPowInv

end Lib.HilbertGalois.Carayol
