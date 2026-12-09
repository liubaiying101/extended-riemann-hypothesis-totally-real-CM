module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeStepInv
import Lib.HilbertGalois.Carayol.CarayolGPrimeStepLoc
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceMatchAux

/-!
# Step Auxiliary Lemmas for `G'` Elliptic Trace Match

Provides `powKernelRG'` positivity helpers, `powKernelG'_fst_snd2_congr`, integral order membership
of `h_b`, and parabolic vanishing (`discr = 0 → ∉ K'`) for `I_pk, h_pk`.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

lemma powKernelRG'_pos_zero_or_one {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {ι : Type} (I : Finset ι) (a : ι → ℂ)
    (h : ι → carayolSimilAdelic D d) (h01 : ∀ i ∈ I, a i = 0 ∨ a i = 1) :
    ∀ (m : ℕ) (p : PowIdxRG' ι m), p ∈ (powKernelRG' I a h m).1 →
      (powKernelRG' I a h m).2.1 p = 0 ∨ (powKernelRG' I a h m).2.1 p = 1
  | 0, (), _ => Or.inr rfl
  | m + 1, (p, i), hp => by
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    rcases powKernelRG'_pos_zero_or_one I a h h01 m p hp1 with h₁ | h₁ <;>
      rcases h01 i hp2 with h₂ | h₂ <;> simp [powKernelRG', h₁, h₂]

lemma powKernelRG'_pos_of_ne_zero {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {ι : Type} (I : Finset ι) (a₁ a₂ : ι → ℂ)
    (h : ι → carayolSimilAdelic D d) (ha : ∀ i ∈ I, a₁ i ≠ 0 → a₂ i = 1) :
    ∀ (m : ℕ) (p : PowIdxRG' ι m), p ∈ (powKernelRG' I a₁ h m).1 →
      (powKernelRG' I a₁ h m).2.1 p ≠ 0 → (powKernelRG' I a₂ h m).2.1 p = 1
  | 0, (), _, _ => rfl
  | m + 1, (p, i), hp, hne => by
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    dsimp only [powKernelRG'] at hne ⊢
    rw [powKernelRG'_pos_of_ne_zero I a₁ a₂ h ha m p hp1 (left_ne_zero_of_mul hne),
      ha i hp2 (right_ne_zero_of_mul hne), one_mul]

lemma powKernelRG'_fst_snd2_congr {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {ι : Type} (I₁ I₂ : Finset ι) (a₁ a₂ : ι → ℂ)
    (h₁ h₂ : ι → carayolSimilAdelic D d) (hI : I₁ = I₂) (hh : h₁ = h₂) :
    ∀ m : ℕ, (powKernelRG' I₁ a₁ h₁ m).1 = (powKernelRG' I₂ a₂ h₂ m).1 ∧
      (powKernelRG' I₁ a₁ h₁ m).2.2 = (powKernelRG' I₂ a₂ h₂ m).2.2 := by
  subst hI; subst hh
  intro m; induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    refine ⟨congrArg (· ×ˢ I₁) ih.1, funext fun p ↦ ?_⟩
    dsimp only [powKernelRG']; rw [ih.2]

lemma powKernelG'_fst_snd2_congr {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {ι : Type} (I₁ I₂ : Finset ι) (a₁ a₂ : ι → ℂ)
    (h₁ h₂ : ι → carayolSimilAdelic D d) (hI : I₁ = I₂) (hh : h₁ = h₂) :
    ∀ m : ℕ, (powKernelG' I₁ a₁ h₁ m).1 = (powKernelG' I₂ a₂ h₂ m).1 ∧
      (powKernelG' I₁ a₁ h₁ m).2.2 = (powKernelG' I₂ a₂ h₂ m).2.2 := by
  subst hI; subst hh
  intro m; induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    refine ⟨congrArg (I₁ ×ˢ ·) ih.1, funext fun p ↦ ?_⟩
    dsimp only [powKernelG']; rw [ih.2]

def gPrimeBaseFinset {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d))
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S) (c_s : σ → carayolSimilAdelic D d)
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) (m' : ℕ) :
    Finset (PowIdxRG' (StepIdxTop' gen w₁ φ₁ K') m' ×
      DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false)) :=
  let stepT := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op
  (powKernelRG' stepT.1 stepT.2.1 stepT.2.2 m').1 ×ˢ Finset.univ

def gPrimeBaseA {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d))
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S) (c_s : σ → carayolSimilAdelic D d)
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) (m' : ℕ) :
    PowIdxRG' (StepIdxTop' gen w₁ φ₁ K') m' ×
      DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false) → ℂ := fun r ↦
  let stepT := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op
  (powKernelRG' stepT.1 stepT.2.1 stepT.2.2 m').2.1 r.1

def gPrimeBaseH {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d))
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S) (c_s : σ → carayolSimilAdelic D d)
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) (m' : ℕ) :
    PowIdxRG' (StepIdxTop' gen w₁ φ₁ K') m' ×
      DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false) → carayolSimilAdelic D d := fun r ↦
  let stepT := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op
  (powKernelRG' stepT.1 stepT.2.1 stepT.2.2 m').2.2 r.1 *
    ((r.2.out : carayolSimilAdelic D d) *
      (carayolUtShift D (w₁.below F) d * carayolSimilUtElem w₁ φ₁ false))

lemma powKernelRG'_ne_zero_iff_ite {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {ι : Type} (I : Finset ι) (a a_pos : ι → ℂ)
    (h : ι → carayolSimilAdelic D d) (ha : ∀ i, a_pos i = if a i ≠ 0 then (1 : ℂ) else 0) :
    ∀ (m : ℕ) (p : PowIdxRG' ι m),
      (powKernelRG' I a_pos h m).2.1 p = if (powKernelRG' I a h m).2.1 p ≠ 0 then 1 else 0
  | 0, () => by simp [powKernelRG']
  | m + 1, (p, i) => by
    dsimp only [powKernelRG']
    rw [powKernelRG'_ne_zero_iff_ite I a a_pos h ha m p, ha i]
    by_cases hp : (powKernelRG' I a h m).2.1 p = 0 <;> by_cases hi : a i = 0 <;> simp [hp, hi]

lemma gPrime_I_pk_factor_gen {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d))
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S) (c_s : σ → carayolSimilAdelic D d)
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (instL : ∀ L : List σ, Fintype (WordIdxG' (SplitGenIdxG' gen) L))
    (S_words : Finset (List σ)) (c_w1 c_w2 : List σ → ℂ) (m' : ℕ) (x : carayolSimilAdelic D d) :
    let step2 := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w2
    let pk2 := powKernelG' step2.1 step2.2.1 step2.2.2 (m' + 1)
    gPrimeHeckeWeight D K'
        (gPrimeBaseFinset w₁ φ₁ K' gen c_s S_words c_w1 m' ×ˢ
          (S_words.sigma fun L ↦ @Finset.univ _ (instL L)))
        (fun q ↦ gPrimeBaseA w₁ φ₁ K' gen c_s S_words c_w2 m' q.1 * c_w2 q.2.1)
        (fun q ↦ gPrimeBaseH w₁ φ₁ K' gen c_s S_words c_w1 m' q.1 *
          (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
            (gPrimeSplitGenElem false gen c_s) q.2.1).2.2 q.2.2) x =
      gPrimeHeckeWeight D K' pk2.1 pk2.2.1 pk2.2.2 x := by
  classical
  intro step2 pk2
  let step1 := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w1
  have hfac := gPrime_stepTop_factor_I_pk w₁ φ₁ gen c_s K' S_words c_w2 m' x
  obtain ⟨h_fst, h_snd⟩ := powKernelRG'_fst_snd2_congr step1.1 step2.1 step1.2.1 step2.2.1
    step1.2.2 step2.2.2 rfl rfl m'
  have hS_univ : (S_words.sigma fun L ↦ @Finset.univ _ (instL L)) =
      (S_words.sigma fun L ↦ @Finset.univ (WordIdxG' (SplitGenIdxG' gen) L) (Fintype.ofFinite _)) :=
    Finset.ext fun p ↦ by simp only [Finset.mem_sigma, Finset.mem_univ]
  have hI_eq : gPrimeBaseFinset w₁ φ₁ K' gen c_s S_words c_w1 m' ×ˢ
        (S_words.sigma fun L ↦ @Finset.univ _ (instL L)) =
      ((powKernelRG' step2.1 step2.2.1 step2.2.2 m').1 ×ˢ
        (Finset.univ : Finset (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false)))) ×ˢ
        (S_words.sigma fun L ↦ @Finset.univ (WordIdxG' (SplitGenIdxG' gen) L)
          (Fintype.ofFinite _)) := by
    dsimp only [gPrimeBaseFinset]; rw [h_fst, hS_univ]
  have ha_eq : (fun q : (PowIdxRG' (StepIdxTop' gen w₁ φ₁ K') m' ×
      DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false)) ×
      Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L ↦
      gPrimeBaseA w₁ φ₁ K' gen c_s S_words c_w2 m' q.1 * c_w2 q.2.1) =
      (fun q ↦ (powKernelRG' step2.1 step2.2.1 step2.2.2 m').2.1 q.1.1 * c_w2 q.2.1) := rfl
  have hh_eq : (fun q : (PowIdxRG' (StepIdxTop' gen w₁ φ₁ K') m' ×
      DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false)) ×
      Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L ↦
      gPrimeBaseH w₁ φ₁ K' gen c_s S_words c_w1 m' q.1 *
        (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
          (gPrimeSplitGenElem false gen c_s) q.2.1).2.2 q.2.2) =
      (fun q ↦ ((powKernelRG' step2.1 step2.2.1 step2.2.2 m').2.2 q.1.1 *
        ((q.1.2.out : carayolSimilAdelic D d) *
          (carayolUtShift D (w₁.below F) d * carayolSimilUtElem w₁ φ₁ false))) *
        (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
          (gPrimeSplitGenElem false gen c_s) q.2.1).2.2 q.2.2) :=
    funext fun q ↦ by dsimp only [gPrimeBaseH]; rw [h_snd]
  rw [hI_eq, ha_eq, hh_eq]
  exact hfac

lemma gPrimeBaseA_one {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d))
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S) (c_s : σ → carayolSimilAdelic D d)
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (m' : ℕ)
    (r : PowIdxRG' (StepIdxTop' gen w₁ φ₁ K') m' ×
      DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false)) :
    gPrimeBaseA w₁ φ₁ K' gen c_s S_words (fun _ ↦ 1) m' r = 1 := by
  have hpow : ∀ n (p : PowIdxRG' (StepIdxTop' gen w₁ φ₁ K') n),
      (powKernelRG' (gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words (fun _ ↦ (1 : ℂ))).1
        (gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words (fun _ ↦ (1 : ℂ))).2.1
        (gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words (fun _ ↦ (1 : ℂ))).2.2 n).2.1 p = 1 := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro p; dsimp only [powKernelRG']; rw [ih p.1, one_mul]
      dsimp only [gPrimeStepKernelTop, gPrimeWordsKernel]
      rw [one_mul, one_mul, wordSumKernelG'_snd_one_eq_one]
  exact hpow m' r.1

lemma gPrime_stepT1_central_zero {D : QuatAlg F}
    {K : Subgroup D.QuatAdelic} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K₀ K' : Subgroup (carayolSimilAdelic D d)) (hK' : K' = carayolSimilProIwahoriAt w₁ φ₁ K₀)
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d) (e_c : σ → (New.𝔸f (cmCompositum F d))ˣ)
    (hc_fac : ∀ s, (c_s s).1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (e_c s))
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (m' : ℕ)
    (c : G'CurveComponents D d K')
    (γ : carayolSimilRatPos D d) (zF : Fˣ) (e_γ : (cmCompositum F d)ˣ)
    (hγ : γ.1.val = e_γ.val • quatMap (algebraMap F (cmCompositum F d)) (centralUnit D zF).val) :
    let stepT1 := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words (fun _ ↦ (1 : ℂ))
    let pkT1 := powKernelG' stepT1.1 stepT1.2.1 stepT1.2.2 (m' + 1)
    gPrimeHeckeWeight D K' pkT1.1 pkT1.2.1 pkT1.2.2
      (c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out) = 0 := by
  subst hK'
  intro stepT1 pkT1
  have hloc_T := gPrimeStepKernelTop_local_step gen c_s e_c hc_fac w₁ rfl φ₁ K₀ S_words (fun _ ↦ 1)
  exact heckeWeight_pow_central_eq_zero_gPrime (K' := carayolSimilProIwahoriAt w₁ φ₁ K₀)
    w₁ φ₁ inf_le_right stepT1.1 stepT1.2.1 stepT1.2.2 false hloc_T.choose
    (fun i _ ↦ hloc_T.choose_spec i) (Nat.succ_pos m') c.out γ zF e_γ hγ

open Classical in
lemma gPrime_pos_support_gen {D : QuatAlg F}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K' : Subgroup (carayolSimilAdelic D d)}
    {ι_pk : Type} (I_pk : Finset ι_pk) (a_pk : ι_pk → ℂ) (h_pk : ι_pk → carayolSimilAdelic D d)
    {ι_p : Type} (I_p : Finset ι_p) (a_p : ι_p → ℂ) (h_p : ι_p → carayolSimilAdelic D d)
    (h_eqP : ∀ x, gPrimeHeckeWeight D K' I_pk (fun q ↦ if a_pk q ≠ 0 then (1 : ℂ) else 0) h_pk x =
      gPrimeHeckeWeight D K' I_p a_p h_p x) (x : carayolSimilAdelic D d) :
    (∃ q ∈ I_pk, a_pk q ≠ 0 ∧ x * h_pk q ∈ K') → gPrimeHeckeWeight D K' I_p a_p h_p x ≠ 0 := by
  rintro ⟨q, hq, hqa, hqmem⟩
  rw [← h_eqP x]
  exact gPrimeHeckeWeight_pos_support_of_exists K' I_pk
    (fun r ↦ if a_pk r ≠ 0 then 1 else 0) (fun r ↦ if a_pk r ≠ 0 then 1 else 0) h_pk
    (fun r _ ↦ by split_ifs <;> simp)
    (fun r _ hr ↦ by split_ifs at hr ⊢ <;> simp_all)
    x ⟨q, hq, by rw [ite_eq_left_iff.mpr fun h ↦ absurd hqa h]; exact one_ne_zero, hqmem⟩

open Classical in
lemma gPrime_step_par_van {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {K : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K₀ K' : Subgroup (carayolSimilAdelic D d)) (hK' : K' = carayolSimilProIwahoriAt w₁ φ₁ K₀)
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d) (e_c : σ → (New.𝔸f (cmCompositum F d))ˣ)
    (hc_fac : ∀ s, (c_s s).1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (e_c s))
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (instL : ∀ L : List σ, Fintype (WordIdxG' (SplitGenIdxG' gen) L))
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) (m' : ℕ)
    (c : G'CurveComponents D d K') (γ : carayolSimilRatPos D d) (d₀ : D.plusGroup τ₀)
    (e_γ : (cmCompositum F d)ˣ)
    (hγ : γ.1.val = e_γ.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val)
    (hdiscr : (D.toGL2Real τ₀ hsplit d₀.1).val.discr = 0)
    (q : (PowIdxRG' (StepIdxTop' gen w₁ φ₁ K') m' ×
        DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false)) ×
        Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L)
    (hq : q ∈ gPrimeBaseFinset w₁ φ₁ K' gen c_s S_words c_w_op m' ×ˢ
        (S_words.sigma fun L ↦ @Finset.univ _ (instL L))) :
    c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out *
      (gPrimeBaseH w₁ φ₁ K' gen c_s S_words c_w_op m' q.1 *
        (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
          (gPrimeSplitGenElem false gen c_s) q.2.1).2.2 q.2.2) ∉ K' := by
  intro hmem
  obtain ⟨zF, hzF⟩ := gPrime_parabolic_eq_central hF hindef hsplit d₀ hdiscr
  have hw0 := gPrime_stepT1_central_zero w₁ φ₁ K₀ K' hK' gen c_s e_c hc_fac S_words m' c γ zF e_γ
    (hzF ▸ hγ)
  have hfac1 := gPrime_I_pk_factor_gen w₁ φ₁ K' gen c_s instL S_words c_w_op (fun _ ↦ 1) m'
    (c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out)
  have h_one : (fun q : (PowIdxRG' (StepIdxTop' gen w₁ φ₁ K') m' ×
      DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false)) ×
      Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L ↦
      gPrimeBaseA w₁ φ₁ K' gen c_s S_words (fun _ ↦ 1) m' q.1 * (1 : ℂ)) = fun _ ↦ 1 :=
    funext fun q ↦ by rw [gPrimeBaseA_one, mul_one]
  rw [h_one] at hfac1
  exact gPrimeHeckeWeight_pos_support_of_exists K'
    (gPrimeBaseFinset w₁ φ₁ K' gen c_s S_words c_w_op m' ×ˢ (S_words.sigma fun L ↦ @Finset.univ _ (instL L)))
    (fun _ ↦ 1) (fun _ ↦ 1)
    (fun q ↦ gPrimeBaseH w₁ φ₁ K' gen c_s S_words c_w_op m' q.1 *
      (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
        (gPrimeSplitGenElem false gen c_s) q.2.1).2.2 q.2.2)
    (fun _ _ ↦ Or.inr rfl) (fun _ _ _ ↦ rfl) _ ⟨q, hq, one_ne_zero, hmem⟩ (hfac1.trans hw0)

lemma gPrime_step_h_eqP {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d))
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d)
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (instL : ∀ L : List σ, Fintype (WordIdxG' (SplitGenIdxG' gen) L))
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) (m' : ℕ) (x : carayolSimilAdelic D d) :
    let c_w_pos := fun L ↦ if c_w_op L ≠ 0 then (1 : ℂ) else 0
    let stepT_pos := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_pos
    let pkT_pos := powKernelG' stepT_pos.1 stepT_pos.2.1 stepT_pos.2.2 (m' + 1)
    gPrimeHeckeWeight D K'
        (gPrimeBaseFinset w₁ φ₁ K' gen c_s S_words c_w_op m' ×ˢ
          (S_words.sigma fun L ↦ @Finset.univ _ (instL L)))
        (fun q ↦ if gPrimeBaseA w₁ φ₁ K' gen c_s S_words c_w_op m' q.1 * c_w_op q.2.1 ≠ 0
          then (1 : ℂ) else 0)
        (fun q ↦ gPrimeBaseH w₁ φ₁ K' gen c_s S_words c_w_op m' q.1 *
          (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
            (gPrimeSplitGenElem false gen c_s) q.2.1).2.2 q.2.2) x =
      gPrimeHeckeWeight D K' pkT_pos.1 pkT_pos.2.1 pkT_pos.2.2 x := by
  intro c_w_pos stepT_pos pkT_pos
  let stepT := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op
  have hTpos_ne : ∀ r, stepT_pos.2.1 r = if stepT.2.1 r ≠ 0 then (1 : ℂ) else 0 := fun r ↦ by
    by_cases hc : c_w_op r.2.1 = 0 <;>
      simp [stepT, stepT_pos, gPrimeStepKernelTop, gPrimeWordsKernel, c_w_pos,
        wordSumKernelG'_snd_one_eq_one, hc]
  have h_ite : (fun q : (PowIdxRG' (StepIdxTop' gen w₁ φ₁ K') m' ×
        DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false)) ×
        Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L ↦
      if gPrimeBaseA w₁ φ₁ K' gen c_s S_words c_w_op m' q.1 * c_w_op q.2.1 ≠ 0
        then (1 : ℂ) else 0) =
      (fun q ↦ gPrimeBaseA w₁ φ₁ K' gen c_s S_words c_w_pos m' q.1 * c_w_pos q.2.1) := by
    funext q
    have hpow : gPrimeBaseA w₁ φ₁ K' gen c_s S_words c_w_pos m' q.1 =
        if gPrimeBaseA w₁ φ₁ K' gen c_s S_words c_w_op m' q.1 ≠ 0 then 1 else 0 := by
      have hcon : ∀ n (p : PowIdxRG' (StepIdxTop' gen w₁ φ₁ K') n),
          (powKernelRG' stepT_pos.1 stepT_pos.2.1 stepT_pos.2.2 n).2.1 p =
            (powKernelRG' stepT.1 stepT_pos.2.1 stepT.2.2 n).2.1 p := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih => intro p; dsimp only [powKernelRG']; rw [ih p.1]
      exact (hcon m' q.1.1).trans
        (powKernelRG'_ne_zero_iff_ite stepT.1 stepT.2.1 stepT_pos.2.1 stepT.2.2 hTpos_ne m' q.1.1)
    rw [hpow]; dsimp only [c_w_pos]
    by_cases h1 : gPrimeBaseA w₁ φ₁ K' gen c_s S_words c_w_op m' q.1 = 0 <;>
      by_cases h2 : c_w_op q.2.1 = 0 <;>
      simp [h1, h2]
  rw [h_ite]
  exact gPrime_I_pk_factor_gen w₁ φ₁ K' gen c_s instL S_words c_w_op c_w_pos m' x

lemma gPrimeBase_eq {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d))
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S) (c_s : σ → carayolSimilAdelic D d)
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) (m' : ℕ) :
    let stepT := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op
    gPrimeBaseFinset w₁ φ₁ K' gen c_s S_words c_w_op m' =
      (powKernelRG' stepT.1 stepT.2.1 stepT.2.2 m').1 ×ˢ
        (Finset.univ : Finset (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))) ∧
    gPrimeBaseA w₁ φ₁ K' gen c_s S_words c_w_op m' =
      (fun r ↦ (powKernelRG' stepT.1 stepT.2.1 stepT.2.2 m').2.1 r.1) ∧
    gPrimeBaseH w₁ φ₁ K' gen c_s S_words c_w_op m' =
      (fun r ↦ (powKernelRG' stepT.1 stepT.2.1 stepT.2.2 m').2.2 r.1 *
        ((r.2.out : carayolSimilAdelic D d) *
          (carayolUtShift D (w₁.below F) d * carayolSimilUtElem w₁ φ₁ false))) := by
  refine ⟨?_, ?_, ?_⟩
  · delta gPrimeBaseFinset; rfl
  · delta gPrimeBaseA; rfl
  · delta gPrimeBaseH; rfl

end Lib.HilbertGalois.Carayol
