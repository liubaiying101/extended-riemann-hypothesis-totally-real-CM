module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeStepInv
import Lib.HilbertGalois.Carayol.CarayolGPrimeUtOrder
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.HilbertGalois.Carayol.CarayolOrbitalAux

/-!
# Local Matrix Step Factorization, Integrality, and Parabolic Central Reduction

Provides:
1. `carayolSimilLocalMatrixAt_splitHecke_ne`, `carayolSimilLocalMatrixAt_central`.
2. `gPrimeStepKernelTop_local_step` & `gPrimeStepKernelDual_local_step`: scalar-shifted
   `U_t`/`U_t⁻` local matrix factorizations at `w₁`.
3. `gPrimeStepTop_mem_order`: `adelicCarayolOrder 𝒪 d` membership for all elements in `I_b`.
4. `gPrime_parabolic_eq_central`: `discr = 0` forces `d₀.1 = centralUnit D zF`.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Lib.HilbertModularForms Matrix Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField Pointwise

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section LocalStepAndParabolic

lemma carayolSimilLocalMatrixAt_splitHecke_ne {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {w₂ : New.FinPlace (cmCompositum F d)} (hstar₂ : star w₂ ≠ w₂) (hne : w₂.below F ≠ w₁.below F)
    (φ₂ : D.atFinPlace (w₂.below F) ≃ₐ[New.LocField (w₂.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₂.below F)))
    (a b : (New.LocField (w₂.below F))ˣ) :
    carayolSimilLocalMatrixAt w₁ φ₁ (carayolSplitHeckeElem w₂ hstar₂ φ₂ a b) = 1 := by
  have h1 : w₁ ≠ w₂ := fun h ↦ hne (congrArg (·.below F) h).symm
  have h2 : w₁ ≠ star w₂ := fun h ↦ hne ((star_place_below_eq w₂).symm.trans (congrArg (·.below F) h).symm)
  have hev_ne {u : New.FinPlace (cmCompositum F d)} (hu : w₁ ≠ u)
      (x : (carayolLocalAlg D (cmCompositum F d) u)ˣ) :
      carayolEvalAtE D (cmCompositum F d) w₁ (carayolSingleAtE D d u x).val = 1 :=
    QuaternionAlgebra.ext
      (by change (1 + New.singleAdele u (x.1.re - 1)) w₁ = 1; simp [New.singleAdele_of_ne hu])
      (by change (New.singleAdele u x.1.imI) w₁ = 0; simp [New.singleAdele_of_ne hu])
      (by change (New.singleAdele u x.1.imJ) w₁ = 0; simp [New.singleAdele_of_ne hu])
      (by change (New.singleAdele u x.1.imK) w₁ = 0; simp [New.singleAdele_of_ne hu])
  apply Units.ext
  change carayolLocalAlgHomAt w₁ φ₁
    (carayolEvalAtE D (cmCompositum F d) w₁ (carayolSplitHeckeRaw w₂ φ₂ a b).val) = 1
  rw [carayolSplitHeckeRaw, Units.val_mul, map_mul, hev_ne h1, hev_ne h2, mul_one, map_one]

lemma carayolSimilLocalMatrixAt_central {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {c : carayolSimilAdelic D d} {e_c : (New.𝔸f (cmCompositum F d))ˣ}
    (hc : c.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_c) :
    (carayolSimilLocalMatrixAt w₁ φ₁ c).val =
      (Units.map (New.evalAt w₁).toMonoidHom e_c).val •
        (1 : Matrix (Fin 2) (Fin 2) (New.LocField w₁)) := by
  change carayolLocalAlgHomAt w₁ φ₁ (carayolEvalAtE D (cmCompositum F d) w₁ c.1.val) = _
  rw [hc, show carayolEvalAtE D (cmCompositum F d) w₁
      ((Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_c).val) =
      ⟨e_c.val w₁, 0, 0, 0⟩ from QuaternionAlgebra.ext rfl rfl rfl rfl,
    carayolLocalAlgHomAt_smul]
  rfl

private lemma splitGenElem_localMatrix_scalar_bool {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (isDual : Bool)
    (w₁ w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w) (hne : w.below F ≠ w₁.below F)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (c : carayolSimilAdelic D d) (e_c : (New.𝔸f (cmCompositum F d))ˣ)
    (hc_fac : c.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_c)
    (b : Bool) (i : if b = true then CarayolDim1Subspace (w.below F) else Unit) :
    ∃ u : (New.LocField w₁)ˣ,
      (carayolSimilLocalMatrixAt w₁ φ₁
        (condCosetElem
          (fun L ↦ (if isDual then c⁻¹ else c) * (if isDual then
            (carayolSimilS w hstar φ_v)⁻¹ * carayolSimilCosetElem w hstar φ_v L
            else carayolSimilCosetElem w hstar φ_v L))
          ((if isDual then c⁻¹ else c) ^ 2 *
            (if isDual then (carayolSimilS w hstar φ_v)⁻¹ else carayolSimilS w hstar φ_v))
          b i)).val = u.val • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w₁)) := by
  let u₀ := Units.map (New.evalAt w₁).toMonoidHom e_c
  let cs := if isDual then c⁻¹ else c
  have hcs_loc : (carayolSimilLocalMatrixAt w₁ φ₁ cs).val =
      (if isDual then u₀⁻¹ else u₀).val • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w₁)) := by
    cases isDual
    · exact carayolSimilLocalMatrixAt_central w₁ φ₁ hc_fac
    · have hci : c⁻¹.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_c⁻¹ := by
        rw [Subgroup.coe_inv, map_inv, hc_fac]
      exact carayolSimilLocalMatrixAt_central w₁ φ₁ hci
  have hs_one : carayolSimilLocalMatrixAt w₁ φ₁ (carayolSimilS w hstar φ_v) = 1 :=
    carayolSimilLocalMatrixAt_splitHecke_ne w₁ φ₁ hstar hne φ_v _ _
  have hT_one (L : CarayolDim1Subspace (w.below F)) :
      carayolSimilLocalMatrixAt w₁ φ₁ (carayolSimilCosetElem w hstar φ_v L) = 1 :=
    carayolSimilLocalMatrixAt_splitUnit_ne w₁ φ₁ hstar hne _
  cases b
  · refine ⟨(if isDual then u₀⁻¹ else u₀) ^ 2, ?_⟩
    simp only [condCosetElem, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [show (carayolSimilLocalMatrixAt w₁ φ₁ cs).val = _ from hcs_loc]
    cases isDual
    · simp [hs_one, smul_smul, sq]
    · simp only [↓reduceIte, hs_one, map_inv, inv_one, Units.val_one, mul_one]
      simp [smul_smul, sq]
  · refine ⟨if isDual then u₀⁻¹ else u₀, ?_⟩
    simp only [condCosetElem, map_mul, Units.val_mul]
    rw [show (carayolSimilLocalMatrixAt w₁ φ₁ cs).val = _ from hcs_loc]
    cases isDual <;> simp [hs_one, hT_one]

private lemma wordSum_localMatrix_scalar {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (isDual : Bool) (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d) (e_c : σ → (New.𝔸f (cmCompositum F d))ˣ)
    (hc_fac : ∀ s, (c_s s).1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (e_c s))
    (w₁ : New.FinPlace (cmCompositum F d)) (hw₁ : w₁.below F = v₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))] :
    ∀ (L : List σ) (p : WordIdxG' (SplitGenIdxG' gen) L), ∃ u : (New.LocField w₁)ˣ,
      (carayolSimilLocalMatrixAt w₁ φ₁ ((wordSumKernelG' (gPrimeSplitGenFinset gen)
        (fun _ _ ↦ (1 : ℂ)) (gPrimeSplitGenElem isDual gen c_s) L).2.2 p)).val =
        u.val • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w₁))
  | [], _ => ⟨1, by simp [wordSumKernelG']⟩
  | s :: L, p => by
    obtain ⟨u₁, hu₁⟩ := splitGenElem_localMatrix_scalar_bool isDual w₁ (gen s).w (gen s).hstar
      (hw₁ ▸ (gen s).hne_v₁) φ₁ (gen s).φ_v (c_s s) (e_c s) (hc_fac s) (gen s).isT p.1
    obtain ⟨u₂, hu₂⟩ := wordSum_localMatrix_scalar isDual gen c_s e_c hc_fac w₁ hw₁ φ₁ L p.2
    refine ⟨u₁ * u₂, ?_⟩
    dsimp only [wordSumKernelG', gPrimeSplitGenElem]
    rw [map_mul, Units.val_mul, hu₁, hu₂, smul_mul_smul_comm, mul_one]; rfl

private lemma localMatrix_utElem_eq {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))) (b : Bool) :
    let u_ϖ := Units.map (carayolLocFieldIncl d w₁).toMonoidHom (New.uniformizer (w₁.below F))
    carayolSimilLocalMatrixAt w₁ φ₁ (carayolSimilUtElem w₁ φ₁ b) =
      if b then TauCeti.diagGL ![u_ϖ⁻¹, u_ϖ] else TauCeti.diagGL ![u_ϖ, u_ϖ⁻¹] := by
  let u_ϖ := Units.map (carayolLocFieldIncl d w₁).toMonoidHom (New.uniformizer (w₁.below F))
  have hl := carayolSimilLocalMatrixAt_d1_single w₁ φ₁
    (if b then TauCeti.diagGL ![(New.uniformizer (w₁.below F))⁻¹, New.uniformizer (w₁.below F)]
     else TauCeti.diagGL ![New.uniformizer (w₁.below F), (New.uniformizer (w₁.below F))⁻¹])
    (diagUt_det (w₁.below F) b)
  refine hl.trans (Units.ext ?_)
  cases b <;> (refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp)

lemma gPrimeStepKernelTop_local_step {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d) (e_c : σ → (New.𝔸f (cmCompositum F d))ˣ)
    (hc_fac : ∀ s, (c_s s).1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (e_c s))
    (w₁ : New.FinPlace (cmCompositum F d)) (hw₁ : w₁.below F = v₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K₀ : Subgroup (carayolSimilAdelic D d))
    [Fintype (DecompQuotient (carayolSimilProIwahoriAt w₁ φ₁ K₀) (carayolSimilProIwahoriAt w₁ φ₁ K₀)
      (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) :
    let K' := carayolSimilProIwahoriAt w₁ φ₁ K₀
    let stepT := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op
    ∃ s_u : StepIdxTop' gen w₁ φ₁ K' → (New.LocField w₁)ˣ,
      ∀ q, ∃ P₁ P₂ : GL (Fin 2) (New.LocField w₁), P₁ ∈ New.proIwahori ∧ P₂ ∈ New.proIwahori ∧
        (carayolSimilLocalMatrixAt w₁ φ₁ (stepT.2.2 q)).val = (s_u q).val •
          (P₁ * TauCeti.diagGL ![Units.map (carayolLocFieldIncl d w₁).toMonoidHom (New.uniformizer (w₁.below F)),
            (Units.map (carayolLocFieldIncl d w₁).toMonoidHom (New.uniformizer (w₁.below F)))⁻¹] * P₂).val := by
  intro K' stepT
  let s_Ut := Units.map (New.evalAt w₁).toMonoidHom (carayolUtShiftIdele (w₁.below F) d)
  have hUt_c := carayolUtShift_localMatrix w₁ φ₁
  have hloc := localMatrix_utElem_eq w₁ φ₁ false
  simp only [Bool.false_eq_true, ↓reduceIte] at hloc
  have hw (p : Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L) :=
    wordSum_localMatrix_scalar false gen c_s e_c hc_fac w₁ hw₁ φ₁ p.1 p.2
  refine ⟨fun q ↦ s_Ut * (hw q.2).choose, fun q ↦ ⟨carayolSimilLocalMatrixAt w₁ φ₁ q.1.out, 1,
    q.1.out.2.2, New.proIwahori.one_mem, ?_⟩⟩
  dsimp only [stepT, gPrimeStepKernelTop, gPrimeWordsKernel]
  rw [map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul, Units.val_mul,
    show (carayolSimilLocalMatrixAt w₁ φ₁ (carayolUtShift D (w₁.below F) d)).val = _ from hUt_c]
  conv_lhs => rw [(hw q.2).choose_spec, hloc]
  simp [smul_smul]; congr 1; rw [mul_comm]; rfl

lemma gPrimeStepKernelDual_local_step {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d) (e_c : σ → (New.𝔸f (cmCompositum F d))ˣ)
    (hc_fac : ∀ s, (c_s s).1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (e_c s))
    (w₁ : New.FinPlace (cmCompositum F d)) (hw₁ : w₁.below F = v₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K₀ : Subgroup (carayolSimilAdelic D d))
    [Fintype (DecompQuotient (carayolSimilProIwahoriAt w₁ φ₁ K₀) (carayolSimilProIwahoriAt w₁ φ₁ K₀)
      (carayolSimilUtElem w₁ φ₁ true))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) :
    let K' := carayolSimilProIwahoriAt w₁ φ₁ K₀
    let stepD := gPrimeStepKernelDual gen c_s w₁ φ₁ K' S_words c_w_op
    ∃ s_u : StepIdxDual' gen w₁ φ₁ K' → (New.LocField w₁)ˣ,
      ∀ q, ∃ P₁ P₂ : GL (Fin 2) (New.LocField w₁), P₁ ∈ New.proIwahori ∧ P₂ ∈ New.proIwahori ∧
        (carayolSimilLocalMatrixAt w₁ φ₁ (stepD.2.2 q)).val = (s_u q).val •
          (P₁ * TauCeti.diagGL ![(Units.map (carayolLocFieldIncl d w₁).toMonoidHom (New.uniformizer (w₁.below F)))⁻¹,
            Units.map (carayolLocFieldIncl d w₁).toMonoidHom (New.uniformizer (w₁.below F))] * P₂).val := by
  intro K' stepD
  let s_Ut := Units.map (New.evalAt w₁).toMonoidHom (carayolUtShiftIdele (w₁.below F) d)
  have hUt_ci : (carayolSimilLocalMatrixAt w₁ φ₁ (carayolUtShift D (w₁.below F) d)⁻¹).val =
      s_Ut⁻¹.val • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w₁)) := by
    have hci : (carayolUtShift D (w₁.below F) d)⁻¹.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom
        (carayolUtShiftIdele (w₁.below F) d)⁻¹ := by rw [Subgroup.coe_inv, map_inv, carayolUtShift_fac]
    exact carayolSimilLocalMatrixAt_central w₁ φ₁ hci
  have hloc := localMatrix_utElem_eq w₁ φ₁ true
  simp only [↓reduceIte] at hloc
  have hw (p : Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L) :=
    wordSum_localMatrix_scalar true gen c_s e_c hc_fac w₁ hw₁ φ₁ p.1 p.2
  refine ⟨fun q ↦ (hw q.1).choose * s_Ut⁻¹, fun q ↦ ⟨carayolSimilLocalMatrixAt w₁ φ₁ q.2.out, 1,
    q.2.out.2.2, New.proIwahori.one_mem, ?_⟩⟩
  dsimp only [stepD, gPrimeStepKernelDual, gPrimeWordsKernel]
  rw [map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul, Units.val_mul, hUt_ci]
  conv_lhs => rw [(hw q.1).choose_spec, hloc]
  simp [smul_smul]; congr 1; rw [mul_comm]

private lemma splitGenElem_mem_order_bool {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : New.FinPlace (cmCompositum F d)} {hstar : star w ≠ w}
    {φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))}
    {c : carayolSimilAdelic D d}
    (h1 : ∀ L, (c * carayolSimilCosetElem w hstar φ_v L).val.val ∈ adelicCarayolOrder 𝒪 d)
    (h2 : (c ^ 2 * carayolSimilS w hstar φ_v).val.val ∈ adelicCarayolOrder 𝒪 d)
    (b : Bool) (i : if b = true then CarayolDim1Subspace (w.below F) else Unit) :
    (condCosetElem (fun L ↦ (if false = true then c⁻¹ else c) * (if false = true then
        (carayolSimilS w hstar φ_v)⁻¹ * carayolSimilCosetElem w hstar φ_v L
        else carayolSimilCosetElem w hstar φ_v L))
      ((if false = true then c⁻¹ else c) ^ 2 *
        (if false = true then (carayolSimilS w hstar φ_v)⁻¹ else carayolSimilS w hstar φ_v))
      b i).val.val ∈ adelicCarayolOrder 𝒪 d := by
  cases b
  · simpa [condCosetElem] using h2
  · simpa [condCosetElem] using h1 i

lemma gPrimeStepTop_mem_order {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (𝒪 : D.QuatOrder) (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)} (hNeat₀ : CarayolGPrimeNeatLevel D 𝒪 d K₀)
    (hK₀_v₁ : ∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)),
      M.val.det = 1 → ∀ hdet,
      carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈ K₀)
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    (hK₀_split : ∀ s, ∀ M ∈ New.localIntGL (Fin 2) ((gen s).w.below F),
      carayolSplitUnitElem (gen s).w (gen s).hstar (Units.map (gen s).φ_v.symm.toMonoidHom M) ∈ K₀)
    (c_s : σ → carayolSimilAdelic D d) (e_c : σ → (New.𝔸f (cmCompositum F d))ˣ)
    (hc_fac : ∀ s, (c_s s).1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (e_c s))
    (hc_int : ∀ s, (e_c s).val ∈ New.Ô (cmCompositum F d))
    (hc_star : ∀ s, Valued.v ((e_c s).val (star (gen s).w) * (carayolLocFieldIncl d (star (gen s).w)
      (carayolLocCast (star_place_below_eq (gen s).w) (New.uniformizer ((gen s).w.below F)).1))⁻¹) ≤ 1)
    [Fintype (DecompQuotient (carayolSimilProIwahoriAt w₁ φ₁ K₀) (carayolSimilProIwahoriAt w₁ φ₁ K₀)
      (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) (m : ℕ) :
    let K' := carayolSimilProIwahoriAt w₁ φ₁ K₀
    let stepT := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op
    (∀ (L : List σ) (p : WordIdxG' (SplitGenIdxG' gen) L),
      ((wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
        (gPrimeSplitGenElem false gen c_s) L).2.2 p).val.val ∈ adelicCarayolOrder 𝒪 d) ∧
    (∀ q, (stepT.2.2 q).val.val ∈ adelicCarayolOrder 𝒪 d) ∧
    (∀ r, ((powKernelRG' stepT.1 stepT.2.1 stepT.2.2 m).2.2 r).val.val ∈ adelicCarayolOrder 𝒪 d) := by
  intro K' stepT
  have hword : ∀ (L : List σ) (p : WordIdxG' (SplitGenIdxG' gen) L),
      ((wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
        (gPrimeSplitGenElem false gen c_s) L).2.2 p).val.val ∈ adelicCarayolOrder 𝒪 d := by
    intro L p; induction L with
    | nil => exact (adelicCarayolOrder 𝒪 d).one_mem
    | cons s L ih =>
      have hsp := splitOrder_mem_of_int 𝒪 hNeat₀ (gen s).w (gen s).hstar (gen s).φ_v
        (hK₀_split s) (hc_fac s) (hc_int s) (hc_star s)
      exact (adelicCarayolOrder 𝒪 d).mul_mem
        (splitGenElem_mem_order_bool 𝒪 hsp.1 hsp.2 (gen s).isT p.1) (ih p.2)
  have hstep : ∀ q, (stepT.2.2 q).val.val ∈ adelicCarayolOrder 𝒪 d := fun q ↦ by
    have hu : (q.1.out : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d := fun w' ↦
      localCarayolOrder_of_subring_mem 𝒪 K₀ hNeat₀ q.1.out.2.1 w'
    have hut : (carayolUtShift D (w₁.below F) d * carayolSimilUtElem w₁ φ₁ false).val.val ∈
        adelicCarayolOrder 𝒪 d :=
      carayolUtShift_mul_utElem_mem_order 𝒪 w₁ φ₁ hNeat₀ hK₀_v₁
    exact (adelicCarayolOrder 𝒪 d).mul_mem ((adelicCarayolOrder 𝒪 d).mul_mem hu hut) (hword _ _)
  have hpow : ∀ r, ((powKernelRG' stepT.1 stepT.2.1 stepT.2.2 m).2.2 r).val.val ∈
      adelicCarayolOrder 𝒪 d := by
    induction m with
    | zero => intro _; exact (adelicCarayolOrder 𝒪 d).one_mem
    | succ m ih => intro r; exact (adelicCarayolOrder 𝒪 d).mul_mem (ih r.1) (hstep r.2)
  exact ⟨hword, hstep, hpow⟩

omit [Algebra F New.Ω] in
lemma gPrime_parabolic_eq_central {D : QuatAlg F} {τ₀ : InfinitePlace F} (hF : 2 ≤ Module.finrank ℚ F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d₀ : D.plusGroup τ₀) (hdiscr : (D.toGL2Real τ₀ hsplit d₀.1).val.discr = 0) :
    ∃ zF : Fˣ, d₀.1 = centralUnit D zF := by
  obtain ⟨htr, hdet⟩ := toGL2Real_trace_and_det D τ₀ hsplit d₀.1
  have htr_sq : D.trd d₀.1.val ^ 2 = 4 * D.nrd d₀.1.val := (realEmb τ₀).injective (by
    have hd : realEmb τ₀ (D.trd d₀.1.val ^ 2 - 4 * D.nrd d₀.1.val) = 0 := by
      rw [map_sub, map_pow, map_mul, map_ofNat, ← htr, ← hdet,
        (D.toGL2Real τ₀ hsplit d₀.1).val_det_apply, ← Matrix.discr_fin_two]; exact hdiscr
    exact sub_eq_zero.mp (by simpa [map_sub, map_pow, map_mul, map_ofNat] using hd))
  have hc_eq := eq_algebraMap_of_trd_sq_eq_four_mul_nrd hF hindef htr_sq
  have hne : D.trd d₀.1.val / 2 ≠ 0 := fun h0 ↦ Units.ne_zero d₀.1 (by rw [hc_eq, h0, map_zero])
  exact ⟨Units.mk0 (D.trd d₀.1.val / 2) hne, Units.ext hc_eq⟩

end LocalStepAndParabolic

end Lib.HilbertGalois.Carayol