module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeDatumAux
public import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceAux
public import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceMatchAux
public import Lib.HilbertGalois.Carayol.CarayolGPrimeUtSum
import Lib.HilbertGalois.Carayol.CarayolGPrimeStepLoc
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceStepHelpers
import Lib.HilbertGalois.Carayol.CarayolGPrimeUtOrder

/-!
# Step Assembly Helper for `G'` Elliptic Trace Match

Isolates `gPrime_step_succ_assemble` (parabolic vanishing, elliptic coverage, orbital scale
cancellation, and trace transfer for `m = m' + 1`) from the Bergman trace invocation in
`CarayolGPrimeTraceStep`.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

lemma wordSumKernelG'_eigen_eq {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {σ : Type} {I₀ : σ → Type} (I : ∀ s, Finset (I₀ s))
    (a : ∀ s, I₀ s → ℂ) (h : ∀ s, I₀ s → carayolSimilAdelic D d) {w_base : QuatWeight F}
    {f : IndefGPrimeFn D τ₀ d w_base} (eig : σ → ℂ)
    (hf : ∀ s, gPrimeHeckeSum D τ₀ d w_base (I s) (a s) (h s) f = eig s • f) :
    ∀ L : List σ, gPrimeHeckeSum D τ₀ d w_base (wordSumKernelG' I a h L).1
      (wordSumKernelG' I a h L).2.1 (wordSumKernelG' I a h L).2.2 f = (L.map eig).prod • f
  | [] => by
    ext z g τ'; rw [gPrimeHeckeSum_apply]; dsimp only [WordIdxG', wordSumKernelG']
    rw [Finset.sum_singleton, one_smul, mul_one, List.map_nil, List.prod_nil, one_smul]
  | s :: L => by
    dsimp only [WordIdxG', wordSumKernelG']
    rw [← gPrimeHeckeSum_comp, LinearMap.comp_apply, wordSumKernelG'_eigen_eq I a h eig hf L,
      map_smul, hf s, smul_smul, mul_comm, List.map_cons, List.prod_cons]

lemma gPrime_step_succ_assemble {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w w_base : QuatWeight F} {k : ℕ}
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (isDual : Bool)
    (hw_b : ∀ b : carayolCauchyIdx w τ₀,
      (if isDual then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k
       else carayolCauchyWeight w τ₀ b.1) = carayolCauchyWeight w_base τ₀ b.1)
    (χ_base : New.AlgHeckeChar (cmCompositum F d))
    {K₀ : Subgroup (carayolSimilAdelic D d)} (hNeat₀ : CarayolGPrimeNeatLevel D 𝒪 d K₀)
    (hNeat' : CarayolGPrimeNeatLevel D 𝒪 d (carayolSimilProIwahoriAt w₁ φ₁ K₀))
    (hK₀_v₁ : ∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)),
      M.val.det = 1 → ∀ hdet,
      carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈ K₀)
    {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ_base.val.1 a_T a_S)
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
    (hb0_false : ∀ s, IsHeckeRightBalancedG' (carayolSimilProIwahoriAt w₁ φ₁ K₀)
      (gPrimeSplitGenFinset gen s) (fun _ ↦ (1 : ℂ)) (gPrimeSplitGenElem false gen c_s s))
    (hUt_hb_false : IsHeckeRightBalancedG' (carayolSimilProIwahoriAt w₁ φ₁ K₀) Finset.univ
      (fun _ : DecompQuotient (carayolSimilProIwahoriAt w₁ φ₁ K₀) (carayolSimilProIwahoriAt w₁ φ₁ K₀)
        (carayolSimilUtElem w₁ φ₁ false) ↦ (1 : ℂ))
      (fun v ↦ (v.out : carayolSimilAdelic D d) *
        (carayolUtShift D (w₁.below F) d * carayolSimilUtElem w₁ φ₁ false)))
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ)
    {ι_step : Type}
    (stepRaw stepPos : Finset ι_step × (ι_step → ℂ) × (ι_step → carayolSimilAdelic D d))
    (e_exp : ℤ)
    (he_exp : e_exp = if isDual then ∑ τ : InfinitePlace F, w.detPow τ else -∑ τ : InfinitePlace F, w.detPow τ)
    (hb_sc : IsHeckeRightBalancedG' (carayolSimilProIwahoriAt w₁ φ₁ K₀)
      stepRaw.1 (gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2 e_exp) stepRaw.2.2)
    (m' : ℕ)
    (hRight_pos : ∀ u ∈ carayolSimilProIwahoriAt w₁ φ₁ K₀, ∀ x,
      gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀)
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).1
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.1
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.2 (x * u) =
      gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀)
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).1
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.1
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.2 x)
    (S_J : Finset (gPrimeEllipticJ D τ₀ hsplit d (carayolSimilProIwahoriAt w₁ φ₁ K₀)))
    (hS_J_mem : ∀ j : gPrimeEllipticJ D τ₀ hsplit d (carayolSimilProIwahoriAt w₁ φ₁ K₀),
      gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀)
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).1
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.1
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.2
        (j.1.1.out⁻¹ * carayolSimilRatPosToAdelic j.1.2.out * j.1.1.out) ≠ 0 → j ∈ S_J)
    (hm_raw : ∀ x,
      let stepT := gPrimeStepKernelTop gen c_s w₁ φ₁ (carayolSimilProIwahoriAt w₁ φ₁ K₀) S_words c_w_op
      gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀)
          (powKernelG' stepRaw.1 stepRaw.2.1 stepRaw.2.2 (m' + 1)).1
          (powKernelG' stepRaw.1 stepRaw.2.1 stepRaw.2.2 (m' + 1)).2.1
          (powKernelG' stepRaw.1 stepRaw.2.1 stepRaw.2.2 (m' + 1)).2.2 x =
        gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀)
          (powKernelG' stepT.1 stepT.2.1 stepT.2.2 (m' + 1)).1
          (powKernelG' stepT.1 stepT.2.1 stepT.2.2 (m' + 1)).2.1
          (powKernelG' stepT.1 stepT.2.1 stepT.2.2 (m' + 1)).2.2 (if isDual then x⁻¹ else x))
    (hm_pos : ∀ x,
      let c_w_pos := fun L ↦ if c_w_op L ≠ 0 then (1 : ℂ) else 0
      let stepT_pos := gPrimeStepKernelTop gen c_s w₁ φ₁ (carayolSimilProIwahoriAt w₁ φ₁ K₀) S_words c_w_pos
      gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀)
          (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).1
          (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.1
          (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.2 x =
        gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀)
          (powKernelG' stepT_pos.1 stepT_pos.2.1 stepT_pos.2.2 (m' + 1)).1
          (powKernelG' stepT_pos.1 stepT_pos.2.1 stepT_pos.2.2 (m' + 1)).2.1
          (powKernelG' stepT_pos.1 stepT_pos.2.1 stepT_pos.2.2 (m' + 1)).2.2
          (if isDual then x⁻¹ else x))
    (E_dat : CarayolEllipticOrbitDatumE F d w) (hD : E_dat.D_q = D) (hτ : E_dat.τ₀ = τ₀)
    (N_glob : ℕ) (C_geom : ℂ)
    (comp : E_dat.J → G'CurveComponents D d (carayolSimilProIwahoriAt w₁ φ₁ K₀))
    (orb : ∀ j : E_dat.J, G'ConjOrbit D (carayolSimilProIwahoriAt w₁ φ₁ K₀) (comp j).out)
    (hN_pos : 0 < N_glob) (hC_ne : C_geom ≠ 0) (h𝒪 : (hD ▸ E_dat.𝒪) = 𝒪)
    (he0 : HEq E_dat.e₀ (Classical.choice hsplit)) (hg0 : ∀ j, E_dat.g₀_pt j = 1)
    (hcov_raw : ∀ j_raw ∈ S_J, ∃ j ∈ E_dat.J₀, comp j = j_raw.1.1 ∧
      HEq (orb j) (if isDual then gPrimeConjOrbitInv D _ j_raw.1.1.out j_raw.1.2 else j_raw.1.2))
    (hinj_raw : ∀ j₁ j₂, comp j₁ = comp j₂ → HEq (orb j₁) (orb j₂) → j₁ = j₂)
    (horb_raw : ∀ j ∈ E_dat.J₀,
      (hD ▸ ((E_dat.ε j : cmCompositum F d) •
        quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val)) =
        ((N_glob : cmCompositum F d) ^ 2) • (orb j).out.1⁻¹.val ∧
      E_dat.c_pt j * (∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
          (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) =
        C_geom * gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀)
          (powKernelG' stepRaw.1 (gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2 e_exp) stepRaw.2.2 (m' + 1)).1
          (powKernelG' stepRaw.1 (gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2 e_exp) stepRaw.2.2 (m' + 1)).2.1
          (powKernelG' stepRaw.1 (gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2 e_exp) stepRaw.2.2 (m' + 1)).2.2
          ((comp j).out⁻¹ * carayolSimilRatPosToAdelic (if isDual then (orb j).out⁻¹ else (orb j).out) *
            (comp j).out) *
          ((carayolSimilScaleVal (carayolSimilRatPosToAdelic (orb j).out) : ℚ) : ℂ) ^
            (-∑ τ : InfinitePlace F, w.detPow τ))
    (htr : ∀ b : carayolCauchyIdx w τ₀,
      let χ := if isDual then χ_base.val.1⁻¹ else χ_base.val.1
      let pk := powKernelG' stepRaw.1 (gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2 e_exp) stepRaw.2.2 (m' + 1)
      let w_b_eval := if isDual then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k
        else carayolCauchyWeight w τ₀ b.1
      (if isDual then E_dat.ellipticSumZeroE (carayolCauchyRecast hτ b.1)
       else E_dat.ellipticSumTopE (carayolCauchyRecast hτ b.1)) =
        LinearMap.trace ℂ (IndefGPrimeForms D τ₀ hsplit d w_b_eval χ (carayolSimilProIwahoriAt w₁ φ₁ K₀))
          ((gPrimeHeckeSum D τ₀ d w_b_eval pk.1 pk.2.1 pk.2.2).restrict
            (fun _ hf ↦ gPrimeHeckeSum_mem_indefGPrimeForms D τ₀ hsplit w_b_eval χ
              (carayolSimilProIwahoriAt w₁ φ₁ K₀) pk.1 pk.2.1 pk.2.2
              (powKernelG'_props (τ₀ := τ₀) stepRaw.1 (gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2 e_exp)
                stepRaw.2.2 hb_sc w_b_eval (m' + 1)).1 hf))) :
    let χ := if isDual then χ_base.val.1⁻¹ else χ_base.val.1
    let stepSc := (stepRaw.1, gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2 e_exp, stepRaw.2.2)
    let Aop_step : ∀ b : carayolCauchyIdx w τ₀,
        Module.End ℂ (IndefGPrimeForms D τ₀ hsplit d (carayolCauchyWeight w_base τ₀ b.1) χ
          (carayolSimilProIwahoriAt w₁ φ₁ K₀)) :=
      fun b ↦ (gPrimeHeckeSum D τ₀ d (carayolCauchyWeight w_base τ₀ b.1) stepSc.1 stepSc.2.1 stepSc.2.2).restrict
        (fun _ hf ↦ gPrimeHeckeSum_mem_indefGPrimeForms D τ₀ hsplit _ χ
          (carayolSimilProIwahoriAt w₁ φ₁ K₀) _ _ _ hb_sc hf)
    ∃ (ι_b : Type) (I_b : Finset ι_b) (a_b : ι_b → ℂ) (h_b : ι_b → carayolSimilAdelic D d)
      (E_dat : CarayolEllipticOrbitDatumE F d w) (hD : E_dat.D_q = D) (hτ : E_dat.τ₀ = τ₀)
      (N_glob : ℕ) (C_geom : ℂ)
      (comp : E_dat.J → G'CurveComponents D d (carayolSimilProIwahoriAt w₁ φ₁ K₀))
      (orb : ∀ j : E_dat.J, G'ConjOrbit D (carayolSimilProIwahoriAt w₁ φ₁ K₀) (comp j).out),
      0 < N_glob ∧ C_geom ≠ 0 ∧ (hD ▸ E_dat.𝒪) = 𝒪 ∧
      HEq E_dat.e₀ (Classical.choice hsplit) ∧ (∀ j, E_dat.g₀_pt j = 1) ∧
      (∀ i ∈ I_b, (h_b i).val.val ∈ adelicCarayolOrder 𝒪 d) ∧
      letI : ∀ L : List σ, Fintype (WordIdxG' (SplitGenIdxG' gen) L) := fun _ ↦ Fintype.ofFinite _
      let I_pk := I_b ×ˢ (S_words.sigma fun L ↦ (Finset.univ : Finset (WordIdxG' (SplitGenIdxG' gen) L)))
      let a_pk := fun q : ι_b × Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L ↦ a_b q.1 * c_w_op q.2.1
      let h_pk := fun q : ι_b × Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L ↦
        h_b q.1 * (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
          (gPrimeSplitGenElem false gen c_s) q.2.1).2.2 q.2.2
      (∀ x, ∀ u ∈ carayolSimilProIwahoriAt w₁ φ₁ K₀,
        gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀) I_pk a_pk h_pk (x * u) =
          gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀) I_pk a_pk h_pk x) ∧
      (∀ u ∈ carayolSimilProIwahoriAt w₁ φ₁ K₀, ∀ q ∈ I_pk, a_pk q ≠ 0 →
        ∃ q' ∈ I_pk, a_pk q' ≠ 0 ∧ (h_pk q')⁻¹ * u * h_pk q ∈ carayolSimilProIwahoriAt w₁ φ₁ K₀) ∧
      (∀ (c : G'CurveComponents D d (carayolSimilProIwahoriAt w₁ φ₁ K₀)) (γ : carayolSimilRatPos D d)
        (d₀ : D.plusGroup τ₀) (e_γ : (cmCompositum F d)ˣ),
        γ.1.val = e_γ.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val →
        (D.toGL2Real τ₀ hsplit d₀.1).val.discr = 0 →
        ∀ q ∈ I_pk, c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out * h_pk q ∉
          carayolSimilProIwahoriAt w₁ φ₁ K₀) ∧
      (∀ j₁ ∈ E_dat.J₀, ∀ j₂ ∈ E_dat.J₀, comp j₁ = comp j₂ → HEq (orb j₁) (orb j₂) → j₁ = j₂) ∧
      (∀ (c : G'CurveComponents D d (carayolSimilProIwahoriAt w₁ φ₁ K₀))
        (o : G'ConjOrbit D (carayolSimilProIwahoriAt w₁ φ₁ K₀) c.out),
        (∃ z₀ : UpperHalfPlane, carayolSimilActUHP τ₀ hsplit o.out z₀ = z₀) →
        (∃ q ∈ I_pk, a_pk q ≠ 0 ∧ c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out * h_pk q ∈
          carayolSimilProIwahoriAt w₁ φ₁ K₀) →
        ∃ j ∈ E_dat.J₀, comp j = c ∧ HEq (orb j) o) ∧
      (∀ j ∈ E_dat.J₀,
        (hD ▸ ((E_dat.ε j : cmCompositum F d) •
          quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val)) =
          ((N_glob : cmCompositum F d) ^ 2) • (orb j).out.1⁻¹.val ∧
        E_dat.c_pt j * (∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
            (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) =
          C_geom * gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀) I_pk a_pk h_pk
            ((comp j).out⁻¹ * carayolSimilRatPosToAdelic (orb j).out * (comp j).out)) ∧
      ∀ b : carayolCauchyIdx w τ₀,
        (if isDual then E_dat.ellipticSumZeroE (carayolCauchyRecast hτ b.1)
         else E_dat.ellipticSumTopE (carayolCauchyRecast hτ b.1)) =
        LinearMap.trace ℂ (IndefGPrimeForms D τ₀ hsplit d (carayolCauchyWeight w_base τ₀ b.1) χ
          (carayolSimilProIwahoriAt w₁ φ₁ K₀)) (Aop_step b ^ (m' + 1)) := by
  classical
  intro χ stepSc Aop_step
  subst he_exp
  let c_w_pos : List σ → ℂ := fun L ↦ if c_w_op L ≠ 0 then (1 : ℂ) else 0
  let stepT := gPrimeStepKernelTop gen c_s w₁ φ₁ (carayolSimilProIwahoriAt w₁ φ₁ K₀) S_words c_w_op
  let stepT_pos := gPrimeStepKernelTop gen c_s w₁ φ₁ (carayolSimilProIwahoriAt w₁ φ₁ K₀) S_words c_w_pos
  let pk := powKernelG' stepSc.1 stepSc.2.1 stepSc.2.2 (m' + 1)
  let pkT := powKernelG' stepT.1 stepT.2.1 stepT.2.2 (m' + 1)
  let pkT_pos := powKernelG' stepT_pos.1 stepT_pos.2.1 stepT_pos.2.2 (m' + 1)
  let ι_b := PowIdxRG' (StepIdxTop' gen w₁ φ₁ (carayolSimilProIwahoriAt w₁ φ₁ K₀)) m' ×
    DecompQuotient (carayolSimilProIwahoriAt w₁ φ₁ K₀) (carayolSimilProIwahoriAt w₁ φ₁ K₀)
      (carayolSimilUtElem w₁ φ₁ false)
  let I_b := gPrimeBaseFinset w₁ φ₁ (carayolSimilProIwahoriAt w₁ φ₁ K₀) gen c_s S_words c_w_op m'
  let a_b := gPrimeBaseA w₁ φ₁ (carayolSimilProIwahoriAt w₁ φ₁ K₀) gen c_s S_words c_w_op m'
  let h_b := gPrimeBaseH w₁ φ₁ (carayolSimilProIwahoriAt w₁ φ₁ K₀) gen c_s S_words c_w_op m'
  let instL : ∀ L : List σ, Fintype (WordIdxG' (SplitGenIdxG' gen) L) := fun _ ↦ Fintype.ofFinite _
  let I_pk := I_b ×ˢ (S_words.sigma fun L ↦ @Finset.univ _ (instL L))
  let a_pk : ι_b × (Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L) → ℂ :=
    fun q ↦ a_b q.1 * c_w_op q.2.1
  let h_pk : ι_b × (Σ L : List σ, WordIdxG' (SplitGenIdxG' gen) L) → carayolSimilAdelic D d :=
    fun q ↦ h_b q.1 * (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
      (gPrimeSplitGenElem false gen c_s) q.2.1).2.2 q.2.2
  have hb_ord : ∀ i ∈ I_b, (h_b i).val.val ∈ adelicCarayolOrder 𝒪 d := fun i _ ↦
    (adelicCarayolOrder 𝒪 d).mul_mem
      ((gPrimeStepTop_mem_order 𝒪 w₁ φ₁ hNeat₀ hK₀_v₁ gen hK₀_split c_s e_c hc_fac hc_int hc_star
        S_words c_w_op m').2.2 i.1)
      ((adelicCarayolOrder 𝒪 d).mul_mem
        (fun w' ↦ localCarayolOrder_of_subring_mem 𝒪 K₀ hNeat₀ i.2.out.2.1 w')
        (carayolUtShift_mul_utElem_mem_order 𝒪 w₁ φ₁ hNeat₀ hK₀_v₁))
  have hb_pk := gPrime_step_I_pk_balanced w₁ φ₁ (carayolSimilProIwahoriAt w₁ φ₁ K₀) gen c_s
    hb0_false hUt_hb_false instL S_words c_w_op m'
  have hpar : ∀ (c : G'CurveComponents D d (carayolSimilProIwahoriAt w₁ φ₁ K₀))
      (γ : carayolSimilRatPos D d) (d₀ : D.plusGroup τ₀) (e_γ : (cmCompositum F d)ˣ),
      γ.1.val = e_γ.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val →
      (D.toGL2Real τ₀ hsplit d₀.1).val.discr = 0 →
      ∀ q ∈ I_pk, c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out * h_pk q ∉
        carayolSimilProIwahoriAt w₁ φ₁ K₀ := by
    intro c γ d₀ e_γ hγ hdiscr q hq
    have h1 := gPrime_step_par_van hF hindef hsplit w₁ φ₁ K₀ _ rfl
      gen c_s e_c hc_fac instL S_words c_w_op m' c γ d₀ e_γ hγ hdiscr q
    dsimp only [I_pk, I_b, h_pk, h_b] at hq ⊢
    exact (by convert h1 hq)
  have h_heq : ∀ x, gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀) I_pk
        (fun q ↦ if a_pk q ≠ 0 then (1 : ℂ) else 0) h_pk x =
      gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀) pkT_pos.1 pkT_pos.2.1 pkT_pos.2.2 x :=
    gPrime_step_h_eqP w₁ φ₁ (carayolSimilProIwahoriAt w₁ φ₁ K₀) gen c_s instL S_words c_w_op m'
  have h_sup : ∀ x, (∃ q ∈ I_pk, a_pk q ≠ 0 ∧ x * h_pk q ∈ carayolSimilProIwahoriAt w₁ φ₁ K₀) →
      gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀) pkT_pos.1 pkT_pos.2.1 pkT_pos.2.2 x ≠ 0 :=
    gPrime_pos_support_gen I_pk a_pk h_pk pkT_pos.1 pkT_pos.2.1 pkT_pos.2.2 h_heq
  have hcov := gPrime_step_elliptic_cover isDual I_pk a_pk h_pk pkT_pos.1 pkT_pos.2.1 pkT_pos.2.2 stepPos m'
    hRight_pos hm_pos h_sup S_J hS_J_mem comp orb hcov_raw hpar
  have h_fac : ∀ x, gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀) I_pk a_pk h_pk x =
      gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀) pkT.1 pkT.2.1 pkT.2.2 x := by
    intro x
    convert gPrime_I_pk_factor_gen w₁ φ₁ (carayolSimilProIwahoriAt w₁ φ₁ K₀)
      gen c_s instL S_words c_w_op c_w_op m' x
  refine ⟨ι_b, I_b, a_b, h_b, E_dat, hD, hτ, N_glob, C_geom, comp, orb, hN_pos, hC_ne, h𝒪, he0, hg0,
    hb_ord, ?_, ?_, ?_, fun j₁ _ j₂ _ hc ho ↦ hinj_raw j₁ j₂ hc ho, ?_,
    fun j hj ↦ ⟨(horb_raw j hj).1, ?_⟩, fun b ↦ ?_⟩
  · intro x u hu; convert hb_pk.right_mul hu x
  · intro u hu q hq hqa; convert gPrime_step_right_stable hb_pk u hu q hq hqa
  · intro c γ d₀ e_γ hγ hdiscr q hq; convert hpar c γ d₀ e_γ hγ hdiscr q hq
  · intro c o hfix hex; exact hcov c o hfix (by convert hex)
  · exact gPrime_step_weight_cancel 𝒪 hNeat' isDual (∑ τ : InfinitePlace F, w.detPow τ) m'
      I_pk a_pk h_pk pkT.1 pkT.2.1 pkT.2.2 stepRaw
      h_fac hm_raw C_geom _ (comp j) (orb j) (horb_raw j hj).2
  · have hpk_b := powKernelG'_props (τ₀ := τ₀) stepSc.1 stepSc.2.1 stepSc.2.2 hb_sc
      (carayolCauchyWeight w_base τ₀ b.1) (m' + 1)
    exact (htr b).trans (trace_pow_eq_of_weight_eq (hsplit := hsplit) (hw_b b) χ
      (carayolSimilProIwahoriAt w₁ φ₁ K₀) pk.1 pk.2.1 pk.2.2
      hpk_b.1 stepSc.1 stepSc.2.1 stepSc.2.2 hb_sc (m' + 1) hpk_b.2)

private lemma wordSumKernelG'_a_indep {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {σ : Type} {I₀ : σ → Type} (I : ∀ s, Finset (I₀ s))
    (a₁ a₂ : ∀ s, I₀ s → ℂ) (h : ∀ s, I₀ s → carayolSimilAdelic D d) :
    ∀ L : List σ,
      (wordSumKernelG' I a₁ h L).1 = (wordSumKernelG' I a₂ h L).1 ∧
      (wordSumKernelG' I a₁ h L).2.2 = (wordSumKernelG' I a₂ h L).2.2
  | [] => ⟨rfl, rfl⟩
  | s :: L => by
    obtain ⟨h1, h2⟩ := wordSumKernelG'_a_indep I a₁ a₂ h L
    exact ⟨congrArg (I s ×ˢ ·) h1, funext fun p ↦ congrArg (h s p.1 * ·) (congrFun h2 p.2)⟩

lemma gPrime_stepTop_comp {D : QuatAlg F} (τ₀ : InfinitePlace F) (𝒪 : D.QuatOrder)
    {K : Subgroup D.QuatAdelic} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w_base : QuatWeight F} (M_det : ℤ) (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d)) (hNeat' : CarayolGPrimeNeatLevel D 𝒪 d K')
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S) (c_s : σ → carayolSimilAdelic D d)
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) :
    let stepT := gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op
    let g_Ut := carayolSimilUtElem w₁ φ₁ false
    let c_Ut := carayolUtShift D (w₁.below F) d
    let tw : σ → ℂ := fun s ↦ ((carayolSimilScaleVal (c_s s) : ℚ) : ℂ) ^ (-M_det)
    let I0 := gPrimeSplitGenFinset gen; let a0 := gPrimeSplitGenCoeff gen tw
    let h0 := gPrimeSplitGenElem false gen c_s
    gPrimeHeckeSum D τ₀ d w_base stepT.1 (gPrimeScaledCoeff stepT.2.1 stepT.2.2 (-M_det)) stepT.2.2 =
      (gPrimeHeckeSum D τ₀ d w_base Finset.univ
        (fun _ : DecompQuotient K' K' g_Ut ↦ ((carayolSimilScaleVal (c_Ut * g_Ut) : ℚ) : ℂ) ^ (-M_det))
        (fun v ↦ (v.out : carayolSimilAdelic D d) * (c_Ut * g_Ut))).comp
      (gPrimeHeckeSum D τ₀ d w_base (S_words.sigma fun L ↦ (wordSumKernelG' I0 a0 h0 L).1)
        (fun p ↦ c_w_op p.1 * (wordSumKernelG' I0 a0 h0 p.1).2.1 p.2)
        (fun p ↦ (wordSumKernelG' I0 a0 h0 p.1).2.2 p.2)) := by
  intro stepT g_Ut c_Ut tw I0 a0 h0
  rw [gPrimeHeckeSum_comp]; dsimp only [stepT, gPrimeStepKernelTop, gPrimeWordsKernel]
  have hind := wordSumKernelG'_a_indep I0 (fun _ _ ↦ 1) a0 h0
  have hI : (Finset.univ : Finset (DecompQuotient K' K' g_Ut)) ×ˢ
        (S_words.sigma fun L ↦ (wordSumKernelG' I0 (fun _ _ ↦ 1) h0 L).1) =
      Finset.univ ×ˢ (S_words.sigma fun L ↦ (wordSumKernelG' I0 a0 h0 L).1) := by
    congr 1; ext ⟨L, p⟩; simp only [Finset.mem_sigma]; rw [(hind L).1]
  have hh : (fun q : StepIdxTop' gen w₁ φ₁ K' ↦
        ((q.1.out : carayolSimilAdelic D d) * (c_Ut * g_Ut)) *
          (wordSumKernelG' I0 (fun _ _ ↦ 1) h0 q.2.1).2.2 q.2.2) =
      (fun q : StepIdxTop' gen w₁ φ₁ K' ↦
        ((q.1.out : carayolSimilAdelic D d) * (c_Ut * g_Ut)) *
          (wordSumKernelG' I0 a0 h0 q.2.1).2.2 q.2.2) :=
    funext fun q ↦ by rw [(hind q.2.1).2]
  rw [show ((Finset.univ : Finset (DecompQuotient K' K' g_Ut)) ×ˢ
        (S_words.sigma fun L ↦ (wordSumKernelG' I0 (fun _ _ ↦ 1) h0 L).1)) =
      Finset.univ ×ˢ (S_words.sigma fun L ↦ (wordSumKernelG' I0 a0 h0 L).1) from hI,
    show (fun q : StepIdxTop' gen w₁ φ₁ K' ↦
        ((q.1.out : carayolSimilAdelic D d) * (c_Ut * g_Ut)) *
          (wordSumKernelG' I0 (fun _ _ ↦ 1) h0 q.2.1).2.2 q.2.2) = _ from hh]
  refine congrArg (fun a ↦ gPrimeHeckeSum D τ₀ d w_base _ a _) (funext fun q ↦ ?_)
  have hwk := gPrimeWordsKernel_scale_eq false gen c_s M_det q.2.1 q.2.2
  simp only [Bool.false_eq_true, ↓reduceIte] at hwk
  dsimp only [gPrimeScaledCoeff]
  rw [carayolSimilScaleVal_mul, carayolSimilScaleVal_mul,
    carayolSimilScaleVal_mem_neat_eq_one 𝒪 hNeat' q.1.out.2, one_mul, Rat.cast_mul, mul_zpow, one_mul]
  rw [← (hind q.2.1).2, mul_assoc (c_w_op q.2.1) _ _,
    mul_left_comm _ (((carayolSimilScaleVal (c_Ut * g_Ut) : ℚ) : ℂ) ^ (-M_det)),
    mul_left_comm (c_w_op q.2.1) (((carayolSimilScaleVal (c_Ut * g_Ut) : ℚ) : ℂ) ^ (-M_det)), hwk]

open Classical in
lemma gPrime_stepDual_comp {D : QuatAlg F} (τ₀ : InfinitePlace F) (𝒪 : D.QuatOrder)
    {K : Subgroup D.QuatAdelic} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w_base : QuatWeight F} (M_det : ℤ) (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d)) (hNeat' : CarayolGPrimeNeatLevel D 𝒪 d K')
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S) (c_s : σ → carayolSimilAdelic D d)
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ true))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) :
    let stepD := gPrimeStepKernelDual gen c_s w₁ φ₁ K' S_words c_w_op
    let g_Ut := carayolSimilUtElem w₁ φ₁ true
    let c_Ut_s := (carayolUtShift D (w₁.below F) d)⁻¹
    let tw : σ → ℂ := fun s ↦ ((carayolSimilScaleVal (c_s s) : ℚ) : ℂ) ^ (-M_det)
    let I0 := gPrimeSplitGenFinset gen; let a0 := gPrimeSplitGenCoeff gen tw
    let h0 := gPrimeSplitGenElem true gen c_s
    gPrimeHeckeSum D τ₀ d w_base stepD.1 (gPrimeScaledCoeff stepD.2.1 stepD.2.2 M_det) stepD.2.2 =
      (gPrimeHeckeSum D τ₀ d w_base ((S_words.image List.reverse).sigma fun L ↦ (wordSumKernelG' I0 a0 h0 L).1)
        (fun p ↦ c_w_op p.1.reverse * (wordSumKernelG' I0 a0 h0 p.1).2.1 p.2)
        (fun p ↦ (wordSumKernelG' I0 a0 h0 p.1).2.2 p.2)).comp
      (gPrimeHeckeSum D τ₀ d w_base Finset.univ
        (fun _ : DecompQuotient K' K' g_Ut ↦ ((carayolSimilScaleVal (c_Ut_s * g_Ut) : ℚ) : ℂ) ^ M_det)
        (fun v ↦ (v.out : carayolSimilAdelic D d) * (c_Ut_s * g_Ut))) := by
  intro stepD g_Ut c_Ut_s tw I0 a0 h0
  rw [gPrimeHeckeSum_comp]; dsimp only [stepD, gPrimeStepKernelDual, gPrimeWordsKernel]
  have hind := wordSumKernelG'_a_indep I0 (fun _ _ ↦ 1) a0 h0
  have hI : ((S_words.image List.reverse).sigma fun L ↦ (wordSumKernelG' I0 (fun _ _ ↦ 1) h0 L).1) ×ˢ
        (Finset.univ : Finset (DecompQuotient K' K' g_Ut)) =
      ((S_words.image List.reverse).sigma fun L ↦ (wordSumKernelG' I0 a0 h0 L).1) ×ˢ Finset.univ := by
    congr 1; ext ⟨L, p⟩; simp only [Finset.mem_sigma]; rw [(hind L).1]
  have hh : (fun q : StepIdxDual' gen w₁ φ₁ K' ↦
        (wordSumKernelG' I0 (fun _ _ ↦ 1) h0 q.1.1).2.2 q.1.2 *
          ((q.2.out : carayolSimilAdelic D d) * (c_Ut_s * g_Ut))) =
      (fun q : StepIdxDual' gen w₁ φ₁ K' ↦
        (wordSumKernelG' I0 a0 h0 q.1.1).2.2 q.1.2 *
          ((q.2.out : carayolSimilAdelic D d) * (c_Ut_s * g_Ut))) :=
    funext fun q ↦ by rw [(hind q.1.1).2]
  rw [hI, hh]
  refine congrArg (fun a ↦ gPrimeHeckeSum D τ₀ d w_base _ a _) (funext fun q ↦ ?_)
  have hwk := gPrimeWordsKernel_scale_eq true gen c_s M_det q.1.1 q.1.2
  simp only [↓reduceIte] at hwk
  dsimp only [gPrimeScaledCoeff]
  rw [carayolSimilScaleVal_mul, carayolSimilScaleVal_mul,
    carayolSimilScaleVal_mem_neat_eq_one 𝒪 hNeat' q.2.out.2, one_mul, Rat.cast_mul, mul_zpow, mul_one]
  rw [← (hind q.1.1).2, ← mul_assoc (c_w_op q.1.1.reverse * _) _ _,
    mul_assoc (c_w_op q.1.1.reverse), hwk]

end Lib.HilbertGalois.Carayol
