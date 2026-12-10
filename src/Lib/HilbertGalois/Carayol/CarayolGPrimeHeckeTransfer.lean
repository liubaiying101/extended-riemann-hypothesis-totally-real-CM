module

public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceMatchAux
import Lib.HilbertGalois.Carayol.CarayolGPrimeHeckeTransferTop
import Lib.HilbertGalois.Carayol.CarayolGPrimeHeckeTransferZero

/-!
# Native `G'` Hecke/Bergman–Woods Hole Elliptic Trace Transfer

Exports the unified (`isDual`-parameterized), top-weight (`h = w.k τ₀ - 1`), and bottom-weight
(`h = 0`) `G'` trace/transfer theorems:
* `carayol_gPrime_woodsHole_elliptic_trace_unif`
* `carayol_gPrime_woodsHole_elliptic_trace_top` (re-exported via `public import`)
* `carayol_gPrime_woodsHole_elliptic_trace_zero` (re-exported via `public import`)
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Unified (`isDual`-parameterized) `G'` Bergman–Woods Hole elliptic trace match. -/
theorem carayol_gPrime_woodsHole_elliptic_trace_unif (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {k : ℕ}
    (hw_ge : ∀ τ, 2 ≤ w.k τ) (hw3 : 3 ≤ w.k τ₀)
    (hw_wt : ∀ τ, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hmax₁ : IsMaximalCompactAt D K (w₁.below F) φ₁)
    {f_D : IndefQuatFn D τ₀ w} (hf_mem : f_D ∈ IndefQuatForms D τ₀ hsplit w K) (hf_ne : f_D ≠ 0)
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (hn₁ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ)
    (hn₂ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ)
    (hχ_ext : ∀ a : (New.𝔸f F)ˣ,
      χ_base.val.1 (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (h_ext_ne : carayolSimilExtend f_D χ_base.val.1 ≠ 0)
    (isDual : Bool) {K₀ : Subgroup (carayolSimilAdelic D d)}
    (hKo₀ : IsOpen (K₀ : Set (carayolSimilAdelic D d)))
    (hNeat₀ : CarayolGPrimeNeatLevel D 𝒪 d K₀)
    (hK₀_v₁ : ∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)),
      M.val.det = 1 → ∀ hdet,
      carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈ K₀)
    (hK₀_compat : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
      χ_base.val.1 e_u = 1 ∧ q_u ∈ (if isDual then carayolDualLevel D K ω_D else K) ∧
      Valued.v (e_u.val w₁ - 1) < 1)
    {a_T a_S : New.FinPlace F → ℂ}
    (ha_T : ∀ v φ_v, IsMaximalCompactAt D K v φ_v → indefQuatHeckeT D v φ_v K f_D = a_T v • f_D)
    (ha_S : ∀ v φ_v, IsMaximalCompactAt D K v φ_v →
      ∀ z g, f_D z (g * D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)) = a_S v • f_D z g)
    {σ : Type} (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ_base.val.1 a_T a_S)
    (hK₀_split : ∀ s, ∀ M ∈ New.localIntGL (Fin 2) ((gen s).w.below F),
      carayolSplitUnitElem (gen s).w (gen s).hstar (Units.map (gen s).φ_v.symm.toMonoidHom M) ∈ K₀)
    (c_s : σ → carayolSimilAdelic D d) (e_c : σ → (New.𝔸f (cmCompositum F d))ˣ)
    (hc_fac : ∀ s, (c_s s).1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (e_c s))
    (hc_int : ∀ s, (e_c s).val ∈ New.Ô (cmCompositum F d))
    (hc_star : ∀ s, Valued.v ((e_c s).val (star (gen s).w) * (carayolLocFieldIncl d (star (gen s).w)
      (carayolLocCast (star_place_below_eq (gen s).w) (New.uniformizer ((gen s).w.below F)).1))⁻¹) ≤ 1) :
    let K' := carayolSimilProIwahoriAt w₁ φ₁ K₀
    let X := fun b : carayolCauchyIdx w τ₀ ↦ IndefGPrimeForms D τ₀ hsplit d
      (if isDual then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k else carayolCauchyWeight w τ₀ b.1)
      (if isDual then χ_base.val.1⁻¹ else χ_base.val.1) K'
    let tw : σ → ℂ := fun s ↦ ((carayolSimilScaleVal (c_s s) : ℚ) : ℂ) ^ (-∑ τ : InfinitePlace F, w.detPow τ)
    let χ_eff : σ → ℂ := fun s ↦ tw s * (χ_base.val.1 (e_c s) : ℂ)
    let eig : σ → ℂ := fun s ↦ if (gen s).isT
      then χ_eff s * carayolSplitHeckeEig (gen s) else (χ_eff s) ^ 2 * carayolSplitHeckeEig (gen s)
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
  · exact carayol_gPrime_woodsHole_elliptic_trace_top D τ₀ hF hindef hsplit hw_ge hw3 hw_wt 𝒪 hKo
      w₁ hstar₁ φ₁ hmax₁ hf_mem hf_ne hω χ_base hn₁ hn₂ hχ_ext h_ext_ne hKo₀ hNeat₀ hK₀_v₁
      hK₀_compat ha_T ha_S gen hK₀_split c_s e_c hc_fac hc_int hc_star
  · exact carayol_gPrime_woodsHole_elliptic_trace_zero D τ₀ hF hindef hsplit hw_ge hw3 hw_wt 𝒪 hKo
      w₁ hstar₁ φ₁ hmax₁ hf_mem hf_ne hω χ_base hn₁ hn₂ hχ_ext h_ext_ne hKo₀ hNeat₀ hK₀_v₁
      hK₀_compat ha_T ha_S gen hK₀_split c_s e_c hc_fac hc_int hc_star

end Lib.HilbertGalois.Carayol
