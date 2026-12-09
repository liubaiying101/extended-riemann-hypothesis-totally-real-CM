module

public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceMatchAux
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceAux
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceMatch
import Lib.HilbertGalois.Carayol.CarayolSimilEllipticScale
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit

/-!
# Bottom-Weight Native `G'` Hecke/Bergman–Woods Hole Elliptic Trace Transfer

Exports `carayol_gPrime_woodsHole_elliptic_trace_zero` (`isDual = true`, `h = 0`, dual level/weight).
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Bottom-weight (`h = 0`) `G'` Bergman–Woods Hole elliptic trace match via dual weight/level. -/
theorem carayol_gPrime_woodsHole_elliptic_trace_zero (D : QuatAlg F) (τ₀ : InfinitePlace F)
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
      χ_base.val.1 e_u = 1 ∧ q_u ∈ carayolDualLevel D K ω_D ∧ Valued.v (e_u.val w₁ - 1) < 1)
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
      (if true then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k else carayolCauchyWeight w τ₀ b.1)
      (if true then χ_base.val.1⁻¹ else χ_base.val.1) K'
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
              (if true then E_dat.ellipticSumZeroE (carayolCauchyRecast hτ b.1)
               else E_dat.ellipticSumTopE (carayolCauchyRecast hτ b.1)) =
                LinearMap.trace ℂ (X b) ((Aop S_words c_w_op b) ^ m) := by
  intro K' X tw χ_eff eig
  have hω_open : IsOpen (ω_D.ker : Set (New.𝔸f F)ˣ) := by
    obtain ⟨z₀, g₀, hz₀⟩ : ∃ z g, f_D z g ≠ 0 := by
      by_contra h; push Not at h; exact hf_ne (by ext z g i; exact congrFun (h z g) i)
    exact Subgroup.isOpen_mono (H₁ := K.comap (carayolQuatScalarUnit D))
      (fun c hc ↦ Units.ext <| sub_eq_zero.mp ((smul_eq_zero.mp
        (by rw [sub_smul, Units.val_one, one_smul, ← hω c z₀ g₀, hf_mem.2.1 _ hc, sub_self])).resolve_right hz₀))
      (hKo.preimage (continuous_quatScalarAdelic D))
  have hcomm : ∀ b : carayolCauchyIdx w τ₀,
      carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k =
        carayolCauchyWeight (carayolDualWeight w k) τ₀ b.1 := fun b ↦ by
    dsimp [carayolDualWeight, carayolCauchyWeight]; congr 1; funext τ; classical split_ifs <;> ring
  have haS_ne (v : New.FinPlace F) (φ_v : _) (hm : IsMaximalCompactAt D K v φ_v) : a_S v ≠ 0 :=
    carayol_aS_ne_zero v φ_v hf_ne (fun z ↦ funext fun g ↦ ha_S v φ_v hm z g)
  have hg_ω (c : (New.𝔸f F)ˣ) (z : UpperHalfPlane) (g : D.QuatAdelic) :
      carayolDualForm D τ₀ w k ω_D f_D z (g * carayolQuatScalarUnit D c) =
        ((ω_D⁻¹ c : ℂˣ) : ℂ) • carayolDualForm D τ₀ w k ω_D f_D z g := by
    have hsc : dualNrdUnit D (carayolQuatScalarUnit D c) = c ^ 2 := Units.ext <| Subtype.ext <| funext fun w' ↦ by
      let r := c.val.val w'; change ((⟨r, 0, 0, 0⟩ : D.atFinPlace w') * star ⟨r, 0, 0, 0⟩).re = r ^ 2; simp [sq]
    ext idx
    change ((ω_D (dualNrdUnit D (g * carayolQuatScalarUnit D c)) : ℂˣ) : ℂ)⁻¹ *
        f_D z (g * carayolQuatScalarUnit D c) idx =
      ((ω_D⁻¹ c : ℂˣ) : ℂ) * (((ω_D (dualNrdUnit D g) : ℂˣ) : ℂ)⁻¹ * f_D z g idx)
    rw [map_mul, hsc, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, mul_inv,
      congrFun (hω c z g) idx]
    change _ * (((ω_D c : ℂˣ) : ℂ) * f_D z g idx) = _
    simp [sq, Units.val_inv_eq_inv_val]; field_simp [Units.ne_zero _]
  have hχ_inv (a : (New.𝔸f F)ˣ) :
      χ_base.val.1⁻¹ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D⁻¹ a := by
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, hχ_ext a]
  have hg_ext_ne : carayolSimilExtend (carayolDualForm D τ₀ w k ω_D f_D) χ_base.val.1⁻¹ ≠ 0 := by
    intro h0; apply h_ext_ne; ext z g i
    obtain ⟨e, q, hg⟩ := carayolSimilAdelic_factor_quat_cm g
    have hval := congrFun (congrFun (congrFun h0 z) g) i
    rw [carayolSimilExtend_apply hg_ω hχ_inv z g hg] at hval
    simp only [carayolDualForm] at hval
    have hfq0 : f_D z q i = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hval).resolve_left (Units.ne_zero _))).resolve_left
        (inv_ne_zero (Units.ne_zero _))
    rw [carayolSimilExtend_apply hω hχ_ext z g hg]; simp [hfq0]
  obtain ⟨Aop_dual, hAop⟩ := gPrime_trace_match_core D τ₀ hF hindef hsplit hw_ge hw3 hw_wt 𝒪
    (isOpen_carayolDualLevel hKo hω_open) w₁ hstar₁ φ₁
    (isMaximalCompactAt_carayolDualLevel _ φ₁ hmax₁ hf_mem.2.1 hf_ne hω) true rfl hcomm
    (carayolDualForm_mem hF hindef hw_ge hw_wt hf_mem hf_ne hω) (carayolDualForm_ne_zero hf_ne)
    hg_ω χ_base hn₁ hn₂ hχ_inv hg_ext_ne hKo₀ hNeat₀ hK₀_v₁
    (fun u hu ↦ let ⟨e_u, q_u, ho, hu_eq, he, hq, hv⟩ := hK₀_compat u hu
      ⟨e_u, q_u, ho, hu_eq, by simp [he], hq, hv⟩)
    gen hK₀_split c_s e_c hc_fac hc_int hc_star eig
    (aT_b := fun v ↦ (a_S v)⁻¹ * a_T v) (aS_b := fun v ↦ (a_S v)⁻¹)
    (carayolDualForm_heckeT _ φ₁ hmax₁ hf_mem.2.1 hf_ne hω (ha_T _ φ₁ hmax₁)
      (fun z ↦ funext fun g ↦ ha_S _ φ₁ hmax₁ z g))
    (carayolDualForm_heckeS _ φ₁ hf_ne hω (fun z ↦ funext fun g ↦ ha_S _ φ₁ hmax₁ z g)).2
    (fun s ↦ ⟨isMaximalCompactAt_carayolDualLevel _ _ (gen s).hmax hf_mem.2.1 hf_ne hω,
      carayolDualForm_heckeT _ (gen s).φ_v (gen s).hmax hf_mem.2.1 hf_ne hω (ha_T _ (gen s).φ_v (gen s).hmax)
        (fun z ↦ funext fun g ↦ ha_S _ (gen s).φ_v (gen s).hmax z g),
      fun z g ↦ congrFun ((carayolDualForm_heckeS _ (gen s).φ_v hf_ne hω
        (fun z ↦ funext fun g ↦ ha_S _ (gen s).φ_v (gen s).hmax z g)).2 z) g,
      by have h0 := haS_ne _ _ (gen s).hmax
         have hχ0 : (χ_base.val.1 (New.locIdele (star (gen s).w) (New.uniformizer (star (gen s).w))) : ℂ) ≠ 0 :=
           Units.ne_zero _
         cases h : (gen s).isT <;>
           (simp [eig, χ_eff, tw, carayolSplitHeckeEig, h]; field_simp [h0, hχ0]; exact Or.inl trivial)⟩)
  let eX (b : carayolCauchyIdx w τ₀) := indefGPrimeFormsEquivOfEqChar (D := D) (τ₀ := τ₀) (hsplit := hsplit)
    (hcomm b) (by simp : χ_base.val.1⁻¹ = if true = true then χ_base.val.1⁻¹ else χ_base.val.1)
    (carayolSimilProIwahoriAt w₁ φ₁ K₀)
  refine ⟨fun S_words c_w_op b ↦ (eX b).symm.toLinearMap ∘ₗ Aop_dual S_words c_w_op b ∘ₗ (eX b).toLinearMap,
    fun S_words c_w_op hc ↦ ⟨fun hN ↦ (hAop S_words c_w_op hc).1 (nilpotent_conj_iff_gPrime (eX _) _ hN),
      fun m hm ↦ ?_⟩⟩
  obtain ⟨ι_b, I_b, a_b, h_b, E_dat, hD, hτ, N_glob, C_geom, comp, orb, hN, hC, h𝒪, he0, hg0, hb_ord,
    hw_inv, h_stab, hpar, hinj, hcov, horb, htr⟩ := (hAop S_words c_w_op hc).2 m hm
  exact ⟨ι_b, I_b, a_b, h_b, E_dat, hD, hτ, N_glob, C_geom, comp, orb, hN, hC, h𝒪, he0, hg0, hb_ord,
    hw_inv, h_stab, hpar, hinj, hcov, horb, fun b ↦ by dsimp only; rw [htr b, trace_conj_pow_eq_gPrime]⟩

end Lib.HilbertGalois.Carayol
