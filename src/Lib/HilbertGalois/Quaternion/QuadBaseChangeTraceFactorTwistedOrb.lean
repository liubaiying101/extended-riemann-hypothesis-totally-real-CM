module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedOrbTerms
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedTerms
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedTorus
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorProj
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorRestricted
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorRestricted2
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedBundleEval
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedBundleSupp
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnfold
import Mathlib.Tactic.Lemma

/-!
# Twisted adelic-to-local orbital factorization

* `twisted_orbital_shifted_pureTensor_eq_prod`:
  global-to-local factorization of the shifted twisted elliptic orbital sum for `pureTensorGL2`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

private lemma splitLocGLEquivAt_scalar {d : ℕ} {v : New.FinPlace F}
    {w : New.FinPlace (quadExtField F d)}
    (hb : w.below F = v) (hr : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = v.q)
    (u : (New.LocField w)ˣ) :
    splitLocGLEquivAt F hb hr hq (Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.map (splitLocRingEquivAt F hb hr hq).symm.toRingHom.toMonoidHom u)) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) u := by
  subst hb
  exact Units.ext (Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [splitLocGLEquivAt, splitLocGLEquiv, splitLocRingEquivAt,
        Matrix.GeneralLinearGroup.coe_scalar])

private lemma splitLocGLEquivAt_scalar_mul {d : ℕ} {v : New.FinPlace F}
    {w : New.FinPlace (quadExtField F d)}
    (hb : w.below F = v) (hr : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = v.q)
    (u : (New.LocField w)ˣ) (x : GL (Fin 2) (New.LocField v)) :
    splitLocGLEquivAt F hb hr hq (Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.map (splitLocRingEquivAt F hb hr hq).symm.toRingHom.toMonoidHom u)⁻¹ * x) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ * splitLocGLEquivAt F hb hr hq x := by
  rw [map_mul, map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)), map_inv,
    splitLocGLEquivAt_scalar, ← map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2))]

private lemma twistedLocBundle_prod_split {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) (s : (New.𝔸f (quadExtField F d))ˣ)
    (f₀ f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (hf₀' : ∀ w x, f₀' w x = f₀ w (Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.map (adeleEvalRingHom w).toMonoidHom s)⁻¹ * x))
    {v : New.FinPlace F} (h : isSplitPlace F (d := d) v) :
    let b := twistedLocBundle F h2 hσ 𝔫 γ f₀' v
    (∑' q : DoubleCoset.Quotient (b.T : Set b.G) (b.K : Set b.G),
        (Nat.card (b.M ⧸ (b.T ⊓ b.K.map (MulAut.conj q.out).toMonoidHom).subgroupOf b.M) : ℂ) *
          b.fn q.out) =
      twistedLocOrbitalTerm F h2 hσ 𝔫 γ s f₀ v := by
  intro b
  have hb : b = splitLocBundle F 𝔫 γ f₀' h := twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h
  clear_value b; subst hb
  dsimp only [splitLocBundle, instGroupTwistedLocBundle]
  rw [twistedLocOrbitalTerm, dite_eq_left_of_eq_true (eq_true h)]
  refine tsum_congr fun q ↦ ?_
  let w₁ := h.choose; let w₂ := h.choose_spec.choose; let hs := h.choose_spec.choose_spec
  let E₁ := splitLocGLEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
  let E₂ := splitLocGLEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
  refine congrArg₂ (· * ·) (commensIndex_of_le (inf_conj_le_maxCompactSubgroup_splitTwistedZ F
    (E₁.symm (evalGL w₁ (diagEmb γ))) (E₂.symm (evalGL w₂ (diagEmb γ)))
    (isCompact_localK1_factor 𝔫 v) (isCompact_localK1_factor 𝔫 v) q.out)).symm ?_
  rw [hf₀', hf₀', splitLocGLEquivAt_scalar_mul F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1,
    splitLocGLEquivAt_scalar_mul F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1]; rfl

private lemma twistedLocBundle_prod_nonsplit {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) (s : (New.𝔸f (quadExtField F d))ˣ)
    (f₀ f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (hf₀' : ∀ w x, f₀' w x = f₀ w (Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.map (adeleEvalRingHom w).toMonoidHom s)⁻¹ * x))
    {v : New.FinPlace F} (h : ¬ isSplitPlace F (d := d) v) :
    let b := twistedLocBundle F h2 hσ 𝔫 γ f₀' v
    (∑' q : DoubleCoset.Quotient (b.T : Set b.G) (b.K : Set b.G),
        (Nat.card (b.M ⧸ (b.T ⊓ b.K.map (MulAut.conj q.out).toMonoidHom).subgroupOf b.M) : ℂ) *
          b.fn q.out) =
      twistedLocOrbitalTerm F h2 hσ 𝔫 γ s f₀ v := by
  intro b
  have hb : b = nonSplitLocBundle F h2 hσ 𝔫 γ f₀' h := twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h
  clear_value b; subst hb
  dsimp only [nonSplitLocBundle, instGroupTwistedLocBundle]
  rw [twistedLocOrbitalTerm, dite_eq_right_of_eq_false (eq_false h)]
  refine tsum_congr fun q ↦ ?_
  let hw := nonSplitWitness F h2 hσ h; let w := hw.choose
  refine congrArg₂ (· * ·) (commensIndex_of_le (inf_conj_le_maxCompactSubgroup_nonSplitTwistedZ F
    hw.choose_spec.2.1 (evalGL w (diagEmb γ))
    (isCompact_localK1_factor (quadExtLevel F d 𝔫) w) q.out)).symm ?_
  rw [hf₀']; rfl

private lemma twisted_orbital_hsupp_global [NumberField.IsTotallyReal F]
    {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    (𝔫 : (Ideal (𝓞 F))⁰) (S : Finset (New.FinPlace F))
    (hSram : ∀ v ∈ quadRamSet F d, v ∈ S) (hSn : ∀ v, v.asIdeal ∣ 𝔫.1 → v ∈ S)
    (hSδ : ∀ v, evalGL v (diagEmb δ) ∉ New.localIntGL (Fin 2) v → v ∈ S)
    (hS2 : ∀ v, Valued.v (2 : New.LocField v) ≠ 1 → v ∈ S)
    (hSΔ : ∀ v, Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 -
      4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) ≠ 1 → v ∈ S)
    (hSγ : ∀ w : New.FinPlace (quadExtField F d),
      evalGL w (diagEmb γ) ∉ New.localIntGL (Fin 2) w → w.below F ∈ S)
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (hf₀' : ∀ w ∈ placesAboveFinset F h2 S, IsLocalTestFn (localK1 (quadExtLevel F d 𝔫) w) (f₀' w)) :
    Set.Finite {q : DoubleCoset.Quotient (adelicTwistedCent F d γ : Set _)
        (K1 (quadExtLevel F d 𝔫) : Set _) |
      pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (placesAboveFinset F h2 S) f₀'
        (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out) ≠ 0} := by
  have hT := twistedLocBundle_hT F h2 hσ 𝔫 γ f₀'
  have hK := twistedLocBundle_hK F h2 hσ 𝔫 γ f₀'
  have hreal := twistedLocBundle_hreal F hd.pos h2 hσ 𝔫 γ f₀'
  have hfinK := twistedLocBundle_hfinK F h2 hσ 𝔫 γ f₀'
  have hf_supp := twistedLocBundle_hf_supp F hd hd8 h2 hσ hnorm 𝔫 S hSram hSn hSδ hS2 hSΔ hSγ f₀'
  have hf_eval_conj := twistedLocBundle_hf_eval_conj F h2 hσ 𝔫 γ S f₀'
  have hfn_inv := twistedLocBundle_hfn_inv F hd.pos h2 hσ 𝔫 γ S f₀' hf₀'
  have hsuppL := twistedLocBundle_hsuppL F h2 hσ hδ hnorm 𝔫 S f₀' hf₀'
  let e : (∀ v : S, DoubleCoset.Quotient
        ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).T : Set (twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).G)
        ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).K : Set (twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).G)) → _ :=
    fun x ↦ DoubleCoset.mk (adelicTwistedCent F d γ) (K1 (quadExtLevel F d 𝔫))
      (hreal S fun v ↦ if hv : v ∈ S then (x ⟨v, hv⟩).out else 1).choose
  refine ((Set.Finite.pi fun v ↦ hsuppL v.1 v.2).image e).subset fun q hq ↦ ?_
  let x : ∀ v : S, DoubleCoset.Quotient
      ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).T : Set (twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).G)
      ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).K : Set (twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).G) :=
    fun v ↦ DoubleCoset.mk (twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).T
      (twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).K ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).pi q.out)
  have hK_conj : ∀ w ∉ placesAboveFinset F h2 S,
      evalGL w (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out) ∈ localK1 (quadExtLevel F d 𝔫) w :=
    fun w hw ↦ by
      by_contra hnot; apply hq; dsimp only [Set.mem_ofPred_eq, pureTensorGL2]
      rw [ite_eq_right (not_forall.mpr ⟨w, not_imp.mpr ⟨hw, hnot⟩⟩)]
  refine ⟨x, fun v _ ↦ ?_, ?_⟩
  · obtain ⟨t, ht, k, hk, h2'⟩ := DoubleCoset.mk_out_eq_mul
      (twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).T (twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).K
      ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).pi q.out)
    change (twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).fn (x v).out ≠ 0
    dsimp only [x]; rw [h2', hfn_inv v.1 v.2 t ht k hk ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v.1).pi q.out)]
    by_contra h0; apply hq
    rw [hf_eval_conj q.out hK_conj]; exact Finset.prod_eq_zero v.2 h0
  · rw [← DoubleCoset.out_eq' q]
    exact DoubleCoset.eq.mpr (restrictedFactor_exists_doubleCoset_lift
      (fun v ↦ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).pi)
      (fun v ↦ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).T)
      (fun v ↦ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).K)
      (adelicTwistedCent F d γ) (K1 (quadExtLevel F d 𝔫)) hT hK hreal (S ∪ (hfinK q.out).toFinset)
      (fun v ↦ by
        by_cases hv : v ∈ S
        · obtain ⟨t, ht, k, hk, h2'⟩ := DoubleCoset.mk_out_eq_mul
            (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).T (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).K
            ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v).pi q.out)
          exact ⟨t⁻¹, (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).T.inv_mem ht,
            k⁻¹, (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).K.inv_mem hk,
            by rw [(hreal S _).choose_spec v, ite_eq_left hv, dite_eq_left_of_eq_true (eq_true hv)]
               simp only [x, h2']; group⟩
        · obtain ⟨t, ht, k, hk, h2'⟩ := hf_supp q.out hq v hv
          exact ⟨t, ht, k, hk, by rw [(hreal S _).choose_spec v, ite_eq_right hv, h2', mul_one]⟩)
      (fun v hv ↦ by
        rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv
        exact ⟨by rw [(hreal S _).choose_spec v, ite_eq_right hv.1]
                  exact (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).K.one_mem, hv.2⟩))

private lemma twisted_orbital_unfold_torus [NumberField.IsTotallyReal F]
    {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ) (htr : δ.1.trace ≠ 0)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    (𝔫 : (Ideal (𝓞 F))⁰) (S : Finset (New.FinPlace F))
    (hSram : ∀ v ∈ quadRamSet F d, v ∈ S) (hSn : ∀ v, v.asIdeal ∣ 𝔫.1 → v ∈ S)
    (hSδ : ∀ v, evalGL v (diagEmb δ) ∉ New.localIntGL (Fin 2) v → v ∈ S)
    (hS2 : ∀ v, Valued.v (2 : New.LocField v) ≠ 1 → v ∈ S)
    (hSΔ : ∀ v, Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 -
      4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) ≠ 1 → v ∈ S)
    (hSγ : ∀ w : New.FinPlace (quadExtField F d),
      evalGL w (diagEmb γ) ∉ New.localIntGL (Fin 2) w → w.below F ∈ S)
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (hf₀' : ∀ w ∈ placesAboveFinset F h2 S, IsLocalTestFn (localK1 (quadExtLevel F d 𝔫) w) (f₀' w)) :
    ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ),
        (quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ *
          pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (placesAboveFinset F h2 S) f₀'
            (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out) =
      (Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ)⁻¹ *
        twistedTorusVolumeFactor F d γ 𝔫 *
        ∏ v ∈ S, ∑' q : DoubleCoset.Quotient
            ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v).T : Set (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).G)
            ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v).K : Set (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).G),
          (Nat.card ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v).M ⧸
            ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v).T ⊓
              (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).K.map (MulAut.conj q.out).toMonoidHom).subgroupOf
              (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).M) : ℂ) *
            (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).fn q.out := by
  have _ := isTotallyReal_quadExtField F hd.pos
  let F₀ := quadExtField F d; let 𝔫₀ := quadExtLevel F d 𝔫; let S₀ := placesAboveFinset F h2 S
  have hφ₀ : IsGL2TestFn (K1 𝔫₀) (pureTensorGL2 (localK1 𝔫₀) S₀ f₀') :=
    isGL2TestFn_pureTensorGL2 (mem_K1_iff_forall_evalAt_factor 𝔫₀) S₀ hf₀'
  let T_A := adelicTwistedCent F d γ; let L₀ := (quadTwistedStrictCent F d γ).map diagEmb
  let M₀ := adelicTwistedCentMax F d γ; let K₀ := K1 𝔫₀
  let g_fn : GL (Fin 2) (New.𝔸f F₀) → ℂ :=
    fun a ↦ pureTensorGL2 (localK1 𝔫₀) S₀ f₀' (a⁻¹ * diagEmb γ * quadSigmaGL2Adele F d a)
  have hg_T : ∀ t ∈ T_A, ∀ x, g_fn (t * x) = g_fn x := fun t ht x ↦ by
    have hc : t⁻¹ * diagEmb γ * quadSigmaGL2Adele F d t = diagEmb γ := by nth_rw 1 [← (ht : _ = _)]; group
    dsimp only [g_fn]
    rw [show (t * x)⁻¹ * diagEmb γ * quadSigmaGL2Adele F d (t * x) =
        x⁻¹ * (t⁻¹ * diagEmb γ * quadSigmaGL2Adele F d t) * quadSigmaGL2Adele F d x
      by rw [map_mul]; group, hc]
  have hg_K : ∀ k ∈ K₀, ∀ x, g_fn (x * k) = g_fn x := fun k hk x ↦ by
    dsimp only [g_fn]
    rw [show (x * k)⁻¹ * diagEmb γ * quadSigmaGL2Adele F d (x * k) =
        k⁻¹ * (x⁻¹ * diagEmb γ * quadSigmaGL2Adele F d x) * quadSigmaGL2Adele F d k
      by rw [map_mul]; group, hφ₀.2.1 _ (quadSigmaGL2Adele_mem_K1 F 𝔫 hk), hφ₀.1 k⁻¹ (K₀.inv_mem hk)]
  have hg_rel : ∀ g₁ g₂, (genDoubleCoset diagEmb K₀ (quadTwistedStrictCent F d γ)).r g₁ g₂ →
      g_fn g₁ = g_fn g₂ := fun _ _ ⟨t, u, h⟩ ↦ by
    rw [h, hg_K u.1 u.2, hg_T (diagEmb t.1) (quadTwistedStrictCent_map_le_adelicTwistedCent F d γ ⟨t.1, t.2, rfl⟩)]
  rw [twistedProj_orbital_eq_strict F hd.pos h2 hσ 𝔫 hδ htr hnorm hφ₀]
  change (Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ)⁻¹ *
      ∑' r : Quotient (genDoubleCoset diagEmb K₀ (quadTwistedStrictCent F d γ)),
        (genStabCard diagEmb K₀ (gl2CenterUnitsIn 𝔫₀ ⊓ quadTwistedStrictCent F d γ)
          (quadTwistedStrictCent F d γ) r.out : ℂ)⁻¹ * g_fn r.out = _
  rw [tsum_genDoubleCoset_map_eq diagEmb diagEmb_inj K₀ (gl2CenterUnitsIn 𝔫₀ ⊓ quadTwistedStrictCent F d γ)
      (quadTwistedStrictCent F d γ)
      (fun t _ z hz ↦ by
        have hc := quadTwistedStrictCent_inter_Z0_map_comm F d 𝔫 γ _ ⟨z, hz, rfl⟩ (diagEmb t)
        have htz : t * z * t⁻¹ = z := diagEmb_inj (by rw [map_mul, map_mul, map_inv, ← hc]; group)
        rwa [htz])
      g_fn hg_rel,
    global_torus_unfold_sum T_A L₀ M₀ ((gl2CenterUnitsIn 𝔫₀ ⊓ quadTwistedStrictCent F d γ).map diagEmb) K₀
      (adelicTwistedCent_comm F hd h2 hσ hδ hnorm) (quadTwistedStrictCent_map_le_adelicTwistedCent F d γ)
      (adelicTwistedCentMax_le_adelicTwistedCent F d γ) (quadTwistedStrictCent_inter_Z0_map_le F d 𝔫 γ)
      (quadTwistedStrictCent_inter_Z0_map_comm F d 𝔫 γ) (adelicTwistedCent_inf_K1_conj_le_max F hd h2 hσ hδ hnorm 𝔫)
      (finite_adelicTwistedCent_quot_fib F hd h2 hσ hδ hnorm 𝔫)
      (finite_adelicTwistedCentMax_quot_K1_conj F hd h2 hσ hδ hnorm 𝔫)
      (finite_adelicTwistedCent_quot_LU F hd h2 hσ hδ hnorm 𝔫)
      (finite_adelicTwistedCent_quot_sup_max F hd h2 hσ hδ hnorm 𝔫)
      (finite_adelicTwistedCent_quot_LM F hd h2 hσ hδ hnorm 𝔫) g_fn hg_T hg_K
      (twisted_orbital_hsupp_global F hd hd8 h2 hσ hδ hnorm 𝔫 S hSram hSn hSδ hS2 hSΔ hSγ f₀' hf₀'),
    restricted_doubleCoset_sum_factor
      (fun v ↦ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).pi)
      (fun v ↦ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).T)
      (fun v ↦ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).K)
      (fun v ↦ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).M)
      T_A K₀ M₀
      (twistedLocBundle_hT F h2 hσ 𝔫 γ f₀') (twistedLocBundle_hK F h2 hσ 𝔫 γ f₀')
      (twistedLocBundle_hM F h2 hσ 𝔫 γ f₀') (twistedLocBundle_hreal F hd.pos h2 hσ 𝔫 γ f₀')
      (twistedLocBundle_hfinK F h2 hσ 𝔫 γ f₀') (adelicTwistedCent_comm F hd h2 hσ hδ hnorm) S
      (twistedLocBundle_hMoff F hd h2 hσ hnorm 𝔫 S hSram hSn hSδ hS2 hSΔ hSγ f₀')
      (fun v ↦ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).fn) g_fn hg_T hg_K
      (fun a ha ↦ twistedLocBundle_hf_supp F hd hd8 h2 hσ hnorm 𝔫 S hSram hSn hSδ hS2 hSΔ hSγ f₀' a ha)
      (twistedLocBundle_hf_eval F hd.pos h2 hσ 𝔫 γ S hSn hSγ f₀')
      (twistedLocBundle_hsuppL F h2 hσ hδ hnorm 𝔫 S f₀' hf₀'),
    mul_assoc]
  rfl

private lemma twisted_orbital_hshift_eq {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (𝔫 : (Ideal (𝓞 F))⁰) (S : Finset (New.FinPlace F))
    (hSn : ∀ v, v.asIdeal ∣ 𝔫.1 → v ∈ S)
    (s : (New.𝔸f (quadExtField F d))ˣ)
    (hSs : ∀ w : New.FinPlace (quadExtField F d), Valued.v (s.1 w) ≠ 1 → w.below F ∈ S)
    (f₀ : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (placesAboveFinset F h2 S) f₀ (scalarGL s⁻¹ * g) =
      pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (placesAboveFinset F h2 S)
        (fun w x ↦ f₀ w (Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (adeleEvalRingHom w).toMonoidHom s)⁻¹ * x)) g := by
  let 𝔫₀ := quadExtLevel F d 𝔫; let S₀ := placesAboveFinset F h2 S
  let sw (w : New.FinPlace (quadExtField F d)) : (New.LocField w)ˣ :=
    Units.map (adeleEvalRingHom w).toMonoidHom s
  have hw_ndvd {w : New.FinPlace (quadExtField F d)} (hwS : w ∉ S₀) : ¬ w.asIdeal ∣ 𝔫₀.1 := fun hdvd ↦
    hwS ((mem_placesAboveFinset F h2 S w).mpr
      (hSn (w.below F) (Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp hdvd)))))
  have hev (w : New.FinPlace (quadExtField F d)) :
      evalGL w (scalarGL s⁻¹ * g) = Matrix.GeneralLinearGroup.scalar (Fin 2) (sw w)⁻¹ * evalGL w g := by
    have hs0 : evalGL w (scalarGL s) = Matrix.GeneralLinearGroup.scalar (Fin 2) (sw w) :=
      Units.ext (Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [evalGL, sw, scalarGL, Matrix.GeneralLinearGroup.coe_scalar])
    rw [map_mul, show scalarGL s⁻¹ = (scalarGL s)⁻¹ from
      map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)) s, map_inv, hs0,
      ← map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2))]
  have hiff : (∀ w ∉ S₀, evalGL w (scalarGL s⁻¹ * g) ∈ localK1 𝔫₀ w) ↔
      (∀ w ∉ S₀, evalGL w g ∈ localK1 𝔫₀ w) := forall₂_congr fun w hw ↦ by
    have hs1 : Valued.v (((sw w)⁻¹ : (New.LocField w)ˣ) : New.LocField w) = 1 := by
      have hs' : Valued.v (s.1 w) = 1 := by_contra fun h ↦ hw ((mem_placesAboveFinset F h2 S w).mpr (hSs w h))
      rw [Units.val_inv_eq_inv_val, map_inv₀, show (sw w : New.LocField w) = s.1 w from rfl, hs', inv_one]
    rw [hev w, localK1_eq_localIntGL_of_not_dvd_factor 𝔫₀ (hw_ndvd hw)]
    exact (New.localIntGL (Fin 2) w).mul_mem_cancel_left (scalar_mem_localIntGL_of_val_eq_one w hs1)
  dsimp only [pureTensorGL2]
  change (if ∀ w ∉ S₀, evalGL w (scalarGL s⁻¹ * g) ∈ localK1 𝔫₀ w then _ else 0) =
    if ∀ w ∉ S₀, evalGL w g ∈ localK1 𝔫₀ w then _ else 0
  by_cases hc : ∀ w ∉ S₀, evalGL w g ∈ localK1 𝔫₀ w
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    exact Finset.prod_congr rfl fun w _ ↦ congrArg (f₀ w) (hev w)
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]

/-- **M4**: Shifted twisted adelic-to-local orbital factorization for `pureTensorGL2`. -/
theorem twisted_orbital_shifted_pureTensor_eq_prod [NumberField.IsTotallyReal F]
    {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ) (htr : δ.1.trace ≠ 0)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    (𝔫 : (Ideal (𝓞 F))⁰) (S : Finset (New.FinPlace F))
    (hSram : ∀ v ∈ quadRamSet F d, v ∈ S) (hSn : ∀ v, v.asIdeal ∣ 𝔫.1 → v ∈ S)
    (hSδ : ∀ v, evalGL v (diagEmb δ) ∉ New.localIntGL (Fin 2) v → v ∈ S)
    (hS2 : ∀ v, Valued.v (2 : New.LocField v) ≠ 1 → v ∈ S)
    (hSΔ : ∀ v, Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 -
      4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) ≠ 1 → v ∈ S)
    (hSγ : ∀ w : New.FinPlace (quadExtField F d),
      evalGL w (diagEmb γ) ∉ New.localIntGL (Fin 2) w → w.below F ∈ S)
    (s : (New.𝔸f (quadExtField F d))ˣ)
    (hSs : ∀ w : New.FinPlace (quadExtField F d), Valued.v (s.1 w) ≠ 1 → w.below F ∈ S)
    (f₀ : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (hf₀ : ∀ w ∈ placesAboveFinset F h2 S, IsLocalTestFn (localK1 (quadExtLevel F d 𝔫) w) (f₀ w)) :
    ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ),
        (quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ *
          pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (placesAboveFinset F h2 S) f₀
            (scalarGL s⁻¹ * (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out)) =
      (Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ)⁻¹ *
        twistedTorusVolumeFactor F d γ 𝔫 * ∏ v ∈ S, twistedLocOrbitalTerm F h2 hσ 𝔫 γ s f₀ v := by
  let f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ := fun w x ↦
    f₀ w (Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.map (adeleEvalRingHom w).toMonoidHom s)⁻¹ * x)
  have hf₀' : ∀ w ∈ placesAboveFinset F h2 S, IsLocalTestFn (localK1 (quadExtLevel F d 𝔫) w) (f₀' w) :=
    fun w hw ↦ isLocalTestFn_shift_scalar (hf₀ w hw) _
  have htsum :
      (∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ),
        (quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ *
          pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (placesAboveFinset F h2 S) f₀
            (scalarGL s⁻¹ * (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out))) =
      ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ),
        (quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ *
          pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (placesAboveFinset F h2 S) f₀'
            (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out) :=
    tsum_congr fun q ↦ congrArg ((quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ * ·)
      (twisted_orbital_hshift_eq F h2 𝔫 S hSn s hSs f₀ (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out))
  rw [htsum, twisted_orbital_unfold_torus F hd hd8 h2 hσ hδ htr hnorm 𝔫 S hSram hSn hSδ hS2 hSΔ hSγ f₀' hf₀']
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun v _ ↦ ?_)
  by_cases h : isSplitPlace F (d := d) v
  · exact twistedLocBundle_prod_split F h2 hσ 𝔫 γ s f₀ f₀' (fun _ _ ↦ rfl) h
  · exact twistedLocBundle_prod_nonsplit F h2 hσ 𝔫 γ s f₀ f₀' (fun _ _ ↦ rfl) h

end Lib.HilbertGalois
