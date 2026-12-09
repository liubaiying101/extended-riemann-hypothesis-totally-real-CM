module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedBundle
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedBundleSupp
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalTorus
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnram
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnramInert
import Mathlib.Tactic.Lemma

/-!
# Off-support and evaluation lemmas for `TwistedLocBundle`

Verifies `twistedLocBundle_hMoff`, `twistedLocBundle_hf_supp`, `twistedLocBundle_hf_eval_conj`,
and `twistedLocBundle_hf_eval`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

lemma twistedLocBundle_hMoff [NumberField.IsTotallyReal F] {d : ℕ} (hd : d.Prime)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {δ : GL (Fin 2) F} {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    (𝔫 : (Ideal (𝓞 F))⁰) (S : Finset (New.FinPlace F))
    (hSram : ∀ v ∈ quadRamSet F d, v ∈ S) (hSn : ∀ v, v.asIdeal ∣ 𝔫.1 → v ∈ S)
    (hSδ : ∀ v, evalGL v (diagEmb δ) ∉ New.localIntGL (Fin 2) v → v ∈ S)
    (hS2 : ∀ v, Valued.v (2 : New.LocField v) ≠ 1 → v ∈ S)
    (hSΔ : ∀ v, Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 -
      4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) ≠ 1 → v ∈ S)
    (hSγ : ∀ w : New.FinPlace (quadExtField F d),
      evalGL w (diagEmb γ) ∉ New.localIntGL (Fin 2) w → w.below F ∈ S)
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ) :
    ∀ v ∉ S, (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).M ≤
      (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).T ⊓ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).K :=
  fun v hv ↦ by
  have hδv : evalGL v (diagEmb δ) ∈ New.localIntGL (Fin 2) v := by_contra fun h ↦ hv (hSδ v h)
  have h2v : Valued.v (2 : New.LocField v) = 1 := by_contra fun h ↦ hv (hS2 v h)
  have hΔv : Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 -
      4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) = 1 := by_contra fun h ↦ hv (hSΔ v h)
  have hn : ¬ v.asIdeal ∣ 𝔫.1 := fun h ↦ hv (hSn v h)
  by_cases h : isSplitPlace F (d := d) v
  · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
    rw [twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h] at hb; subst b
    dsimp only [splitLocBundle, instGroupTwistedLocBundle]
    let w₁ := h.choose; let w₂ := h.choose_spec.choose; let hs := h.choose_spec.choose_spec
    have hγ₁K : (splitLocGLEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1).symm
        (evalGL w₁ (diagEmb γ)) ∈ New.localIntGL (Fin 2) v :=
      (splitLocGLEquivAt_mem_localIntGL_iff F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 _).mp
        (by rw [MulEquiv.apply_symm_apply]; exact by_contra fun h0 ↦ hv (hs.2.1 ▸ hSγ w₁ h0))
    have hγ₂K : (splitLocGLEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1).symm
        (evalGL w₂ (diagEmb γ)) ∈ New.localIntGL (Fin 2) v :=
      (splitLocGLEquivAt_mem_localIntGL_iff F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 _).mp
        (by rw [MulEquiv.apply_symm_apply]; exact by_contra fun h0 ↦ hv (hs.2.2.1 ▸ hSγ w₂ h0))
    rw [localK1_eq_localIntGL_of_not_dvd_factor 𝔫 hn]
    exact maxCompactSubgroup_splitTwistedZ_le_unram F hγ₁K hγ₂K
      (split_norm_rel F hs.2.1 hs.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
        hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.1 hnorm) h2v hΔv
  · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
    rw [twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h] at hb; subst b
    dsimp only [nonSplitLocBundle, instGroupTwistedLocBundle]
    let hw := nonSplitWitness F h2 hσ h; let w := hw.choose; have hwb := hw.choose_spec.1
    have hinert : w.q = (w.below F).q ^ 2 :=
      hwb.symm ▸ (hw.choose_spec.2.2.1.resolve_right fun he2 ↦ hv (hSram v ⟨w, hwb, he2⟩))
    have hw_ndvd : ¬ w.asIdeal ∣ (quadExtLevel F d 𝔫).1 := fun hdvd ↦
      hv (hwb ▸ hSn (w.below F) (Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp hdvd))))
    rw [localK1_eq_localIntGL_of_not_dvd_factor (quadExtLevel F d 𝔫) hw_ndvd]
    exact maxCompactSubgroup_nonSplitTwistedZ_le_unram F hd h2 hσ hw.choose_spec.2.1 hinert
      (hwb.symm ▸ hδv) (hwb.symm ▸ h2v) (hwb.symm ▸ hΔv) (nonsplit_norm_rel F hw.choose_spec.2.1 hnorm)

lemma twistedLocBundle_hf_supp [NumberField.IsTotallyReal F] {d : ℕ} (hd : d.Prime)
    (hd8 : d % 8 = 1) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {δ : GL (Fin 2) F} {γ : GL (Fin 2) (quadExtField F d)}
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
    (a : GL (Fin 2) (New.𝔸f (quadExtField F d)))
    (ha : pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (placesAboveFinset F h2 S) f₀'
      (a⁻¹ * diagEmb γ * quadSigmaGL2Adele F d a) ≠ 0) :
    ∀ v ∉ S, ∃ t ∈ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).T,
      ∃ k ∈ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).K,
      (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).pi a = t * k := fun v hv ↦ by
  let 𝔫₀ := quadExtLevel F d 𝔫; let S₀ := placesAboveFinset F h2 S
  have hw_ndvd {w : New.FinPlace (quadExtField F d)} (hwS : w ∉ S₀) : ¬ w.asIdeal ∣ 𝔫₀.1 :=
    fun hdvd ↦ hwS ((mem_placesAboveFinset F h2 S w).mpr
      (hSn (w.below F) (Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp hdvd)))))
  have hout : ∀ w : New.FinPlace (quadExtField F d), w.below F = v →
      evalGL w (a⁻¹ * diagEmb γ * quadSigmaGL2Adele F d a) ∈ New.localIntGL (Fin 2) w :=
    fun w hwb ↦ by
      have hwS : w ∉ S₀ := by rw [mem_placesAboveFinset, hwb]; exact hv
      rw [← localK1_eq_localIntGL_of_not_dvd_factor 𝔫₀ (hw_ndvd hwS)]
      by_contra hnot; apply ha; dsimp only [pureTensorGL2]
      rw [ite_eq_right (not_forall.mpr ⟨w, not_imp.mpr ⟨hwS, hnot⟩⟩)]
  have hδv : evalGL v (diagEmb δ) ∈ New.localIntGL (Fin 2) v := by_contra fun h ↦ hv (hSδ v h)
  have h2v : Valued.v (2 : New.LocField v) = 1 := by_contra fun h ↦ hv (hS2 v h)
  have hΔv : Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 -
      4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) = 1 := by_contra fun h ↦ hv (hSΔ v h)
  have hn : ¬ v.asIdeal ∣ 𝔫.1 := fun h ↦ hv (hSn v h)
  by_cases h : isSplitPlace F (d := d) v
  · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
    rw [twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h] at hb; subst b
    dsimp only [splitLocBundle, instGroupTwistedLocBundle]
    let w₁ := h.choose; let w₂ := h.choose_spec.choose; let hs := h.choose_spec.choose_spec
    let E₁ := splitLocGLEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
    let E₂ := splitLocGLEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
    set γ₁ := E₁.symm (evalGL w₁ (diagEmb γ)); set γ₂ := E₂.symm (evalGL w₂ (diagEmb γ))
    have hwσ' : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₂ = w₁ :=
      (congrArg (New.FinPlace.comap (quadExtGalAut F d).toRingHom) hs.2.2.2.1).symm.trans
        (comap_quadExtGalAut_sq F hσ w₁)
    have h12 := split_norm_rel F hs.2.1 hs.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
      hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.1 hnorm
    have h21 := split_norm_rel F hs.2.2.1 hs.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
      hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 hwσ' hnorm
    have hγ₁K : γ₁ ∈ New.localIntGL (Fin 2) v :=
      (splitLocGLEquivAt_mem_localIntGL_iff F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 _).mp
        (by rw [MulEquiv.apply_symm_apply]; exact by_contra fun h0 ↦ hv (hs.2.1 ▸ hSγ w₁ h0))
    have hγ₂K : γ₂ ∈ New.localIntGL (Fin 2) v :=
      (splitLocGLEquivAt_mem_localIntGL_iff F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 _).mp
        (by rw [MulEquiv.apply_symm_apply]; exact by_contra fun h0 ↦ hv (hs.2.2.1 ▸ hSγ w₂ h0))
    have hq1 : (E₁.symm (evalGL w₁ a))⁻¹ * γ₁ * (E₂.symm (evalGL w₂ a)) ∈
        New.localIntGL (Fin 2) v := by
      have h' := (splitLocGLEquivAt_mem_localIntGL_iff F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 _).mp
        (by rw [MulEquiv.apply_symm_apply]; exact hout w₁ hs.2.1)
      simp only [map_mul, map_inv] at h'
      rw [evalGL_split_sigma_cancel F hs.2.1 hs.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
        hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.1 a] at h'
      exact h'
    have hq2 : (E₂.symm (evalGL w₂ a))⁻¹ * γ₂ * (E₁.symm (evalGL w₁ a)) ∈
        New.localIntGL (Fin 2) v := by
      have h' := (splitLocGLEquivAt_mem_localIntGL_iff F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 _).mp
        (by rw [MulEquiv.apply_symm_apply]; exact hout w₂ hs.2.2.1)
      simp only [map_mul, map_inv] at h'
      rw [evalGL_split_sigma_cancel F hs.2.2.1 hs.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
        hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 hwσ' a] at h'
      exact h'
    obtain ⟨t, htZ, _, _⟩ :=
      (doubleCoset_twisted_split_mem_localIntGL_iff_eq_one v hγ₁K hγ₂K h12 h21 hΔv _ _).mp ⟨hq1, hq2⟩
    have hreg : (evalGL v (diagEmb δ)).1.trace ^ 2 ≠
        4 * ((evalGL v (diagEmb δ)).det : New.LocField v) := fun he ↦ by simp [he] at hΔv
    have hc1 : evalGL v (diagEmb δ) * γ₁ = γ₁ * evalGL v (diagEmb δ) := by
      nth_rw 1 [← h12]; rw [mul_assoc, h21]
    have hc2 : evalGL v (diagEmb δ) * γ₂ = γ₂ * evalGL v (diagEmb δ) := by
      nth_rw 1 [← h21]; rw [mul_assoc, h12]
    refine ⟨(t, t), ⟨by rw [localCent_comm v hreg t htZ γ₁ fun _ hx ↦ Set.mem_singleton_iff.mp hx ▸ hc1]; group,
        by rw [localCent_comm v hreg t htZ γ₂ fun _ hx ↦ Set.mem_singleton_iff.mp hx ▸ hc2]; group⟩,
      (t⁻¹ * E₁.symm (evalGL w₁ a), t⁻¹ * E₂.symm (evalGL w₂ a)),
      ⟨by rwa [localK1_eq_localIntGL_of_not_dvd_factor 𝔫 hn],
       by rwa [localK1_eq_localIntGL_of_not_dvd_factor 𝔫 hn]⟩,
      Prod.ext
        (by change E₁.symm (evalGL w₁ a) = t * (t⁻¹ * E₁.symm (evalGL w₁ a)); group)
        (by change E₂.symm (evalGL w₂ a) = t * (t⁻¹ * E₂.symm (evalGL w₂ a)); group)⟩
  · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
    rw [twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h] at hb; subst b
    dsimp only [nonSplitLocBundle, instGroupTwistedLocBundle]
    let hw := nonSplitWitness F h2 hσ h; let w := hw.choose; have hwb := hw.choose_spec.1
    have hinert : w.q = (w.below F).q ^ 2 :=
      hwb.symm ▸ (hw.choose_spec.2.2.1.resolve_right fun he2 ↦ hv (hSram v ⟨w, hwb, he2⟩))
    have hγK : evalGL w (diagEmb γ) ∈ New.localIntGL (Fin 2) w :=
      by_contra fun h0 ↦ hv (hwb ▸ hSγ w h0)
    have hq := hout w hwb
    rw [map_mul, map_mul, map_inv, evalGL_quadSigmaGL2Adele F hw.choose_spec.2.1] at hq
    obtain ⟨t, ht, k, hk, heq⟩ := DoubleCoset.eq.mp
      ((doubleCoset_twisted_inert_mem_localIntGL_iff_eq_one F hd hd8 h2 hσ w hw.choose_spec.2.1
        hinert hγK (hwb.symm ▸ hδv) (hwb.symm ▸ h2v) (hwb.symm ▸ hΔv)
        (nonsplit_norm_rel F hw.choose_spec.2.1 hnorm) (evalGL w a)).mp hq)
    exact ⟨t⁻¹, (nonSplitTwistedZ F hw.choose_spec.2.1 (evalGL w (diagEmb γ))).inv_mem ht, k⁻¹,
      by rw [localK1_eq_localIntGL_of_not_dvd_factor 𝔫₀ (hw_ndvd (by rw [mem_placesAboveFinset, hwb]; exact hv))]
         exact (New.localIntGL (Fin 2) w).inv_mem hk,
      by change evalGL w a = t⁻¹ * k⁻¹
         rw [show evalGL w a = t⁻¹ * (t * evalGL w a * k) * k⁻¹ by group, ← heq, mul_one]⟩

lemma twistedLocBundle_hf_eval_conj {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) (S : Finset (New.FinPlace F))
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (a : GL (Fin 2) (New.𝔸f (quadExtField F d)))
    (hK_conj : ∀ w ∉ placesAboveFinset F h2 S,
      evalGL w (a⁻¹ * diagEmb γ * quadSigmaGL2Adele F d a) ∈ localK1 (quadExtLevel F d 𝔫) w) :
    pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (placesAboveFinset F h2 S) f₀'
        (a⁻¹ * diagEmb γ * quadSigmaGL2Adele F d a) =
      ∏ v ∈ S, (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).fn ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v).pi a) := by
  let S₀ := placesAboveFinset F h2 S
  dsimp only [pureTensorGL2]
  rw [ite_eq_left (by simpa [evalGL] using hK_conj),
    ← Finset.prod_fiberwise_of_maps_to (g := New.FinPlace.below F)
      (fun w hw ↦ (mem_placesAboveFinset F h2 S w).mp hw)]
  refine Finset.prod_congr rfl fun v hv ↦ ?_; by_cases h : isSplitPlace F (d := d) v
  · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
    rw [twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h] at hb; subst b
    dsimp only [splitLocBundle, instGroupTwistedLocBundle]
    let w₁ := h.choose; let w₂ := h.choose_spec.choose; let hs := h.choose_spec.choose_spec
    let E₁ := splitLocGLEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
    let E₂ := splitLocGLEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
    have hfil : S₀.filter (fun w ↦ w.below F = v) = {w₁, w₂} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨_, hwb⟩ ↦ hs.2.2.2.2.2.2.2.2 w hwb,
        fun hw ↦ hw.elim (fun h ↦ h ▸ ⟨(mem_placesAboveFinset F h2 S w₁).mpr (hs.2.1.symm ▸ hv), hs.2.1⟩)
          (fun h ↦ h ▸ ⟨(mem_placesAboveFinset F h2 S w₂).mpr (hs.2.2.1.symm ▸ hv), hs.2.2.1⟩)⟩
    have hwσ' : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₂ = w₁ :=
      (congrArg (New.FinPlace.comap (quadExtGalAut F d).toRingHom) hs.2.2.2.1).symm.trans
        (comap_quadExtGalAut_sq F hσ w₁)
    rw [hfil, Finset.prod_pair hs.1]; congr 1
    · change f₀' w₁ (evalGL w₁ (a⁻¹ * diagEmb γ * quadSigmaGL2Adele F d a)) =
        f₀' w₁ (E₁ ((E₁.symm (evalGL w₁ a))⁻¹ * E₁.symm (evalGL w₁ (diagEmb γ)) * E₂.symm (evalGL w₂ a)))
      dsimp only [E₁]
      rw [map_mul, map_mul, map_inv, ← evalGL_split_sigma_cancel F hs.2.1 hs.2.2.1 hs.2.2.2.2.2.2.1
        hs.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.1 a,
        ← map_inv (splitLocGLEquivAt F _ _ _).symm, ← map_mul (splitLocGLEquivAt F _ _ _).symm,
        ← map_mul (splitLocGLEquivAt F _ _ _).symm, MulEquiv.apply_symm_apply]
    · change f₀' w₂ (evalGL w₂ (a⁻¹ * diagEmb γ * quadSigmaGL2Adele F d a)) =
        f₀' w₂ (E₂ ((E₂.symm (evalGL w₂ a))⁻¹ * E₂.symm (evalGL w₂ (diagEmb γ)) * E₁.symm (evalGL w₁ a)))
      dsimp only [E₂]
      rw [map_mul, map_mul, map_inv, ← evalGL_split_sigma_cancel F hs.2.2.1 hs.2.1 hs.2.2.2.2.2.2.2.1
        hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 hwσ' a,
        ← map_inv (splitLocGLEquivAt F _ _ _).symm, ← map_mul (splitLocGLEquivAt F _ _ _).symm,
        ← map_mul (splitLocGLEquivAt F _ _ _).symm, MulEquiv.apply_symm_apply]
  · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
    rw [twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h] at hb; subst b
    dsimp only [nonSplitLocBundle, instGroupTwistedLocBundle]
    let hw := nonSplitWitness F h2 hσ h; let w := hw.choose
    have hfil : S₀.filter (fun u ↦ u.below F = v) = {w} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, hub⟩ ↦ hw.choose_spec.2.2.2 u hub,
        fun hu ↦ hu ▸ ⟨(mem_placesAboveFinset F h2 S w).mpr (hw.choose_spec.1.symm ▸ hv), hw.choose_spec.1⟩⟩
    rw [hfil, Finset.prod_singleton]
    change f₀' w (evalGL w (a⁻¹ * diagEmb γ * quadSigmaGL2Adele F d a)) =
      f₀' w ((evalGL w a)⁻¹ * evalGL w (diagEmb γ) *
        Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hw.choose_spec.2.1)
          (evalGL w a))
    rw [map_mul, map_mul, map_inv, evalGL_quadSigmaGL2Adele F hw.choose_spec.2.1]

lemma twistedLocBundle_hf_eval [NumberField.IsTotallyReal F] {d : ℕ} (hd : 0 < d)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) (S : Finset (New.FinPlace F))
    (hSn : ∀ v, v.asIdeal ∣ 𝔫.1 → v ∈ S)
    (hSγ : ∀ w : New.FinPlace (quadExtField F d),
      evalGL w (diagEmb γ) ∉ New.localIntGL (Fin 2) w → w.below F ∈ S)
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (a : GL (Fin 2) (New.𝔸f (quadExtField F d)))
    (ha : ∀ v ∉ S, (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).pi a ∈ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).K) :
    pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (placesAboveFinset F h2 S) f₀'
        (a⁻¹ * diagEmb γ * quadSigmaGL2Adele F d a) =
      ∏ v ∈ S, (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).fn ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v).pi a) := by
  have _ := isTotallyReal_quadExtField F hd; let F₀ := quadExtField F d
  let 𝔫₀ := quadExtLevel F d 𝔫; let S₀ := placesAboveFinset F h2 S
  have hw_ndvd {w : New.FinPlace F₀} (hwS : w ∉ S₀) : ¬ w.asIdeal ∣ 𝔫₀.1 := fun hdvd ↦
    hwS ((mem_placesAboveFinset F h2 S w).mpr
      (hSn (w.below F) (Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp hdvd)))))
  have ha_out : ∀ w ∉ S₀, evalGL w a ∈ localK1 𝔫₀ w := fun w hw ↦ by
    have hv := ha (w.below F) fun hm ↦ hw ((mem_placesAboveFinset F h2 S w).mpr hm)
    by_cases h : isSplitPlace F (d := d) (w.below F)
    · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' (w.below F) = b at hv
      rw [twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h] at hb; subst b
      dsimp only [splitLocBundle, instGroupTwistedLocBundle] at hv
      let hs := h.choose_spec.choose_spec
      let E₁ := splitLocGLEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
      let E₂ := splitLocGLEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
      have hv' : E₁.symm (evalGL h.choose a) ∈ localK1 𝔫 (w.below F) ∧
          E₂.symm (evalGL h.choose_spec.choose a) ∈ localK1 𝔫 (w.below F) := hv
      rcases hs.2.2.2.2.2.2.2.2 w rfl with hww | hww <;> rw [hww]
      · have h' := (splitLocGLEquivAt_mem_localK1_iff F 𝔫 hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 _).mpr hv'.1
        rwa [E₁.apply_symm_apply] at h'
      · have h' := (splitLocGLEquivAt_mem_localK1_iff F 𝔫 hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 _).mpr hv'.2
        rwa [E₂.apply_symm_apply] at h'
    · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' (w.below F) = b at hv
      rw [twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h] at hb; subst b
      dsimp only [nonSplitLocBundle, instGroupTwistedLocBundle] at hv
      rw [(nonSplitWitness F h2 hσ h).choose_spec.2.2.2 w rfl]; exact hv
  let c₀ := finPlaceProdGL S₀ fun w ↦ (evalGL w a)⁻¹
  have hσa'K := quadSigmaGL2Adele_mem_K1 F 𝔫 ((mem_K1_iff_forall_evalAt_factor 𝔫₀ (a * c₀)).mpr fun w ↦ by
    change evalGL w (a * c₀) ∈ localK1 𝔫₀ w; rw [map_mul]; by_cases hw : w ∈ S₀
    · rw [evalGL_finPlaceProdGL_of_mem hw, mul_inv_cancel]; exact (localK1 𝔫₀ w).one_mem
    · rw [evalGL_finPlaceProdGL_of_not_mem hw, mul_one]; exact ha_out w hw)
  refine twistedLocBundle_hf_eval_conj F h2 hσ 𝔫 γ S f₀' a fun w hw ↦ ?_
  have hwv : w.below F ∉ S := fun hm ↦ hw ((mem_placesAboveFinset F h2 S w).mpr hm)
  rw [localK1_eq_localIntGL_of_not_dvd_factor 𝔫₀ (hw_ndvd hw), map_mul, map_mul, map_inv]
  refine (New.localIntGL (Fin 2) w).mul_mem ((New.localIntGL (Fin 2) w).mul_mem
    ((New.localIntGL (Fin 2) w).inv_mem
      ((localK1_eq_localIntGL_of_not_dvd_factor 𝔫₀ (hw_ndvd hw)) ▸ ha_out w hw))
    (by_contra fun h0 ↦ hwv (hSγ w h0))) ?_
  let w' := New.FinPlace.comap (quadExtGalAut F d).toRingHom w
  have hw'b : w'.below F = w.below F := by
    ext x
    change RingOfIntegers.mapRingHom (quadExtGalAut F d).toRingHom
        (RingOfIntegers.mapRingHom (algebraMap F F₀) x) ∈ w.asIdeal ↔ _
    rw [show RingOfIntegers.mapRingHom (quadExtGalAut F d).toRingHom
        (RingOfIntegers.mapRingHom (algebraMap F F₀) x) =
        RingOfIntegers.mapRingHom (algebraMap F F₀) x from
      Subtype.ext ((quadExtGalAut F d).commutes x)]; rfl
  have hmem := (mem_K1_iff_forall_evalAt_factor 𝔫₀ _).mp hσa'K w
  change evalGL w (quadSigmaGL2Adele F d (a * c₀)) ∈ localK1 𝔫₀ w at hmem
  rw [map_mul (quadSigmaGL2Adele F d), map_mul (evalGL w),
    show evalGL w (quadSigmaGL2Adele F d c₀) = 1 by
      rw [evalGL_quadSigmaGL2Adele F (rfl : w.comap _ = w'),
        evalGL_finPlaceProdGL_of_not_mem
          (fun hm ↦ hwv (hw'b ▸ (mem_placesAboveFinset F h2 S w').mp hm)), map_one], mul_one] at hmem
  rwa [← localK1_eq_localIntGL_of_not_dvd_factor 𝔫₀ (hw_ndvd hw)]

end Lib.HilbertGalois
