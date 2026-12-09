module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedBundle
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedSupp
import Mathlib.Tactic.Lemma

/-!
# Realization and support lemmas for `TwistedLocBundle`

Verifies `twistedLocBundle_hreal`, `twistedLocBundle_hfinK`, `twistedLocBundle_hfn_inv`,
and `twistedLocBundle_hsuppL`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

lemma twistedLocBundle_hreal [NumberField.IsTotallyReal F] {d : ℕ} (hd : 0 < d)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d))
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (t : Finset (New.FinPlace F)) (g : ∀ v, (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).G) :
    ∃ a : GL (Fin 2) (New.𝔸f (quadExtField F d)),
      ∀ v, (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).pi a = if v ∈ t then g v else 1 := by
  have _ := isTotallyReal_quadExtField F hd; let F₀ := quadExtField F d
  let g₀ : ∀ w : New.FinPlace F₀, GL (Fin 2) (New.LocField w) := fun w ↦
    if h : isSplitPlace F (d := d) (w.below F) then
      let hs := h.choose_spec.choose_spec
      let gv : GL (Fin 2) (New.LocField (w.below F)) × GL (Fin 2) (New.LocField (w.below F)) :=
        cast (congrArg TwistedLocBundle.G (twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h)) (g (w.below F))
      if hw1 : w = h.choose then
        cast (congrArg (fun x ↦ GL (Fin 2) (New.LocField x)) hw1.symm)
          (splitLocGLEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 gv.1)
      else if hw2 : w = h.choose_spec.choose then
        cast (congrArg (fun x ↦ GL (Fin 2) (New.LocField x)) hw2.symm)
          (splitLocGLEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 gv.2)
      else 1
    else if hw0 : w = (nonSplitWitness F h2 hσ h).choose then
      cast (congrArg (fun x ↦ GL (Fin 2) (New.LocField x)) hw0.symm)
        (cast (congrArg TwistedLocBundle.G (twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h)) (g (w.below F)))
    else 1
  have hg₀_1 (w : New.FinPlace F₀) (u : New.FinPlace F) (hu : w.below F = u)
      (h : isSplitPlace F (d := d) u) (hw : w = h.choose) :
      HEq (g₀ w) (splitLocGLEquivAt F h.choose_spec.choose_spec.2.1
        h.choose_spec.choose_spec.2.2.2.2.2.2.1 h.choose_spec.choose_spec.2.2.2.2.1
        (cast (congrArg TwistedLocBundle.G (twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h)) (g u)).1) := by
    subst hu; dsimp only [g₀]; rw [dite_eq_left h, dite_eq_left hw]; exact cast_heq _ _
  have hg₀_2 (w : New.FinPlace F₀) (u : New.FinPlace F) (hu : w.below F = u)
      (h : isSplitPlace F (d := d) u) (hne : w ≠ h.choose) (hw : w = h.choose_spec.choose) :
      HEq (g₀ w) (splitLocGLEquivAt F h.choose_spec.choose_spec.2.2.1
        h.choose_spec.choose_spec.2.2.2.2.2.2.2.1 h.choose_spec.choose_spec.2.2.2.2.2.1
        (cast (congrArg TwistedLocBundle.G (twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h)) (g u)).2) := by
    subst hu; dsimp only [g₀]; rw [dite_eq_left h, dite_eq_right hne, dite_eq_left hw]; exact cast_heq _ _
  have hg₀_ns (w : New.FinPlace F₀) (u : New.FinPlace F) (hu : w.below F = u)
      (h : ¬ isSplitPlace F (d := d) u) (hw : w = (nonSplitWitness F h2 hσ h).choose) :
      HEq (g₀ w) (cast (congrArg TwistedLocBundle.G
        (twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h)) (g u)) := by
    subst hu; dsimp only [g₀]; rw [dite_eq_right h, dite_eq_left hw]; exact cast_heq _ _
  let a := finPlaceProdGL (placesAboveFinset F h2 t) g₀; refine ⟨a, fun v ↦ eq_of_heq ?_⟩
  by_cases hv : v ∈ t
  · rw [ite_eq_left hv]; by_cases h : isSplitPlace F (d := d) v
    · let w₁ := h.choose; let w₂ := h.choose_spec.choose; let hs := h.choose_spec.choose_spec
      let gv : GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v) :=
        cast (congrArg TwistedLocBundle.G (twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h)) (g v)
      have h1 : (splitLocGLEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1).symm (evalGL w₁ a) = gv.1 := by
        dsimp only [a]
        rw [evalGL_finPlaceProdGL_of_mem ((mem_placesAboveFinset F h2 t w₁).mpr (by rw [hs.2.1]; exact hv)),
          eq_of_heq (hg₀_1 w₁ v hs.2.1 h rfl)]
        exact (splitLocGLEquivAt F _ _ _).symm_apply_apply _
      have h2' : (splitLocGLEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1).symm (evalGL w₂ a) =
          gv.2 := by
        dsimp only [a]
        rw [evalGL_finPlaceProdGL_of_mem ((mem_placesAboveFinset F h2 t w₂).mpr (by rw [hs.2.2.1]; exact hv)),
          eq_of_heq (hg₀_2 w₂ v hs.2.2.1 h hs.1.symm rfl)]
        exact (splitLocGLEquivAt F _ _ _).symm_apply_apply _
      exact (by
        generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
        rw [twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h] at hb; subst b
        dsimp only [splitLocBundle, instGroupTwistedLocBundle]
        exact heq_of_eq (Prod.ext h1 h2' : _ = gv) :
          HEq ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v).pi a) gv).trans
        (cast_heq (congrArg TwistedLocBundle.G (twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h)) (g v))
    · let hw := nonSplitWitness F h2 hσ h; let w := hw.choose
      let gv : GL (Fin 2) (New.LocField w) :=
        cast (congrArg TwistedLocBundle.G (twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h)) (g v)
      have h1 : evalGL w a = gv := by
        dsimp only [a]
        rw [evalGL_finPlaceProdGL_of_mem ((mem_placesAboveFinset F h2 t w).mpr
            (by rw [hw.choose_spec.1]; exact hv))]
        exact eq_of_heq (hg₀_ns w v hw.choose_spec.1 h rfl)
      exact (by
        generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
        rw [twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h] at hb; subst b
        dsimp only [nonSplitLocBundle, instGroupTwistedLocBundle]
        exact heq_of_eq h1 :
          HEq ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v).pi a) gv).trans
        (cast_heq (congrArg TwistedLocBundle.G (twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h)) (g v))
  · rw [ite_eq_right hv]; by_cases h : isSplitPlace F (d := d) v
    · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
      rw [twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h] at hb; subst b
      dsimp only [splitLocBundle, instGroupTwistedLocBundle, a]
      exact heq_of_eq (Prod.ext
        (by change (splitLocGLEquivAt F _ _ _).symm (evalGL h.choose (finPlaceProdGL _ g₀)) = 1
            rw [evalGL_finPlaceProdGL_of_not_mem (by rw [mem_placesAboveFinset, h.choose_spec.choose_spec.2.1]; exact hv),
              map_one])
        (by change (splitLocGLEquivAt F _ _ _).symm (evalGL h.choose_spec.choose (finPlaceProdGL _ g₀)) = 1
            rw [evalGL_finPlaceProdGL_of_not_mem (by rw [mem_placesAboveFinset, h.choose_spec.choose_spec.2.2.1]; exact hv),
              map_one]))
    · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
      rw [twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h] at hb; subst b
      dsimp only [nonSplitLocBundle, instGroupTwistedLocBundle, a]
      exact heq_of_eq (by
        change evalGL (nonSplitWitness F h2 hσ h).choose (finPlaceProdGL _ g₀) = 1
        exact evalGL_finPlaceProdGL_of_not_mem (by
          rw [mem_placesAboveFinset F h2, (nonSplitWitness F h2 hσ h).choose_spec.1]; exact hv) g₀)

lemma twistedLocBundle_hfinK {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d))
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (a : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    {v | (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).pi a ∉ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).K}.Finite := by
  let 𝔫₀ := quadExtLevel F d 𝔫
  have hfw : {w : New.FinPlace (quadExtField F d) | evalGL w a ∉ localK1 𝔫₀ w}.Finite :=
    ((Ideal.finite_factors (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫₀.2)).union
      (finite_evalGL_not_mem_localIntGL a)).subset fun w hw ↦ by
        by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
        exact hw ((localK1_eq_localIntGL_of_not_dvd_factor 𝔫₀ hnot.1).symm ▸ hnot.2)
  refine (hfw.image (New.FinPlace.below F)).subset fun v hv ↦ ?_
  change (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).pi a ∉ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).K at hv
  by_cases h : isSplitPlace F (d := d) v
  · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b at hv
    rw [twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h] at hb; subst b
    dsimp only [splitLocBundle, instGroupTwistedLocBundle] at hv
    let hs := h.choose_spec.choose_spec
    let E₁ := splitLocGLEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
    let E₂ := splitLocGLEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
    have hv' : ¬ (E₁.symm (evalGL h.choose a) ∈ localK1 𝔫 v ∧
        E₂.symm (evalGL h.choose_spec.choose a) ∈ localK1 𝔫 v) := hv
    rcases not_and_or.mp hv' with h1 | h2'
    · exact ⟨_, fun hm ↦ h1 ((splitLocGLEquivAt_mem_localK1_iff F 𝔫 hs.2.1
        hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 _).mp (by rwa [E₁.apply_symm_apply])), hs.2.1⟩
    · exact ⟨_, fun hm ↦ h2' ((splitLocGLEquivAt_mem_localK1_iff F 𝔫 hs.2.2.1
        hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 _).mp (by rwa [E₂.apply_symm_apply])), hs.2.2.1⟩
  · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b at hv
    rw [twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h] at hb; subst b
    dsimp only [nonSplitLocBundle, instGroupTwistedLocBundle] at hv
    exact ⟨_, hv, (nonSplitWitness F h2 hσ h).choose_spec.1⟩

lemma twistedLocBundle_hfn_inv [NumberField.IsTotallyReal F] {d : ℕ} (hd : 0 < d)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) (S : Finset (New.FinPlace F))
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (hf₀' : ∀ w ∈ placesAboveFinset F h2 S, IsLocalTestFn (localK1 (quadExtLevel F d 𝔫) w) (f₀' w)) :
    ∀ v ∈ S, ∀ t ∈ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).T,
      ∀ k ∈ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).K, ∀ x : (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).G,
        (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).fn (t * x * k) =
          (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).fn x := fun v hv t ht k hk x ↦ by
  have _ := isTotallyReal_quadExtField F hd; let 𝔫₀ := quadExtLevel F d 𝔫
  let S₀ := placesAboveFinset F h2 S; by_cases h : isSplitPlace F (d := d) v
  · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b at t ht k hk x ⊢
    rw [twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h] at hb; subst b
    dsimp only [splitLocBundle] at t ht k hk x ⊢
    let w₁ := h.choose; let w₂ := h.choose_spec.choose; let hs := h.choose_spec.choose_spec
    let E₁ := splitLocGLEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
    let E₂ := splitLocGLEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
    set γ₁ := E₁.symm (evalGL w₁ (diagEmb γ)); set γ₂ := E₂.symm (evalGL w₂ (diagEmb γ))
    have hw₁S : w₁ ∈ S₀ := (mem_placesAboveFinset F h2 S w₁).mpr (hs.2.1 ▸ hv)
    have hw₂S : w₂ ∈ S₀ := (mem_placesAboveFinset F h2 S w₂).mpr (hs.2.2.1 ▸ hv)
    change f₀' w₁ (E₁ ((t.1 * x.1 * k.1)⁻¹ * γ₁ * (t.2 * x.2 * k.2))) *
        f₀' w₂ (E₂ ((t.2 * x.2 * k.2)⁻¹ * γ₂ * (t.1 * x.1 * k.1))) =
      f₀' w₁ (E₁ (x.1⁻¹ * γ₁ * x.2)) * f₀' w₂ (E₂ (x.2⁻¹ * γ₂ * x.1))
    have ht₁ : t.1⁻¹ * γ₁ * t.2 = γ₁ := by nth_rw 1 [← (ht.1 : t.1 * γ₁ * t.2⁻¹ = γ₁)]; group
    have ht₂ : t.2⁻¹ * γ₂ * t.1 = γ₂ := by nth_rw 1 [← (ht.2 : t.2 * γ₂ * t.1⁻¹ = γ₂)]; group
    have hk' : k.1 ∈ localK1 𝔫 v ∧ k.2 ∈ localK1 𝔫 v := hk
    rw [show (t.1 * x.1 * k.1)⁻¹ * γ₁ * (t.2 * x.2 * k.2) =
        k.1⁻¹ * (x.1⁻¹ * (t.1⁻¹ * γ₁ * t.2) * x.2) * k.2 by group, ht₁,
      show (t.2 * x.2 * k.2)⁻¹ * γ₂ * (t.1 * x.1 * k.1) =
        k.2⁻¹ * (x.2⁻¹ * (t.2⁻¹ * γ₂ * t.1) * x.1) * k.1 by group, ht₂,
      map_mul E₁, map_mul E₁, map_inv E₁,
      (hf₀' w₁ hw₁S).2.1 _ ((splitLocGLEquivAt_mem_localK1_iff F 𝔫 hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 k.2).mpr hk'.2),
      (hf₀' w₁ hw₁S).1 _ ((localK1 𝔫₀ w₁).inv_mem
        ((splitLocGLEquivAt_mem_localK1_iff F 𝔫 hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 k.1).mpr hk'.1)),
      map_mul E₂, map_mul E₂, map_inv E₂,
      (hf₀' w₂ hw₂S).2.1 _ ((splitLocGLEquivAt_mem_localK1_iff F 𝔫 hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 k.1).mpr hk'.1),
      (hf₀' w₂ hw₂S).1 _ ((localK1 𝔫₀ w₂).inv_mem
        ((splitLocGLEquivAt_mem_localK1_iff F 𝔫 hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 k.2).mpr hk'.2))]
  · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b at t ht k hk x ⊢
    rw [twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h] at hb; subst b
    dsimp only [nonSplitLocBundle] at t ht k hk x ⊢
    let hw := nonSplitWitness F h2 hσ h; let w := hw.choose
    have hwS : w ∈ S₀ := (mem_placesAboveFinset F h2 S w).mpr (hw.choose_spec.1 ▸ hv)
    let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hw.choose_spec.2.1)
    change f₀' w ((t * x * k)⁻¹ * evalGL w (diagEmb γ) * σ_loc (t * x * k)) =
      f₀' w (x⁻¹ * evalGL w (diagEmb γ) * σ_loc x)
    have ht' : t⁻¹ * evalGL w (diagEmb γ) * σ_loc t = evalGL w (diagEmb γ) := by
      have ht0 : t * evalGL w (diagEmb γ) * (σ_loc t)⁻¹ = evalGL w (diagEmb γ) := ht
      calc t⁻¹ * evalGL w (diagEmb γ) * σ_loc t
          = t⁻¹ * (t * evalGL w (diagEmb γ) * (σ_loc t)⁻¹) * σ_loc t := by rw [ht0]
        _ = evalGL w (diagEmb γ) := by group
    have hk' : k ∈ localK1 𝔫₀ w := hk
    let ak := finPlaceProdGL ({w} : Finset (New.FinPlace (quadExtField F d)))
      fun u ↦ if hu : u = w then hu ▸ k else 1
    have hak : ak ∈ K1 𝔫₀ := (mem_K1_iff_forall_evalAt_factor 𝔫₀ ak).mpr fun u ↦ by
      change evalGL u ak ∈ localK1 𝔫₀ u
      by_cases hu : u = w
      · subst hu; rw [evalGL_finPlaceProdGL_of_mem (Finset.mem_singleton_self w)]; simp [hk']
      · rw [evalGL_finPlaceProdGL_of_not_mem (by simp [hu])]; exact (localK1 𝔫₀ u).one_mem
    have hσk : σ_loc k ∈ localK1 𝔫₀ w := by
      have h1 := (mem_K1_iff_forall_evalAt_factor 𝔫₀ _).mp (quadSigmaGL2Adele_mem_K1 F 𝔫 hak) w
      change evalGL w (quadSigmaGL2Adele F d ak) ∈ localK1 𝔫₀ w at h1
      rw [evalGL_quadSigmaGL2Adele F hw.choose_spec.2.1,
        evalGL_finPlaceProdGL_of_mem (Finset.mem_singleton_self w)] at h1
      simp only [↓reduceDIte] at h1; exact h1
    rw [show (t * x * k)⁻¹ * evalGL w (diagEmb γ) * σ_loc (t * x * k) =
        k⁻¹ * (x⁻¹ * (t⁻¹ * evalGL w (diagEmb γ) * σ_loc t) * σ_loc x) * σ_loc k
      by rw [map_mul, map_mul]; group, ht', (hf₀' w hwS).2.1 _ hσk,
      (hf₀' w hwS).1 _ ((localK1 𝔫₀ w).inv_mem hk')]

lemma twistedLocBundle_hsuppL [NumberField.IsTotallyReal F] {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ) {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    (𝔫 : (Ideal (𝓞 F))⁰) (S : Finset (New.FinPlace F))
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (hf₀' : ∀ w ∈ placesAboveFinset F h2 S, IsLocalTestFn (localK1 (quadExtLevel F d 𝔫) w) (f₀' w)) :
    ∀ v ∈ S, {q : DoubleCoset.Quotient ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v).T :
        Set (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).G)
        ((twistedLocBundle F h2 hσ 𝔫 γ f₀' v).K : Set (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).G) |
      (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).fn q.out ≠ 0}.Finite := fun v hv ↦ by
  let 𝔫₀ := quadExtLevel F d 𝔫
  have hregv : (evalGL v (diagEmb δ)).1.trace ^ 2 ≠
      4 * ((evalGL v (diagEmb δ)).det : New.LocField v) := (reg_of_isTotallyImaginaryElliptic hδ).2 v
  by_cases h : isSplitPlace F (d := d) v
  · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
    rw [twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h] at hb; subst b
    dsimp only [splitLocBundle, instGroupTwistedLocBundle]
    let w₁ := h.choose; let w₂ := h.choose_spec.choose; let hs := h.choose_spec.choose_spec
    let E₁ := splitLocGLEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
    let E₂ := splitLocGLEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
    have hwσ' : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₂ = w₁ :=
      (congrArg (New.FinPlace.comap (quadExtGalAut F d).toRingHom) hs.2.2.2.1).symm.trans
        (comap_quadExtGalAut_sq F hσ w₁)
    have h12 := split_norm_rel F hs.2.1 hs.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
      hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.1 hnorm
    have h21 := split_norm_rel F hs.2.2.1 hs.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
      hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 hwσ' hnorm
    exact finite_splitTwistedZ_doubleCoset_support F v (localK1 𝔫 v)
      (isOpen_localK1_factor 𝔫 v) (isCompact_localK1_factor 𝔫 v)
      (fun x ↦ f₀' w₁ (E₁ x)) (fun x ↦ f₀' w₂ (E₂ x))
      (isLocalTestFn_comp_mulEquiv E₁
        (fun g ↦ (splitLocGLEquivAt_mem_localK1_iff F 𝔫 hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 g).symm)
        (hf₀' w₁ ((mem_placesAboveFinset F h2 S w₁).mpr (hs.2.1 ▸ hv))))
      (isLocalTestFn_comp_mulEquiv E₂
        (fun g ↦ (splitLocGLEquivAt_mem_localK1_iff F 𝔫 hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 g).symm)
        (hf₀' w₂ ((mem_placesAboveFinset F h2 S w₂).mpr (hs.2.2.1 ▸ hv))))
      (E₁.symm (evalGL w₁ (diagEmb γ))) (E₂.symm (evalGL w₂ (diagEmb γ)))
      (h12 ▸ hregv) (h12.trans h21.symm)
  · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
    rw [twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h] at hb; subst b
    dsimp only [nonSplitLocBundle, instGroupTwistedLocBundle]
    let hw := nonSplitWitness F h2 hσ h; let w := hw.choose
    exact finite_nonSplitTwistedZ_doubleCoset_support F hσ w hw.choose_spec.2.1
      (localK1 𝔫₀ w) (isOpen_localK1_factor 𝔫₀ w) (isCompact_localK1_factor 𝔫₀ w)
      (f₀' w) (hf₀' w ((mem_placesAboveFinset F h2 S w).mpr (hw.choose_spec.1 ▸ hv)))
      (evalGL w (diagEmb γ)) (evalGL (w.below F) (diagEmb δ))
      ((reg_of_isTotallyImaginaryElliptic hδ).2 (w.below F))
      (nonsplit_norm_rel F hw.choose_spec.2.1 hnorm)

end Lib.HilbertGalois
