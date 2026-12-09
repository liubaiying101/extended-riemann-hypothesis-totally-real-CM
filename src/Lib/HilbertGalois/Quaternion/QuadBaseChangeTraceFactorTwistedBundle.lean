module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedTerms
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedTorus
import Lib.HilbertGalois.Quaternion.QuadBaseChangeSplitMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
import Mathlib.Tactic.Lemma

/-!
# Restricted-product bundle setup for twisted orbital factorization

* `TwistedLocBundle`, `twistedLocBundle`: local bundle packaging `(G_v, π_v, T_v, K_v, M_v, fn_v)`.
* `twistedLocBundle_hT`, `twistedLocBundle_hK`, `twistedLocBundle_hM`: subgroup identifications.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

structure TwistedLocBundle (d : ℕ) where
  G : Type
  [instG : Group G]
  pi : GL (Fin 2) (New.𝔸f (quadExtField F d)) →* G
  T : Subgroup G
  K : Subgroup G
  M : Subgroup G
  fn : G → ℂ

@[reducible] instance instGroupTwistedLocBundle {d : ℕ} (b : TwistedLocBundle F d) : Group b.G :=
  b.instG

def splitLocBundle {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d))
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    {v : New.FinPlace F} (h : isSplitPlace F (d := d) v) : TwistedLocBundle F d :=
  let w₁ := h.choose; let w₂ := h.choose_spec.choose; let hs := h.choose_spec.choose_spec
  let E₁ := splitLocGLEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
  let E₂ := splitLocGLEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
  let γ₁ := E₁.symm (evalGL w₁ (diagEmb γ)); let γ₂ := E₂.symm (evalGL w₂ (diagEmb γ))
  { G := GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v)
    pi := MonoidHom.prod (E₁.symm.toMonoidHom.comp (evalGL w₁)) (E₂.symm.toMonoidHom.comp (evalGL w₂))
    T := splitTwistedZ F γ₁ γ₂
    K := (localK1 𝔫 v).prod (localK1 𝔫 v)
    M := maxCompactSubgroup (splitTwistedZ F γ₁ γ₂)
    fn := fun x ↦ f₀' w₁ (E₁ (x.1⁻¹ * γ₁ * x.2)) * f₀' w₂ (E₂ (x.2⁻¹ * γ₂ * x.1)) }

def nonSplitLocBundle {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d))
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    {v : New.FinPlace F} (h : ¬ isSplitPlace F (d := d) v) : TwistedLocBundle F d :=
  let hw := nonSplitWitness F h2 hσ h; let w := hw.choose
  { G := GL (Fin 2) (New.LocField w)
    pi := evalGL w
    T := nonSplitTwistedZ F hw.choose_spec.2.1 (evalGL w (diagEmb γ))
    K := localK1 (quadExtLevel F d 𝔫) w
    M := maxCompactSubgroup (nonSplitTwistedZ F hw.choose_spec.2.1 (evalGL w (diagEmb γ)))
    fn := fun x ↦ f₀' w (x⁻¹ * evalGL w (diagEmb γ) *
      Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hw.choose_spec.2.1) x) }

def twistedLocBundle {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d))
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (v : New.FinPlace F) : TwistedLocBundle F d :=
  if h : isSplitPlace F (d := d) v then splitLocBundle F 𝔫 γ f₀' h
  else nonSplitLocBundle F h2 hσ 𝔫 γ f₀' h

lemma twistedLocBundle_pos {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d))
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    {v : New.FinPlace F} (h : isSplitPlace F (d := d) v) :
    twistedLocBundle F h2 hσ 𝔫 γ f₀' v = splitLocBundle F 𝔫 γ f₀' h :=
  dite_eq_left_of_eq_true (eq_true h)

lemma twistedLocBundle_neg {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d))
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    {v : New.FinPlace F} (h : ¬ isSplitPlace F (d := d) v) :
    twistedLocBundle F h2 hσ 𝔫 γ f₀' v = nonSplitLocBundle F h2 hσ 𝔫 γ f₀' h :=
  dite_eq_right_of_eq_false (eq_false h)

lemma twistedLocBundle_hT {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d))
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (a : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    a ∈ adelicTwistedCent F d γ ↔
      ∀ v, (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).pi a ∈ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).T := by
  constructor
  · intro ha v; by_cases h : isSplitPlace F (d := d) v
    · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
      rw [twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h] at hb; subst b
      dsimp only [splitLocBundle, instGroupTwistedLocBundle]
      let w₁ := h.choose; let w₂ := h.choose_spec.choose; let hs := h.choose_spec.choose_spec
      have hwσ' : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₂ = w₁ :=
        (congrArg (New.FinPlace.comap (quadExtGalAut F d).toRingHom) hs.2.2.2.1).symm.trans
          (comap_quadExtGalAut_sq F hσ w₁)
      refine ⟨?_, ?_⟩
      · have h1 := congrArg (fun x ↦
          (splitLocGLEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1).symm (evalGL w₁ x)) ha
        simp only [map_mul, map_inv] at h1
        rwa [evalGL_split_sigma_cancel F hs.2.1 hs.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
          hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.1 a] at h1
      · have h2' := congrArg (fun x ↦
          (splitLocGLEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1).symm (evalGL w₂ x)) ha
        simp only [map_mul, map_inv] at h2'
        rwa [evalGL_split_sigma_cancel F hs.2.2.1 hs.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
          hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 hwσ' a] at h2'
    · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
      rw [twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h] at hb; subst b
      dsimp only [nonSplitLocBundle, instGroupTwistedLocBundle]
      have h1 := congrArg (evalGL (nonSplitWitness F h2 hσ h).choose) ha
      simp only [map_mul, map_inv,
        evalGL_quadSigmaGL2Adele F (nonSplitWitness F h2 hσ h).choose_spec.2.1] at h1
      exact h1
  · intro hall; refine gl2_adele_ext fun w ↦ ?_; have hv := hall (w.below F)
    by_cases h : isSplitPlace F (d := d) (w.below F)
    · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' (w.below F) = b at hv
      rw [twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h] at hb; subst b
      dsimp only [splitLocBundle, instGroupTwistedLocBundle] at hv
      let w₁ := h.choose; let w₂ := h.choose_spec.choose; let hs := h.choose_spec.choose_spec
      let E₁ := splitLocGLEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
      let E₂ := splitLocGLEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
      have hwσ' : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₂ = w₁ :=
        (congrArg (New.FinPlace.comap (quadExtGalAut F d).toRingHom) hs.2.2.2.1).symm.trans
          (comap_quadExtGalAut_sq F hσ w₁)
      rcases hs.2.2.2.2.2.2.2.2 w rfl with hww | hww <;> rw [hww]
      · have h1 : E₁.symm (evalGL w₁ a) * E₁.symm (evalGL w₁ (diagEmb γ)) *
            (E₂.symm (evalGL w₂ a))⁻¹ = E₁.symm (evalGL w₁ (diagEmb γ)) := hv.1
        rw [← evalGL_split_sigma_cancel F hs.2.1 hs.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
          hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.1 a] at h1
        have h1' := congrArg E₁ h1
        simp only [E₁, map_mul, map_inv, MulEquiv.apply_symm_apply] at h1'
        rwa [← map_inv (evalGL w₁), ← map_mul (evalGL w₁), ← map_mul (evalGL w₁)] at h1'
      · have h2' : E₂.symm (evalGL w₂ a) * E₂.symm (evalGL w₂ (diagEmb γ)) *
            (E₁.symm (evalGL w₁ a))⁻¹ = E₂.symm (evalGL w₂ (diagEmb γ)) := hv.2
        rw [← evalGL_split_sigma_cancel F hs.2.2.1 hs.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
          hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 hwσ' a] at h2'
        have h2'' := congrArg E₂ h2'
        simp only [E₂, map_mul, map_inv, MulEquiv.apply_symm_apply] at h2''
        rwa [← map_inv (evalGL w₂), ← map_mul (evalGL w₂), ← map_mul (evalGL w₂)] at h2''
    · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' (w.below F) = b at hv
      rw [twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h] at hb; subst b
      dsimp only [nonSplitLocBundle, instGroupTwistedLocBundle] at hv
      rw [(nonSplitWitness F h2 hσ h).choose_spec.2.2.2 w rfl]
      have hv' : evalGL (nonSplitWitness F h2 hσ h).choose a *
          evalGL (nonSplitWitness F h2 hσ h).choose (diagEmb γ) *
          (Matrix.GeneralLinearGroup.map
            (New.locMap (quadExtGalAut F d).toRingHom (nonSplitWitness F h2 hσ h).choose_spec.2.1)
            (evalGL (nonSplitWitness F h2 hσ h).choose a))⁻¹ =
          evalGL (nonSplitWitness F h2 hσ h).choose (diagEmb γ) := hv
      rwa [← evalGL_quadSigmaGL2Adele F (nonSplitWitness F h2 hσ h).choose_spec.2.1 a,
        ← map_inv, ← map_mul, ← map_mul] at hv'

lemma twistedLocBundle_hK {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d))
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (a : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    a ∈ K1 (quadExtLevel F d 𝔫) ↔
      ∀ v, (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).pi a ∈ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).K := by
  rw [mem_K1_iff_forall_evalAt_factor]; constructor
  · intro ha v; by_cases h : isSplitPlace F (d := d) v
    · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
      rw [twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h] at hb; subst b
      dsimp only [splitLocBundle, instGroupTwistedLocBundle]
      let hs := h.choose_spec.choose_spec
      let E₁ := splitLocGLEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
      let E₂ := splitLocGLEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
      change E₁.symm (evalGL h.choose a) ∈ localK1 𝔫 v ∧
        E₂.symm (evalGL h.choose_spec.choose a) ∈ localK1 𝔫 v
      exact ⟨(splitLocGLEquivAt_mem_localK1_iff F 𝔫 hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 _).mp
          (by rw [E₁.apply_symm_apply]; exact ha _),
        (splitLocGLEquivAt_mem_localK1_iff F 𝔫 hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 _).mp
          (by rw [E₂.apply_symm_apply]; exact ha _)⟩
    · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
      rw [twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h] at hb; subst b; exact ha _
  · intro hall w; have hv := hall (w.below F); by_cases h : isSplitPlace F (d := d) (w.below F)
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

lemma twistedLocBundle_hM {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d))
    (f₀' : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (a : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    a ∈ adelicTwistedCentMax F d γ ↔
      ∀ v, (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).pi a ∈ (twistedLocBundle F h2 hσ 𝔫 γ f₀' v).M := by
  refine ⟨fun ha v ↦ ?_, fun hall ↦ ⟨(twistedLocBundle_hT F h2 hσ 𝔫 γ f₀' a).mpr fun v ↦ ?_,
      fun v ↦ ⟨fun w hwσ hwb ↦ ?_, fun w₁ w₂ hb₁ hb₂ hr₁ hq₁ hr₂ hq₂ hne hwσ ↦ ?_⟩⟩⟩
  · by_cases h : isSplitPlace F (d := d) v
    · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
      rw [twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h] at hb; subst b
      dsimp only [splitLocBundle, instGroupTwistedLocBundle]; let hs := h.choose_spec.choose_spec
      exact (ha.2 v).2 _ _ hs.2.1 hs.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
        hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 hs.1 hs.2.2.2.1
    · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b
      rw [twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h] at hb; subst b
      dsimp only [nonSplitLocBundle, instGroupTwistedLocBundle]
      exact (ha.2 v).1 _ (nonSplitWitness F h2 hσ h).choose_spec.2.1 (nonSplitWitness F h2 hσ h).choose_spec.1
  · have hv := hall v; by_cases h : isSplitPlace F (d := d) v
    · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b at hv ⊢
      rw [twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h] at hb; subst b
      dsimp only [splitLocBundle, instGroupTwistedLocBundle] at hv ⊢
      exact QBCS.maxCompactSubgroup_le _ hv
    · generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b at hv ⊢
      rw [twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h] at hb; subst b
      dsimp only [nonSplitLocBundle, instGroupTwistedLocBundle] at hv ⊢
      exact QBCS.maxCompactSubgroup_le _ hv
  · by_cases h : isSplitPlace F (d := d) v
    · obtain ⟨w₁, w₂, hne, hb₁, hb₂, hw₁₂, _⟩ := h
      exact absurd (not_split_and_nonSplit F h2 hσ hne hb₁ hb₂ hw₁₂ hwb hwσ) id
    · subst hwb; have hv := hall (w.below F)
      generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' (w.below F) = b at hv
      rw [twistedLocBundle_neg F h2 hσ 𝔫 γ f₀' h] at hb; subst b
      dsimp only [nonSplitLocBundle, instGroupTwistedLocBundle] at hv
      have hw' : w = (nonSplitWitness F h2 hσ h).choose :=
        (nonSplitWitness F h2 hσ h).choose_spec.2.2.2 w rfl
      revert hwσ; rw [hw']; exact fun _ ↦ hv
  · by_cases h : isSplitPlace F (d := d) v
    · have hv := hall v
      generalize hb : twistedLocBundle F h2 hσ 𝔫 γ f₀' v = b at hv
      rw [twistedLocBundle_pos F h2 hσ 𝔫 γ f₀' h] at hb; subst b
      dsimp only [splitLocBundle, instGroupTwistedLocBundle] at hv
      rcases h.choose_spec.choose_spec.2.2.2.2.2.2.2.2 w₁ hb₁ with rfl | rfl <;>
        rcases h.choose_spec.choose_spec.2.2.2.2.2.2.2.2 w₂ hb₂ with rfl | rfl
      · exact absurd rfl hne
      · exact hv
      · let E₁ := splitLocGLEquivAt F hb₁ hr₁ hq₁; let E₂ := splitLocGLEquivAt F hb₂ hr₂ hq₂
        let swapAut : (GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v)) ≃*
            (GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v)) :=
          ⟨⟨Prod.swap, Prod.swap, Prod.swap_swap, Prod.swap_swap⟩, fun _ _ ↦ rfl⟩
        exact (QBCS.maxCompactSubgroup_map_eq swapAut.toMonoidHom swapAut.toMonoidHom
          continuous_swap continuous_swap
          (splitTwistedZ F (E₂.symm (evalGL h.choose (diagEmb γ)))
            (E₁.symm (evalGL h.choose_spec.choose (diagEmb γ))))
          (splitTwistedZ F (E₁.symm (evalGL h.choose_spec.choose (diagEmb γ)))
            (E₂.symm (evalGL h.choose (diagEmb γ))))
          (fun _ hx ↦ ⟨⟨hx.2, hx.1⟩, Prod.swap_swap _⟩)
          (fun _ hx ↦ ⟨⟨hx.2, hx.1⟩, Prod.swap_swap _⟩)) ▸ ⟨_, hv, rfl⟩
      · exact absurd rfl hne
    · exact absurd ((nonSplitWitness F h2 hσ h).choose_spec.2.2.2 w₁ hb₁ |>.trans
        ((nonSplitWitness F h2 hσ h).choose_spec.2.2.2 w₂ hb₂).symm) hne

end Lib.HilbertGalois
