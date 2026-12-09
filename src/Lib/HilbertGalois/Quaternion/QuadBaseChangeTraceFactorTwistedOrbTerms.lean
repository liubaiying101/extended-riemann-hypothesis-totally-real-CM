module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedBundleEval
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedTerms
import Lib.HilbertGalois.Quaternion.QuadBaseChangeSplitMatchP01
import Mathlib.Tactic.Lemma

/-!
# Local twisted orbital term identifications

* `twistedLocOrbitalTerm_eq_split`, `twistedLocOrbitalTerm_eq_nonsplit`:
  explicit identification of `twistedLocOrbitalTerm` at split and non-split places.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section LocalTwistedTermsEq

private lemma splitLocTwistedOrbitalTerm_swap {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (γ : GL (Fin 2) (quadExtField F d)) (s : (New.𝔸f (quadExtField F d))ˣ)
    (f₀ : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    {v : New.FinPlace F} {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hb₁ : w₁.below F = v) (hr₁ : w₁.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₁ : w₁.q = v.q)
    (hb₂ : w₂.below F = v) (hr₂ : w₂.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₂ : w₂.q = v.q)
    (hf₁ : IsLocalTestFn (localK1 (quadExtLevel F d 𝔫) w₁) (f₀ w₁))
    (hf₂ : IsLocalTestFn (localK1 (quadExtLevel F d 𝔫) w₂) (f₀ w₂)) :
    splitLocTwistedOrbitalTerm F 𝔫 γ s f₀ hb₁ hr₁ hq₁ hb₂ hr₂ hq₂ =
      splitLocTwistedOrbitalTerm F 𝔫 γ s f₀ hb₂ hr₂ hq₂ hb₁ hr₁ hq₁ := by
  let E₁ := splitLocGLEquivAt F hb₁ hr₁ hq₁; let E₂ := splitLocGLEquivAt F hb₂ hr₂ hq₂
  let γ₁ := E₁.symm (evalGL w₁ (diagEmb γ)); let γ₂ := E₂.symm (evalGL w₂ (diagEmb γ))
  let z₁ := Units.map (splitLocRingEquivAt F hb₁ hr₁ hq₁).symm.toRingHom.toMonoidHom
    (Units.map (adeleEvalRingHom (K := quadExtField F d) w₁).toMonoidHom s)
  let z₂ := Units.map (splitLocRingEquivAt F hb₂ hr₂ hq₂).symm.toRingHom.toMonoidHom
    (Units.map (adeleEvalRingHom (K := quadExtField F d) w₂).toMonoidHom s)
  let G := GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v)
  let K := (localK1 𝔫 v).prod (localK1 𝔫 v)
  let swapAut : G ≃* G := ⟨⟨Prod.swap, Prod.swap, Prod.swap_swap, Prod.swap_swap⟩, fun _ _ ↦ rfl⟩
  let eDC : DoubleCoset.Quotient (splitTwistedZ F γ₁ γ₂ : Set G) (K : Set G) ≃
      DoubleCoset.Quotient (splitTwistedZ F γ₂ γ₁ : Set G) (K : Set G) :=
    ⟨Quotient.lift (fun x ↦ DoubleCoset.mk _ _ x.swap) fun _ _ h ↦ by
        obtain ⟨t, ht, k, hk, h1⟩ := DoubleCoset.eq.mp (Quotient.sound h)
        exact DoubleCoset.eq.mpr ⟨t.swap, ⟨ht.2, ht.1⟩, k.swap, ⟨hk.2, hk.1⟩, by rw [h1]; rfl⟩,
     Quotient.lift (fun x ↦ DoubleCoset.mk _ _ x.swap) fun _ _ h ↦ by
        obtain ⟨t, ht, k, hk, h1⟩ := DoubleCoset.eq.mp (Quotient.sound h)
        exact DoubleCoset.eq.mpr ⟨t.swap, ⟨ht.2, ht.1⟩, k.swap, ⟨hk.2, hk.1⟩, by rw [h1]; rfl⟩,
     Quotient.ind fun _ ↦ by change DoubleCoset.mk _ _ (Prod.swap (Prod.swap _)) = _; simp,
     Quotient.ind fun _ ↦ by change DoubleCoset.mk _ _ (Prod.swap (Prod.swap _)) = _; simp⟩
  dsimp only [splitLocTwistedOrbitalTerm]; rw [← eDC.tsum_eq]; refine tsum_congr fun q ↦ ?_
  have heq : eDC q = DoubleCoset.mk _ _ q.out.swap := (congrArg eDC (DoubleCoset.out_eq' q)).symm
  obtain ⟨t₂, ht₂, k₂, hk₂, hq_out⟩ := DoubleCoset.mk_out_eq_mul (splitTwistedZ F γ₂ γ₁) K q.out.swap
  have hout : (eDC q).out = (t₂.swap * q.out * k₂.swap).swap := by rw [heq, hq_out]; rfl
  let t := t₂.swap; let k := k₂.swap
  have ht : t ∈ splitTwistedZ F γ₁ γ₂ := ⟨ht₂.2, ht₂.1⟩; have hk : k ∈ K := ⟨hk₂.2, hk₂.1⟩
  have ht₁ : t.1⁻¹ * γ₁ * t.2 = γ₁ := by nth_rw 1 [← ht.1]; group
  have ht₂' : t.2⁻¹ * γ₂ * t.1 = γ₂ := by nth_rw 1 [← ht.2]; group
  let c : G ≃* G := MulAut.conj t
  have hM_conj : (maxCompactSubgroup (splitTwistedZ F γ₁ γ₂)).map c.toMonoidHom =
      maxCompactSubgroup (splitTwistedZ F γ₁ γ₂) :=
    QBCS.maxCompactSubgroup_map_eq c.toMonoidHom (MulAut.conj t⁻¹).toMonoidHom
      ((continuous_const.mul continuous_id).mul continuous_const)
      ((continuous_const.mul continuous_id).mul continuous_const) _ _
      (fun _ hx ↦ ⟨(splitTwistedZ F γ₁ γ₂).mul_mem ((splitTwistedZ F γ₁ γ₂).mul_mem ht hx)
        ((splitTwistedZ F γ₁ γ₂).inv_mem ht), by simp [c]; group⟩)
      (fun _ hx ↦ ⟨(splitTwistedZ F γ₁ γ₂).mul_mem
        ((splitTwistedZ F γ₁ γ₂).mul_mem ((splitTwistedZ F γ₁ γ₂).inv_mem ht) hx) ht, by simp [c]; group⟩)
  have hM_swap : (maxCompactSubgroup (splitTwistedZ F γ₁ γ₂)).map swapAut.toMonoidHom =
      maxCompactSubgroup (splitTwistedZ F γ₂ γ₁) :=
    QBCS.maxCompactSubgroup_map_eq swapAut.toMonoidHom swapAut.toMonoidHom
      continuous_swap continuous_swap _ _
      (fun _ hx ↦ ⟨⟨hx.2, hx.1⟩, Prod.swap_swap _⟩) (fun _ hx ↦ ⟨⟨hx.2, hx.1⟩, Prod.swap_swap _⟩)
  have hconj_eq : (splitTwistedZ F γ₁ γ₂ ⊓ K.map (MulAut.conj q.out).toMonoidHom).map c.toMonoidHom =
      splitTwistedZ F γ₁ γ₂ ⊓ K.map (MulAut.conj (t * q.out * k)).toMonoidHom := by
    ext x; refine ⟨fun ⟨y, ⟨hyT, u, huK, hyu⟩, hyx⟩ ↦
        ⟨hyx ▸ (splitTwistedZ F γ₁ γ₂).mul_mem ((splitTwistedZ F γ₁ γ₂).mul_mem ht hyT)
            ((splitTwistedZ F γ₁ γ₂).inv_mem ht),
         k⁻¹ * u * k, K.mul_mem (K.mul_mem (K.inv_mem hk) huK) hk, by
          dsimp only [c] at hyx; simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyu hyx ⊢
          rw [← hyx, ← hyu]; group⟩,
      fun ⟨hxT, u, huK, hxu⟩ ↦
        ⟨t⁻¹ * x * t, ⟨(splitTwistedZ F γ₁ γ₂).mul_mem
            ((splitTwistedZ F γ₁ γ₂).mul_mem ((splitTwistedZ F γ₁ γ₂).inv_mem ht) hxT) ht,
          k * u * k⁻¹, K.mul_mem (K.mul_mem hk huK) (K.inv_mem hk), by
            simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hxu ⊢; rw [← hxu]; group⟩,
         by change t * (t⁻¹ * x * t) * t⁻¹ = x; group⟩⟩
  have hswap_eq : (splitTwistedZ F γ₁ γ₂ ⊓ K.map (MulAut.conj (t * q.out * k)).toMonoidHom).map
        swapAut.toMonoidHom =
      splitTwistedZ F γ₂ γ₁ ⊓ K.map (MulAut.conj (eDC q).out).toMonoidHom := by
    ext y; refine ⟨fun ⟨x, ⟨hxT, u, huK, hxu⟩, hxy⟩ ↦
        ⟨hxy ▸ ⟨hxT.2, hxT.1⟩, u.swap, ⟨huK.2, huK.1⟩, by rw [← hxy, ← hxu, hout]; rfl⟩,
      fun ⟨hyT, u, huK, hyu⟩ ↦
        ⟨y.swap, ⟨⟨hyT.2, hyT.1⟩, u.swap, ⟨huK.2, huK.1⟩,
          by have h1 := congrArg Prod.swap hyu; rw [hout] at h1; exact h1⟩, Prod.swap_swap y⟩⟩
  have hci1 := QBCS.commensIndex_map_of_invOn (A₁ := maxCompactSubgroup (splitTwistedZ F γ₁ γ₂))
    (B₁ := splitTwistedZ F γ₁ γ₂ ⊓ K.map (MulAut.conj q.out).toMonoidHom)
    c.toMonoidHom (MulAut.conj t⁻¹).toMonoidHom le_top le_top (fun _ _ ↦ by simp [c]; group)
  have hci2 := QBCS.commensIndex_map_of_invOn (A₁ := maxCompactSubgroup (splitTwistedZ F γ₁ γ₂))
    (B₁ := splitTwistedZ F γ₁ γ₂ ⊓ K.map (MulAut.conj (t * q.out * k)).toMonoidHom)
    swapAut.toMonoidHom swapAut.toMonoidHom le_top le_top (fun _ _ ↦ Prod.swap_swap _)
  rw [hM_conj, hconj_eq] at hci1; rw [hM_swap, hswap_eq] at hci2
  have hsc (z : (New.LocField v)ˣ) (u x y : GL (Fin 2) (New.LocField v)) :
      Matrix.GeneralLinearGroup.scalar (Fin 2) z * (u * x * y) =
        u * (Matrix.GeneralLinearGroup.scalar (Fin 2) z * x) * y := by
    rw [← mul_assoc _ (u * x), ← mul_assoc _ u, ← scalar_comm_gl2_factor z u]; group
  have hfn_eq :
      f₀ w₂ (E₂ (Matrix.GeneralLinearGroup.scalar (Fin 2) z₂⁻¹ * ((eDC q).out.1⁻¹ * γ₂ * (eDC q).out.2))) *
        f₀ w₁ (E₁ (Matrix.GeneralLinearGroup.scalar (Fin 2) z₁⁻¹ * ((eDC q).out.2⁻¹ * γ₁ * (eDC q).out.1))) =
      f₀ w₁ (E₁ (Matrix.GeneralLinearGroup.scalar (Fin 2) z₁⁻¹ * (q.out.1⁻¹ * γ₁ * q.out.2))) *
        f₀ w₂ (E₂ (Matrix.GeneralLinearGroup.scalar (Fin 2) z₂⁻¹ * (q.out.2⁻¹ * γ₂ * q.out.1))) := by
    rw [hout,
      show (t * q.out * k).swap.1⁻¹ * γ₂ * (t * q.out * k).swap.2 =
        k.2⁻¹ * (q.out.2⁻¹ * (t.2⁻¹ * γ₂ * t.1) * q.out.1) * k.1 by simp [t, k]; group,
      show (t * q.out * k).swap.2⁻¹ * γ₁ * (t * q.out * k).swap.1 =
        k.1⁻¹ * (q.out.1⁻¹ * (t.1⁻¹ * γ₁ * t.2) * q.out.2) * k.2 by simp [t, k]; group,
      ht₁, ht₂', hsc z₂⁻¹ k.2⁻¹ _ k.1, hsc z₁⁻¹ k.1⁻¹ _ k.2, map_mul E₂, map_mul E₂, map_inv E₂,
      hf₂.2.1 _ ((splitLocGLEquivAt_mem_localK1_iff F 𝔫 hb₂ hr₂ hq₂ k.1).mpr hk.1),
      hf₂.1 _ ((localK1 (quadExtLevel F d 𝔫) w₂).inv_mem
        ((splitLocGLEquivAt_mem_localK1_iff F 𝔫 hb₂ hr₂ hq₂ k.2).mpr hk.2)),
      map_mul E₁, map_mul E₁, map_inv E₁,
      hf₁.2.1 _ ((splitLocGLEquivAt_mem_localK1_iff F 𝔫 hb₁ hr₁ hq₁ k.2).mpr hk.2),
      hf₁.1 _ ((localK1 (quadExtLevel F d 𝔫) w₁).inv_mem
        ((splitLocGLEquivAt_mem_localK1_iff F 𝔫 hb₁ hr₁ hq₁ k.1).mpr hk.1)), mul_comm]
  rw [← hci1.trans hci2, hfn_eq]

theorem twistedLocOrbitalTerm_eq_split {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) (s : (New.𝔸f (quadExtField F d))ˣ)
    (f₀ : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    {v : New.FinPlace F} {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hne : w₁ ≠ w₂) (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v)
    (_hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (hr₁ : w₁.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₁ : w₁.q = v.q)
    (hr₂ : w₂.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₂ : w₂.q = v.q)
    (hf₁ : IsLocalTestFn (localK1 (quadExtLevel F d 𝔫) w₁) (f₀ w₁))
    (hf₂ : IsLocalTestFn (localK1 (quadExtLevel F d 𝔫) w₂) (f₀ w₂)) :
    twistedLocOrbitalTerm F h2 hσ 𝔫 γ s f₀ v =
      splitLocTwistedOrbitalTerm F 𝔫 γ s f₀ hb₁ hr₁ hq₁ hb₂ hr₂ hq₂ := by
  dsimp only [twistedLocOrbitalTerm]; split_ifs with hsp
  · have hcongr {a₁ a₂ b₁ b₂ : New.FinPlace (quadExtField F d)} (ea : a₁ = b₁) (eb : a₂ = b₂)
        (ha₁ : a₁.below F = v) (hra₁ : a₁.asIdeal.ramificationIdx (𝓞 F) = 1) (hqa₁ : a₁.q = v.q)
        (ha₂ : a₂.below F = v) (hra₂ : a₂.asIdeal.ramificationIdx (𝓞 F) = 1) (hqa₂ : a₂.q = v.q)
        (hb₁' : b₁.below F = v) (hrb₁' : b₁.asIdeal.ramificationIdx (𝓞 F) = 1) (hqb₁' : b₁.q = v.q)
        (hb₂' : b₂.below F = v) (hrb₂' : b₂.asIdeal.ramificationIdx (𝓞 F) = 1) (hqb₂' : b₂.q = v.q) :
        splitLocTwistedOrbitalTerm F 𝔫 γ s f₀ ha₁ hra₁ hqa₁ ha₂ hra₂ hqa₂ =
          splitLocTwistedOrbitalTerm F 𝔫 γ s f₀ hb₁' hrb₁' hqb₁' hb₂' hrb₂' hqb₂' := by subst ea eb; rfl
    rcases hsp.choose_spec.choose_spec.2.2.2.2.2.2.2.2 w₁ hb₁ with h1 | h1 <;>
      rcases hsp.choose_spec.choose_spec.2.2.2.2.2.2.2.2 w₂ hb₂ with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact hcongr h1.symm h2.symm _ _ _ _ _ _ hb₁ hr₁ hq₁ hb₂ hr₂ hq₂
    · exact (hcongr h2.symm h1.symm _ _ _ _ _ _ hb₂ hr₂ hq₂ hb₁ hr₁ hq₁).trans
        (splitLocTwistedOrbitalTerm_swap F 𝔫 γ s f₀ hb₂ hr₂ hq₂ hb₁ hr₁ hq₁ hf₂ hf₁)
    · exact absurd (h1.trans h2.symm) hne
  · exact absurd ((nonSplitWitness F h2 hσ hsp).choose_spec.2.2.2 w₁ hb₁ |>.trans
      ((nonSplitWitness F h2 hσ hsp).choose_spec.2.2.2 w₂ hb₂).symm) hne

theorem twistedLocOrbitalTerm_eq_nonsplit {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) (s : (New.𝔸f (quadExtField F d))ˣ)
    (f₀ : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    {v : New.FinPlace F} {w : New.FinPlace (quadExtField F d)}
    (hb : w.below F = v) (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    twistedLocOrbitalTerm F h2 hσ 𝔫 γ s f₀ v =
      nonSplitLocTwistedOrbitalTerm F 𝔫 γ s f₀ hwσ := by
  dsimp only [twistedLocOrbitalTerm]; split_ifs with hsp
  · obtain ⟨w₁, w₂, hne, hb₁, hb₂, hw₁₂, _⟩ := hsp
    exact absurd (not_split_and_nonSplit F h2 hσ hne hb₁ hb₂ hw₁₂ hb hwσ) id
  · obtain rfl := ((nonSplitWitness F h2 hσ hsp).choose_spec.2.2.2 w hb).symm; rfl

end LocalTwistedTermsEq

end Lib.HilbertGalois
