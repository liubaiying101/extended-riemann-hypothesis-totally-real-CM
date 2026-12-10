module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP18
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP07
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP15
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP16
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP17
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section IwahoriAlgebra
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma localIwahoriU1Pow_biEquiv_support {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (n : ℕ) :
    let v := w.below F
    let I_v := localIwahori v
    (∀ u g, u ∈ I_v →
      localIwahoriU1Pow F d w hwσ n (u * g) =
        localQuadCharVal F d w hwσ (u.1 0 0) * localIwahoriU1Pow F d w hwσ n g ∧
      localIwahoriU1Pow F d w hwσ n (g * u) =
        localIwahoriU1Pow F d w hwσ n g * localQuadCharVal F d w hwσ (u.1 0 0)) ∧
    (∃ S : Set (GL (Fin 2) (New.LocField v)), IsCompact S ∧
      ∀ g, localIwahoriU1Pow F d w hwσ n g ≠ 0 → g ∈ S) := by
  intro v I_v
  let χ (u : GL (Fin 2) (New.LocField v)) : ℂ := localQuadCharVal F d w hwσ (u.1 0 0)
  have hχ_mul : ∀ u₁ u₂, u₁ ∈ I_v → u₂ ∈ I_v → χ (u₁ * u₂) = χ u₁ * χ u₂ :=
    fun u₁ u₂ h₁ h₂ ↦ localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram h₁ h₂
  have hχ_sq : ∀ u ∈ I_v, χ u * χ u⁻¹ = 1 := fun u hu ↦ by
    rw [← hχ_mul u u⁻¹ hu (I_v.inv_mem hu), mul_inv_cancel]
    change localQuadCharVal F d w hwσ ((1 : GL (Fin 2) (New.LocField v)).1 0 0) = 1
    simp [localQuadCharVal_one w hwσ]
  have hU_bi := localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
  obtain ⟨⟨hS1c, hS1s⟩, -⟩ := localIwahoriU_support w hwσ
  induction n with
  | zero =>
    simpa [localIwahoriU1Pow] using localIwahoriTPow_biEquiv_support hd hd8 hσ w hwσ hram 0
  | succ n ih =>
    obtain ⟨ih_bi, Sn, hSnc, hSns⟩ := ih
    refine ⟨fun u g hu ↦ ⟨localConv_left_equivariant v I_v χ hχ_mul hχ_sq _ _
        (fun l x hl ↦ (hU_bi l x hl).1) (fun x r hr ↦ (hU_bi r x hr).2.1)
        (fun l x hl ↦ (ih_bi l x hl).1) u g hu, ?_⟩,
      ⟨_, hS1c.mul hSnc, fun g hg ↦ localConv_support_mul v I_v _ _ hS1s hSns hg⟩⟩
    change localConv v I_v (localIwahoriU1 F d w hwσ) (localIwahoriU1Pow F d w hwσ n) (g * u) = _
    calc localConv v I_v _ _ (g * u)
        = ∑' r : GL (Fin 2) (New.LocField v) ⧸ I_v,
            localIwahoriU1 F d w hwσ r.out * (localIwahoriU1Pow F d w hwσ n (r.out⁻¹ * g) * χ u) :=
            tsum_congr fun r ↦ by rw [← mul_assoc r.out⁻¹ g u, (ih_bi u (r.out⁻¹ * g) hu).2]
      _ = ∑' r : GL (Fin 2) (New.LocField v) ⧸ I_v,
            (localIwahoriU1 F d w hwσ r.out * localIwahoriU1Pow F d w hwσ n (r.out⁻¹ * g)) * χ u :=
            tsum_congr fun r ↦ by ring
      _ = localConv v I_v _ _ g * χ u := tsum_mul_right

lemma localIwahoriU2Pow_biEquiv_support {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (n : ℕ) :
    let v := w.below F
    let I_v := localIwahori v
    (∀ u g, u ∈ I_v →
      localIwahoriU2Pow F d w hwσ n (u * g) =
        localQuadCharVal F d w hwσ (u.1 0 0) * localIwahoriU2Pow F d w hwσ n g ∧
      localIwahoriU2Pow F d w hwσ n (g * u) =
        localIwahoriU2Pow F d w hwσ n g * localQuadCharVal F d w hwσ (u.1 0 0)) ∧
    (∃ S : Set (GL (Fin 2) (New.LocField v)), IsCompact S ∧
      ∀ g, localIwahoriU2Pow F d w hwσ n g ≠ 0 → g ∈ S) := by
  intro v I_v
  let χ (u : GL (Fin 2) (New.LocField v)) : ℂ := localQuadCharVal F d w hwσ (u.1 0 0)
  have hχ_mul : ∀ u₁ u₂, u₁ ∈ I_v → u₂ ∈ I_v → χ (u₁ * u₂) = χ u₁ * χ u₂ :=
    fun u₁ u₂ h₁ h₂ ↦ localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram h₁ h₂
  have hχ_sq : ∀ u ∈ I_v, χ u * χ u⁻¹ = 1 := fun u hu ↦ by
    rw [← hχ_mul u u⁻¹ hu (I_v.inv_mem hu), mul_inv_cancel]
    change localQuadCharVal F d w hwσ ((1 : GL (Fin 2) (New.LocField v)).1 0 0) = 1
    simp [localQuadCharVal_one w hwσ]
  have hU_bi := localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
  obtain ⟨-, ⟨hS2c, hS2s⟩⟩ := localIwahoriU_support w hwσ
  induction n with
  | zero =>
    simpa [localIwahoriU2Pow] using localIwahoriTPow_biEquiv_support hd hd8 hσ w hwσ hram 0
  | succ n ih =>
    obtain ⟨ih_bi, Sn, hSnc, hSns⟩ := ih
    refine ⟨fun u g hu ↦ ⟨localConv_left_equivariant v I_v χ hχ_mul hχ_sq _ _
        (fun l x hl ↦ (hU_bi l x hl).2.2.1) (fun x r hr ↦ (hU_bi r x hr).2.2.2)
        (fun l x hl ↦ (ih_bi l x hl).1) u g hu, ?_⟩,
      ⟨_, hS2c.mul hSnc, fun g hg ↦ localConv_support_mul v I_v _ _ hS2s hSns hg⟩⟩
    change localConv v I_v (localIwahoriU2 F d w hwσ) (localIwahoriU2Pow F d w hwσ n) (g * u) = _
    calc localConv v I_v _ _ (g * u)
        = ∑' r : GL (Fin 2) (New.LocField v) ⧸ I_v,
            localIwahoriU2 F d w hwσ r.out * (localIwahoriU2Pow F d w hwσ n (r.out⁻¹ * g) * χ u) :=
            tsum_congr fun r ↦ by rw [← mul_assoc r.out⁻¹ g u, (ih_bi u (r.out⁻¹ * g) hu).2]
      _ = ∑' r : GL (Fin 2) (New.LocField v) ⧸ I_v,
            (localIwahoriU2 F d w hwσ r.out * localIwahoriU2Pow F d w hwσ n (r.out⁻¹ * g)) * χ u :=
            tsum_congr fun r ↦ by ring
      _ = localConv v I_v _ _ g * χ u := tsum_mul_right

lemma localIwahoriU1Pow_comm {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (a : ℕ)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    localConv (w.below F) (localIwahori (w.below F))
      (localIwahoriU1Pow F d w hwσ a) (localIwahoriU1 F d w hwσ) g =
      localIwahoriU1Pow F d w hwσ (a + 1) g := by
  let v := w.below F
  let I_v := localIwahori v
  have hU_bi := localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
  obtain ⟨⟨hS1c, hS1s⟩, -⟩ := localIwahoriU_support w hwσ
  induction a generalizing g with
  | zero =>
    change localConv v I_v (localIwahoriTPow F d w hwσ 0) (localIwahoriU1 F d w hwσ) g =
      localConv v I_v (localIwahoriU1 F d w hwσ) (localIwahoriTPow F d w hwσ 0) g
    rw [localConv_iwahori_unit_left hd hd8 hσ w hwσ hram _ (fun u hu x ↦ (hU_bi u x hu).1),
      localConv_iwahori_unit_right hd hd8 hσ w hwσ hram _ (fun u hu x ↦ (hU_bi u x hu).2.1)]
  | succ a ih =>
    obtain ⟨h1_bi, S₁', hS1'c, hS1's⟩ := localIwahoriU1Pow_biEquiv_support hd hd8 hσ w hwσ hram a
    change localConv v I_v (localConv v I_v (localIwahoriU1 F d w hwσ) (localIwahoriU1Pow F d w hwσ a))
      (localIwahoriU1 F d w hwσ) g = _
    rw [localConv_iwahori_assoc hd hd8 hσ w hwσ hram _ _ _
      (fun u hu x ↦ (hU_bi u x hu).1) (fun u hu x ↦ (hU_bi u x hu).2.1)
      (fun u hu x ↦ (h1_bi u x hu).1) (fun u hu x ↦ (h1_bi u x hu).2)
      (fun u hu x ↦ (hU_bi u x hu).1) hS1c hS1'c hS1s hS1's]
    simp_rw [funext ih]
    rfl

lemma iwahoriU1_conv_U2Pow_succ {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (b : ℕ)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    localConv (w.below F) (localIwahori (w.below F))
      (localIwahoriU1 F d w hwσ) (localIwahoriU2Pow F d w hwσ (b + 1)) g =
      (w.below F).q * shiftOp (w.below F)
        (localQuadCharVal F d w hwσ (New.uniformizer (w.below F) : New.LocField (w.below F)))
        (localIwahoriU2Pow F d w hwσ b) g := by
  let v := w.below F
  let I_v := localIwahori v
  have hU_bi := localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
  obtain ⟨⟨hS1c, hS1s⟩, ⟨hS2c, hS2s⟩⟩ := localIwahoriU_support w hwσ
  obtain ⟨hb_bi, -, -⟩ := localIwahoriU2Pow_biEquiv_support hd hd8 hσ w hwσ hram b
  obtain ⟨h0_bi, -, -⟩ := localIwahoriTPow_biEquiv_support hd hd8 hσ w hwσ hram 0
  rw [localIwahoriU2Pow, ← localConv_iwahori_assoc hd hd8 hσ w hwσ hram _ _ _
    (fun u hu x ↦ (hU_bi u x hu).1) (fun u hu x ↦ (hU_bi u x hu).2.1)
    (fun u hu x ↦ (hU_bi u x hu).2.2.1) (fun u hu x ↦ (hU_bi u x hu).2.2.2)
    (fun u hu x ↦ (hb_bi u x hu).1) hS1c hS2c hS1s hS2s]
  have heq : localConv v I_v (localIwahoriU1 F d w hwσ) (localIwahoriU2 F d w hwσ) =
      fun x ↦ (v.q : ℂ) * shiftOp v
        (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v))
        (localIwahoriTPow F d w hwσ 0) x := funext (iwahoriU1_conv_U2 hd hd8 hσ w hwσ hram)
  rw [heq, localConv_iwahori_smul_left,
    localConv_iwahori_shift_left hd hd8 hσ w hwσ hram _ _ _
      (fun u hu x ↦ (h0_bi u x hu).2) (fun u hu x ↦ (hb_bi u x hu).1)]
  dsimp only [shiftOp]
  rw [localConv_iwahori_unit_left hd hd8 hσ w hwσ hram _ (fun u hu x ↦ (hb_bi u x hu).1)]

lemma iwahoriU2_conv_U1Pow_succ {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (a : ℕ)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    localConv (w.below F) (localIwahori (w.below F))
      (localIwahoriU2 F d w hwσ) (localIwahoriU1Pow F d w hwσ (a + 1)) g =
      (w.below F).q * shiftOp (w.below F)
        (localQuadCharVal F d w hwσ (New.uniformizer (w.below F) : New.LocField (w.below F)))
        (localIwahoriU1Pow F d w hwσ a) g := by
  let v := w.below F
  let I_v := localIwahori v
  have hU_bi := localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
  obtain ⟨⟨hS1c, hS1s⟩, ⟨hS2c, hS2s⟩⟩ := localIwahoriU_support w hwσ
  obtain ⟨ha_bi, -, -⟩ := localIwahoriU1Pow_biEquiv_support hd hd8 hσ w hwσ hram a
  obtain ⟨h0_bi, -, -⟩ := localIwahoriTPow_biEquiv_support hd hd8 hσ w hwσ hram 0
  rw [localIwahoriU1Pow, ← localConv_iwahori_assoc hd hd8 hσ w hwσ hram _ _ _
    (fun u hu x ↦ (hU_bi u x hu).2.2.1) (fun u hu x ↦ (hU_bi u x hu).2.2.2)
    (fun u hu x ↦ (hU_bi u x hu).1) (fun u hu x ↦ (hU_bi u x hu).2.1)
    (fun u hu x ↦ (ha_bi u x hu).1) hS2c hS1c hS2s hS1s]
  have heq : localConv v I_v (localIwahoriU2 F d w hwσ) (localIwahoriU1 F d w hwσ) =
      fun x ↦ (v.q : ℂ) * shiftOp v
        (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v))
        (localIwahoriTPow F d w hwσ 0) x := funext (iwahoriU2_conv_U1 hd hd8 hσ w hwσ hram)
  rw [heq, localConv_iwahori_smul_left,
    localConv_iwahori_shift_left hd hd8 hσ w hwσ hram _ _ _
      (fun u hu x ↦ (h0_bi u x hu).2) (fun u hu x ↦ (ha_bi u x hu).1)]
  dsimp only [shiftOp]
  rw [localConv_iwahori_unit_left hd hd8 hσ w hwσ hram _ (fun u hu x ↦ (ha_bi u x hu).1)]

lemma iwahoriPsi_recurrence {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (k : ℕ)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    let v := w.below F
    localConv v (localIwahori v)
      (fun x ↦ localIwahoriU1 F d w hwσ x + localIwahoriU2 F d w hwσ x)
      (iwahoriPsi F d w hwσ k) g =
      iwahoriPsi F d w hwσ (k + 1) g +
        (if _hk : k = 0 then 0 else
          (v.q : ℂ) * shiftOp v
            (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v))
            (iwahoriPsi F d w hwσ (k - 1)) g) := by
  intro v
  let I_v := localIwahori v
  let U₁ := localIwahoriU1 F d w hwσ
  let U₂ := localIwahoriU2 F d w hwσ
  have hU_bi := localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
  obtain ⟨⟨hS1c, hS1s⟩, ⟨hS2c, hS2s⟩⟩ := localIwahoriU_support w hwσ
  let S_gen := DoubleCoset.doubleCoset (Matrix.GeneralLinearGroup.mk''
      (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1]) (by simp [Matrix.det_diagonal]))
      (I_v : Set _) I_v ∪
    DoubleCoset.doubleCoset (Matrix.GeneralLinearGroup.mk''
      (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)]) (by simp [Matrix.det_diagonal]))
      (I_v : Set _) I_v
  have hSgen_c : IsCompact S_gen := hS1c.union hS2c
  have hSgen_s : ∀ x, U₁ x + U₂ x ≠ 0 → x ∈ S_gen := fun x hx ↦ by
    by_cases h1 : U₁ x ≠ 0
    · exact Or.inl (hS1s x h1)
    · push Not at h1
      have h2 : U₂ x ≠ 0 := by intro h2'; exact hx (by simp [h1, h2'])
      exact Or.inr (hS2s x h2)
  have hconv_fin : ∀ (φ : GL (Fin 2) (New.LocField v) → ℂ)
      {S : Set (GL (Fin 2) (New.LocField v))}, IsCompact S → (∀ x, φ x ≠ 0 → x ∈ S) →
      ∀ (m : ℕ) (f : ℕ → GL (Fin 2) (New.LocField v) → ℂ),
      localConv v I_v φ (fun x ↦ ∑ a ∈ Finset.range m, f a x) g =
        ∑ a ∈ Finset.range m, localConv v I_v φ (f a) g := by
    intro φ S hSc hSs m f
    induction m with
    | zero => simp [localConv]
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      rw [localConv_iwahori_add_right v φ _ _ hSc hSs g, ih]
  change localConv v I_v (fun x ↦ U₁ x + U₂ x) (fun x ↦ ∑ a ∈ Finset.range (k + 1),
      localConv v I_v (localIwahoriU1Pow F d w hwσ a) (localIwahoriU2Pow F d w hwσ (k - a)) x) g = _
  rw [hconv_fin (fun x ↦ U₁ x + U₂ x) hSgen_c hSgen_s (k + 1) _]
  have h_add : ∀ a ∈ Finset.range (k + 1),
      localConv v I_v (fun x ↦ U₁ x + U₂ x)
        (localConv v I_v (localIwahoriU1Pow F d w hwσ a) (localIwahoriU2Pow F d w hwσ (k - a))) g =
      localConv v I_v U₁ (localConv v I_v (localIwahoriU1Pow F d w hwσ a)
        (localIwahoriU2Pow F d w hwσ (k - a))) g +
      localConv v I_v U₂ (localConv v I_v (localIwahoriU1Pow F d w hwσ a)
        (localIwahoriU2Pow F d w hwσ (k - a))) g := fun a _ ↦
    localConv_iwahori_add_left v U₁ U₂ _ hS1c hS2c hS1s hS2s g
  rw [Finset.sum_congr rfl h_add, Finset.sum_add_distrib]
  have h1_term (a : ℕ) :
      localConv v I_v U₁ (localConv v I_v (localIwahoriU1Pow F d w hwσ a)
        (localIwahoriU2Pow F d w hwσ (k - a))) g =
      localConv v I_v (localIwahoriU1Pow F d w hwσ (a + 1))
        (localIwahoriU2Pow F d w hwσ (k + 1 - (a + 1))) g := by
    obtain ⟨ha_bi, Sa, hSac, hSas⟩ := localIwahoriU1Pow_biEquiv_support hd hd8 hσ w hwσ hram a
    obtain ⟨hb_bi, Sb, hSbc, hSbs⟩ := localIwahoriU2Pow_biEquiv_support hd hd8 hσ w hwσ hram (k - a)
    rw [← localConv_iwahori_assoc hd hd8 hσ w hwσ hram _ _ _
      (fun u hu x ↦ (hU_bi u x hu).1) (fun u hu x ↦ (hU_bi u x hu).2.1)
      (fun u hu x ↦ (ha_bi u x hu).1) (fun u hu x ↦ (ha_bi u x hu).2)
      (fun u hu x ↦ (hb_bi u x hu).1) hS1c hSac hS1s hSas]
    rw [show k + 1 - (a + 1) = k - a by omega]
    rfl
  have h2_term_zero :
      localConv v I_v U₂ (localConv v I_v (localIwahoriU1Pow F d w hwσ 0)
        (localIwahoriU2Pow F d w hwσ k)) g =
      localConv v I_v (localIwahoriU1Pow F d w hwσ 0)
        (localIwahoriU2Pow F d w hwσ (k + 1)) g := by
    obtain ⟨hb_bi, -, -⟩ := localIwahoriU2Pow_biEquiv_support hd hd8 hσ w hwσ hram k
    obtain ⟨hb1_bi, -, -⟩ := localIwahoriU2Pow_biEquiv_support hd hd8 hσ w hwσ hram (k + 1)
    have hinner : localConv v I_v (localIwahoriU1Pow F d w hwσ 0) (localIwahoriU2Pow F d w hwσ k) =
        localIwahoriU2Pow F d w hwσ k :=
      funext (localConv_iwahori_unit_left hd hd8 hσ w hwσ hram _ (fun u hu x ↦ (hb_bi u x hu).1))
    rw [hinner, ← localIwahoriU2Pow, localIwahoriU1Pow,
      localConv_iwahori_unit_left hd hd8 hσ w hwσ hram _ (fun u hu x ↦ (hb1_bi u x hu).1)]
  have h2_term_succ (a : ℕ) (ha : a + 1 ≤ k) :
      localConv v I_v U₂ (localConv v I_v (localIwahoriU1Pow F d w hwσ (a + 1))
        (localIwahoriU2Pow F d w hwσ (k - (a + 1)))) g =
      (v.q : ℂ) * shiftOp v
        (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v))
        (localConv v I_v (localIwahoriU1Pow F d w hwσ a)
          (localIwahoriU2Pow F d w hwσ (k - 1 - a))) g := by
    obtain ⟨ha1_bi, Sa1, hSa1c, hSa1s⟩ := localIwahoriU1Pow_biEquiv_support hd hd8 hσ w hwσ hram (a + 1)
    obtain ⟨ha_bi, Sa, hSac, hSas⟩ := localIwahoriU1Pow_biEquiv_support hd hd8 hσ w hwσ hram a
    obtain ⟨hb_bi, -, -⟩ := localIwahoriU2Pow_biEquiv_support hd hd8 hσ w hwσ hram (k - (a + 1))
    rw [← localConv_iwahori_assoc hd hd8 hσ w hwσ hram _ _ _
      (fun u hu x ↦ (hU_bi u x hu).2.2.1) (fun u hu x ↦ (hU_bi u x hu).2.2.2)
      (fun u hu x ↦ (ha1_bi u x hu).1) (fun u hu x ↦ (ha1_bi u x hu).2)
      (fun u hu x ↦ (hb_bi u x hu).1) hS2c hSa1c hS2s hSa1s]
    have heq : localConv v I_v U₂ (localIwahoriU1Pow F d w hwσ (a + 1)) =
        fun x ↦ (v.q : ℂ) * shiftOp v
          (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v))
          (localIwahoriU1Pow F d w hwσ a) x :=
      funext (iwahoriU2_conv_U1Pow_succ hd hd8 hσ w hwσ hram a)
    rw [heq, localConv_iwahori_smul_left,
      localConv_iwahori_shift_left hd hd8 hσ w hwσ hram _ _ _
        (fun u hu x ↦ (ha_bi u x hu).2) (fun u hu x ↦ (hb_bi u x hu).1),
      show k - (a + 1) = k - 1 - a by omega]
  have hsum1 : ∑ a ∈ Finset.range (k + 1),
      localConv v I_v U₁ (localConv v I_v (localIwahoriU1Pow F d w hwσ a)
        (localIwahoriU2Pow F d w hwσ (k - a))) g =
      ∑ j ∈ Finset.range (k + 1),
        localConv v I_v (localIwahoriU1Pow F d w hwσ (j + 1))
          (localIwahoriU2Pow F d w hwσ (k + 1 - (j + 1))) g :=
    Finset.sum_congr rfl fun a _ ↦ h1_term a
  rw [hsum1]
  cases k with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, ↓reduceDIte,
      add_zero, iwahoriPsi, Finset.sum_range_succ']
    rw [h2_term_zero, add_comm]
  | succ k' =>
    have hne : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h hne, show k' + 1 - 1 = k' by omega]
    conv_lhs => arg 2; rw [Finset.sum_range_succ']
    have hsplit2 : ∑ a ∈ Finset.range (k' + 1),
        localConv v I_v U₂ (localConv v I_v (localIwahoriU1Pow F d w hwσ (a + 1))
          (localIwahoriU2Pow F d w hwσ (k' + 1 - (a + 1)))) g =
        (v.q : ℂ) * shiftOp v
          (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v))
          (iwahoriPsi F d w hwσ k') g := by
      have hcongr : ∑ a ∈ Finset.range (k' + 1),
          localConv v I_v U₂ (localConv v I_v (localIwahoriU1Pow F d w hwσ (a + 1))
            (localIwahoriU2Pow F d w hwσ (k' + 1 - (a + 1)))) g =
          ∑ a ∈ Finset.range (k' + 1),
            (v.q : ℂ) * shiftOp v
              (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v))
              (localConv v I_v (localIwahoriU1Pow F d w hwσ a)
                (localIwahoriU2Pow F d w hwσ (k' - a))) g :=
        Finset.sum_congr rfl fun a ha ↦ by
          have := h2_term_succ a (Finset.mem_range.mp ha)
          simpa [Nat.succ_sub_one] using this
      rw [hcongr]
      dsimp only [shiftOp, iwahoriPsi, v, I_v]
      simp only [Finset.mul_sum]
    rw [hsplit2, Nat.sub_zero, h2_term_zero]
    have hpsi : iwahoriPsi F d w hwσ (k' + 2) g =
        (∑ j ∈ Finset.range (k' + 2),
          localConv v I_v (localIwahoriU1Pow F d w hwσ (j + 1))
            (localIwahoriU2Pow F d w hwσ (k' + 2 - (j + 1))) g) +
        localConv v I_v (localIwahoriU1Pow F d w hwσ 0) (localIwahoriU2Pow F d w hwσ (k' + 2)) g := by
      dsimp only [iwahoriPsi, v, I_v]
      rw [Finset.sum_range_succ']
      simp
    dsimp only [v, I_v] at hpsi ⊢
    rw [hpsi]
    ring

end IwahoriAlgebra

end Lib.HilbertGalois.QBCR
