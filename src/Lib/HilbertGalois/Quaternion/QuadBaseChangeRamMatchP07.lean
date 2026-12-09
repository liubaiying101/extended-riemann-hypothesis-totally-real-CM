module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP06
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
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

section RamHeckeDecomp
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma localConv_left_equivariant {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (U : Subgroup (GL (Fin 2) (New.LocField v)))
    (χ : GL (Fin 2) (New.LocField v) → ℂ)
    (_hχ_mul : ∀ u₁ u₂, u₁ ∈ U → u₂ ∈ U → χ (u₁ * u₂) = χ u₁ * χ u₂)
    (hχ_sq : ∀ u ∈ U, χ u * χ u⁻¹ = 1)
    (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    (h1L : ∀ u g, u ∈ U → φ₁ (u * g) = χ u * φ₁ g)
    (h1R : ∀ g u, u ∈ U → φ₁ (g * u) = φ₁ g * χ u)
    (h2L : ∀ u g, u ∈ U → φ₂ (u * g) = χ u * φ₂ g)
    (u g : GL (Fin 2) (New.LocField v)) (hu : u ∈ U) :
    localConv v U φ₁ φ₂ (u * g) = χ u * localConv v U φ₁ φ₂ g := by
  let G := GL (Fin 2) (New.LocField v)
  let e : G ⧸ U ≃ G ⧸ U :=
    { toFun := Quotient.lift (fun x ↦ QuotientGroup.mk (u * x)) fun x₁ x₂ h ↦
        QuotientGroup.eq.mpr (by
          have h12 : x₁⁻¹ * x₂ ∈ U := QuotientGroup.leftRel_apply.mp h
          change (u * x₁)⁻¹ * (u * x₂) ∈ U
          simpa [mul_assoc] using h12)
      invFun := Quotient.lift (fun x ↦ QuotientGroup.mk (u⁻¹ * x)) fun x₁ x₂ h ↦
        QuotientGroup.eq.mpr (by
          have h12 : x₁⁻¹ * x₂ ∈ U := QuotientGroup.leftRel_apply.mp h
          change (u⁻¹ * x₁)⁻¹ * (u⁻¹ * x₂) ∈ U
          simpa [mul_assoc] using h12)
      left_inv := Quotient.ind fun x ↦ by
        change QuotientGroup.mk (u⁻¹ * (u * x)) = QuotientGroup.mk x
        simp
      right_inv := Quotient.ind fun x ↦ by
        change QuotientGroup.mk (u * (u⁻¹ * x)) = QuotientGroup.mk x
        simp }
  calc localConv v U φ₁ φ₂ (u * g)
      = ∑' r : G ⧸ U, φ₁ (e r).out * φ₂ ((e r).out⁻¹ * (u * g)) :=
        (Equiv.tsum_eq e fun r ↦ φ₁ r.out * φ₂ (r.out⁻¹ * (u * g))).symm
    _ = ∑' r : G ⧸ U, χ u * (φ₁ r.out * φ₂ (r.out⁻¹ * g)) := by
        refine tsum_congr fun r ↦ ?_
        have heq : e r = QuotientGroup.mk (u * r.out) := by
          conv_lhs => rw [← Quotient.out_eq' r]
          rfl
        have hk : (u * r.out)⁻¹ * (e r).out ∈ U :=
          QuotientGroup.eq.mp (heq ▸ (Quotient.out_eq' (e r)).symm)
        have h1 : (e r).out = u * r.out * ((u * r.out)⁻¹ * (e r).out) := by group
        have h2 : (e r).out⁻¹ * (u * g) =
            ((u * r.out)⁻¹ * (e r).out)⁻¹ * (r.out⁻¹ * g) := by group
        conv_lhs => arg 1; rw [h1, h1R _ _ hk, h1L _ _ hu]
        conv_lhs => arg 2; rw [h2, h2L _ _ (U.inv_mem hk)]
        calc χ u * φ₁ r.out * χ ((u * r.out)⁻¹ * (e r).out) *
                (χ ((u * r.out)⁻¹ * (e r).out)⁻¹ * φ₂ (r.out⁻¹ * g))
            = χ u * (φ₁ r.out *
                (χ ((u * r.out)⁻¹ * (e r).out) * χ ((u * r.out)⁻¹ * (e r).out)⁻¹) *
                φ₂ (r.out⁻¹ * g)) := by ring
          _ = χ u * (φ₁ r.out * φ₂ (r.out⁻¹ * g)) := by rw [hχ_sq _ hk, mul_one]
    _ = χ u * localConv v U φ₁ φ₂ g := tsum_mul_left

lemma localSphericalHeckeT_biinv_support {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) :
    (∀ g k₁ k₂, k₁ ∈ New.localIntGL (Fin 2) v → k₂ ∈ New.localIntGL (Fin 2) v →
      localSphericalHeckeT v (k₁ * g * k₂) = localSphericalHeckeT v g) ∧
    (∃ S : Set (GL (Fin 2) (New.LocField v)), IsCompact S ∧
      ∀ g, localSphericalHeckeT v g ≠ 0 → g ∈ S) := by
  let K_v := New.localIntGL (Fin 2) v
  let d_v : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
      (by simp [Matrix.det_diagonal])
  have hT_def (x : GL (Fin 2) (New.LocField v)) :
      localSphericalHeckeT v x = if x ∈ DoubleCoset.doubleCoset d_v K_v K_v then 1 else 0 := rfl
  refine ⟨fun g k₁ k₂ hk₁ hk₂ ↦ ?_,
    ⟨DoubleCoset.doubleCoset d_v K_v K_v, doubleCoset_isCompact d_v (New.isCompact_localIntGL v),
      fun g hg ↦ by by_contra hnot; simp [hT_def, hnot] at hg⟩⟩
  have hmem : k₁ * g * k₂ ∈ DoubleCoset.doubleCoset d_v K_v K_v ↔
      g ∈ DoubleCoset.doubleCoset d_v K_v K_v := by
    constructor <;> intro hg
    · rcases DoubleCoset.mem_doubleCoset.mp hg with ⟨a, ha, b, hb, hEq⟩
      exact DoubleCoset.mem_doubleCoset.mpr ⟨k₁⁻¹ * a, K_v.mul_mem (K_v.inv_mem hk₁) ha,
        b * k₂⁻¹, K_v.mul_mem hb (K_v.inv_mem hk₂), by
          calc g = k₁⁻¹ * (k₁ * g * k₂) * k₂⁻¹ := by group
            _ = k₁⁻¹ * (a * d_v * b) * k₂⁻¹ := by rw [hEq]
            _ = k₁⁻¹ * a * d_v * (b * k₂⁻¹) := by simp only [mul_assoc]⟩
    · rcases DoubleCoset.mem_doubleCoset.mp hg with ⟨a, ha, b, hb, rfl⟩
      exact DoubleCoset.mem_doubleCoset.mpr ⟨k₁ * a, K_v.mul_mem hk₁ ha,
        b * k₂, K_v.mul_mem hb hk₂, by group⟩
  simp [hT_def, hmem]

lemma localConvPow_spherical_biinv_support {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (n : ℕ) :
    (∀ g k₁ k₂, k₁ ∈ New.localIntGL (Fin 2) v → k₂ ∈ New.localIntGL (Fin 2) v →
      localConvPow v (New.localIntGL (Fin 2) v) (localSphericalHeckeT v) n (k₁ * g * k₂) =
        localConvPow v (New.localIntGL (Fin 2) v) (localSphericalHeckeT v) n g) ∧
    (∃ S : Set (GL (Fin 2) (New.LocField v)), IsCompact S ∧
      ∀ g, localConvPow v (New.localIntGL (Fin 2) v) (localSphericalHeckeT v) n g ≠ 0 → g ∈ S) := by
  let K_v := New.localIntGL (Fin 2) v
  obtain ⟨hT_bi, S₁, hS₁_c, hS₁_s⟩ := localSphericalHeckeT_biinv_support v
  induction n with
  | zero =>
    refine ⟨fun g k₁ k₂ hk₁ hk₂ ↦ ?_, ⟨(K_v : Set _), New.isCompact_localIntGL v, fun g hg ↦ ?_⟩⟩
    · have hmem : k₁ * g * k₂ ∈ New.localIntGL (Fin 2) v ↔ g ∈ New.localIntGL (Fin 2) v :=
        ⟨fun h ↦ by simpa [mul_assoc] using K_v.mul_mem (K_v.inv_mem hk₁) (K_v.mul_mem h (K_v.inv_mem hk₂)),
         fun h ↦ K_v.mul_mem (K_v.mul_mem hk₁ h) hk₂⟩
      simp only [localConvPow, hmem]
    · by_contra hnot
      change (if g ∈ K_v then (1 : ℂ) else 0) ≠ 0 at hg
      split_ifs at hg <;> contradiction
  | succ n ih =>
    obtain ⟨ih_bi, S_n, hSn_c, hSn_s⟩ := ih
    refine ⟨fun g k₁ k₂ hk₁ hk₂ ↦ ?_, ⟨S₁ * S_n, hS₁_c.mul hSn_c, fun g hg ↦
      localConv_support_mul v K_v _ _ hS₁_s hSn_s hg⟩⟩
    have hL : localConv v K_v (localSphericalHeckeT v)
        (localConvPow v K_v (localSphericalHeckeT v) n) (k₁ * (g * k₂)) =
        1 * localConv v K_v (localSphericalHeckeT v)
          (localConvPow v K_v (localSphericalHeckeT v) n) (g * k₂) :=
      localConv_left_equivariant v K_v (fun _ ↦ 1) (fun _ _ _ _ ↦ by simp)
        (fun _ _ ↦ by simp) _ _
        (fun u x hu ↦ by simpa using hT_bi x u 1 hu K_v.one_mem)
        (fun x u hu ↦ by simpa using hT_bi x 1 u K_v.one_mem hu)
        (fun u x hu ↦ by simpa using ih_bi x u 1 hu K_v.one_mem)
        k₁ (g * k₂) hk₁
    rw [localConvPow, mul_assoc, hL, one_mul]
    refine tsum_congr fun r ↦ ?_
    rw [← mul_assoc r.out⁻¹ g k₂]
    simpa [K_v] using congrArg (localSphericalHeckeT v r.out * ·)
      (ih_bi (r.out⁻¹ * g) 1 k₂ K_v.one_mem hk₂)

lemma localIwahoriTPow_biEquiv_support {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (n : ℕ) :
    let v := w.below F
    let I_v := localIwahori v
    (∀ u g, u ∈ I_v →
      localIwahoriTPow F d w hwσ n (u * g) =
        localQuadCharVal F d w hwσ (u.1 0 0) * localIwahoriTPow F d w hwσ n g ∧
      localIwahoriTPow F d w hwσ n (g * u) =
        localIwahoriTPow F d w hwσ n g * localQuadCharVal F d w hwσ (u.1 0 0)) ∧
    (∃ S : Set (GL (Fin 2) (New.LocField v)), IsCompact S ∧
      ∀ g, localIwahoriTPow F d w hwσ n g ≠ 0 → g ∈ S) := by
  intro v I_v
  let χ (u : GL (Fin 2) (New.LocField v)) : ℂ := localQuadCharVal F d w hwσ (u.1 0 0)
  have hχ_mul : ∀ u₁ u₂, u₁ ∈ I_v → u₂ ∈ I_v → χ (u₁ * u₂) = χ u₁ * χ u₂ :=
    fun u₁ u₂ h₁ h₂ ↦ localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram h₁ h₂
  have hχ_sq : ∀ u ∈ I_v, χ u * χ u⁻¹ = 1 := fun u hu ↦ by
    rw [← hχ_mul u u⁻¹ hu (I_v.inv_mem hu), mul_inv_cancel]
    simp only [χ, Units.val_one, Matrix.one_apply_eq, localQuadCharVal, one_ne_zero, ↓reduceDIte,
      localQuadChar]
    split_ifs with h
    · rfl
    · exact (h ⟨1, by simp⟩).elim
  have hU_bi := localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
  let d₁ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
      (by simp [Matrix.det_diagonal])
  let d₂ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)])
      (by simp [Matrix.det_diagonal])
  let S_gen : Set (GL (Fin 2) (New.LocField v)) :=
    DoubleCoset.doubleCoset d₁ I_v I_v ∪ DoubleCoset.doubleCoset d₂ I_v I_v
  have hSgen_c : IsCompact S_gen :=
    (doubleCoset_isCompact d₁ (isCompact_localIwahori v)).union
      (doubleCoset_isCompact d₂ (isCompact_localIwahori v))
  have hSgen_s : ∀ g, localIwahoriU1 F d w hwσ g + localIwahoriU2 F d w hwσ g ≠ 0 → g ∈ S_gen := by
    intro g hg
    by_contra hnot
    simp only [S_gen, Set.mem_union, not_or] at hnot
    have hU1_0 : localIwahoriU1 F d w hwσ g = 0 := by
      dsimp only [localIwahoriU1]
      split_ifs with h
      · exact (hnot.1 (by rwa [show (Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1]) _ : GL _ _) = d₁ from Units.ext rfl] at h)).elim
      · rfl
    have hU2_0 : localIwahoriU2 F d w hwσ g = 0 := by
      dsimp only [localIwahoriU2]
      split_ifs with h
      · exact (hnot.2 (by rwa [show (Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)]) _ : GL _ _) = d₂ from Units.ext rfl] at h)).elim
      · rfl
    rw [hU1_0, hU2_0, add_zero] at hg
    exact hg rfl
  induction n with
  | zero =>
    refine ⟨fun u g hu ↦ ?_, ⟨(I_v : Set _), isCompact_localIwahori v, fun g hg ↦ ?_⟩⟩
    · refine ⟨?_, ?_⟩
      · change (if u * g ∈ I_v then χ (u * g) else 0) = χ u * (if g ∈ I_v then χ g else 0)
        by_cases hg : g ∈ I_v
        · simp [hg, I_v.mul_mem hu hg, hχ_mul u g hu hg]
        · have hug : u * g ∉ I_v := fun h ↦ hg (by simpa [mul_assoc] using I_v.mul_mem (I_v.inv_mem hu) h)
          simp [hg, hug]
      · change (if g * u ∈ I_v then χ (g * u) else 0) = (if g ∈ I_v then χ g else 0) * χ u
        by_cases hg : g ∈ I_v
        · simp [hg, I_v.mul_mem hg hu, hχ_mul g u hg hu]
        · have hgu : g * u ∉ I_v := fun h ↦ hg (by simpa [mul_assoc] using I_v.mul_mem h (I_v.inv_mem hu))
          simp [hg, hgu]
    · by_contra hnot
      change (if g ∈ I_v then χ g else 0) ≠ 0 at hg
      split_ifs at hg <;> contradiction
  | succ n ih =>
    obtain ⟨ih_bi, S_n, hSn_c, hSn_s⟩ := ih
    refine ⟨fun u g hu ↦ ?_, ⟨S_gen * S_n, hSgen_c.mul hSn_c, fun g hg ↦
      localConv_support_mul v I_v _ _ hSgen_s hSn_s hg⟩⟩
    refine ⟨?_, ?_⟩
    · refine localConv_left_equivariant v I_v χ hχ_mul hχ_sq _ _ ?_ ?_ ?_ u g hu
      · intro l x hl; obtain ⟨h1, -, h3, -⟩ := hU_bi l x hl; simp only [h1, h3, χ]; ring
      · intro x r hr; obtain ⟨-, h2, -, h4⟩ := hU_bi r x hr; simp only [h2, h4, χ]; ring
      · intro l x hl; exact (ih_bi l x hl).1
    · change localConv v I_v _ _ (g * u) = localConv v I_v _ _ g * χ u
      calc localConv v I_v (fun x ↦ localIwahoriU1 F d w hwσ x + localIwahoriU2 F d w hwσ x)
              (localIwahoriTPow F d w hwσ n) (g * u)
          = ∑' r : GL (Fin 2) (New.LocField v) ⧸ I_v,
              (localIwahoriU1 F d w hwσ r.out + localIwahoriU2 F d w hwσ r.out) *
              (localIwahoriTPow F d w hwσ n (r.out⁻¹ * g) * χ u) := by
              refine tsum_congr fun r ↦ ?_
              rw [← mul_assoc r.out⁻¹ g u, (ih_bi u (r.out⁻¹ * g) hu).2]
        _ = ∑' r : GL (Fin 2) (New.LocField v) ⧸ I_v,
              ((localIwahoriU1 F d w hwσ r.out + localIwahoriU2 F d w hwσ r.out) *
                localIwahoriTPow F d w hwσ n (r.out⁻¹ * g)) * χ u := by
              refine tsum_congr fun r ↦ by ring
        _ = localConv v I_v (fun x ↦ localIwahoriU1 F d w hwσ x + localIwahoriU2 F d w hwσ x)
              (localIwahoriTPow F d w hwσ n) g * χ u := tsum_mul_right

end RamHeckeDecomp

end Lib.HilbertGalois.QBCR
