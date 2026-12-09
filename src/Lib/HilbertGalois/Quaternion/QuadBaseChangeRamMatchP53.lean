module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP09
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma twistedOrbital_hilbert90_conj_eq {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {t Δ : New.LocField (w.below F)} {d_Δ : ℕ}
    (hΔ_ns : ¬ IsSquare Δ) (_hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (δ₀ : GL (Fin 2) (New.LocField (w.below F))) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (γ₀ γ₀' H : GL (Fin 2) (New.LocField w))
    (hnorm₀ : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ₀)
    (hnorm₀' : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ₀' * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ₀')
    (hH_conj : H⁻¹ * γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) H = γ₀')
    (hH_comm : ∀ z ∈ Subgroup.centralizer {δ₀},
      H * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) z =
        Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) z * H)
    (φ : GL (Fin 2) (New.LocField w) → ℂ)
    (hφ : ∀ g k₁ k₂, k₁ ∈ New.localIntGL (Fin 2) w → k₂ ∈ New.localIntGL (Fin 2) w →
      φ (k₁ * g * k₂) = φ g) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCentralizer w hwσ γ₀
    let Z_γ' := twistedCentralizer w hwσ γ₀'
    (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * γ₀ * σ_loc q.out)) =
    ∑' q' : DoubleCoset.Quotient (Z_γ' : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ') (Z_γ' ⊓ K_w.map (MulAut.conj q'.out).toMonoidHom) *
      φ (q'.out⁻¹ * γ₀' * σ_loc q'.out) := by
  intro σ_loc K_w Z_γ Z_γ'
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
  have hreg₀ : δ₀.1.trace ^ 2 ≠ 4 * δ₀.1.det := by
    rw [hδ₀, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    intro h0
    exact hΔ_ne ((mul_eq_zero.mp (by linear_combination h0 : 4 * Δ = 0)).resolve_left (by norm_num))
  have hZ_eq : Z_γ = (Subgroup.centralizer {δ₀}).map ι_loc :=
    Z_γ_eq_map_Z_δ hd hσ w hwσ hram hd8 γ₀ δ₀ hreg₀ hnorm₀
  have hZ'_eq : Z_γ' = (Subgroup.centralizer {δ₀}).map ι_loc :=
    Z_γ_eq_map_Z_δ hd hσ w hwσ hram hd8 γ₀' δ₀ hreg₀ hnorm₀'
  have hZZ : Z_γ = Z_γ' := hZ_eq.trans hZ'_eq.symm
  have hZ_comm_H : ∀ z ∈ Z_γ, H * z = z * H := by
    intro z hz
    rw [hZ_eq] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    exact hH_comm z₀ hz₀
  have hσKw (k : GL (Fin 2) (New.LocField w)) (hk : k ∈ K_w) : σ_loc k ∈ K_w := by
    rw [mem_localIntGL_iff_det w] at hk ⊢
    have hσv : ∀ x : New.LocField w, Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ x) = Valued.v x :=
      New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
    refine ⟨fun i j ↦ ?_, ?_⟩
    · change Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ (k.1 i j)) ≤ 1
      rw [hσv]; exact hk.1 i j
    · change Valued.v ((σ_loc k).1.det) = 1
      have hdt : (σ_loc k).1.det = New.locMap (quadExtGalAut F d).toRingHom hwσ k.1.det := by
        simp [σ_loc, Matrix.GeneralLinearGroup.map, Matrix.det_fin_two, map_sub, map_mul]
      rw [hdt, hσv]; exact hk.2
  have hZ_conj_H (z : GL (Fin 2) (New.LocField w)) (hz : z ∈ Z_γ) :
      z⁻¹ * γ₀ * σ_loc z = γ₀ := by
    have hz' : z * γ₀ * (σ_loc z)⁻¹ = γ₀ := hz
    calc z⁻¹ * γ₀ * σ_loc z = z⁻¹ * (z * γ₀ * (σ_loc z)⁻¹) * σ_loc z := by rw [hz']
      _ = γ₀ := by group
  have hZ'_conj_H (z : GL (Fin 2) (New.LocField w)) (hz : z ∈ Z_γ') :
      z⁻¹ * γ₀' * σ_loc z = γ₀' := by
    have hz' : z * γ₀' * (σ_loc z)⁻¹ = γ₀' := hz
    calc z⁻¹ * γ₀' * σ_loc z = z⁻¹ * (z * γ₀' * (σ_loc z)⁻¹) * σ_loc z := by rw [hz']
      _ = γ₀' := by group
  let e : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) ≃
      DoubleCoset.Quotient (Z_γ' : Set _) (K_w : Set _) :=
    { toFun := Quotient.lift (fun g ↦ DoubleCoset.mk Z_γ' K_w (H⁻¹ * g)) fun a b hab ↦ by
        obtain ⟨z, hz, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hab
        have hcm : H⁻¹ * z = z * H⁻¹ := by
          calc H⁻¹ * z = H⁻¹ * (z * H) * H⁻¹ := by group
            _ = H⁻¹ * (H * z) * H⁻¹ := by rw [hZ_comm_H z hz]
            _ = z * H⁻¹ := by group
        exact DoubleCoset.eq.mpr ⟨z, hZZ ▸ hz, k, hk, by rw [← mul_assoc, ← mul_assoc, hcm]; group⟩
      invFun := Quotient.lift (fun g' ↦ DoubleCoset.mk Z_γ K_w (H * g')) fun a b hab ↦ by
        obtain ⟨z', hz', k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hab
        have hcm := hZ_comm_H z' (hZZ.symm ▸ hz')
        exact DoubleCoset.eq.mpr ⟨z', hZZ.symm ▸ hz', k, hk, by
          calc H * (z' * a * k) = (H * z') * a * k := by group
            _ = (z' * H) * a * k := by rw [hcm]
            _ = _ := by group⟩
      left_inv := Quotient.ind fun g ↦ by
        change DoubleCoset.mk Z_γ K_w (H * (H⁻¹ * g)) = DoubleCoset.mk Z_γ K_w g; simp
      right_inv := Quotient.ind fun g' ↦ by
        change DoubleCoset.mk Z_γ' K_w (H⁻¹ * (H * g')) = DoubleCoset.mk Z_γ' K_w g'; simp }
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun q ↦ ?_
  have heq : e q = DoubleCoset.mk Z_γ' K_w (H⁻¹ * q.out) := by
    conv_lhs => rw [← DoubleCoset.out_eq' q]
    rfl
  have hmem : (e q).out ∈ DoubleCoset.doubleCoset (H⁻¹ * q.out) (Z_γ' : Set _) K_w :=
    DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp (by rw [DoubleCoset.out_eq', heq]))
  rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨z', hz', k, hk, hq_out⟩
  have hval : φ ((e q).out⁻¹ * γ₀' * σ_loc (e q).out) = φ (q.out⁻¹ * γ₀ * σ_loc q.out) := by
    rw [hq_out]
    calc φ ((z' * (H⁻¹ * q.out) * k)⁻¹ * γ₀' * σ_loc (z' * (H⁻¹ * q.out) * k))
        = φ (k⁻¹ * (q.out⁻¹ * H * (z'⁻¹ * γ₀' * σ_loc z') * (σ_loc H)⁻¹ * σ_loc q.out) * σ_loc k) := by
            simp only [map_mul, map_inv]; congr 1; group
      _ = φ (k⁻¹ * (q.out⁻¹ * (H * γ₀' * (σ_loc H)⁻¹) * σ_loc q.out) * σ_loc k) := by
            rw [hZ'_conj_H z' hz']; congr 1; group
      _ = φ (q.out⁻¹ * (H * γ₀' * (σ_loc H)⁻¹) * σ_loc q.out) :=
            hφ _ k⁻¹ (σ_loc k) (K_w.inv_mem hk) (hσKw k hk)
      _ = φ (q.out⁻¹ * γ₀ * σ_loc q.out) := by
            have hH_conj' : H⁻¹ * γ₀ * σ_loc H = γ₀' := hH_conj
            have hγ₀ : H * γ₀' * (σ_loc H)⁻¹ = γ₀ := by rw [← hH_conj']; group
            rw [hγ₀]
  have hci : commensIndex (maxCompactSubgroup Z_γ') (Z_γ' ⊓ K_w.map (MulAut.conj (e q).out).toMonoidHom) =
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) := by
    rw [hq_out, commensIndex_doubleCoset_eq Z_γ' K_w hz' hk, ← hZZ]
    have hK_eq : Z_γ ⊓ K_w.map (MulAut.conj (H⁻¹ * q.out)).toMonoidHom =
        Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom := by
      ext z
      simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor <;> rintro ⟨hzZ, k₀, hk₀, hzk⟩
      · refine ⟨hzZ, k₀, hk₀, ?_⟩
        calc q.out * k₀ * q.out⁻¹ = H * (H⁻¹ * q.out * k₀ * (H⁻¹ * q.out)⁻¹) * H⁻¹ := by group
          _ = H * z * H⁻¹ := by rw [hzk]
          _ = z * H * H⁻¹ := by rw [hZ_comm_H z hzZ]
          _ = z := by group
      · refine ⟨hzZ, k₀, hk₀, ?_⟩
        calc H⁻¹ * q.out * k₀ * (H⁻¹ * q.out)⁻¹ = H⁻¹ * (q.out * k₀ * q.out⁻¹) * H := by group
          _ = H⁻¹ * z * H := by rw [hzk]
          _ = H⁻¹ * (H * z) := by rw [mul_assoc H⁻¹ z H, hZ_comm_H z hzZ]
          _ = z := by group
    rw [hK_eq]
  rw [hval, hci]

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
