module

public import Lib.HilbertGalois.Carayol.CarayolSplitCosetBijection
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisStarAux

/-!
# Opposite-Split-Place Coset Bijection: Local Matrix Form

`carayol_star_local_matrix_bijection` is the statement at one place `v` of `F`, in terms of
matrices over the completion at `v`, behind `carayolLevelCover_maxCompact_star_bijection`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Submodule
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] {D : QuatAlg F}

private lemma basicDoubleCoset_of_dim1 {v : New.FinPlace F} (L : CarayolDim1Subspace v) :
    New.transposeGL (New.basicCosetRep L.1) ∈ New.basicDoubleCoset (Fin 2) v 1 :=
  New.transposeGL_mem_basicDoubleCoset.mpr <|
    Eq.mp (congrArg (fun j ↦ New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) v j) L.2)
      (New.basicCosetRep_mem_basicDoubleCoset L.1)

/-- Local matrix form of the opposite-split-place bijection. Let `φ₁`, `φ₂'` be two splittings of
`D` at `v` such that `φ₂'.symm.trans φ₁` and its inverse preserve the integral matrices. Write
`A_L` for the basic coset matrix of a line `L` and `Z L` for its image under `φ₂'.symm.trans φ₁`.
Then there is a bijection `σ_mid` of pairs of lines such that, for `r = σ_mid (L₁, L₂)`, the
products `A_{L₁} · (det Z_{L₂})⁻¹ Z_{L₂}` and `(det Z_{r.1})⁻¹ Z_{r.1} · A_{r.2}` differ by an
integral matrix. -/
theorem carayol_star_local_matrix_bijection {v : New.FinPlace F} [Fintype (CarayolDim1Subspace v)]
    (φ₁ φ₂' : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (hψ_KM : ∀ M ∈ New.localIntGL (Fin 2) v,
      Units.map (φ₂'.symm.trans φ₁).toMonoidHom M ∈ New.localIntGL (Fin 2) v)
    (hψ_inv_KM : ∀ M ∈ New.localIntGL (Fin 2) v,
      Units.map (φ₁.symm.trans φ₂').toMonoidHom M ∈ New.localIntGL (Fin 2) v) :
    let A_L : CarayolDim1Subspace v → GL (Fin 2) (New.LocField v) :=
      fun L ↦ New.transposeGL (New.basicCosetRep L.1)
    let Z : CarayolDim1Subspace v → GL (Fin 2) (New.LocField v) :=
      fun L ↦ Units.map (φ₂'.symm.trans φ₁).toMonoidHom (A_L L)
    ∃ σ_mid : CarayolDim1Subspace v × CarayolDim1Subspace v ≃
        CarayolDim1Subspace v × CarayolDim1Subspace v,
      ∀ L₁ L₂ : CarayolDim1Subspace v,
        let r := σ_mid (L₁, L₂)
        (carayolScaleDetInv (Z r.1) * A_L r.2)⁻¹ * (A_L L₁ * carayolScaleDetInv (Z L₂)) ∈
          New.localIntGL (Fin 2) v := by
  classical
  let Dim1 := CarayolDim1Subspace v
  let K_M := New.localIntGL (Fin 2) v
  let A_L : Dim1 → GL (Fin 2) (New.LocField v) := fun L ↦ New.transposeGL (New.basicCosetRep L.1)
  let S_M : Dim1 → GL (Fin 2) (New.LocField v) := fun M ↦ carayolScaleDetInv (A_L M)
  let Z : Dim1 → GL (Fin 2) (New.LocField v) := fun L ↦ Units.map (φ₂'.symm.trans φ₁).toMonoidHom (A_L L)
  have hZ_mem (L : Dim1) : Z L ∈ New.basicDoubleCoset (Fin 2) v 1 :=
    carayol_algEquiv_preserves_int_and_det φ₁ φ₂' hψ_KM (A_L L) (basicDoubleCoset_of_dim1 L)
  let α_raw : Dim1 → Dim1 := fun L ↦ (carayol_basicDoubleCoset_left_coset (Z L) (hZ_mem L)).choose
  have hα_inj : Function.Injective α_raw := fun L₁ L₂ h ↦ by
    have hc₁ := (carayol_basicDoubleCoset_left_coset (Z L₁) (hZ_mem L₁)).choose_spec.1
    have hc₂ := (carayol_basicDoubleCoset_left_coset (Z L₂) (hZ_mem L₂)).choose_spec.1
    dsimp only [α_raw] at h; rw [h] at hc₁
    have hZ_diff : (Z L₁)⁻¹ * Z L₂ ∈ K_M := by
      have heq : (Z L₁)⁻¹ * Z L₂ = ((A_L (α_raw L₂))⁻¹ * Z L₁)⁻¹ * ((A_L (α_raw L₂))⁻¹ * Z L₂) := by
        rw [_root_.mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (A_L (α_raw L₂)), mul_inv_cancel, one_mul]
      exact heq ▸ K_M.mul_mem (K_M.inv_mem hc₁) hc₂
    have hA_diff : (A_L L₁)⁻¹ * A_L L₂ ∈ K_M := by
      have heq : Units.map (φ₁.symm.trans φ₂').toMonoidHom ((Z L₁)⁻¹ * Z L₂) = (A_L L₁)⁻¹ * A_L L₂ := Units.ext <| by
        simp [Z, Units.val_mul, Units.coe_map]
      exact heq ▸ hψ_inv_KM _ hZ_diff
    have heq1 : (A_L L₂)⁻¹ * A_L L₂ ∈ K_M := by rw [inv_mul_cancel]; exact K_M.one_mem
    dsimp only [A_L, K_M] at hA_diff heq1
    exact (carayol_basicDoubleCoset_left_coset (A_L L₂) (basicDoubleCoset_of_dim1 L₂)).unique hA_diff heq1
  let α_eq : Equiv.Perm Dim1 := Equiv.ofBijective α_raw (Finite.injective_iff_bijective.mp hα_inj)
  let k_Z (L : Dim1) : GL (Fin 2) (New.LocField v) := carayolScaleDetInv ((A_L (α_eq L))⁻¹ * Z L)
  have hkZ_mem (L : Dim1) : k_Z L ∈ K_M :=
    (carayolScaleDetInv_mem_localIntGL_iff _).mpr (carayol_basicDoubleCoset_left_coset (Z L) (hZ_mem L)).choose_spec.1
  have hSZ_eq (L : Dim1) : carayolScaleDetInv (Z L) = S_M (α_eq L) * k_Z L := by
    have hz : Z L = A_L (α_eq L) * ((A_L (α_eq L))⁻¹ * Z L) := (mul_inv_cancel_left _ _).symm
    conv_lhs => rw [hz]
    exact carayolScaleDetInv_mul (A_L (α_eq L)) ((A_L (α_eq L))⁻¹ * Z L)
  have hkA_mem (L M : Dim1) : k_Z L * A_L M ∈ New.basicDoubleCoset (Fin 2) v 1 :=
    (mul_one (k_Z L * A_L M)) ▸ New.mul_mul_mem_basicDoubleCoset (basicDoubleCoset_of_dim1 M) (hkZ_mem L) K_M.one_mem
  let β (L M : Dim1) : Dim1 := (carayol_basicDoubleCoset_left_coset (k_Z L * A_L M) (hkA_mem L M)).choose
  have hβ_inj (L : Dim1) : Function.Injective (β L) := fun M₁ M₂ h ↦ by
    have hc₁ := (carayol_basicDoubleCoset_left_coset (k_Z L * A_L M₁) (hkA_mem L M₁)).choose_spec.1
    have hc₂ := (carayol_basicDoubleCoset_left_coset (k_Z L * A_L M₂) (hkA_mem L M₂)).choose_spec.1
    dsimp only [β] at h; rw [h] at hc₁
    have hk_diff : (k_Z L * A_L M₁)⁻¹ * (k_Z L * A_L M₂) ∈ K_M := by
      have heq : (k_Z L * A_L M₁)⁻¹ * (k_Z L * A_L M₂) =
          ((A_L (β L M₂))⁻¹ * (k_Z L * A_L M₁))⁻¹ * ((A_L (β L M₂))⁻¹ * (k_Z L * A_L M₂)) := by
        conv_rhs => rw [_root_.mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (A_L (β L M₂)), mul_inv_cancel, one_mul]
      exact heq ▸ K_M.mul_mem (K_M.inv_mem hc₁) hc₂
    have hk_cancel : (k_Z L * A_L M₁)⁻¹ * (k_Z L * A_L M₂) = (A_L M₁)⁻¹ * A_L M₂ := by
      rw [_root_.mul_inv_rev, mul_assoc, ← mul_assoc (k_Z L)⁻¹, inv_mul_cancel, one_mul]
    have hkA_diff : (A_L M₁)⁻¹ * A_L M₂ ∈ K_M := hk_cancel ▸ hk_diff
    have heq1 : (A_L M₂)⁻¹ * A_L M₂ ∈ K_M := by rw [inv_mul_cancel]; exact K_M.one_mem
    dsimp only [A_L, K_M] at hkA_diff heq1
    exact (carayol_basicDoubleCoset_left_coset (A_L M₂) (basicDoubleCoset_of_dim1 M₂)).unique hkA_diff heq1
  let β_eq (L : Dim1) : Equiv.Perm Dim1 := Equiv.ofBijective (β L) (Finite.injective_iff_bijective.mp (hβ_inj L))
  obtain ⟨σ_loc, hσ_loc⟩ := carayolSplit_transpose_doubleCoset_bijection (F := F) (v := v)
  let σ_mid : Dim1 × Dim1 ≃ Dim1 × Dim1 :=
    { toFun := fun p ↦ let q := σ_loc (p.1, α_eq p.2); (α_eq.symm q.2, (β_eq (α_eq.symm q.2)).symm q.1)
      invFun := fun r ↦ let s := σ_loc.symm (β_eq r.1 r.2, α_eq r.1); (s.1, α_eq.symm s.2)
      left_inv := fun ⟨p₁, p₂⟩ ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      right_inv := fun ⟨r₁, r₂⟩ ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] }
  refine ⟨σ_mid, fun L₁ L₂ ↦ ?_⟩
  let r := σ_mid (L₁, L₂)
  dsimp only
  rw [hSZ_eq r.1, hSZ_eq L₂]
  let k'' := (A_L (β r.1 r.2))⁻¹ * (k_Z r.1 * A_L r.2)
  have hk''_mem : k'' ∈ K_M :=
    (carayol_basicDoubleCoset_left_coset (k_Z r.1 * A_L r.2) (hkA_mem r.1 r.2)).choose_spec.1
  have hkA : k_Z r.1 * A_L r.2 = A_L (β r.1 r.2) * k'' := (mul_inv_cancel_left _ _).symm
  have hσ_r : (β r.1 r.2, α_eq r.1) = σ_loc (L₁, α_eq L₂) := by
    change (β_eq r.1 r.2, α_eq r.1) = _
    dsimp only [r, σ_mid, Equiv.coe_fn_mk]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hmid := hσ_loc (L₁, α_eq L₂)
  rw [← hσ_r] at hmid
  have heq : (S_M (α_eq r.1) * k_Z r.1 * A_L r.2)⁻¹ * (A_L L₁ * (S_M (α_eq L₂) * k_Z L₂)) =
      k''⁻¹ * ((S_M (α_eq r.1) * A_L (β r.1 r.2))⁻¹ * (A_L L₁ * S_M (α_eq L₂))) * k_Z L₂ := by
    rw [mul_assoc (S_M (α_eq r.1)), hkA, ← mul_assoc (S_M (α_eq r.1))]
    simp only [_root_.mul_inv_rev, mul_assoc]
  rw [heq]; exact K_M.mul_mem (K_M.mul_mem (K_M.inv_mem hk''_mem) hmid) (hkZ_mem L₂)

end Lib.HilbertGalois.Carayol
