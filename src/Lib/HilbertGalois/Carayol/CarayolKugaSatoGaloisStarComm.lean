module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeElem
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStab
public import Lib.HilbertGalois.Carayol.CarayolSplitMatIso
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisStarAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolSimilNormOne
import Lib.HilbertGalois.Carayol.CarayolSplitCosetBijection

/-!
# Opposite-Split-Place Coset Bijection (`w₂ = star w₁`)

Proves `carayolLevelCover_maxCompact_star_bijection`: at opposite split places `w₂ = star w₁` where
`𝒦` is maximal compact at `{w₁, star w₁}`, `h₁ L₁ * h₂ L₂` bijects onto `h₂ L₂' * h₁ L₁' * 𝒦`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Submodule WithZero
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section StarBijection

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [New.PrimeSevenModEight d]
  [IsCMField (cmCompositum F d)]

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma basicDoubleCoset_of_dim1 {v : New.FinPlace F} (L : CarayolDim1Subspace v) :
    New.transposeGL (New.basicCosetRep L.1) ∈ New.basicDoubleCoset (Fin 2) v 1 :=
  New.transposeGL_mem_basicDoubleCoset.mpr <|
    Eq.mp (congrArg (fun j ↦ New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) v j) L.2)
      (New.basicCosetRep_mem_basicDoubleCoset L.1)

omit [IsTotallyReal F] [Algebra F New.Ω] [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)] in
private lemma star_local_matrix_bijection {v : New.FinPlace F} [Fintype (CarayolDim1Subspace v)]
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

/-- Opposite-split-place cross-square bijection (`w₂ = star w₁`) modulo `𝒦`. -/
theorem carayolLevelCover_maxCompact_star_bijection
    {α : (carayolAlg D (cmCompositum F d))ˣ} {Q : Finset ℕ} {b_Q : ℕ → ℤ} {N₁ m_b s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {p₁ f₁ p₂ f₂ : ℕ} (hp₁ : p₁.Prime) {b₁ : ℤ}
    (hdvd₁ : (p₁ : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₁ : 𝓞 _)) * (star (carayolHalfInt F d) - (b₁ : 𝓞 _)))
    (hcop₁ : IsCoprime (carayolHalfInt F d - (b₁ : 𝓞 _)) (star (carayolHalfInt F d) - (b₁ : 𝓞 _)))
    (hp₂ : p₂.Prime) {b₂ : ℤ}
    (hdvd₂ : (p₂ : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₂ : 𝓞 _)) * (star (carayolHalfInt F d) - (b₂ : 𝓞 _)))
    (hcop₂ : IsCoprime (carayolHalfInt F d - (b₂ : 𝓞 _)) (star (carayolHalfInt F d) - (b₂ : 𝓞 _)))
    (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (hw₁_q : w₁.q = (w₁.below F).q) [Fintype (CarayolDim1Subspace (w₁.below F))]
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)] Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hφ₁_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w₁,
      z ∈ localCarayolOrder 𝒪 d w₁ ↔ ∀ i j, carayolSplitMatIso (F := F) (D := D) d w₁ φ₁ z i j ∈ New.LocInt w₁)
    (hstar₂ : star (star w₁) ≠ star w₁) [Fintype (CarayolDim1Subspace ((star w₁).below F))]
    (φ₂ : D.atFinPlace ((star w₁).below F) ≃ₐ[New.LocField ((star w₁).below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField ((star w₁).below F)))
    (hφ₂_w : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w₁),
      z ∈ localCarayolOrder 𝒪 d (star w₁) ↔
        ∀ i j, carayolSplitMatIso (F := F) (D := D) d (star w₁) φ₂ z i j ∈ New.LocInt (star w₁))
    (hK_in₁ : ∀ u : carayolSimilAdelic D d, carayolSimilScaleVal u = 1 →
      (∀ w' : New.FinPlace (cmCompositum F d), w' ≠ w₁ → w' ≠ star w₁ →
        ∃ k₀ ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a,
          carayolEvalAtE D (cmCompositum F d) w' u.val.val =
            carayolEvalAtE D (cmCompositum F d) w' k₀.val.val) →
      carayolEvalAtE D (cmCompositum F d) w₁ u.val.val ∈ localCarayolOrder 𝒪 d w₁ →
      carayolEvalAtE D (cmCompositum F d) w₁ (u⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪 d w₁ →
      u ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a)
    (hK_out₁ : ∀ k ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a,
      carayolEvalAtE D (cmCompositum F d) w₁ k.val.val ∈ localCarayolOrder 𝒪 d w₁ ∧
      carayolEvalAtE D (cmCompositum F d) w₁ (k⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪 d w₁)
    (hK_in₂ : ∀ u : carayolSimilAdelic D d, carayolSimilScaleVal u = 1 →
      (∀ w' : New.FinPlace (cmCompositum F d), w' ≠ star w₁ → w' ≠ star (star w₁) →
        ∃ k₀ ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a,
          carayolEvalAtE D (cmCompositum F d) w' u.val.val =
            carayolEvalAtE D (cmCompositum F d) w' k₀.val.val) →
      carayolEvalAtE D (cmCompositum F d) (star w₁) u.val.val ∈ localCarayolOrder 𝒪 d (star w₁) →
      carayolEvalAtE D (cmCompositum F d) (star w₁) (u⁻¹ : carayolSimilAdelic D d).val.val ∈
        localCarayolOrder 𝒪 d (star w₁) →
      u ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a)
    (hK_out₂ : ∀ k ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a,
      carayolEvalAtE D (cmCompositum F d) (star w₁) k.val.val ∈ localCarayolOrder 𝒪 d (star w₁) ∧
      carayolEvalAtE D (cmCompositum F d) (star w₁) (k⁻¹ : carayolSimilAdelic D d).val.val ∈
        localCarayolOrder 𝒪 d (star w₁)) :
    let h₁ := fun L : CarayolDim1Subspace (w₁.below F) ↦
      carayolHeckeIsogElem (f := f₁) hp₁ hdvd₁ hcop₁ w₁ hstar₁ φ₁ L.1
    let h₂ := fun L : CarayolDim1Subspace ((star w₁).below F) ↦
      carayolHeckeIsogElem (f := f₂) hp₂ hdvd₂ hcop₂ (star w₁) hstar₂ φ₂ L.1
    ∃ σ : CarayolDim1Subspace (w₁.below F) × CarayolDim1Subspace ((star w₁).below F) ≃
        CarayolDim1Subspace ((star w₁).below F) × CarayolDim1Subspace (w₁.below F),
      ∀ p : CarayolDim1Subspace (w₁.below F) × CarayolDim1Subspace ((star w₁).below F),
        (h₂ (σ p).1 * h₁ (σ p).2)⁻¹ * (h₁ p.1 * h₂ p.2) ∈
          carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a := by
  classical
  let E := cmCompositum F d; let v := w₁.below F; let _ := hw₁_q
  let 𝒦 := carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a
  let Dim1 := CarayolDim1Subspace v; let K_M := New.localIntGL (Fin 2) v
  let φ₂' : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v) :=
    carayolAlgEquivCast (star_place_below_eq w₁) φ₂
  have hsc_one : carayolSimilScaleVal (1 : carayolSimilAdelic D d) = 1 :=
    mul_left_cancel₀ (carayolSimilScaleVal_pos (1 : carayolSimilAdelic D d)).ne'
      (by simpa using (carayolSimilScaleVal_mul (1 : carayolSimilAdelic D d) 1).symm)
  have hsc_u {w : New.FinPlace E} (hs : star w ≠ w) (y : (D.atFinPlace (w.below F))ˣ) :
      carayolSimilScaleVal (carayolSplitUnitElem w hs y) = 1 := by
    have h1 := (carayolSplitUnitElem w hs y).property.choose_spec.choose_spec.2
    have h2 : (carayolSplitUnitElem w hs y).val.val * carayolStarAdelic (carayolSplitUnitElem w hs y).val.val =
        carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((1 : New.𝔸f ℚ) * ((1 : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by
      rw [carayolSplitUnitElem, carayolSplitUnitRaw_mul_star w hs y]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolCMInclAdelic]
    exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos _) one_pos
      (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re (h1.symm.trans h2)))
  have hsc_inv {g : carayolSimilAdelic D d} (hg : carayolSimilScaleVal g = 1) : carayolSimilScaleVal g⁻¹ = 1 := by
    have hm := carayolSimilScaleVal_mul g⁻¹ g; rw [inv_mul_cancel, hsc_one, hg, mul_one] at hm; exact hm.symm
  have hψ_KM (M : GL (Fin 2) (New.LocField v)) (hM : M ∈ K_M) :
      Units.map (φ₂'.symm.trans φ₁).toMonoidHom M ∈ K_M :=
    carayol_algEquiv_KM_of_star hsc_u rfl hstar₁ hstar₂ φ₁ hφ₁_w φ₂ hφ₂_w hK_in₂ hK_out₁ (star_place_below_eq w₁) M hM
  have hpsi_cast : ∀ (u₁ u₂ : New.FinPlace F) (h : u₁ = u₂)
      (ψₐ : D.atFinPlace u₂ ≃ₐ[New.LocField u₂] Matrix (Fin 2) (Fin 2) (New.LocField u₂))
      (ψ_b : D.atFinPlace u₁ ≃ₐ[New.LocField u₁] Matrix (Fin 2) (Fin 2) (New.LocField u₁))
      (M₀ : GL (Fin 2) (New.LocField u₂)),
      (Units.map ((carayolAlgEquivCast h.symm ψₐ).symm.trans ψ_b).toMonoidHom (h.symm ▸ M₀) ∈
        New.localIntGL (Fin 2) u₁) →
      Units.map (ψₐ.symm.trans (carayolAlgEquivCast h ψ_b)).toMonoidHom M₀ ∈ New.localIntGL (Fin 2) u₂ := by
    rintro _ _ rfl _ _ _ h; exact h
  have hψ_inv_KM (M : GL (Fin 2) (New.LocField v)) (hM : M ∈ K_M) :
      Units.map (φ₁.symm.trans φ₂').toMonoidHom M ∈ K_M := by
    have hr := carayol_algEquiv_KM_of_star hsc_u (star_star w₁).symm hstar₂ hstar₁ φ₂ hφ₂_w φ₁ hφ₁_w hK_in₁ hK_out₂
      (star_place_below_eq w₁).symm ((star_place_below_eq w₁).symm ▸ M) <| by
      have hm : ∀ (u₁ u₂ : New.FinPlace F) (h : u₁ = u₂) (M₀ : GL (Fin 2) (New.LocField u₁)),
          M₀ ∈ New.localIntGL (Fin 2) u₁ → (h ▸ M₀ : GL (Fin 2) (New.LocField u₂)) ∈ New.localIntGL (Fin 2) u₂ := by
        rintro _ _ rfl _; exact id
      exact hm v ((star w₁).below F) (star_place_below_eq w₁).symm M hM
    exact hpsi_cast ((star w₁).below F) v (star_place_below_eq w₁) φ₁ φ₂ M hr
  obtain ⟨σ_mid, hσ_mid⟩ := star_local_matrix_bijection φ₁ φ₂' hψ_KM hψ_inv_KM
  let e_dim : CarayolDim1Subspace ((star w₁).below F) ≃ Dim1 :=
    Equiv.cast (congrArg CarayolDim1Subspace (star_place_below_eq w₁))
  let σ : Dim1 × CarayolDim1Subspace ((star w₁).below F) ≃
      CarayolDim1Subspace ((star w₁).below F) × Dim1 :=
    { toFun := fun p ↦ let r := σ_mid (p.1, e_dim p.2); (e_dim.symm r.1, r.2)
      invFun := fun r ↦ let s := σ_mid.symm (e_dim r.1, r.2); (s.1, e_dim.symm s.2)
      left_inv := fun ⟨p₁, p₂⟩ ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      right_inv := fun ⟨r₁, r₂⟩ ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply] }
  refine ⟨σ, fun ⟨L₁, L₂⟩ ↦ ?_⟩
  let r := σ (L₁, L₂)
  let h₁_raw := fun L : Dim1 ↦ carayolHeckeIsogElem (f := f₁) hp₁ hdvd₁ hcop₁ w₁ hstar₁ φ₁ L.1
  let h₂_raw := fun L : CarayolDim1Subspace ((star w₁).below F) ↦
    carayolHeckeIsogElem (f := f₂) hp₂ hdvd₂ hcop₂ (star w₁) hstar₂ φ₂ L.1
  have h₁_eq (L : Dim1) : h₁_raw L = carayolCentralScalar D (f := f₁) hp₁ hdvd₁ hcop₁ * carayolSimilCosetElem w₁ hstar₁ φ₁ L := by
    have hn0 : L.1 ≠ ⊥ := fun h ↦ by have := L.2; rw [h, finrank_bot] at this; omega
    have hn2 : L.1 ≠ ⊤ := fun h ↦ by have := L.2; rw [h, finrank_top, Module.finrank_fin_fun] at this; omega
    simp only [h₁_raw, carayolHeckeIsogElem, hn0, hn2, ↓reduceDIte]; rfl
  have h₂_eq (L : CarayolDim1Subspace ((star w₁).below F)) :
      h₂_raw L = carayolCentralScalar D (f := f₂) hp₂ hdvd₂ hcop₂ * carayolSimilCosetElem (star w₁) hstar₂ φ₂ L := by
    have hn0 : L.1 ≠ ⊥ := fun h ↦ by have := L.2; rw [h, finrank_bot] at this; omega
    have hn2 : L.1 ≠ ⊤ := fun h ↦ by have := L.2; rw [h, finrank_top, Module.finrank_fin_fun] at this; omega
    simp only [h₂_raw, carayolHeckeIsogElem, hn0, hn2, ↓reduceDIte]
  let u₁ (L : Dim1) := carayolSimilCosetElem w₁ hstar₁ φ₁ L
  let u₂ (L : CarayolDim1Subspace ((star w₁).below F)) := carayolSimilCosetElem (star w₁) hstar₂ φ₂ L
  let u_diff : carayolSimilAdelic D d := (u₂ r.1 * u₁ r.2)⁻¹ * (u₁ L₁ * u₂ L₂)
  have hcan : (h₂_raw r.1 * h₁_raw r.2)⁻¹ * (h₁_raw L₁ * h₂_raw L₂) = u_diff := by
    let c₁ := carayolCentralScalar D (f := f₁) hp₁ hdvd₁ hcop₁
    let c₂ := carayolCentralScalar D (f := f₂) hp₂ hdvd₂ hcop₂
    have hc₁ : ∀ g, g * c₁ = c₁ * g := carayolCentralScalar_comm D (f := f₁) hp₁ hdvd₁ hcop₁
    have hc₂ : ∀ g, g * c₂ = c₂ * g := carayolCentralScalar_comm D (f := f₂) hp₂ hdvd₂ hcop₂
    have hL : h₂_raw r.1 * h₁_raw r.2 = (c₂ * c₁) * (u₂ r.1 * u₁ r.2) := by
      rw [h₂_eq r.1, h₁_eq r.2]
      change (c₂ * u₂ r.1) * (c₁ * u₁ r.2) = _
      rw [mul_assoc c₂, ← mul_assoc (u₂ r.1), hc₁, mul_assoc c₁, ← mul_assoc c₂ c₁]
    have hR : h₁_raw L₁ * h₂_raw L₂ = (c₂ * c₁) * (u₁ L₁ * u₂ L₂) := by
      rw [h₁_eq L₁, h₂_eq L₂]
      change (c₁ * u₁ L₁) * (c₂ * u₂ L₂) = _
      rw [mul_assoc c₁, ← mul_assoc (u₁ L₁), hc₂, mul_assoc c₂, ← mul_assoc c₁ c₂, hc₂ c₁]
    rw [hL, hR, _root_.mul_inv_rev, mul_assoc, ← mul_assoc (c₂ * c₁)⁻¹ (c₂ * c₁), inv_mul_cancel, one_mul]
  rw [hcan]
  let A_L : Dim1 → GL (Fin 2) (New.LocField v) := fun L ↦ New.transposeGL (New.basicCosetRep L.1)
  let Z : Dim1 → GL (Fin 2) (New.LocField v) := fun L ↦ Units.map (φ₂'.symm.trans φ₁).toMonoidHom (A_L L)
  let ι := carayolLocFieldIncl d w₁
  let toW₁ : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w₁) :=
    Units.map (RingHom.mapMatrix ι).toMonoidHom
  let eW : carayolSimilAdelic D d →* GL (Fin 2) (New.LocField w₁) :=
    (Units.map (carayolSplitMatIso (F := F) (D := D) d w₁ φ₁).toMonoidHom).comp
      ((Units.map (carayolEvalAtE D E w₁).toMonoidHom).comp (Subgroup.subtype _))
  have heW_u1 (L : Dim1) : eW (u₁ L) = toW₁ (A_L L) := Units.ext <| by
    change (carayolSplitMatIso (F := F) (D := D) d w₁ φ₁
      (carayolEvalAtE D E w₁ (carayolSplitUnitElem w₁ hstar₁ _).val.val)) = _
    rw [carayolSplitUnitElem_evalAtE_w, carayolSplitMatIso_localQuatIncl]; ext i j
    simp [A_L, φ₁.apply_symm_apply, toW₁, ι]
  have heW_u2 (L : CarayolDim1Subspace ((star w₁).below F)) :
      eW (u₂ L) = toW₁ (carayolScaleDetInv (Z (e_dim L))) := Units.ext <| by
    let x := Units.map φ₂.symm.toMonoidHom (New.transposeGL (New.basicCosetRep L.1))
    have h_sw : (star w₁).below F = w₁.below F := star_place_below_eq w₁
    have hx_cast : (h_sw ▸ x : (D.atFinPlace (w₁.below F))ˣ) =
        Units.map φ₂'.symm.toMonoidHom (A_L (e_dim L)) := by
      have hg : ∀ (u : New.FinPlace F) (hu : (star w₁).below F = u)
          (ψ : D.atFinPlace ((star w₁).below F) ≃ₐ[New.LocField ((star w₁).below F)]
            Matrix (Fin 2) (Fin 2) (New.LocField ((star w₁).below F)))
          (M₀ : GL (Fin 2) (New.LocField ((star w₁).below F))),
          (hu ▸ Units.map ψ.symm.toMonoidHom M₀ : (D.atFinPlace u)ˣ) =
            Units.map (carayolAlgEquivCast hu ψ).symm.toMonoidHom (hu ▸ M₀) := by rintro _ rfl ψ M₀; rfl
      have hM_eq : (h_sw ▸ New.transposeGL (New.basicCosetRep L.1) : GL (Fin 2) (New.LocField (w₁.below F))) =
          A_L (e_dim L) := by
        have hg2 : ∀ (u : New.FinPlace F) (hu : (star w₁).below F = u) (L₀ : CarayolDim1Subspace ((star w₁).below F)),
            (hu ▸ New.transposeGL (New.basicCosetRep L₀.1) : GL (Fin 2) (New.LocField u)) =
              New.transposeGL (New.basicCosetRep (Equiv.cast (congrArg CarayolDim1Subspace hu) L₀).1) := by
          rintro _ rfl _; rfl
        exact hg2 (w₁.below F) h_sw L
      exact (hg (w₁.below F) h_sw φ₂ _).trans (congrArg _ hM_eq)
    change carayolSplitMatIso (F := F) (D := D) d w₁ φ₁ (carayolEvalAtE D E w₁ (carayolSplitUnitElem (star w₁) hstar₂ x).val.val) = _
    rw [carayolSplitUnitElem_evalAt_star hstar₂ x, carayolSplitMatIso_localQuatIncl, hx_cast, carayol_phi_star_inv φ₁]
    rfl
  have hM_mem : (carayolScaleDetInv (Z (e_dim r.1)) * A_L r.2)⁻¹ * (A_L L₁ * carayolScaleDetInv (Z (e_dim L₂))) ∈ K_M := by
    have hr1 : e_dim r.1 = (σ_mid (L₁, e_dim L₂)).1 := by dsimp [r, σ]; exact Equiv.apply_symm_apply _ _
    have hr2 : r.2 = (σ_mid (L₁, e_dim L₂)).2 := rfl
    rw [hr1, hr2]; exact hσ_mid L₁ (e_dim L₂)
  have heW_mem : eW u_diff ∈ New.localIntGL (Fin 2) w₁ := by
    have heq : eW u_diff = toW₁ ((carayolScaleDetInv (Z (e_dim r.1)) * A_L r.2)⁻¹ * (A_L L₁ * carayolScaleDetInv (Z (e_dim L₂)))) := by
      dsimp only [u_diff]; simp only [map_mul, map_inv, heW_u1, heW_u2]
    rw [heq]; refine New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr ?_, fun i j ↦ New.mem_LocInt.mpr ?_⟩
    · change Valued.v (ι _) ≤ 1; rw [v_carayolLocFieldIncl_of_isSplit hstar₁]; exact New.mem_LocInt.mp (hM_mem.isIntMatrix i j)
    · change Valued.v (ι _) ≤ 1; rw [v_carayolLocFieldIncl_of_isSplit hstar₁]; exact New.mem_LocInt.mp (hM_mem.isIntMatrix_inv i j)
  have hsc_diff : carayolSimilScaleVal u_diff = 1 := by
    have h1 (L : Dim1) : carayolSimilScaleVal (u₁ L) = 1 := hsc_u hstar₁ _
    have h2 (L : CarayolDim1Subspace ((star w₁).below F)) : carayolSimilScaleVal (u₂ L) = 1 := hsc_u hstar₂ _
    dsimp only [u_diff]; rw [carayolSimilScaleVal_mul, hsc_inv (by rw [carayolSimilScaleVal_mul, h2, h1, mul_one]),
      carayolSimilScaleVal_mul, h1, h2, mul_one, mul_one]
  refine hK_in₁ u_diff hsc_diff (fun w' hw' hsw' ↦ ⟨1, 𝒦.one_mem, ?_⟩) ?_ ?_
  · have hu₁_ne (L : Dim1) : carayolEvalAtE D E w' (u₁ L).val.val = 1 := carayolSplitUnitElem_evalAtE_ne hstar₁ hw' hsw' _
    have hu₂_ne (L : CarayolDim1Subspace ((star w₁).below F)) : carayolEvalAtE D E w' (u₂ L).val.val = 1 :=
      carayolSplitUnitElem_evalAtE_ne hstar₂ hsw' (by rw [star_star]; exact hw') _
    have hi {z : carayolSimilAdelic D d} (hz : carayolEvalAtE D E w' z.val.val = 1) :
        carayolEvalAtE D E w' (z⁻¹ : carayolSimilAdelic D d).val.val = 1 := by
      have hm := congrArg (carayolEvalAtE D E w') (show (z⁻¹ : _).val.val * z.val.val = 1 from by
        rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, Units.val_one])
      rwa [map_mul, map_one, hz, mul_one] at hm
    dsimp only [u_diff]; rw [Subgroup.coe_mul, Units.val_mul, map_mul, hi (by
      rw [Subgroup.coe_mul, Units.val_mul, map_mul, hu₂_ne, hu₁_ne, mul_one]), Subgroup.coe_mul, Units.val_mul,
      map_mul, hu₁_ne, hu₂_ne, mul_one, Subgroup.coe_one, Units.val_one, map_one, one_mul]
  · exact (hφ₁_w _).mpr fun i j ↦ New.mem_LocInt.mpr ((New.mem_intGL.mp heW_mem).1 i j)
  · have heW_inv : carayolSplitMatIso (F := F) (D := D) d w₁ φ₁
        (carayolEvalAtE D E w₁ (u_diff⁻¹ : carayolSimilAdelic D d).val.val) = (eW u_diff)⁻¹.val :=
      congrArg Units.val (map_inv eW u_diff).symm
    exact (hφ₁_w _).mpr fun i j ↦ heW_inv ▸ New.mem_LocInt.mpr ((New.mem_intGL.mp heW_mem).2 i j)

end StarBijection

end Lib.HilbertGalois.Carayol
