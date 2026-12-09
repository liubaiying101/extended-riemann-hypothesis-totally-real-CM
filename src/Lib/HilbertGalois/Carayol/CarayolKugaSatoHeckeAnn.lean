module

public import Lib.HilbertGalois.Carayol.CarayolAdelicOrder
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeElem
public import Lib.HilbertGalois.Carayol.CarayolSplitMatIso
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolSimilFactor
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower

/-!
# Integrality, Annihilation & `w`-Evaluation of `h_A^{isog}` / `U_p^{isog}`

Specializes `carayol_central_mul_splitUnit_mem_order` to:
1. `carayolHeckeIsogElem_mem_order` & `carayolUpIsogElem_mem_order`: both lie in `adelicCarayolOrder 𝒪 d`.
2. `carayolHeckeIsogElem_inv_q2_mem_order`: `(p ^ f) ^ 2 • (h_A^{isog})⁻¹ ∈ adelicCarayolOrder 𝒪 d`.
3. `carayolHeckeIsogElem_inv_starPow_away`: `(star β - b) ^ (2 * f) • (h_A^{isog})⁻¹` lies in
   `localCarayolOrder 𝒪 d w'` at every place `w' ≠ w`.
4. `carayolHeckeIsogElem_w_eval`: explicit `carayolSplitMatIso` evaluation at `w`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section LocalValHelpers

private lemma v_natPow_le_exp_neg_one {E : Type} [Field E] [NumberField E]
    {w : New.FinPlace E} {p f : ℕ} (hf : 1 ≤ f) (hp : (p : 𝓞 E) ∈ w.asIdeal) :
    Valued.v ((p ^ f : ℕ) : New.LocField w) ≤ WithZero.exp (-1 : ℤ) := by
  have hp_lt : Valued.v (p : New.LocField w) < 1 := by
    rw [show (p : New.LocField w) = algebraMap E (New.LocField w) ((p : 𝓞 E) : E) by simp,
      New.v_algebraMap_eq_intValuation]
    exact (w.intValuation_lt_one_iff_mem (p : 𝓞 E)).mpr hp
  have hp_le : Valued.v (p : New.LocField w) ≤ WithZero.exp (-1 : ℤ) := by
    have h1 := New.v_uniformizer_inv_mul_le_one_iff.mpr hp_lt
    rw [map_mul, map_inv₀, New.v_uniformizer, WithZero.inv_exp, neg_neg] at h1
    simpa [← mul_assoc, ← WithZero.exp_add] using mul_le_mul' (le_refl (WithZero.exp (-1 : ℤ))) h1
  have hf_sub : f = 1 + (f - 1) := by omega
  rw [hf_sub, pow_add, pow_one, Nat.cast_mul, map_mul]
  calc Valued.v (p : New.LocField w) * Valued.v ((p ^ (f - 1) : ℕ) : New.LocField w)
      ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul' hp_le (by
        rw [Nat.cast_pow, map_pow]; exact pow_le_one' hp_lt.le _)
    _ = WithZero.exp (-1 : ℤ) := mul_one _

omit [IsTotallyReal F] in
private lemma v_starBeta_div_p_le_one {d p : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    {w' : New.FinPlace (cmCompositum F d)}
    (hw' : w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b) :
    Valued.v (algebraMap (cmCompositum F d) (New.LocField w')
      ((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d)) : 𝓞 (cmCompositum F d)) :
        cmCompositum F d) * (p : New.LocField w')⁻¹) ≤ 1 := by
  let E := cmCompositum F d; let β := carayolHalfInt F d
  obtain ⟨k, hk⟩ := hdvd
  have hnot : β - (b : 𝓞 E) ∉ w'.asIdeal := fun hmem ↦ by
    obtain ⟨u, v, huv⟩ := hcop
    exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (huv ▸ w'.asIdeal.add_mem (w'.asIdeal.mul_mem_left u hmem) (w'.asIdeal.mul_mem_left v hw'.2)))
  have hβ_one : Valued.v (algebraMap E (New.LocField w') ((β - (b : 𝓞 E) : 𝓞 E) : E)) = 1 := by
    rw [New.v_algebraMap_eq_intValuation]
    exact le_antisymm (w'.intValuation_le_one _) (not_lt.mp (by rwa [w'.intValuation_lt_one_iff_mem]))
  have hk_le : Valued.v (algebraMap E (New.LocField w') (k : E)) ≤ 1 := by
    rw [New.v_algebraMap_eq_intValuation]; exact w'.intValuation_le_one k
  have hp_ne : (p : New.LocField w') ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have heq : algebraMap E (New.LocField w') ((β - (b : 𝓞 E) : 𝓞 E) : E) *
      (algebraMap E (New.LocField w') ((star β - (b : 𝓞 E) : 𝓞 E) : E) * (p : New.LocField w')⁻¹) =
      algebraMap E (New.LocField w') (k : E) := by
    have hk' : algebraMap E (New.LocField w') ((β - (b : 𝓞 E) : 𝓞 E) : E) *
        algebraMap E (New.LocField w') ((star β - (b : 𝓞 E) : 𝓞 E) : E) =
        (p : New.LocField w') * algebraMap E (New.LocField w') (k : E) := by
      have := congrArg (fun z : 𝓞 E ↦ algebraMap E (New.LocField w') (z : E)) hk
      simpa [map_mul] using this
    rw [← mul_assoc, hk', mul_right_comm, mul_inv_cancel₀ hp_ne, one_mul]
  have hv := congrArg Valued.v heq
  rw [map_mul, hβ_one, one_mul] at hv
  rw [hv]; exact hk_le

private lemma carayolSimilS_eq_splitUnit {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))) :
    carayolSimilS w hstar φ_v =
      carayolSplitUnitElem w hstar
        (Units.map φ_v.symm.toMonoidHom
          (TauCeti.diagGL ![New.uniformizer (w.below F), New.uniformizer (w.below F)])) := by
  let v := w.below F; let ϖ := New.uniformizer v
  let x : (D.atFinPlace v)ˣ := Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![ϖ, ϖ])
  have hdiag (c : (New.LocField v)ˣ) :
      φ_v.symm (TauCeti.diagGL ![c, c]).val = algebraMap (New.LocField v) _ c.1 := by
    have hm : (TauCeti.diagGL ![c, c]).val =
        algebraMap (New.LocField v) (Matrix (Fin 2) (Fin 2) (New.LocField v)) c.1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]
    rw [hm, φ_v.symm.commutes]
  have hst : star x⁻¹.val = (Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹])).val := by
    have hinv : x⁻¹.val = algebraMap (New.LocField v) _ ϖ⁻¹.1 := by
      change (Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![ϖ, ϖ])⁻¹).val = _
      have : (TauCeti.diagGL ![ϖ, ϖ])⁻¹ = TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹] :=
        inv_eq_of_mul_eq_one_right (Units.ext (by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]))
      rw [this]; exact hdiag ϖ⁻¹
    rw [hinv]
    change star (algebraMap (New.LocField v) (D.atFinPlace v) ϖ⁻¹.1) =
      φ_v.symm (TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹]).val
    rw [hdiag ϖ⁻¹]
    ext <;> simp [Algebra.algebraMap_eq_smul_one]
  refine Subtype.ext (Units.ext ?_)
  change (carayolSplitHeckeRaw w φ_v ϖ ϖ).val = (carayolSplitUnitRaw w x).val
  simp only [carayolSplitHeckeRaw, carayolSplitUnitRaw, Units.val_mul]
  congr 1
  refine congrArg (fun u ↦ (carayolSingleAtE D d (star w) (Units.map (carayolLocalQuatIncl D d (star w)).toMonoidHom u)).val) ?_
  refine Units.ext ?_
  generalize_proofs
  have hsub : ∀ (u : New.FinPlace F) (hu : u = v) (a b : (D.atFinPlace v)ˣ),
      a.val = b.val → (hu ▸ a : (D.atFinPlace u)ˣ).val = (hu ▸ b : (D.atFinPlace u)ˣ).val := by
    rintro _ rfl a b h; exact h
  exact hsub _ (star_place_below_eq w)
    (Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹]))
    ⟨star x⁻¹.val, star x.val, by rw [← star_mul, x.mul_inv, star_one],
      by rw [← star_mul, x.inv_mul, star_one]⟩ hst.symm

end LocalValHelpers

section MainIntegrality

/-- Every integral polarized Hecke isogeny element `h_A^{isog}` lies in `adelicCarayolOrder 𝒪 d`. -/
theorem carayolHeckeIsogElem_mem_order {D : QuatAlg F} {𝒪 : D.QuatOrder} {d p f : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)] (hp : p.Prime) (hf : 1 ≤ f) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hw_p : (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hβ_w : carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (hφ_st : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w),
      z ∈ localCarayolOrder 𝒪 d (star w) ↔
        ∀ i j : Fin 2,
          carayolSplitMatIso (F := F) (D := D) d (star w) ((star_place_below_eq w).symm ▸ φ_v) z i j ∈
            New.LocInt (star w))
    (A : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))) :
    (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A).val.val ∈
      adelicCarayolOrder 𝒪 d := by
  let v := w.below F
  have hv_p : (p : 𝓞 F) ∈ v.asIdeal := by simpa [v, New.FinPlace.mem_comap] using hw_p
  have hv_pf : Valued.v ((p ^ f : ℕ) : New.LocField v) ≤ WithZero.exp (-1 : ℤ) :=
    v_natPow_le_exp_neg_one hf hv_p
  unfold carayolHeckeIsogElem
  split_ifs with h0 h2
  · exact (adelicCarayolOrder 𝒪 d).one_mem
  · rw [carayolSimilS_eq_splitUnit w hstar φ_v]
    refine carayol_central_mul_splitUnit_mem_order (k := 2) hp hdvd hcop w hw_p hβ_w hstar φ_v
      hφ_w hφ_st _ (fun i j ↦ ?_) ?_
    · change φ_v (φ_v.symm (TauCeti.diagGL ![New.uniformizer v, New.uniformizer v]).val) i j ∈ _
      rw [AlgEquiv.apply_symm_apply]
      have hv_u : Valued.v (New.uniformizer v).1 ≤ 1 := by
        rw [New.v_uniformizer, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by decide)
      fin_cases i <;> fin_cases j <;> simp [New.mem_LocInt, hv_u]
    · change ((p ^ f : ℕ) : New.LocField v) ^ 2 *
        (φ_v (φ_v.symm (TauCeti.diagGL ![New.uniformizer v, New.uniformizer v]).val)).det⁻¹ ∈ _
      rw [AlgEquiv.apply_symm_apply, New.mem_LocInt, map_mul, map_pow, map_inv₀]
      have hdet : Valued.v (TauCeti.diagGL ![New.uniformizer v, New.uniformizer v]).val.det =
          WithZero.exp (-2 : ℤ) := by simp [New.v_uniformizer, ← WithZero.exp_add]
      rw [hdet, WithZero.inv_exp, neg_neg]
      simpa [← WithZero.exp_nsmul, ← WithZero.exp_add] using
        mul_le_mul' (pow_le_pow_left' hv_pf 2) (le_refl (WithZero.exp (2 : ℤ)))
  · rw [show carayolCentralScalar D (f := f) hp hdvd hcop =
        carayolCentralScalar D (f := f) hp hdvd hcop ^ 1 from (pow_one _).symm]
    have h1 : Module.finrank (New.ResField v) A = 1 := by
      have hle : Module.finrank (New.ResField v) A ≤ 2 := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le A
      have hne0 : Module.finrank (New.ResField v) A ≠ 0 := fun hz ↦ h0 (Submodule.finrank_eq_zero.mp hz)
      have hne2 : Module.finrank (New.ResField v) A ≠ 2 := fun h2' ↦ h2 <|
        Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using h2')
      omega
    have hmem : New.basicCosetRep A ∈ New.basicDoubleCoset (Fin 2) v 1 := by
      simpa [v, h1] using New.basicCosetRep_mem_basicDoubleCoset A
    obtain ⟨hm_int, -, hm_det⟩ := hmem
    refine carayol_central_mul_splitUnit_mem_order (k := 1) hp hdvd hcop w hw_p hβ_w hstar φ_v
      hφ_w hφ_st _ (fun i j ↦ ?_) ?_
    · change φ_v (φ_v.symm (New.transposeGL (New.basicCosetRep A)).val) i j ∈ _
      rw [AlgEquiv.apply_symm_apply]
      exact New.mem_LocInt.mpr (hm_int j i)
    · change ((p ^ f : ℕ) : New.LocField v) ^ 1 *
        (φ_v (φ_v.symm (New.transposeGL (New.basicCosetRep A)).val)).det⁻¹ ∈ _
      rw [AlgEquiv.apply_symm_apply, New.mem_LocInt, pow_one,
        map_mul, map_inv₀, show (New.transposeGL (New.basicCosetRep A)).val.det =
          (New.basicCosetRep A).val.det from Matrix.det_transpose _, hm_det, WithZero.inv_exp, neg_neg]
      simpa [← WithZero.exp_add] using mul_le_mul' hv_pf (le_refl (WithZero.exp (1 : ℤ)))

/-- Every integral `U_p^{isog}` element at `w₁` lies in `adelicCarayolOrder 𝒪 d`. -/
theorem carayolUpIsogElem_mem_order {D : QuatAlg F} {𝒪 : D.QuatOrder} {d p₁ f₁ : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)] (hp₁ : p₁.Prime) (hf₁ : 1 ≤ f₁)
    {b₁ : ℤ}
    (hdvd₁ : (p₁ : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₁ : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b₁ : 𝓞 (cmCompositum F d))))
    (hcop₁ : IsCoprime (carayolHalfInt F d - (b₁ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₁ : 𝓞 (cmCompositum F d))))
    (w₁ : New.FinPlace (cmCompositum F d)) (hw₁_p : (p₁ : 𝓞 (cmCompositum F d)) ∈ w₁.asIdeal)
    (hβ₁_w : carayolHalfInt F d - (b₁ : 𝓞 (cmCompositum F d)) ∈ w₁.asIdeal)
    (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hφ₁_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w₁,
      z ∈ localCarayolOrder 𝒪 d w₁ ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w₁ φ₁ z i j ∈ New.LocInt w₁)
    (hφ₁_st : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w₁),
      z ∈ localCarayolOrder 𝒪 d (star w₁) ↔
        ∀ i j : Fin 2,
          carayolSplitMatIso (F := F) (D := D) d (star w₁) ((star_place_below_eq w₁).symm ▸ φ₁) z i j ∈
            New.LocInt (star w₁))
    (a : New.LocInt (w₁.below F)) :
    (carayolUpIsogElem (f₁ := f₁) hp₁ hdvd₁ hcop₁ w₁ hstar₁ φ₁ a).val.val ∈
      adelicCarayolOrder 𝒪 d := by
  let v₁ := w₁.below F
  have hv₁_p : (p₁ : 𝓞 F) ∈ v₁.asIdeal := by simpa [v₁, New.FinPlace.mem_comap] using hw₁_p
  have hv₁_pf := v_natPow_le_exp_neg_one hf₁ hv₁_p
  rw [carayolUpIsogElem, show carayolCentralScalar D (f := f₁) hp₁ hdvd₁ hcop₁ =
    carayolCentralScalar D (f := f₁) hp₁ hdvd₁ hcop₁ ^ 1 from (pow_one _).symm]
  refine carayol_central_mul_splitUnit_mem_order (k := 1) hp₁ hdvd₁ hcop₁ w₁ hw₁_p hβ₁_w hstar₁
    φ₁ hφ₁_w hφ₁_st _ (fun i j ↦ ?_) ?_
  · change φ₁ (φ₁.symm (carayolUpMat a).val) i j ∈ _
    rw [AlgEquiv.apply_symm_apply]
    fin_cases i <;> fin_cases j <;> simp [carayolUpMat, New.mem_LocInt]
  · change ((p₁ ^ f₁ : ℕ) : New.LocField v₁) ^ 1 *
      (φ₁ (φ₁.symm (carayolUpMat a).val)).det⁻¹ ∈ _
    rw [AlgEquiv.apply_symm_apply, New.mem_LocInt, pow_one, map_mul, map_inv₀]
    have hdet : Valued.v (carayolUpMat a).val.det = WithZero.exp (-1 : ℤ) := by
      simp [carayolUpMat, Matrix.det_fin_two, New.v_uniformizer]
    rw [hdet, WithZero.inv_exp, neg_neg]
    simpa [← WithZero.exp_add] using mul_le_mul' hv₁_pf (le_refl (WithZero.exp (1 : ℤ)))

/-- Annihilation of `(h_A^{isog})⁻¹`: `(p^f)^2 • (h_A^{isog})⁻¹` lies in `adelicCarayolOrder 𝒪 d`
(and at every `w' ≠ w`, `(star β - b)^{2f} • (h_A^{isog})⁻¹ ∈ localCarayolOrder 𝒪 d w'`). -/
theorem carayolHeckeIsogElem_inv_ann {D : QuatAlg F} {𝒪 : D.QuatOrder} {d p f : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)] (hp : p.Prime) (hf : 1 ≤ f) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hw_p : (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hβ_w : carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (hφ_st : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w),
      z ∈ localCarayolOrder 𝒪 d (star w) ↔
        ∀ i j : Fin 2,
          carayolSplitMatIso (F := F) (D := D) d (star w) ((star_place_below_eq w).symm ▸ φ_v) z i j ∈
            New.LocInt (star w))
    (A : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))) :
    let h := carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A
    let E := cmCompositum F d
    (∀ w' : New.FinPlace E,
      algebraMap (New.LocField w') _ (((p ^ f) ^ 2 : ℕ) : New.LocField w') *
        carayolEvalAtE D E w' (h⁻¹).val.val ∈ localCarayolOrder 𝒪 d w') ∧
    (∀ w' : New.FinPlace E, w' ≠ w →
      algebraMap (New.LocField w') _ (algebraMap E (New.LocField w')
        (((star (carayolHalfInt F d) - (b : 𝓞 E)) ^ (2 * f) : 𝓞 E) : E)) *
        carayolEvalAtE D E w' (h⁻¹).val.val ∈ localCarayolOrder 𝒪 d w') := by
  intro h E
  have h1 : ∀ w' : New.FinPlace E,
      algebraMap (New.LocField w') _ (((p ^ f) ^ 2 : ℕ) : New.LocField w') *
        carayolEvalAtE D E w' (h⁻¹).val.val ∈ localCarayolOrder 𝒪 d w' := by
    have h_st_int : h.val.val ∈ adelicCarayolOrder 𝒪 d :=
      carayolHeckeIsogElem_mem_order hp hf hdvd hcop w hw_p hβ_w hstar φ_v hφ_w hφ_st A
    have hsc := carayolHeckeIsogElem_scale (f := f) hp hdvd hcop w hstar φ_v A
    have hdim_le : Module.finrank (New.ResField (w.below F)) A ≤ 2 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le A
    obtain ⟨c_q, ε, hc_pos, hrel⟩ := h.property
    have hcq_eq : c_q = (((p ^ f) ^ Module.finrank (New.ResField (w.below F)) A : ℕ) : ℚ) := by
      have h₁ := h.property.choose_spec.choose_spec.2
      exact (rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos h) hc_pos
        (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re (h₁.symm.trans hrel)))).symm.trans hsc
    let s_q : New.𝔸f ℚ := algebraMap ℚ (New.𝔸f ℚ) c_q⁻¹ * ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ)
    have hinv_eq : (h⁻¹).val.val =
        carayolCMInclAdelic D E (New.finAdeleIncl ℚ E s_q) * carayolStarAdelic h.val.val := by
      have hmul : h.val.val * (carayolCMInclAdelic D E (New.finAdeleIncl ℚ E s_q) *
          carayolStarAdelic h.val.val) = 1 := by
        have hcomm : ∀ (a : New.𝔸f E) (z : carayolAdelicAlg D E),
            z * carayolCMInclAdelic D E a = carayolCMInclAdelic D E a * z := fun a z ↦ by
          rcases z with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
            simp [carayolCMInclAdelic] <;> ring
        rw [← mul_assoc, hcomm, mul_assoc, hrel, ← map_mul, ← map_mul]
        have h1Q : s_q * (algebraMap ℚ (New.𝔸f ℚ) c_q * (ε.val : New.𝔸f ℚ)) = 1 := by
          have hε1 : ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) * (ε.val : New.𝔸f ℚ) = 1 := by
            exact_mod_cast (show (ε⁻¹ * ε : (New.Ô ℚ)ˣ).val.val = 1 by simp)
          have hc1 : algebraMap ℚ (New.𝔸f ℚ) c_q⁻¹ * algebraMap ℚ (New.𝔸f ℚ) c_q = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hc_pos.ne', map_one]
          rw [mul_mul_mul_comm, hc1, hε1, mul_one]
        rw [h1Q, map_one, map_one]
      have hleft := congrArg ((h⁻¹).val.val * ·) hmul
      rw [← mul_assoc, show (h⁻¹).val.val * h.val.val = 1 from by
        rw [← Units.val_mul]; exact congrArg Units.val (inv_mul_cancel h.val), one_mul, mul_one] at hleft
      exact hleft.symm
    intro w'
    rw [hinv_eq, map_mul, ← mul_assoc]
    refine (localCarayolOrder 𝒪 d w').mul_mem ?_ (star_mem_adelicCarayolOrder 𝒪 d h_st_int w')
    have hpow_nat : ((p ^ f) ^ 2 : ℕ) = (p ^ f) ^ Module.finrank (New.ResField (w.below F)) A *
        (p ^ f) ^ (2 - Module.finrank (New.ResField (w.below F)) A) := by
      rw [← pow_add, Nat.add_sub_of_le hdim_le]
    have hval_int : (((p ^ f) ^ 2 : ℕ) : New.LocField w') *
        New.evalAt w' (New.finAdeleIncl ℚ E s_q) ∈ New.LocInt w' := by
      dsimp only [s_q]; rw [map_mul, map_mul, hcq_eq, hpow_nat]
      have hc0' : (((p ^ f) ^ Module.finrank (New.ResField (w.below F)) A : ℕ) : New.LocField w') ≠ 0 :=
        Nat.cast_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hp.ne_zero))
      have hcan : (((p ^ f) ^ Module.finrank (New.ResField (w.below F)) A *
            (p ^ f) ^ (2 - Module.finrank (New.ResField (w.below F)) A) : ℕ) : New.LocField w') *
          New.evalAt w' (New.finAdeleIncl ℚ E (algebraMap ℚ (New.𝔸f ℚ) ((((p ^ f) ^ Module.finrank (New.ResField (w.below F)) A : ℕ) : ℚ)⁻¹))) =
          (((p ^ f) ^ (2 - Module.finrank (New.ResField (w.below F)) A) : ℕ) : New.LocField w') := by
        rw [Nat.cast_mul, New.adeleMap_algebraMap,
          show New.evalAt w' (algebraMap E (New.𝔸f E) (algebraMap ℚ E _)) =
            algebraMap E (New.LocField w') (algebraMap ℚ E _) from rfl,
          map_inv₀, map_inv₀, map_natCast, map_natCast, mul_right_comm, mul_inv_cancel₀ hc0', one_mul]
      rw [← mul_assoc, hcan]
      refine mul_mem (natCast_mem (New.LocInt w') _) ?_
      rw [New.evalAt_apply, New.adeleMap_apply (algebraMap ℚ E) rfl]
      exact New.mem_LocInt.mpr ((New.v_locMap_le_one_iff (algebraMap ℚ E) rfl).mpr
        (New.mem_Ô.mp (ε⁻¹ : (New.Ô ℚ)ˣ).val.2 (w'.below ℚ)))
    have hcm_eq : algebraMap (New.LocField w') (carayolLocalAlg D E w') (((p ^ f) ^ 2 : ℕ) : New.LocField w') *
        carayolEvalAtE D E w' (carayolCMInclAdelic D E (New.finAdeleIncl ℚ E s_q)) =
        algebraMap (New.LocField w') (carayolLocalAlg D E w')
          ((((p ^ f) ^ 2 : ℕ) : New.LocField w') * New.evalAt w' (New.finAdeleIncl ℚ E s_q)) := by
      rw [map_mul (algebraMap (New.LocField w') (carayolLocalAlg D E w'))]; rfl
    rw [hcm_eq]
    exact Subring.subset_closure (Or.inl ⟨⟨_, hval_int⟩, rfl⟩)
  refine ⟨h1, fun w' hw' ↦ ?_⟩
  by_cases hS : w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b
  · have hdiv : algebraMap E (New.LocField w')
        (((star (carayolHalfInt F d) - (b : 𝓞 E)) ^ (2 * f) : 𝓞 E) : E) *
        (((p ^ f) ^ 2 : ℕ) : New.LocField w')⁻¹ ∈ New.LocInt w' := by
      rw [New.mem_LocInt, show (((p ^ f) ^ 2 : ℕ) : New.LocField w') = (p : New.LocField w') ^ (2 * f) by
        push_cast; rw [← pow_mul, mul_comm], ← inv_pow,
        show algebraMap E (New.LocField w') (((star (carayolHalfInt F d) - (b : 𝓞 E)) ^ (2 * f) : 𝓞 E) : E) =
          (algebraMap E (New.LocField w') ((star (carayolHalfInt F d) - (b : 𝓞 E) : 𝓞 E) : E)) ^ (2 * f) by
          simp [map_pow], ← mul_pow, map_pow]
      exact pow_le_one' (v_starBeta_div_p_le_one hp hdvd hcop hS) _
    have hq2_ne : (((p ^ f) ^ 2 : ℕ) : New.LocField w') ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hp.ne_zero))
    have hfac : algebraMap (New.LocField w') (carayolLocalAlg D E w')
          (algebraMap E (New.LocField w') (((star (carayolHalfInt F d) - (b : 𝓞 E)) ^ (2 * f) : 𝓞 E) : E)) *
          carayolEvalAtE D E w' (h⁻¹).val.val =
        algebraMap (New.LocField w') (carayolLocalAlg D E w')
          (algebraMap E (New.LocField w') (((star (carayolHalfInt F d) - (b : 𝓞 E)) ^ (2 * f) : 𝓞 E) : E) *
            (((p ^ f) ^ 2 : ℕ) : New.LocField w')⁻¹) *
        (algebraMap (New.LocField w') (carayolLocalAlg D E w') (((p ^ f) ^ 2 : ℕ) : New.LocField w') *
          carayolEvalAtE D E w' (h⁻¹).val.val) := by
      rw [← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ hq2_ne, mul_one]
    rw [hfac]
    exact (localCarayolOrder 𝒪 d w').mul_mem (Subring.subset_closure (Or.inl ⟨⟨_, hdiv⟩, rfl⟩)) (h1 w')
  · have hsw' : w' ≠ star w := fun heq ↦ hS <| by
      subst heq
      refine ⟨by rw [New.mem_star_place]; simpa using hw_p, ?_⟩
      rw [New.mem_star_place]; simpa [star_sub] using hβ_w
    have hh_one : carayolEvalAtE D E w' h.val.val = 1 := by
      have hc1 : carayolEvalAtE D E w' (carayolCentralScalar D (f := f) hp hdvd hcop).val.val = 1 := by
        rw [carayolCentralScalar_evalAtE]; simp only [hS, ↓reduceIte]
      dsimp only [h]; unfold carayolHeckeIsogElem
      split_ifs
      · exact map_one _
      · rw [Subgroup.coe_mul, Units.val_mul, map_mul, Subgroup.coe_pow, Units.val_pow_eq_pow_val,
          map_pow, hc1, one_pow, one_mul, carayolSimilS_eq_splitUnit,
          carayolSplitUnitElem_evalAtE_ne hstar hw' hsw']
      · rw [Subgroup.coe_mul, Units.val_mul, map_mul, hc1, one_mul]
        unfold carayolSimilCosetElem
        exact carayolSplitUnitElem_evalAtE_ne hstar hw' hsw' _
    have hinv_one : carayolEvalAtE D E w' (h⁻¹).val.val = 1 := by
      have hmul : carayolEvalAtE D E w' (h⁻¹).val.val * carayolEvalAtE D E w' h.val.val = 1 := by
        rw [← map_mul, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one,
          Units.val_one, map_one]
      rwa [hh_one, mul_one] at hmul
    rw [hinv_one, mul_one]
    have hint : algebraMap E (New.LocField w')
        (((star (carayolHalfInt F d) - (b : 𝓞 E)) ^ (2 * f) : 𝓞 E) : E) ∈ New.LocInt w' := by
      rw [New.mem_LocInt, New.v_algebraMap_eq_intValuation]; exact w'.intValuation_le_one _
    exact Subring.subset_closure (Or.inl ⟨⟨_, hint⟩, rfl⟩)

end MainIntegrality

end Lib.HilbertGalois.Carayol
