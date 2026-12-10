module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeElem
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqTors
import Lib.HilbertGalois.Carayol.CarayolKugaSatoAdelicTop
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeAnn
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolSimilNormOne
import Mathlib.Algebra.Azumaya.Basic

/-!
# Morita kernel, annihilation, and rows

1. `carayol_moritaSectionMap_mul_mem_iff` & `carayol_morita_ker_ann_and_rows`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Submodule IsLocalRing
open scoped Matrix NumberField Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section MoritaKerHelpers

private lemma v_locIncl_uniformizer {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : New.FinPlace (cmCompositum F d)} (hstar : star w ≠ w) :
    Valued.v ((New.uniformizer w).val⁻¹ * carayolLocFieldIncl d w (New.uniformizer (w.below F)).val) = 1 := by
  rw [map_mul, map_inv₀, v_carayolLocFieldIncl_of_isSplit hstar, New.v_uniformizer, New.v_uniformizer,
    WithZero.inv_exp, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]

private lemma evalAtE_singleAtE_self {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) (x : (carayolLocalAlg D (cmCompositum F d) w)ˣ) :
    carayolEvalAtE D (cmCompositum F d) w (carayolSingleAtE D d w x).val = x.val :=
  QuaternionAlgebra.ext (by change (1 + New.singleAdele w (x.val.re - 1)) w = x.val.re; simp)
    (by change (New.singleAdele w x.val.imI) w = x.val.imI; simp) (by change (New.singleAdele w x.val.imJ) w = x.val.imJ; simp)
    (by change (New.singleAdele w x.val.imK) w = x.val.imK; simp)

private lemma evalAtE_singleAtE_ne {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    {v w : New.FinPlace (cmCompositum F d)} (h : v ≠ w) (x : (carayolLocalAlg D (cmCompositum F d) w)ˣ) :
    carayolEvalAtE D (cmCompositum F d) v (carayolSingleAtE D d w x).val = 1 :=
  QuaternionAlgebra.ext (by change (1 + New.singleAdele w (x.val.re - 1)) v = 1; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele w x.val.imI) v = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele w x.val.imJ) v = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele w x.val.imK) v = 0; simp [New.singleAdele_of_ne h])

private lemma finrank_sub_fin2_eq_one {K : Type*} [Field K] {A : Submodule K (Fin 2 → K)}
    (h0 : A ≠ ⊥) (h2 : A ≠ ⊤) : Module.finrank K A = 1 := by
  have hle : Module.finrank K A ≤ 2 := (Submodule.finrank_le A).trans (by simp)
  have hne0 : Module.finrank K A ≠ 0 := fun hz ↦ h0 (Submodule.finrank_eq_zero.mp hz)
  have hne2 : Module.finrank K A ≠ 2 := fun h2' ↦ h2 (Submodule.eq_top_of_finrank_eq (by simpa using h2'))
  omega

private lemma centralScalar_evalAt_self_eq_one {D : QuatAlg F} {d p f : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) {b₀ : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣ (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    {w : New.FinPlace (cmCompositum F d)} (hβ_w : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal) :
    carayolEvalAtE D (cmCompositum F d) w (carayolCentralScalar D (f := f) hp hdvd hcop).val.val = 1 := by
  rw [carayolCentralScalar_evalAtE]
  have hnot : w ∉ carayolStarHalfPlaces (F := F) (d := d) p b₀ := fun hw ↦ by
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hβ_w) (w.asIdeal.mul_mem_left v hw.2)))
  simp [hnot]

private lemma splitMat_heckeIsogElem {D : QuatAlg F} {d p f : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) {b₀ : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣ (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hβ_w : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hstar : star w ≠ w) (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (A : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))) :
    let h := carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A; let ι := carayolLocFieldIncl d w
    carayolSplitMatIso d w φ_v (carayolEvalAtE D (cmCompositum F d) w h.val.val) = if A = ⊥ then 1
      else if A = ⊤ then Matrix.diagonal ![ι (New.uniformizer (w.below F)).val, ι (New.uniformizer (w.below F)).val]
      else ((New.basicCosetRep A).val.map ι)ᵀ := by
  intro h ι; have hc1 := centralScalar_evalAt_self_eq_one (D := D) (f := f) hp hdvd hcop hβ_w
  dsimp only [h, carayolHeckeIsogElem]; split_ifs with h0 h2
  · simp
  · rw [Subgroup.coe_mul, Units.val_mul, map_mul, Subgroup.coe_pow, Units.val_pow_eq_pow_val, map_pow, hc1, one_pow, one_mul]
    change carayolSplitMatIso d w φ_v (carayolEvalAtE D (cmCompositum F d) w
      (carayolSplitHeckeRaw w φ_v (New.uniformizer (w.below F)) (New.uniformizer (w.below F))).val) = _
    rw [carayolSplitHeckeRaw, Units.val_mul, map_mul, evalAtE_singleAtE_self, evalAtE_singleAtE_ne d hstar.symm, mul_one]
    change carayolSplitMatIso d w φ_v (carayolLocalQuatIncl D d w _) = _; rw [carayolSplitMatIso_localQuatIncl]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [φ_v.apply_symm_apply, ι]
  · rw [Subgroup.coe_mul, Units.val_mul, map_mul, hc1, one_mul]; unfold carayolSimilCosetElem
    rw [carayolSplitUnitElem_evalAtE_w, carayolSplitMatIso_localQuatIncl]
    change (φ_v (φ_v.symm _)).map ι = _; rw [AlgEquiv.apply_symm_apply]; ext i j; simp

theorem carayol_moritaSectionMap_mul_mem_iff {D : QuatAlg F} (𝒪 : D.QuatOrder) {d p f : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (hp : p.Prime) {b₀ : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hβ_w : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hstar : star w ≠ w) (hw_q : w.q = (w.below F).q)
    (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q b)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (A : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F)))
    (v : Fin 2 → New.ResField w) :
    let h := carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A
    let ϖ := (New.uniformizer w).val
    let raw := carayolSingleAdd D d w ((carayolSplitMatIso d w φ_v).symm
      !![ϖ⁻¹ * (resLift w (v 0)).val, ϖ⁻¹ * (resLift w (v 1)).val; 0, 0])
    raw * h.val.val ∈ carayolSelfDualAdelicLat 𝒪 d α Q b ↔
      v ∈ carayolSplitSubmoduleEquiv w hw_q A := by
  intro h ϖ raw
  have hw_iff : raw * h.val.val ∈ carayolSelfDualAdelicLat 𝒪 d α Q b ↔
      ∀ i j : Fin 2, (!![ϖ⁻¹ * (resLift w (v 0)).val, ϖ⁻¹ * (resLift w (v 1)).val; 0, 0] *
        carayolSplitMatIso d w φ_v (carayolEvalAtE D (cmCompositum F d) w h.val.val)) i j ∈ New.LocInt w := by
    refine ⟨fun hm ↦ ?_, fun hm w' ↦ ?_⟩
    · have hw := hm w
      simp only [carayolSelfDualLocal, hw_not_neg, ↓reduceIte, RingHom.map_mul] at hw
      change carayolEvalAtE D (cmCompositum F d) w raw * carayolEvalAtE D (cmCompositum F d) w h.val.val ∈
          localCarayolOrder 𝒪 d w at hw
      rwa [carayolEvalAtE_singleAdd_same, hφ_w, map_mul, AlgEquiv.apply_symm_apply] at hw
    · by_cases hw' : w' = w
      · rcases hw' with rfl
        simp only [carayolSelfDualLocal, hw_not_neg, ↓reduceIte, RingHom.map_mul]
        change carayolEvalAtE D (cmCompositum F d) w' raw * carayolEvalAtE D (cmCompositum F d) w' h.val.val ∈
            localCarayolOrder 𝒪 d w'
        rwa [carayolEvalAtE_singleAdd_same, hφ_w, map_mul, AlgEquiv.apply_symm_apply]
      · simp [raw, carayolEvalAtE_singleAdd_ne hw']
  rw [hw_iff, splitMat_heckeIsogElem hp hdvd hcop w hβ_w hstar φ_v A]
  let e := carayolSplitResEquiv w hw_q
  change _ ↔ (fun k ↦ e.symm (v k)) ∈ A
  split_ifs with h0 h2
  · subst h0
    simp only [Matrix.mul_one, Submodule.mem_bot, funext_iff, Pi.zero_apply, e.symm.map_eq_zero_iff]
    constructor
    · intro hm j
      have hj : Valued.v (resLift w (v j)).val < 1 := by
        fin_cases j
        · exact New.v_uniformizer_inv_mul_le_one_iff.mp (New.mem_LocInt.mp (hm 0 0))
        · exact New.v_uniformizer_inv_mul_le_one_iff.mp (New.mem_LocInt.mp (hm 0 1))
      rw [← residue_resLift w (v j)]; exact (residue_locInt_eq_zero_iff w _).mpr hj
    · intro hv i j; fin_cases i
      · have hj : Valued.v (resLift w (v j)).val < 1 :=
          (residue_locInt_eq_zero_iff w _).mp (by rw [residue_resLift, hv j])
        fin_cases j <;> exact New.mem_LocInt.mpr (New.v_uniformizer_inv_mul_le_one_iff.mpr hj)
      · fin_cases j <;> simp
  · subst h2; simp only [Submodule.mem_top, iff_true]; intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [mul_assoc, mul_comm (resLift w (v 0)).val, ← mul_assoc]
      exact New.mem_LocInt.mpr (by rw [map_mul, v_locIncl_uniformizer hstar, one_mul]; exact New.mem_LocInt.mp (resLift w (v 0)).2)
    · rw [mul_assoc, mul_comm (resLift w (v 1)).val, ← mul_assoc]
      exact New.mem_LocInt.mpr (by rw [map_mul, v_locIncl_uniformizer hstar, one_mul]; exact New.mem_LocInt.mp (resLift w (v 1)).2)
  · have h1 : Module.finrank (New.ResField (w.below F)) A = 1 := finrank_sub_fin2_eq_one h0 h2
    have hB : New.basicCosetRep A ∈ New.basicDoubleCoset (Fin 2) (w.below F) 1 := by
      simpa [h1] using New.basicCosetRep_mem_basicDoubleCoset A
    have h_entry (j : Fin 2) :
        (!![ϖ⁻¹ * (resLift w (v 0)).val, ϖ⁻¹ * (resLift w (v 1)).val; 0, 0] *
          ((New.basicCosetRep A).val.map (carayolLocFieldIncl d w))ᵀ) 0 j ∈ New.LocInt w ↔
        ∑ k : Fin 2, New.residueOrZero ((New.basicCosetRep A).val j k) * e.symm (v k) = 0 := by
      let b0 : New.LocInt w := ⟨carayolLocFieldIncl d w ((New.basicCosetRep A).val j 0),
        New.mem_LocInt.mpr (by rw [v_carayolLocFieldIncl_of_isSplit hstar]; exact hB.1 j 0)⟩
      let b1 : New.LocInt w := ⟨carayolLocFieldIncl d w ((New.basicCosetRep A).val j 1),
        New.mem_LocInt.mpr (by rw [v_carayolLocFieldIncl_of_isSplit hstar]; exact hB.1 j 1)⟩
      have heq : (!![ϖ⁻¹ * (resLift w (v 0)).val, ϖ⁻¹ * (resLift w (v 1)).val; 0, 0] *
            ((New.basicCosetRep A).val.map (carayolLocFieldIncl d w))ᵀ) 0 j =
          ϖ⁻¹ * (b0 * resLift w (v 0) + b1 * resLift w (v 1)).val := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, b0, b1]; ring
      rw [heq, New.mem_LocInt, New.v_uniformizer_inv_mul_le_one_iff,
        ← residue_locInt_eq_zero_iff w, map_add, map_mul, map_mul, residue_resLift, residue_resLift,
        ← New.residueOrZero_coe b0, ← New.residueOrZero_coe b1,
        locMap_residueOrZero w hstar hw_q _ (hB.1 j 0), locMap_residueOrZero w hstar hw_q _ (hB.1 j 1),
        ← e.apply_symm_apply (v 0), ← e.apply_symm_apply (v 1), ← map_mul, ← map_mul, ← map_add,
        e.map_eq_zero_iff, Fin.sum_univ_two]
    have hker_iff : (fun k ↦ e.symm (v k)) ∈ A ↔
        ∀ j : Fin 2, ∑ k : Fin 2, New.residueOrZero ((New.basicCosetRep A).val j k) * e.symm (v k) = 0 := by
      conv_lhs => rw [← New.residueKer_basicCosetRep A]
      simp only [New.residueKer, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply,
        Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [hker_iff]
    refine ⟨fun hm j ↦ (h_entry j).mp (hm 0 j), fun hv i j ↦ ?_⟩
    fin_cases i
    · exact (h_entry j).mpr (hv j)
    · fin_cases j <;> simp [Matrix.mul_apply]

theorem carayol_morita_ker_ann_and_rows {D : QuatAlg F} (𝒪 : D.QuatOrder) {d p f : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (hp : p.Prime) (hf : 1 ≤ f) {b₀ : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣ (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hw_p : (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hβ_w : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hstar : star w ≠ w) (hw_q : w.q = (w.below F).q) (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q b)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)] Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (hφ_st : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w),
      z ∈ localCarayolOrder 𝒪 d (star w) ↔ ∀ i j : Fin 2,
        carayolSplitMatIso (F := F) (D := D) d (star w) ((star_place_below_eq w).symm ▸ φ_v) z i j ∈ New.LocInt (star w))
    (A : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))) {q₁₁ q₁₂ : 𝒪.carrier}
    (hq₁₁ : ∀ r c : Fin 2, Valued.v (carayolSplitMatIso d w φ_v
      (carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F _) q₁₁.val))) r c -
      if r = 0 ∧ c = 0 then 1 else 0) < 1)
    (hq₁₂ : ∀ r c : Fin 2, Valued.v (carayolSplitMatIso d w φ_v
      (carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F _) q₁₂.val))) r c -
      if r = 0 ∧ c = 1 then 1 else 0) < 1)
    (hα_herm : carayolStar α.val = α.val)
    (hα_unit : ∀ w' : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w'.asIdeal) →
      carayolEvalAtE D _ w' (carayolDiagEmbE D _ α.val) ∈ localCarayolOrder 𝒪 d w' ∧
      carayolEvalAtE D _ w' (carayolDiagEmbE D _ (α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w')
    {u : carayolAdelicAlg D (cmCompositum F d)}
    (hu_ker : u * (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A).val.val ∈
      carayolSelfDualAdelicLat 𝒪 d α Q b) :
    let E := cmCompositum F d; let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
    let c_st : 𝓞 E := (star (carayolHalfInt F d) - (b₀ : 𝓞 E)) ^ (2 * f)
    let u' := carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c_st : E)) * u
    let σ_w := carayolMoritaSectionMap 𝒪 d α Q b w hw_not_neg φ_v hφ_w
    (∀ a ∈ w.asIdeal, carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (a : E)) * u' ∈ ℳ) ∧
    (∃ v₁ ∈ carayolSplitSubmoduleEquiv w hw_q A,
      QuotientAddGroup.mk (carayolDiagEmbE D E (quatMap (algebraMap F E) q₁₁.val) * u') = σ_w v₁) ∧
    (∃ v₂ ∈ carayolSplitSubmoduleEquiv w hw_q A,
      QuotientAddGroup.mk (carayolDiagEmbE D E (quatMap (algebraMap F E) q₁₂.val) * u') = σ_w v₂) := by
  intro E ℳ c_st u' σ_w
  let h := carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A
  have hu'_away (w' : New.FinPlace E) (hw' : w' ≠ w) :
      carayolEvalAtE D E w' u' ∈ carayolSelfDualLocal 𝒪 d α Q b w' := by
    have hann := (carayolHeckeIsogElem_inv_ann hp hf hdvd hcop w hw_p hβ_w hstar φ_v hφ_w hφ_st A).2 w' hw'
    have heq : carayolEvalAtE D E w' u' =
        carayolEvalAtE D E w' (u * h.val.val) *
          (algebraMap (New.LocField w') (carayolLocalAlg D E w') (algebraMap E (New.LocField w') (c_st : E)) *
            carayolEvalAtE D E w' (h⁻¹).val.val) := by
      have hev_cm : carayolEvalAtE D E w' (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c_st : E))) =
          algebraMap (New.LocField w') _ (algebraMap E (New.LocField w') (c_st : E)) := rfl
      rw [map_mul, hev_cm, map_mul, mul_assoc (carayolEvalAtE D E w' u),
        ← mul_assoc (carayolEvalAtE D E w' h.val.val),
        (Algebra.commutes _ (carayolEvalAtE D E w' h.val.val)).symm,
        mul_assoc _ (carayolEvalAtE D E w' h.val.val), ← map_mul,
        show h.val.val * (h⁻¹).val.val = 1 from by rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl,
        map_one, mul_one, ← Algebra.commutes]
    rw [heq]; exact carayolSelfDualLocal_mul_right 𝒪 d α Q b w' (hu_ker w') hann
  let ϖ := (New.uniformizer w).val
  have hM_u' : ∀ i j : Fin 2, ϖ * carayolSplitMatIso d w φ_v (carayolEvalAtE D E w u') i j ∈ New.LocInt w := by
    have hu'h : u' * h.val.val ∈ ℳ := by
      have heq : u' * h.val.val = carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c_st : E)) * (u * h.val.val) := by
        rw [mul_assoc]
      rw [heq]; exact carayolSelfDualAdelicLat_cmMul 𝒪 d α Q b c_st hu_ker
    have hw_int : ∀ i j, (carayolSplitMatIso d w φ_v (carayolEvalAtE D E w u') *
        carayolSplitMatIso d w φ_v (carayolEvalAtE D E w h.val.val)) i j ∈ New.LocInt w := by
      have hm := hu'h w
      simp only [carayolSelfDualLocal, hw_not_neg, ↓reduceIte, RingHom.map_mul] at hm
      change _ ∈ localCarayolOrder 𝒪 d w at hm
      rwa [hφ_w, map_mul] at hm
    let M_h := carayolSplitMatIso d w φ_v (carayolEvalAtE D E w h.val.val)
    let M_inv := carayolSplitMatIso d w φ_v (carayolEvalAtE D E w (h⁻¹).val.val)
    have hmul_id : M_h * M_inv = 1 := by
      rw [← map_mul, ← map_mul, show h.val.val * (h⁻¹).val.val = 1 from by
        rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl, map_one, map_one]
    have hinv_bd : ∀ i j : Fin 2, ϖ * M_inv i j ∈ New.LocInt w := by
      have hM_h := splitMat_heckeIsogElem (D := D) (f := f) hp hdvd hcop w hβ_w hstar φ_v A
      have hinv_eq (X : Matrix (Fin 2) (Fin 2) (New.LocField w)) (hX : M_h * X = 1) : M_inv = X := by
        calc M_inv = 1 * M_inv := (Matrix.one_mul _).symm
          _ = (X * M_h) * M_inv := by rw [mul_eq_one_comm.mp hX]
          _ = X * (M_h * M_inv) := Matrix.mul_assoc _ _ _
          _ = X := by rw [hmul_id, Matrix.mul_one]
      split_ifs at hM_h with h0 h2
      · rw [hinv_eq 1 (by dsimp only [M_h]; rw [hM_h, Matrix.mul_one])]
        intro i j; fin_cases i <;> fin_cases j <;> simp [New.mem_LocInt, ϖ, New.v_uniformizer]
      · let ϖv := carayolLocFieldIncl d w (New.uniformizer (w.below F)).val
        have hϖv_ne : ϖv ≠ 0 := (map_ne_zero_iff _ (carayolLocFieldIncl d w).injective).mpr (New.uniformizer _).ne_zero
        rw [hinv_eq (Matrix.diagonal ![ϖv⁻¹, ϖv⁻¹]) (by
          dsimp only [M_h]; rw [hM_h]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [ϖv, hϖv_ne])]
        have hv_inv : Valued.v (ϖ * ϖv⁻¹) = 1 := by
          rw [← inv_inv (ϖ * ϖv⁻¹), _root_.mul_inv_rev, inv_inv, map_inv₀, mul_comm, v_locIncl_uniformizer hstar, inv_one]
        intro i j; fin_cases i <;> fin_cases j
        · rw [Matrix.diagonal_apply_eq, New.mem_LocInt]; exact hv_inv.le
        · simp
        · simp
        · rw [Matrix.diagonal_apply_eq, New.mem_LocInt]; exact hv_inv.le
      · have h1 : Module.finrank (New.ResField (w.below F)) A = 1 := finrank_sub_fin2_eq_one h0 h2
        have hB : New.basicCosetRep A ∈ New.basicDoubleCoset (Fin 2) (w.below F) 1 := by
          simpa [h1] using New.basicCosetRep_mem_basicDoubleCoset A
        rw [hinv_eq (((New.basicCosetRep A)⁻¹.val.map (carayolLocFieldIncl d w))ᵀ) (by
          dsimp only [M_h]; rw [hM_h, ← Matrix.transpose_mul, ← Matrix.map_mul]
          simp [Matrix.map_one, Matrix.transpose_one])]
        intro i j; rw [Matrix.transpose_apply, Matrix.map_apply, New.mem_LocInt, map_mul,
          v_carayolLocFieldIncl_of_isSplit hstar, New.v_uniformizer]
        simpa [← WithZero.exp_add] using mul_le_mul' (le_refl (WithZero.exp (-1 : ℤ))) (hB.2.1 j i)
    intro i j
    have hrow : ϖ * carayolSplitMatIso d w φ_v (carayolEvalAtE D E w u') i j =
        ∑ k : Fin 2, (carayolSplitMatIso d w φ_v (carayolEvalAtE D E w u') * M_h) i k * (ϖ * M_inv k j) := by
      have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) (New.LocField w) ↦ ϖ * M i j)
        (by rw [Matrix.mul_assoc, hmul_id, Matrix.mul_one] :
          (carayolSplitMatIso d w φ_v (carayolEvalAtE D E w u') * M_h) * M_inv = _)
      rw [← hm, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrow]; exact sum_mem fun k _ ↦ mul_mem (hw_int i k) (hinv_bd k j)
  have hrow (r_idx : Fin 2) (q : 𝒪.carrier)
      (hq : ∀ r c : Fin 2, Valued.v (carayolSplitMatIso d w φ_v
        (carayolEvalAtE D E w (carayolDiagEmbE D E (quatMap (algebraMap F E) q.val))) r c -
        if r = 0 ∧ c = r_idx then 1 else 0) < 1) :
      ∃ v ∈ carayolSplitSubmoduleEquiv w hw_q A,
        QuotientAddGroup.mk (carayolDiagEmbE D E (quatMap (algebraMap F E) q.val) * u') = σ_w v := by
    let M_q := carayolSplitMatIso d w φ_v (carayolEvalAtE D E w (carayolDiagEmbE D E (quatMap (algebraMap F E) q.val)))
    let M_u := carayolSplitMatIso d w φ_v (carayolEvalAtE D E w u')
    let v : Fin 2 → New.ResField w := fun j ↦ IsLocalRing.residue (New.LocInt w) ⟨ϖ * M_u r_idx j, hM_u' r_idx j⟩
    let raw_v := carayolSingleAdd D d w ((carayolSplitMatIso d w φ_v).symm
      !![ϖ⁻¹ * (resLift w (v 0)).val, ϖ⁻¹ * (resLift w (v 1)).val; 0, 0])
    have hdiff : carayolDiagEmbE D E (quatMap (algebraMap F E) q.val) * u' - raw_v ∈ ℳ := fun w' ↦ by
      by_cases hw' : w' = w
      · rcases hw'.symm with rfl
        simp only [carayolSelfDualLocal, hw_not_neg, ↓reduceIte, RingHom.map_sub, RingHom.map_mul, raw_v]
        change _ ∈ localCarayolOrder 𝒪 d w
        rw [carayolEvalAtE_singleAdd_same, hφ_w, map_sub, map_mul, AlgEquiv.apply_symm_apply]
        intro i j
        let E₀r : Matrix (Fin 2) (Fin 2) (New.LocField w) := Matrix.of fun r c ↦ if r = 0 ∧ c = r_idx then 1 else 0
        have h1 (k : Fin 2) : (M_q - E₀r) i k * M_u k j ∈ New.LocInt w := by
          have hq' : ϖ⁻¹ * (M_q - E₀r) i k ∈ New.LocInt w := New.mem_LocInt.mpr (New.v_uniformizer_inv_mul_le_one_iff.mpr (hq i k))
          rw [show (M_q - E₀r) i k * M_u k j = (ϖ⁻¹ * (M_q - E₀r) i k) * (ϖ * M_u k j) by
            rw [mul_comm ϖ⁻¹, mul_assoc ((M_q - E₀r) i k), ← mul_assoc ϖ⁻¹, inv_mul_cancel₀ (New.uniformizer w).ne_zero, one_mul]]
          exact mul_mem hq' (hM_u' k j)
        have h2 : (E₀r * M_u - !![ϖ⁻¹ * (resLift w (v 0)).val, ϖ⁻¹ * (resLift w (v 1)).val; 0, 0]) i j ∈ New.LocInt w := by
          fin_cases i
          · have he_row : (E₀r * M_u) 0 j = M_u r_idx j := by fin_cases r_idx <;> simp [E₀r, Matrix.mul_apply]
            have hres_j : IsLocalRing.residue (New.LocInt w) (⟨ϖ * M_u r_idx j, hM_u' r_idx j⟩ - resLift w (v j)) = 0 := by
              rw [map_sub, residue_resLift]; exact sub_self _
            have hdiv := New.mem_LocInt.mpr (New.v_uniformizer_inv_mul_le_one_iff.mpr ((residue_locInt_eq_zero_iff w _).mp hres_j))
            have hsub_eq : (E₀r * M_u - !![ϖ⁻¹ * (resLift w (v 0)).val, ϖ⁻¹ * (resLift w (v 1)).val; 0, 0]) 0 j =
                ϖ⁻¹ * (⟨ϖ * M_u r_idx j, hM_u' r_idx j⟩ - resLift w (v j)).val := by
              rw [Matrix.sub_apply, he_row]
              fin_cases j <;> simp [mul_sub, ← mul_assoc] <;> rw [inv_mul_cancel₀ (New.uniformizer w).ne_zero, one_mul]
            change (E₀r * M_u - !![ϖ⁻¹ * (resLift w (v 0)).val, ϖ⁻¹ * (resLift w (v 1)).val; 0, 0]) 0 j ∈ New.LocInt w; rwa [hsub_eq]
          · simp [E₀r, Matrix.mul_apply]; fin_cases j <;> exact zero_mem _
        have heq_mat : (M_q * M_u - !![ϖ⁻¹ * (resLift w (v 0)).val, ϖ⁻¹ * (resLift w (v 1)).val; 0, 0]) i j =
            ∑ k : Fin 2, (M_q - E₀r) i k * M_u k j +
              (E₀r * M_u - !![ϖ⁻¹ * (resLift w (v 0)).val, ϖ⁻¹ * (resLift w (v 1)).val; 0, 0]) i j := by
          simp [Matrix.mul_apply, sub_mul]
        change (M_q * M_u - !![ϖ⁻¹ * (resLift w (v 0)).val, ϖ⁻¹ * (resLift w (v 1)).val; 0, 0]) i j ∈ New.LocInt w
        rw [heq_mat]; exact add_mem (sum_mem fun k _ ↦ h1 k) h2
      · dsimp only [raw_v]; rw [RingHom.map_sub, carayolEvalAtE_singleAdd_ne hw', sub_zero]
        have hz : carayolSingleAdd D d w' (carayolEvalAtE D E w' u') ∈ ℳ := fun w'' ↦ by
          by_cases h'' : w'' = w'
          · rcases h''.symm with rfl; rw [carayolEvalAtE_singleAdd_same]; exact hu'_away w' hw'
          · simp [carayolEvalAtE_singleAdd_ne h'']
        simpa only [RingHom.map_mul, carayolEvalAtE_singleAdd_same] using
          carayolSelfDualAdelicLat_left_mul_order 𝒪 hα_herm hα_unit (Subring.subset_closure (Or.inr ⟨q.1, q.2, rfl⟩)) hz w'
    have hv_mem : v ∈ carayolSplitSubmoduleEquiv w hw_q A := by
      refine (carayol_moritaSectionMap_mul_mem_iff 𝒪 (f := f) α Q b hp hdvd hcop w hβ_w hstar hw_q hw_not_neg φ_v hφ_w A v).mp ?_
      have hu'h : u' * h.val.val ∈ ℳ := by
        rw [show u' * h.val.val = carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c_st : E)) * (u * h.val.val) from mul_assoc _ _ _]
        exact carayolSelfDualAdelicLat_cmMul 𝒪 d α Q b c_st hu_ker
      have hh_mem := carayolHeckeIsogElem_mem_order hp hf hdvd hcop w hw_p hβ_w hstar φ_v hφ_w hφ_st A
      have hterm1 : (carayolDiagEmbE D E (quatMap (algebraMap F E) q.val) * u') * h.val.val ∈ ℳ := by
        rw [mul_assoc]; exact carayolSelfDualAdelicLat_left_mul_order 𝒪 hα_herm hα_unit (Subring.subset_closure (Or.inr ⟨q.1, q.2, rfl⟩)) hu'h
      have hterm2 : (carayolDiagEmbE D E (quatMap (algebraMap F E) q.val) * u' - raw_v) * h.val.val ∈ ℳ := fun w' ↦ by
        rw [RingHom.map_mul]; exact carayolSelfDualLocal_mul_right 𝒪 d α Q b w' (hdiff w') (hh_mem w')
      rw [show raw_v * h.val.val = (carayolDiagEmbE D E (quatMap (algebraMap F E) q.val) * u') * h.val.val -
          (carayolDiagEmbE D E (quatMap (algebraMap F E) q.val) * u' - raw_v) * h.val.val from by rw [sub_mul, sub_sub_cancel]]
      exact sub_mem hterm1 hterm2
    refine ⟨v, hv_mem, ?_⟩
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk (carayolMoritaSectionMapRaw d w φ_v v)
    refine QuotientAddGroup.eq.mpr ?_
    change -((carayolDiagEmbE D E (quatMap (algebraMap F E) q.val) * u') : carayolAdelicAlg D E) + raw_v ∈ ℳ
    rw [show -((carayolDiagEmbE D E (quatMap (algebraMap F E) q.val) * u') : carayolAdelicAlg D E) + raw_v =
        -(carayolDiagEmbE D E (quatMap (algebraMap F E) q.val) * u' - raw_v) from by abel]; exact neg_mem hdiff
  refine ⟨fun a ha w' ↦ ?_, hrow 0 q₁₁ hq₁₁, hrow 1 q₁₂ hq₁₂⟩
  by_cases hw' : w' = w
  · rcases hw'.symm with rfl
    simp only [carayolSelfDualLocal, hw_not_neg, ↓reduceIte, RingHom.map_mul]
    change _ ∈ localCarayolOrder 𝒪 d w; rw [hφ_w, map_mul]; intro i j
    have ha_mat : carayolSplitMatIso d w φ_v (algebraMap (New.LocField w) _ (algebraMap E (New.LocField w) (a : E))) =
        Matrix.diagonal (fun _ ↦ algebraMap E (New.LocField w) (a : E)) := by rw [AlgEquiv.commutes, Matrix.algebraMap_eq_diagonal]; rfl
    change (carayolSplitMatIso d w φ_v (algebraMap (New.LocField w) _ (algebraMap E (New.LocField w) (a : E))) *
      carayolSplitMatIso d w φ_v (carayolEvalAtE D E w u')) i j ∈ New.LocInt w
    rw [ha_mat, Matrix.diagonal_mul]
    have ha_div : algebraMap E (New.LocField w) (a : E) * ϖ⁻¹ ∈ New.LocInt w := by
      rw [New.mem_LocInt, mul_comm, New.v_uniformizer_inv_mul_le_one_iff, New.v_algebraMap_eq_intValuation]
      exact (w.intValuation_lt_one_iff_mem a).mpr ha
    rw [show algebraMap E (New.LocField w) (a : E) * carayolSplitMatIso d w φ_v (carayolEvalAtE D E w u') i j =
        (algebraMap E (New.LocField w) (a : E) * ϖ⁻¹) * (ϖ * carayolSplitMatIso d w φ_v (carayolEvalAtE D E w u') i j) by
      rw [mul_assoc, inv_mul_cancel_left₀ (New.uniformizer w).ne_zero]]
    exact mul_mem ha_div (hM_u' i j)
  · have hz : carayolSingleAdd D d w' (carayolEvalAtE D E w' u') ∈ ℳ := fun w'' ↦ by
      by_cases h'' : w'' = w'
      · rcases h''.symm with rfl; rw [carayolEvalAtE_singleAdd_same]; exact hu'_away w' hw'
      · simp [carayolEvalAtE_singleAdd_ne h'']
    simpa only [RingHom.map_mul, carayolEvalAtE_singleAdd_same] using carayolSelfDualAdelicLat_cmMul 𝒪 d α Q b a hz w'

end MoritaKerHelpers

end Lib.HilbertGalois.Carayol
