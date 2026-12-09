module

public import Lib.ClassField.HeckeL.EulerProduct
public import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux5
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux3
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux6
import Lib.HilbertGalois.Carayol.CarayolLevelCoverPeel
import Lib.HilbertGalois.Carayol.CarayolLevelCoverStarMat

/-!
# Carayol Level Cover Peeling: Split-Place Peeling and Sibling Congruence

Provides `peel_at_split_finset` (peeling local `GL₂` units at a finite set of split places inside
`carayolNeatK0`) and `eps_congr_of_sibling` (deducing `ε ≡ 1 mod M_congr` at `star w₁` from a
split sibling pair `w₂, star w₂` above `w₁.below ℚ`).
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Matrix Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section PeelHelpers

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma evalAt_singleQuatUnit_ne_peel (D : QuatAlg F) {u v : New.FinPlace F} (h : u ≠ v)
    (x : (D.atFinPlace v)ˣ) : (D.evalAt u (D.singleQuatUnit v x)).val = 1 :=
  QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v (x.val.re - 1)) u = 1; simp [New.singleAdele_of_ne h])
    (by change New.singleAdele v x.val.imI u = 0; simp [New.singleAdele_of_ne h])
    (by change New.singleAdele v x.val.imJ u = 0; simp [New.singleAdele_of_ne h])
    (by change New.singleAdele v x.val.imK u = 0; simp [New.singleAdele_of_ne h])

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma evalAt_singleQuatUnit_self_peel (D : QuatAlg F) (v : New.FinPlace F)
    (x : (D.atFinPlace v)ˣ) : (D.evalAt v (D.singleQuatUnit v x)).val = x.val :=
  QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v (x.val.re - 1)) v = x.val.re; simp)
    (by change New.singleAdele v x.val.imI v = x.val.imI; simp)
    (by change New.singleAdele v x.val.imJ v = x.val.imJ; simp)
    (by change New.singleAdele v x.val.imK v = x.val.imK; simp)

private lemma peel_at_split_place {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {K : Subgroup D.QuatAdelic} (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    {τ₀ : InfinitePlace F} {wt : QuatWeight F} {f_D : IndefQuatFn D τ₀ wt}
    (hfK : ∀ u ∈ K, ∀ z g, f_D z (g * u) = f_D z g) (hf_ne : f_D ≠ 0)
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (χ_base : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (w₁ : New.FinPlace (cmCompositum F d)) (p_neat : ℕ)
    {w : New.FinPlace (cmCompositum F d)} (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hmax : IsMaximalCompactAt D K (w.below F) φ_v)
    (hp_w : (p_neat : 𝓞 (cmCompositum F d)) ∉ w.asIdeal)
    (hp_sw : (p_neat : 𝓞 (cmCompositum F d)) ∉ (star w).asIdeal)
    (hχ_unr : New.CharUnramifiedAt χ_base (star w))
    (hsw_ne : star w ≠ w₁)
    {k : carayolSimilAdelic D d}
    (hk_ord : carayolEvalAtE D (cmCompositum F d) w k.val.val ∈ localCarayolOrder 𝒪 d w)
    (hki_ord : carayolEvalAtE D (cmCompositum F d) w (k⁻¹ : carayolSimilAdelic D d).val.val ∈
      localCarayolOrder 𝒪 d w) :
    ∃ k_w : carayolSimilAdelic D d,
      k_w ∈ carayolNeatK0 𝒪 K ω_D χ_base w₁ p_neat ∧
      carayolEvalAtE D (cmCompositum F d) w (k_w⁻¹ * k).val.val = 1 ∧
      ∀ w' : New.FinPlace (cmCompositum F d), w' ≠ w → w' ≠ star w →
        carayolEvalAtE D (cmCompositum F d) w' (k_w⁻¹ * k).val.val =
          carayolEvalAtE D (cmCompositum F d) w' k.val.val := by
  let E := cmCompositum F d
  let M_loc : GL (Fin 2) (New.LocField w) := carayolLocalMatAt w φ_v k
  have hM_int : M_loc ∈ New.localIntGL (Fin 2) w := New.mem_intGL.mpr
    ⟨(carayolSplitMatIso_localOrder_iff hK_le hmax _).mp hk_ord,
     (carayolSplitMatIso_localOrder_iff hK_le hmax _).mp hki_ord⟩
  obtain ⟨M₀, hM₀_mem, hA₀_map⟩ := lift_localIntGL_to_below w hstar hM_int
  let x₀ := Units.map φ_v.symm.toMonoidHom M₀
  let k_w := carayolSplitUnitElem w hstar x₀
  have hkw_mem : k_w ∈ carayolNeatK0 𝒪 K ω_D χ_base w₁ p_neat :=
    mem_carayolNeatK0_of_splitUnitElem hK_le hfK hf_ne hω χ_base w₁ p_neat hstar φ_v hmax
      hp_w hp_sw hχ_unr hsw_ne hM₀_mem
  have hfac_ev (w' : New.FinPlace E) (hsw' : w' ≠ star w) :
      carayolEvalAtE D E w' k_w.val.val =
        carayolLocalQuatIncl D d w' (D.evalAt (w'.below F) (D.singleQuatUnit (w.below F) x₀)).val := by
    have hcm : carayolEvalAtE D E w' (Units.map (carayolCMInclAdelic D E).toMonoidHom
          (carayolSplitCentralFactor w x₀)).val = 1 :=
      QuaternionAlgebra.ext (New.locIdele_apply_of_ne hsw' _) (map_zero _) (map_zero _) (map_zero _)
    have hk := congrArg (fun u : carayolAdelicUnits D E ↦ carayolEvalAtE D E w' u.val)
      (carayolSplitUnitElem_eq_cm_mul_quat w hstar x₀)
    change carayolEvalAtE D E w' k_w.val.val = _ at hk
    rw [hk, Units.val_mul, map_mul, hcm, one_mul]
    exact QuaternionAlgebra.ext (New.adeleMap_apply (algebraMap F E) rfl _)
      (New.adeleMap_apply (algebraMap F E) rfl _) (New.adeleMap_apply (algebraMap F E) rfl _)
      (New.adeleMap_apply (algebraMap F E) rfl _)
  have hkw_self : carayolEvalAtE D E w k_w.val.val = carayolEvalAtE D E w k.val.val := by
    apply (carayolSplitMatIso (F := F) (D := D) d w φ_v).injective
    rw [hfac_ev w hstar.symm, evalAt_singleQuatUnit_self_peel, carayolSplitMatIso_localQuatIncl]
    change (φ_v (φ_v.symm M₀.val)).map (carayolLocFieldIncl d w) = _
    rw [φ_v.apply_symm_apply]; exact hA₀_map
  refine ⟨k_w, hkw_mem, ?_, fun w' hw' hsw' ↦ ?_⟩
  · have hm : (k_w⁻¹ : carayolSimilAdelic D d).val.val * k_w.val.val = 1 := by simp
    change carayolEvalAtE D E w ((k_w⁻¹ : carayolSimilAdelic D d).val.val * k.val.val) = 1
    rw [map_mul, ← hkw_self, ← map_mul, hm, map_one]
  · have hbel : w'.below F ≠ w.below F := fun hb ↦ (cmCompositum_places_above_eq_pair hb).elim hw' hsw'
    have hkw_one : carayolEvalAtE D E w' k_w.val.val = 1 := by
      rw [hfac_ev w' hsw', evalAt_singleQuatUnit_ne_peel D hbel, map_one]
    have hkwi : carayolEvalAtE D E w' (k_w⁻¹ : carayolSimilAdelic D d).val.val = 1 := by
      have hm := congrArg (carayolEvalAtE D E w') (show (k_w⁻¹ : carayolSimilAdelic D d).val.val * k_w.val.val = 1 by simp)
      rw [map_mul, map_one, hkw_one, mul_one] at hm; exact hm
    change carayolEvalAtE D E w' ((k_w⁻¹ : carayolSimilAdelic D d).val.val * k.val.val) = _
    rw [map_mul, hkwi, one_mul]

lemma peel_at_split_finset {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {K : Subgroup D.QuatAdelic} (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    {τ₀ : InfinitePlace F} {wt : QuatWeight F} {f_D : IndefQuatFn D τ₀ wt}
    (hfK : ∀ u ∈ K, ∀ z g, f_D z (g * u) = f_D z g) (hf_ne : f_D ≠ 0)
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (χ_base : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (w₁ : New.FinPlace (cmCompositum F d)) (p_neat : ℕ)
    (S_peel : Finset (New.FinPlace (cmCompositum F d)))
    (hS : ∀ w ∈ S_peel, star w ≠ w ∧ star w ∉ S_peel ∧
      (p_neat : 𝓞 (cmCompositum F d)) ∉ w.asIdeal ∧ (p_neat : 𝓞 (cmCompositum F d)) ∉ (star w).asIdeal ∧
      New.CharUnramifiedAt χ_base (star w) ∧ star w ≠ w₁ ∧
      ∃ φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
        Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)), IsMaximalCompactAt D K (w.below F) φ_v)
    {k : carayolSimilAdelic D d}
    (hk_ord : k.val.val ∈ adelicCarayolOrder 𝒪 d)
    (hki_ord : (k⁻¹ : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d) :
    ∃ k_p : carayolSimilAdelic D d,
      k_p ∈ carayolNeatK0 𝒪 K ω_D χ_base w₁ p_neat ∧
      (∀ w ∈ S_peel, carayolEvalAtE D (cmCompositum F d) w (k_p⁻¹ * k).val.val = 1) ∧
      (∀ w' : New.FinPlace (cmCompositum F d), w' ∉ S_peel → star w' ∉ S_peel →
        carayolEvalAtE D (cmCompositum F d) w' (k_p⁻¹ * k).val.val =
          carayolEvalAtE D (cmCompositum F d) w' k.val.val) := by
  induction S_peel using Finset.induction_on generalizing k with
  | empty => exact ⟨1, Subgroup.one_mem _, fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ _ _ ↦ by simp⟩
  | @insert w S hw_not ih =>
    obtain ⟨hstar, hsw_not, hpw, hpsw, hχw, hsw1, φ_v, hmax⟩ := hS w (Finset.mem_insert_self w S)
    obtain ⟨k_w, hkw_mem, hkw_self, hkw_off⟩ := peel_at_split_place hK_le hfK hf_ne hω χ_base w₁
      p_neat hstar φ_v hmax hpw hpsw hχw hsw1 (hk_ord w) (hki_ord w)
    have hrem_ord : (k_w⁻¹ * k).val.val ∈ adelicCarayolOrder 𝒪 d :=
      (adelicCarayolOrder 𝒪 d).mul_mem hkw_mem.2.2.1 hk_ord
    have hremi_ord : ((k_w⁻¹ * k)⁻¹ : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d := by
      have h1 : ((k_w⁻¹ * k)⁻¹ : carayolSimilAdelic D d).val.val = (k⁻¹ : _).val.val * k_w.val.val := by
        simp [_root_.mul_inv_rev]
      rw [h1]; exact (adelicCarayolOrder 𝒪 d).mul_mem hki_ord hkw_mem.2.1
    have hS' : ∀ u ∈ S, star u ≠ u ∧ star u ∉ S ∧
        (p_neat : 𝓞 (cmCompositum F d)) ∉ u.asIdeal ∧ (p_neat : 𝓞 (cmCompositum F d)) ∉ (star u).asIdeal ∧
        New.CharUnramifiedAt χ_base (star u) ∧ star u ≠ w₁ ∧
        ∃ φ_u : D.atFinPlace (u.below F) ≃ₐ[New.LocField (u.below F)]
          Matrix (Fin 2) (Fin 2) (New.LocField (u.below F)), IsMaximalCompactAt D K (u.below F) φ_u :=
      fun u hu ↦
        let ⟨a, b, c, e, f, g, h⟩ := hS u (Finset.mem_insert_of_mem hu)
        ⟨a, fun hm ↦ b (Finset.mem_insert_of_mem hm), c, e, f, g, h⟩
    obtain ⟨k_S, hkS_mem, hkS_on, hkS_off⟩ := ih hS' hrem_ord hremi_ord
    refine ⟨k_w * k_S, (carayolNeatK0 𝒪 K ω_D χ_base w₁ p_neat).mul_mem hkw_mem hkS_mem, fun u hu ↦ ?_,
      fun w' hw' hsw' ↦ ?_⟩
    · have hmul : (k_w * k_S)⁻¹ * k = k_S⁻¹ * (k_w⁻¹ * k) := by group
      rw [hmul]
      rcases Finset.mem_insert.mp hu with rfl | huS
      · have hsw_notS : star u ∉ S := fun h ↦ hsw_not (Finset.mem_insert_of_mem h)
        rw [hkS_off u hw_not hsw_notS, hkw_self]
      · exact hkS_on u huS
    · have hmul : (k_w * k_S)⁻¹ * k = k_S⁻¹ * (k_w⁻¹ * k) := by group
      rw [hmul, hkS_off w' (fun h ↦ hw' (Finset.mem_insert_of_mem h)) (fun h ↦ hsw' (Finset.mem_insert_of_mem h)),
        hkw_off w' (fun h ↦ hw' (h ▸ Finset.mem_insert_self w S))
          (fun h ↦ hsw' (by rw [h, star_star]; exact Finset.mem_insert_self w S))]

lemma eps_congr_of_sibling {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {K : Subgroup D.QuatAdelic} (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {w₁ w₂ : New.FinPlace (cmCompositum F d)} (hw₂_below : w₂.below ℚ = w₁.below ℚ)
    (φ₂ : D.atFinPlace (w₂.below F) ≃ₐ[New.LocField (w₂.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₂.below F)))
    (hmax₂ : IsMaximalCompactAt D K (w₂.below F) φ₂)
    {M_congr : ℕ} (hM_pos : 0 < M_congr) (hM_w2 : Valued.v (M_congr : New.LocField w₂) < 1)
    {k : carayolSimilAdelic D d} {ε : (New.Ô ℚ)ˣ}
    (hε_eq : k.val.val * carayolStarAdelic k.val.val =
      carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ (cmCompositum F d) (ε.val : New.𝔸f ℚ)))
    (hk₂ : ∃ y ∈ localCarayolOrder 𝒪 d w₂,
      carayolEvalAtE D (cmCompositum F d) w₂ k.val.val - 1 = (M_congr : New.LocField w₂) • y)
    (hks₂ : ∃ y ∈ localCarayolOrder 𝒪 d (star w₂),
      carayolEvalAtE D (cmCompositum F d) (star w₂) k.val.val - 1 = (M_congr : New.LocField (star w₂)) • y) :
    (New.evalAt (star w₁) (New.finAdeleIncl ℚ (cmCompositum F d) (ε.val : New.𝔸f ℚ)) - 1) /
      (M_congr : New.LocField (star w₁)) ∈ New.LocInt (star w₁) := by
  let E := cmCompositum F d
  obtain ⟨y₂, hy₂, hky₂⟩ := hk₂
  obtain ⟨y₂', hy₂', hky₂'⟩ := hks₂
  let φ₂' := star_place_below_eq w₂ ▸ φ₂
  let M₂ := carayolSplitMatIso (F := F) (D := D) d w₂ φ₂ (carayolEvalAtE D E w₂ k.val.val)
  let N₂ := (carayolSplitMatIso (F := F) (D := D) d (star w₂) φ₂'
    (carayolEvalAtE D E (star w₂) k.val.val)).map (New.conjLoc (star_star w₂))
  let ε_w₂ : New.LocField w₂ := New.evalAt w₂ (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ))
  have hM_ne : (M_congr : New.LocField w₂) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hM₂_sub (i j) : ((M₂ - 1) i j) / (M_congr : New.LocField w₂) ∈ New.LocInt w₂ := by
    have h1 : M₂ - 1 = (M_congr : New.LocField w₂) • carayolSplitMatIso (F := F) (D := D) d w₂ φ₂ y₂ := by
      rw [← map_one (carayolSplitMatIso (F := F) (D := D) d w₂ φ₂), ← map_sub, hky₂, map_smul]
    rw [h1, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hM_ne]
    exact (carayolSplitMatIso_localOrder_iff hK_le hmax₂ y₂).mp hy₂ i j
  have hN₂_sub (i j) : ((N₂ - 1) i j) / (M_congr : New.LocField w₂) ∈ New.LocInt w₂ := by
    have hmax₂' : IsMaximalCompactAt D K ((star w₂).below F) φ₂' := by
      have hc : ∀ {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂)
          {φ : D.atFinPlace u₂ ≃ₐ[New.LocField u₂] Matrix (Fin 2) (Fin 2) (New.LocField u₂)},
          IsMaximalCompactAt D K u₂ φ → IsMaximalCompactAt D K u₁ (h ▸ φ) := by rintro _ _ rfl _ h; exact h
      exact hc (star_place_below_eq w₂) hmax₂
    have hord := (carayolSplitMatIso_localOrder_iff hK_le hmax₂' y₂').mp hy₂' i j
    have h1 : N₂ - 1 = (M_congr : New.LocField w₂) •
        (carayolSplitMatIso (F := F) (D := D) d (star w₂) φ₂' y₂').map (New.conjLoc (star_star w₂)) := by
      have hm1 : carayolSplitMatIso (F := F) (D := D) d (star w₂) φ₂'
          (carayolEvalAtE D E (star w₂) k.val.val) - 1 =
          (M_congr : New.LocField (star w₂)) • carayolSplitMatIso (F := F) (D := D) d (star w₂) φ₂' y₂' := by
        rw [← map_one (carayolSplitMatIso (F := F) (D := D) d (star w₂) φ₂'), ← map_sub, hky₂', map_smul]
      apply Matrix.ext; intro p q; rw [Matrix.sub_apply]
      change New.conjLoc (star_star w₂) _ - (1 : Matrix (Fin 2) (Fin 2) _) p q = _
      rw [← show New.conjLoc (star_star w₂) ((1 : Matrix (Fin 2) (Fin 2) _) p q) =
          (1 : Matrix (Fin 2) (Fin 2) _) p q from by fin_cases p <;> fin_cases q <;> simp, ← map_sub]
      change New.conjLoc (star_star w₂) ((carayolSplitMatIso d (star w₂) φ₂'
        (carayolEvalAtE D E (star w₂) k.val.val) - 1) p q) = _
      rw [hm1, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast]; rfl
    rw [h1, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hM_ne, Matrix.map_apply,
      New.mem_LocInt, New.v_conjLoc]
    exact New.mem_LocInt.mp hord
  have hrel₂ : M₂.det • N₂ = ε_w₂ • M₂ := carayolSimil_mat_star_rel d w₂ φ₂ hε_eq
  let O := (New.LocInt w₂).toSubring
  have hmem (z : New.LocField w₂) (hz : z / (M_congr : New.LocField w₂) ∈ O) : z ∈ O := by
    rw [show z = (M_congr : New.LocField w₂) * (z / M_congr) by field_simp [hM_ne]]
    exact O.mul_mem (New.mem_LocInt.mpr hM_w2.le) hz
  have hM_int' (i j) : M₂ i j ∈ O := by
    by_cases hij : i = j
    · subst hij; rw [show M₂ i i = 1 + (M₂ i i - 1) by ring]
      exact O.add_mem O.one_mem (hmem _ (by simpa [O] using hM₂_sub i i))
    · exact hmem _ (by simpa [O, Matrix.one_apply_ne hij] using hM₂_sub i j)
  have hN00_int : N₂ 0 0 ∈ O := by
    rw [show N₂ 0 0 = 1 + (N₂ 0 0 - 1) by ring]
    exact O.add_mem O.one_mem (hmem _ (by simpa [O] using hN₂_sub 0 0))
  have hM00_v1 : Valued.v (M₂ 0 0) = 1 := by
    have hlt : Valued.v (M₂ 0 0 - 1) < 1 := by
      rw [show M₂ 0 0 - 1 = (M_congr : New.LocField w₂) * ((M₂ 0 0 - 1) / M_congr) by field_simp [hM_ne], map_mul]
      exact mul_lt_one_of_lt_of_le hM_w2 (New.mem_LocInt.mp (hM₂_sub 0 0))
    refine le_antisymm (New.mem_LocInt.mp (hM_int' 0 0)) (not_lt.mp fun hlt2 ↦ ?_)
    have h1 : Valued.v (1 : New.LocField w₂) < 1 := by
      rw [show (1 : New.LocField w₂) = M₂ 0 0 - (M₂ 0 0 - 1) by ring]; exact Valued.v.map_sub_lt hlt2 hlt
    rw [map_one] at h1; exact lt_irrefl _ h1
  have hdiv_w2 : (ε_w₂ - 1) / (M_congr : New.LocField w₂) ∈ New.LocInt w₂ := by
    have hdet_div : (M₂.det - 1) / (M_congr : New.LocField w₂) ∈ O := by
      have hd : (M₂.det - 1) / (M_congr : New.LocField w₂) =
          ((M₂ - 1) 0 0 / M_congr) * M₂ 1 1 + ((M₂ - 1) 1 1 / M_congr) -
            M₂ 0 1 * ((M₂ - 1) 1 0 / M_congr) := by
        rw [Matrix.det_fin_two]; simp; field_simp [hM_ne]; ring
      rw [hd]; exact O.sub_mem (O.add_mem (O.mul_mem (hM₂_sub 0 0) (hM_int' 1 1)) (hM₂_sub 1 1))
        (O.mul_mem (hM_int' 0 1) (hM₂_sub 1 0))
    have h00 : M₂.det * N₂ 0 0 = ε_w₂ * M₂ 0 0 := congrFun (congrFun hrel₂ 0) 0
    have hprod_div : ((ε_w₂ - 1) / (M_congr : New.LocField w₂)) * M₂ 0 0 ∈ O := by
      have hd : ((ε_w₂ - 1) / (M_congr : New.LocField w₂)) * M₂ 0 0 =
          ((M₂.det - 1) / M_congr) * N₂ 0 0 + ((N₂ - 1) 0 0 / M_congr) - ((M₂ - 1) 0 0 / M_congr) := by
        have hN0 : (N₂ - 1) 0 0 = N₂ 0 0 - 1 := by simp
        have hM0 : (M₂ - 1) 0 0 = M₂ 0 0 - 1 := by simp
        rw [hN0, hM0]; field_simp [hM_ne]; linear_combination -h00
      rw [hd]; exact O.sub_mem (O.add_mem (O.mul_mem hdet_div hN00_int) (hN₂_sub 0 0)) (hM₂_sub 0 0)
    have hv := New.mem_LocInt.mp hprod_div; rw [map_mul, hM00_v1, mul_one] at hv; exact New.mem_LocInt.mpr hv
  have hdiv_Q : ((ε.val : New.𝔸f ℚ) (w₁.below ℚ) - 1) / (M_congr : New.LocField (w₁.below ℚ)) ∈
      New.LocInt (w₁.below ℚ) := by
    have h2 : (ε_w₂ - 1) / (M_congr : New.LocField w₂) =
        New.locMap (algebraMap ℚ E) rfl
          (((ε.val : New.𝔸f ℚ) (w₂.below ℚ) - 1) / (M_congr : New.LocField (w₂.below ℚ))) := by
      rw [map_div₀, map_sub, map_one, map_natCast]
      exact congrArg (fun z ↦ (z - 1) / (M_congr : New.LocField w₂)) (New.adeleMap_apply (algebraMap ℚ E) rfl _)
    rw [h2, New.mem_LocInt] at hdiv_w2
    obtain ⟨r, hr0, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap ℚ E) (rfl : w₂.below ℚ = w₂.below ℚ)
    rw [hr] at hdiv_w2
    have hle : Valued.v (((ε.val : New.𝔸f ℚ) (w₂.below ℚ) - 1) / (M_congr : New.LocField (w₂.below ℚ))) ≤ 1 :=
      by_contra fun hgt ↦ (one_lt_pow₀ (not_le.mp hgt) hr0).not_ge hdiv_w2
    have hcast : ∀ {u₁ u₂ : New.FinPlace ℚ} (h : u₁ = u₂),
        Valued.v (((ε.val : New.𝔸f ℚ) u₁ - 1) / (M_congr : New.LocField u₁)) ≤ 1 →
        Valued.v (((ε.val : New.𝔸f ℚ) u₂ - 1) / (M_congr : New.LocField u₂)) ≤ 1 := by rintro _ _ rfl h; exact h
    exact New.mem_LocInt.mpr (hcast hw₂_below hle)
  have hsw₁_Q : (star w₁).below ℚ = w₁.below ℚ := by
    ext x; change algebraMap (𝓞 ℚ) (𝓞 E) x ∈ (star w₁).asIdeal ↔ algebraMap (𝓞 ℚ) (𝓞 E) x ∈ w₁.asIdeal
    have hst_q : star (algebraMap (𝓞 ℚ) (𝓞 E) x) = algebraMap (𝓞 ℚ) (𝓞 E) x := by
      apply Subtype.ext
      change starRingEnd E (algebraMap ℚ E x.val) = algebraMap ℚ E x.val
      rw [show algebraMap ℚ E x.val = (x.val : E) from rfl, map_ratCast]
    rw [New.mem_star_place, hst_q]
  have hmap : (New.evalAt (star w₁) (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) - 1) /
      (M_congr : New.LocField (star w₁)) =
      New.locMap (algebraMap ℚ E) hsw₁_Q
        (((ε.val : New.𝔸f ℚ) (w₁.below ℚ) - 1) / (M_congr : New.LocField (w₁.below ℚ))) := by
    rw [map_div₀, map_sub, map_one, map_natCast]
    exact congrArg (fun z ↦ (z - 1) / (M_congr : New.LocField (star w₁)))
      (New.adeleMap_apply (algebraMap ℚ E) hsw₁_Q _)
  rw [hmap, New.mem_LocInt]
  obtain ⟨r, -, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap ℚ E) hsw₁_Q
  rw [hr]; exact pow_le_one₀ zero_le (New.mem_LocInt.mp hdiv_Q)

end PeelHelpers

end Lib.HilbertGalois.Carayol
