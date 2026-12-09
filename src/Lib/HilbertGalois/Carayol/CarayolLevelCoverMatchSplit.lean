module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverPeel
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStab
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStarMat
public import Lib.HilbertGalois.Carayol.CarayolSimilNormOne
public import Lib.HilbertGalois.Interface.QuaternionJL
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux3
import Lib.HilbertGalois.Carayol.CarayolLevelCoverMatchAux
import Lib.HilbertGalois.Carayol.CarayolSimilHeckeDecomp

/-!
# Local Split-Unit & Pro-Iwahori Membership for `CarayolMatchedLevelBundle`

Proves:
1. `carayolCongrLevelStab_mem_d1ToSimil_proIwahori`: `hK₀_iw` at `w₁`.
2. `carayolCongrLevelStab_mem_splitUnitElem`: `hK₀_split` at any good split place `wE`.
3. `carayolExtraLevelStab_K_in_out`: `hK_in` and `hK_out` at any good split place `wE` for
   `𝒦 = carayolProIwahoriLevel w₁ φ₁ K₀`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Matrix Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section LocalMembershipHelpers

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma singleQuatUnit_eval_self {D : QuatAlg F} (v : New.FinPlace F) (x : (D.atFinPlace v)ˣ) :
    (D.evalAt v (D.singleQuatUnit v x)).val = x.val :=
  QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v (x.val.re - 1)) v = x.val.re; simp)
    (by change New.singleAdele v x.val.imI v = x.val.imI; simp)
    (by change New.singleAdele v x.val.imJ v = x.val.imJ; simp)
    (by change New.singleAdele v x.val.imK v = x.val.imK; simp)

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma singleQuatUnit_eval_ne {D : QuatAlg F} {u v : New.FinPlace F} (h : u ≠ v)
    (x : (D.atFinPlace v)ˣ) : (D.evalAt u (D.singleQuatUnit v x)).val = 1 :=
  QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v (x.val.re - 1)) u = 1; simp [New.singleAdele_of_ne h])
    (by change New.singleAdele v x.val.imI u = 0; simp [New.singleAdele_of_ne h])
    (by change New.singleAdele v x.val.imJ u = 0; simp [New.singleAdele_of_ne h])
    (by change New.singleAdele v x.val.imK u = 0; simp [New.singleAdele_of_ne h])

/-- `hK₀_iw`: pro-Iwahori elements of `D^1` at `w₁.below F` lie in `carayolCongrLevelStab`. -/
lemma carayolCongrLevelStab_mem_d1ToSimil_proIwahori {D : QuatAlg F} {𝒪' : D.QuatOrder}
    {K'' : Subgroup D.QuatAdelic} (hK''_le : K'' ≤ D.adelicOrderUnits 𝒪')
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {α : (carayolAlg D (cmCompositum F d))ˣ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {b : ℕ → ℤ}
    (hb : ∀ q ∈ Q, IsCoprime (carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b q : 𝓞 (cmCompositum F d))))
    {N₁ m_b M_bq : ℕ} (hM_bq_pos : 0 < M_bq)
    (hM_bq_kill : ∀ l ∈ carayolAdelicDualLat' 𝒪' d α Q b N₁ m_b,
      M_bq • l ∈ carayolSelfDualAdelicLat 𝒪' d α Q b)
    {W_congr : Finset (New.FinPlace (cmCompositum F d))}
    {m : New.FinPlace (cmCompositum F d) → ℕ}
    {hW_not_neg : ∀ w' ∈ W_congr, w' ∉ carayolSplitNegHalf (F := F) d Q b}
    {w₁ : New.FinPlace (cmCompositum F d)}
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hmax₁ : IsMaximalCompactAt D K'' (w₁.below F) φ₁)
    (hM_bq_w1 : (M_bq : 𝓞 (cmCompositum F d)) ∉ w₁.asIdeal)
    (hw₁_W : w₁ ∉ W_congr) (hsw₁_W : star w₁ ∉ W_congr)
    {M : GL (Fin 2) (New.LocField (w₁.below F))} (hM : M ∈ New.proIwahori) (hdet) :
    carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈
      carayolCongrLevelStab 𝒪' d α Q b N₁ m_b W_congr m hW_not_neg := by
  let E := cmCompositum F d
  let x := Units.map φ₁.symm.toMonoidHom M
  let u := carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) x, hdet⟩
  have hM_int : M ∈ New.localIntGL (Fin 2) (w₁.below F) :=
    New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr ((New.mem_proIwahori.mp hM).1 i j),
      fun i j ↦ New.mem_LocInt.mpr ((New.mem_proIwahori.mp (New.proIwahori.inv_mem hM)).1 i j)⟩
  have hev (g : D.QuatAdelic) (hg : ∀ i j, (φ₁ (D.evalAt (w₁.below F) g).val) i j ∈ New.LocInt (w₁.below F)) :
      carayolEvalAtE D E w₁ (carayolQuatInclAdelic D E g).val ∈ localCarayolOrder 𝒪' d w₁ := by
    refine (carayolSplitMatIso_localOrder_iff hK''_le hmax₁ _).mpr fun i j ↦ ?_
    have h1 : carayolEvalAtE D E w₁ (carayolQuatInclAdelic D E g).val =
        carayolLocalQuatIncl D d w₁ (D.evalAt (w₁.below F) g).val :=
      QuaternionAlgebra.ext (New.adeleMap_apply (algebraMap F E) rfl _)
        (New.adeleMap_apply (algebraMap F E) rfl _) (New.adeleMap_apply (algebraMap F E) rfl _)
        (New.adeleMap_apply (algebraMap F E) rfl _)
    rw [h1, carayolSplitMatIso_localQuatIncl, Matrix.map_apply, New.mem_LocInt]
    obtain ⟨r, -, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap F E) (rfl : w₁.below F = w₁.below F)
    rw [carayolLocFieldIncl, hr]; exact pow_le_one₀ zero_le (New.mem_LocInt.mp (hg i j))
  have hu_w : carayolEvalAtE D E w₁ u.val.val ∈ localCarayolOrder 𝒪' d w₁ :=
    hev _ fun i j ↦ by
      rw [singleQuatUnit_eval_self]
      change (φ₁ (φ₁.symm M.val)) i j ∈ _
      rw [AlgEquiv.apply_symm_apply]; exact (New.mem_intGL.mp hM_int).1 i j
  have hui_w : carayolEvalAtE D E w₁ (u⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪' d w₁ := by
    have hinv_u : (u⁻¹ : carayolSimilAdelic D d).val =
        carayolQuatInclAdelic D E (D.singleQuatUnit (w₁.below F) x)⁻¹ := by
      apply Units.ext; exact (map_inv (carayolQuatInclAdelic D E) _).symm ▸ rfl
    rw [hinv_u]
    exact hev _ fun i j ↦ by
      have hi : (D.evalAt (w₁.below F) (D.singleQuatUnit (w₁.below F) x)⁻¹).val = (x⁻¹ : _).val := by
        rw [map_inv]; exact congrArg (fun z : (D.atFinPlace (w₁.below F))ˣ ↦ z⁻¹.val)
          (Units.ext (singleQuatUnit_eval_self (w₁.below F) x))
      rw [hi]; change (φ₁ (φ₁.symm M⁻¹.val)) i j ∈ _
      rw [AlgEquiv.apply_symm_apply]; exact (New.mem_intGL.mp hM_int).2 i j
  refine carayolCongrLevelStab_mem_of_local_match hQ hb hM_bq_pos hM_bq_kill
    hM_bq_w1 hw₁_W hsw₁_W (carayolD1ToSimil_scale_eq_one d _) hu_w hui_w fun w' hw' hsw' ↦
    ⟨1, (carayolCongrLevelStab _ _ _ _ _ _ _ _ _ _).one_mem, ?_⟩
  have hbel : w'.below F ≠ w₁.below F := fun h ↦ (cmCompositum_places_above_eq_pair h).elim hw' hsw'
  have h1 := singleQuatUnit_eval_ne hbel x
  have h2 : carayolEvalAtE D E w' (carayolQuatInclAdelic D E (D.singleQuatUnit (w₁.below F) x)).val =
      carayolLocalQuatIncl D d w' (D.evalAt (w'.below F) (D.singleQuatUnit (w₁.below F) x)).val :=
    QuaternionAlgebra.ext (New.adeleMap_apply (algebraMap F E) rfl _)
      (New.adeleMap_apply (algebraMap F E) rfl _) (New.adeleMap_apply (algebraMap F E) rfl _)
      (New.adeleMap_apply (algebraMap F E) rfl _)
  change carayolEvalAtE D E w' (carayolQuatInclAdelic D E (D.singleQuatUnit (w₁.below F) x)).val = 1
  rw [h2, h1, map_one]

/-- `hK₀_split`: split-unit elements at any good split place `wE` lie in `carayolCongrLevelStab`. -/
lemma carayolCongrLevelStab_mem_splitUnitElem {D : QuatAlg F} {𝒪' : D.QuatOrder}
    {K'' : Subgroup D.QuatAdelic} (hK''_le : K'' ≤ D.adelicOrderUnits 𝒪')
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {α : (carayolAlg D (cmCompositum F d))ˣ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {b : ℕ → ℤ}
    (hb : ∀ q ∈ Q, IsCoprime (carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b q : 𝓞 (cmCompositum F d))))
    {N₁ m_b M_bq : ℕ} (hM_bq_pos : 0 < M_bq)
    (hM_bq_kill : ∀ l ∈ carayolAdelicDualLat' 𝒪' d α Q b N₁ m_b,
      M_bq • l ∈ carayolSelfDualAdelicLat 𝒪' d α Q b)
    {W_congr : Finset (New.FinPlace (cmCompositum F d))}
    {m : New.FinPlace (cmCompositum F d) → ℕ}
    {hW_not_neg : ∀ w' ∈ W_congr, w' ∉ carayolSplitNegHalf (F := F) d Q b}
    {wE : New.FinPlace (cmCompositum F d)} (hstar : star wE ≠ wE)
    (φ_v : D.atFinPlace (wE.below F) ≃ₐ[New.LocField (wE.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (wE.below F)))
    (hmax_v : IsMaximalCompactAt D K'' (wE.below F) φ_v)
    (hM_bq_w : (M_bq : 𝓞 (cmCompositum F d)) ∉ wE.asIdeal)
    (hw_W : wE ∉ W_congr) (hsw_W : star wE ∉ W_congr)
    {M : GL (Fin 2) (New.LocField (wE.below F))} (hM : M ∈ New.localIntGL (Fin 2) (wE.below F)) :
    carayolSplitUnitElem wE hstar (Units.map φ_v.symm.toMonoidHom M) ∈
      carayolCongrLevelStab 𝒪' d α Q b N₁ m_b W_congr m hW_not_neg := by
  let E := cmCompositum F d
  let x := Units.map φ_v.symm.toMonoidHom M
  let u := carayolSplitUnitElem wE hstar x
  have hfac_ev (w' : New.FinPlace E) (hsw' : w' ≠ star wE) :
      carayolEvalAtE D E w' u.val.val =
        carayolLocalQuatIncl D d w' (D.evalAt (w'.below F) (D.singleQuatUnit (wE.below F) x)).val := by
    have hcm : carayolEvalAtE D E w' (Units.map (carayolCMInclAdelic D E).toMonoidHom
          (carayolSplitCentralFactor wE x)).val = 1 :=
      QuaternionAlgebra.ext (New.locIdele_apply_of_ne hsw' _) (map_zero _) (map_zero _) (map_zero _)
    have hk := congrArg (fun z : carayolAdelicUnits D E ↦ carayolEvalAtE D E w' z.val)
      (carayolSplitUnitElem_eq_cm_mul_quat wE hstar x)
    change carayolEvalAtE D E w' u.val.val = _ at hk
    rw [hk, Units.val_mul, map_mul, hcm, one_mul]
    exact QuaternionAlgebra.ext (New.adeleMap_apply (algebraMap F E) rfl _)
      (New.adeleMap_apply (algebraMap F E) rfl _) (New.adeleMap_apply (algebraMap F E) rfl _)
      (New.adeleMap_apply (algebraMap F E) rfl _)
  have hm1 : carayolSplitMatIso (F := F) (D := D) d wE φ_v (carayolEvalAtE D E wE u.val.val) =
      M.val.map (carayolLocFieldIncl d wE) := by
    rw [hfac_ev wE hstar.symm, singleQuatUnit_eval_self, carayolSplitMatIso_localQuatIncl]
    congr 1; exact AlgEquiv.apply_symm_apply _ _
  have hu_w : carayolEvalAtE D E wE u.val.val ∈ localCarayolOrder 𝒪' d wE :=
    (carayolSplitMatIso_localOrder_iff hK''_le hmax_v _).mpr fun i j ↦ by
      rw [hm1, Matrix.map_apply, New.mem_LocInt]
      obtain ⟨r, -, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap F E) (rfl : wE.below F = wE.below F)
      rw [carayolLocFieldIncl, hr]; exact pow_le_one₀ zero_le (New.mem_LocInt.mp ((New.mem_intGL.mp hM).1 i j))
  have hui_w : carayolEvalAtE D E wE (u⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪' d wE :=
    (carayolSplitMatIso_localOrder_iff hK''_le hmax_v _).mpr fun i j ↦ by
      have hinv : carayolSplitMatIso (F := F) (D := D) d wE φ_v
          (carayolEvalAtE D E wE (u⁻¹ : carayolSimilAdelic D d).val.val) =
          M⁻¹.val.map (carayolLocFieldIncl d wE) := by
        have hm3 : carayolSplitMatIso (F := F) (D := D) d wE φ_v
            (carayolEvalAtE D E wE (u⁻¹ : carayolSimilAdelic D d).val.val) * M.val.map (carayolLocFieldIncl d wE) = 1 := by
          rw [← hm1, ← map_mul, ← map_mul, show (u⁻¹ : carayolSimilAdelic D d).val.val * u.val.val = 1 by simp,
            map_one, map_one]
        have h4 := congrArg (· * M⁻¹.val.map (carayolLocFieldIncl d wE)) hm3
        rw [mul_assoc, show M.val.map (carayolLocFieldIncl d wE) * M⁻¹.val.map (carayolLocFieldIncl d wE) = 1 by
          rw [← Matrix.map_mul, show M.val * M⁻¹.val = 1 by simp]
          ext p q; by_cases hpq : p = q <;> simp [Matrix.one_apply, hpq], mul_one, one_mul] at h4
        exact h4
      rw [hinv, Matrix.map_apply, New.mem_LocInt]
      obtain ⟨r, -, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap F E) (rfl : wE.below F = wE.below F)
      rw [carayolLocFieldIncl, hr]; exact pow_le_one₀ zero_le (New.mem_LocInt.mp ((New.mem_intGL.mp hM).2 i j))
  have hu_rel : u.val.val * carayolStarAdelic u.val.val =
      carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (algebraMap ℚ (New.𝔸f ℚ) 1 * ((1 : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by
    simpa [u, carayolSplitUnitElem] using carayolSplitUnitRaw_mul_star wE hstar x
  have hu_sc : carayolSimilScaleVal u = 1 :=
    rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos u) one_pos
      (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re
        (u.property.choose_spec.choose_spec.2.symm.trans hu_rel)))
  refine carayolCongrLevelStab_mem_of_local_match hQ hb hM_bq_pos hM_bq_kill
    hM_bq_w hw_W hsw_W hu_sc hu_w hui_w fun w' hw' hsw' ↦
    ⟨1, (carayolCongrLevelStab _ _ _ _ _ _ _ _ _ _).one_mem, ?_⟩
  have hbel : w'.below F ≠ wE.below F := fun h ↦ (cmCompositum_places_above_eq_pair h).elim hw' hsw'
  rw [hfac_ev w' hsw', singleQuatUnit_eval_ne hbel x, map_one]; rfl

/-- `hK_in` and `hK_out` for `𝒦 = carayolProIwahoriLevel w₁ φ₁ K₀` at any good split place `wE`. -/
lemma carayolExtraLevelStab_K_in_out {D : QuatAlg F} {𝒪' : D.QuatOrder}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {α : (carayolAlg D (cmCompositum F d))ˣ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {b : ℕ → ℤ}
    (hb : ∀ q ∈ Q, IsCoprime (carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b q : 𝓞 (cmCompositum F d))))
    {N₁ m_b s M_bq : ℕ} {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    (hM_bq_pos : 0 < M_bq)
    (hM_bq_kill : ∀ l ∈ carayolAdelicDualLat' 𝒪' d α Q b N₁ m_b,
      M_bq • l ∈ carayolSelfDualAdelicLat 𝒪' d α Q b)
    {W_congr : Finset (New.FinPlace (cmCompositum F d))}
    {m : New.FinPlace (cmCompositum F d) → ℕ}
    {hW_not_neg : ∀ w' ∈ W_congr, w' ∉ carayolSplitNegHalf (F := F) d Q b}
    {w₁ : New.FinPlace (cmCompositum F d)}
    {φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))}
    (hK_eq : carayolExtraLevelStab 𝒪' d α Q b N₁ m_b s a =
      carayolProIwahoriLevel w₁ φ₁ (carayolCongrLevelStab 𝒪' d α Q b N₁ m_b W_congr m hW_not_neg))
    {wE : New.FinPlace (cmCompositum F d)}
    (hM_bq_w : (M_bq : 𝓞 (cmCompositum F d)) ∉ wE.asIdeal)
    (hw_W : wE ∉ W_congr) (hsw_W : star wE ∉ W_congr)
    (hw_w1 : wE ≠ w₁) (hsw_w1 : star wE ≠ w₁) :
    (∀ u : carayolSimilAdelic D d, carayolSimilScaleVal u = 1 →
      (∀ w' : New.FinPlace (cmCompositum F d), w' ≠ wE → w' ≠ star wE →
        ∃ k₀ ∈ carayolExtraLevelStab 𝒪' d α Q b N₁ m_b s a,
          carayolEvalAtE D (cmCompositum F d) w' u.val.val = carayolEvalAtE D (cmCompositum F d) w' k₀.val.val) →
      carayolEvalAtE D (cmCompositum F d) wE u.val.val ∈ localCarayolOrder 𝒪' d wE →
      carayolEvalAtE D (cmCompositum F d) wE (u⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪' d wE →
      u ∈ carayolExtraLevelStab 𝒪' d α Q b N₁ m_b s a) ∧
    (∀ k ∈ carayolExtraLevelStab 𝒪' d α Q b N₁ m_b s a,
      carayolEvalAtE D (cmCompositum F d) wE k.val.val ∈ localCarayolOrder 𝒪' d wE ∧
      carayolEvalAtE D (cmCompositum F d) wE (k⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪' d wE) := by
  refine ⟨fun u hu_sc h_away hu_w hui_w ↦ ?_, fun k hk ↦
    ⟨(carayolLevelStab_mem_adelicCarayolOrder hQ hb hk.1).1 wE,
     (carayolLevelStab_mem_adelicCarayolOrder hQ hb hk.1).2 wE⟩⟩
  rw [hK_eq]
  have hu_K₀ : u ∈ carayolCongrLevelStab 𝒪' d α Q b N₁ m_b W_congr m hW_not_neg :=
    carayolCongrLevelStab_mem_of_local_match hQ hb hM_bq_pos hM_bq_kill
      hM_bq_w hw_W hsw_W hu_sc hu_w hui_w fun w' hw' hsw' ↦ by
        obtain ⟨k₀, hk₀, heq⟩ := h_away w' hw' hsw'
        rw [hK_eq] at hk₀; exact ⟨k₀, hk₀.1, heq⟩
  obtain ⟨k₁, hk₁, heq₁⟩ := h_away w₁ hw_w1.symm hsw_w1.symm
  rw [hK_eq] at hk₁
  have hmat_eq : carayolLocalMatAt w₁ φ₁ u = carayolLocalMatAt w₁ φ₁ k₁ :=
    Units.ext (congrArg (carayolSplitMatIso (F := F) (D := D) d w₁ φ₁) heq₁)
  refine ⟨hu_K₀, ?_⟩
  show carayolLocalMatAt w₁ φ₁ u ∈ New.proIwahori
  rw [hmat_eq]; exact hk₁.2

end LocalMembershipHelpers

end Lib.HilbertGalois.Carayol
