module

public import Lib.ClassField.HeckeL.EulerProduct
public import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux5
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux6
import Lib.HilbertGalois.Carayol.CarayolLevelCoverPeel

/-!
# Carayol Level Cover Peeling: Central Unit on `carayolSplitNegHalf`

Constructs `exists_carayolSplitCentralUnit_mem_neatK0`: a purely central unit `u_Q ∈ carayolNeatK0`
matching a given `ε : (New.Ô ℚ)ˣ` on `carayolSplitNegHalf d Q b` and equal to `1` elsewhere.
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Matrix Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section PeelCentralUnit

/-- Purely central unit `u_Q ∈ carayolNeatK0` matching `ε` on `carayolSplitNegHalf d Q b` and `1` elsewhere. -/
lemma exists_carayolSplitCentralUnit_mem_neatK0 {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {K : Subgroup D.QuatAdelic} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ} {χ_base : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    {w₁ : New.FinPlace (cmCompositum F d)} {p_neat : ℕ}
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {b : ℕ → ℤ}
    (hb : ∀ q ∈ Q, ((q : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b q : 𝓞 (cmCompositum F d)))) ∧
      IsCoprime (carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d)))
        (star (carayolHalfInt F d) - (b q : 𝓞 (cmCompositum F d))))
    (hp_Q : ∀ q ∈ Q, p_neat ≠ q)
    (hp_prime : p_neat.Prime)
    (hw₁_not_neg : w₁ ∉ carayolSplitNegHalf (F := F) d Q b)
    (hχ_neg : ∀ w ∈ carayolSplitNegHalf (F := F) d Q b, New.CharUnramifiedAt χ_base w)
    (ε : (New.Ô ℚ)ˣ) :
    ∃ u_Q : carayolSimilAdelic D d,
      u_Q ∈ carayolNeatK0 𝒪 K ω_D χ_base w₁ p_neat ∧
      (∀ w : New.FinPlace (cmCompositum F d), w ∈ carayolSplitNegHalf (F := F) d Q b →
        carayolEvalAtE D (cmCompositum F d) w u_Q.val.val =
          carayolEvalAtE D (cmCompositum F d) w
            (carayolCMInclAdelic D (cmCompositum F d)
              (New.finAdeleIncl ℚ (cmCompositum F d) (ε.val : New.𝔸f ℚ)))) ∧
      (∀ w : New.FinPlace (cmCompositum F d), w ∉ carayolSplitNegHalf (F := F) d Q b →
        carayolEvalAtE D (cmCompositum F d) w u_Q.val.val = 1) := by
  let E := cmCompositum F d
  have hS_fin : (carayolSplitNegHalf (F := F) d Q b).Finite := by
    refine Set.Finite.subset (Q.finite_toSet.biUnion fun q hq ↦ by
      have : NeZero q := ⟨(hQ q hq).ne_zero⟩
      exact New.finite_natCast_mem (K := E) q) ?_
    rintro w ⟨q, hq, hqw, -⟩; exact Set.mem_biUnion hq hqw
  let S_neg : Finset (New.FinPlace E) := hS_fin.toFinset
  have hmem_S (w : New.FinPlace E) : w ∈ S_neg ↔ w ∈ carayolSplitNegHalf (F := F) d Q b :=
    hS_fin.mem_toFinset
  let εE : (New.𝔸f E)ˣ := Units.map (New.finAdeleIncl ℚ E).toMonoidHom
    (Units.map (New.Ô ℚ).subtype.toMonoidHom ε)
  let epsAt (w : New.FinPlace E) : (New.LocField w)ˣ := Units.map (New.evalAt w).toMonoidHom εE
  have hepsAt_v (w : New.FinPlace E) : Valued.v (epsAt w).val = 1 := by
    change Valued.v (New.evalAt w (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ))) = 1
    rw [New.evalAt_apply, New.adeleMap_apply (algebraMap ℚ E) rfl]
    obtain ⟨r, -, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap ℚ E) (rfl : w.below ℚ = w.below ℚ)
    rw [hr]
    have hv1 : Valued.v ((ε.val : New.𝔸f ℚ) (w.below ℚ)) = 1 := by
      have hle : Valued.v ((ε.val : New.𝔸f ℚ) (w.below ℚ)) ≤ 1 := New.mem_Ô.mp ε.val.2 _
      have hge : Valued.v (((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) (w.below ℚ)) ≤ 1 :=
        New.mem_Ô.mp (ε⁻¹ : (New.Ô ℚ)ˣ).val.2 _
      have hmul : ((ε.val : New.𝔸f ℚ) (w.below ℚ)) * (((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) (w.below ℚ)) = 1 := by
        have h1 : (ε.val : New.𝔸f ℚ) * ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) = 1 := by
          exact_mod_cast (show (ε * ε⁻¹ : (New.Ô ℚ)ˣ).val.val = 1 by simp)
        simpa using congrArg (fun a : New.𝔸f ℚ ↦ a (w.below ℚ)) h1
      refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
      have hlt1 : Valued.v (1 : New.LocField (w.below ℚ)) < 1 := by
        rw [← hmul, map_mul]; exact mul_lt_one_of_lt_of_le hlt hge
      rw [map_one] at hlt1; exact lt_irrefl _ hlt1
    rw [hv1, one_pow]
  let e_Q : (New.𝔸f E)ˣ := ∏ w ∈ S_neg, New.locIdele w (epsAt w)
  have he_Q_val (w' : New.FinPlace E) :
      e_Q.val w' = if w' ∈ S_neg then (epsAt w').val else 1 := by
    have hprod : e_Q.val w' = ∏ w ∈ S_neg, (New.locIdele w (epsAt w)).val w' := by
      change (Units.coeHom (New.LocField w')) (Units.map (New.evalAt w').toMonoidHom e_Q) = _
      rw [map_prod, map_prod]; rfl
    rw [hprod]
    by_cases hw' : w' ∈ S_neg
    · simp only [hw', ↓reduceIte]
      rw [Finset.prod_eq_single w' (fun w _ hne ↦ New.locIdele_apply_of_ne hne.symm _)
        (fun h ↦ absurd hw' h), New.locIdele_apply_self]
    · simp only [hw', ↓reduceIte]
      exact Finset.prod_eq_one fun w hw ↦ New.locIdele_apply_of_ne (by rintro rfl; exact hw' hw) _
  have he_Q_off : e_Q ∈ New.idelesUnitOff ∅ := New.mem_idelesUnitOff.mpr fun w' _ ↦ by
    rw [he_Q_val]; split_ifs with h
    · exact hepsAt_v w'
    · exact map_one _
  have he_Q_χ : χ_base e_Q = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one fun w hw ↦ hχ_neg w ((hmem_S w).mp hw) (epsAt w) (hepsAt_v w)
  let S_Q : Finset (New.FinPlace ℚ) := Q.biUnion fun q ↦
    if hq : q ∈ Q then
      have : NeZero q := ⟨(hQ q hq).ne_zero⟩
      (New.finite_natCast_mem (K := ℚ) q).toFinset
    else ∅
  have hmem_SQ (v : New.FinPlace ℚ) : v ∈ S_Q ↔ ∃ q ∈ Q, (q : 𝓞 ℚ) ∈ v.asIdeal := by
    simp only [S_Q, Finset.mem_biUnion]
    refine ⟨fun ⟨q, hq, hv⟩ ↦ ⟨q, hq, ?_⟩, fun ⟨q, hq, hv⟩ ↦ ⟨q, hq, ?_⟩⟩
    · have : NeZero q := ⟨(hQ q hq).ne_zero⟩
      simp only [hq, ↓reduceDIte] at hv; exact (New.finite_natCast_mem (K := ℚ) q).mem_toFinset.mp hv
    · have : NeZero q := ⟨(hQ q hq).ne_zero⟩
      simp only [hq, ↓reduceDIte]; exact (New.finite_natCast_mem (K := ℚ) q).mem_toFinset.mpr hv
  let ε_Q_raw : (New.𝔸f ℚ)ˣ := ∏ v ∈ S_Q, New.locIdele v (Units.map (New.evalAt v).toMonoidHom
    (Units.map (New.Ô ℚ).subtype.toMonoidHom ε))
  have hε_Q_val (v : New.FinPlace ℚ) :
      ε_Q_raw.val v = if v ∈ S_Q then (ε.val : New.𝔸f ℚ) v else 1 := by
    have hprod : ε_Q_raw.val v = ∏ u ∈ S_Q,
        (New.locIdele u (Units.map (New.evalAt u).toMonoidHom (Units.map (New.Ô ℚ).subtype.toMonoidHom ε))).val v := by
      change (Units.coeHom (New.LocField v)) (Units.map (New.evalAt v).toMonoidHom ε_Q_raw) = _
      rw [map_prod, map_prod]; rfl
    rw [hprod]
    by_cases hv : v ∈ S_Q
    · simp only [hv, ↓reduceIte]
      rw [Finset.prod_eq_single v (fun u _ hne ↦ New.locIdele_apply_of_ne hne.symm _)
        (fun h ↦ absurd hv h), New.locIdele_apply_self]; rfl
    · simp only [hv, ↓reduceIte]
      exact Finset.prod_eq_one fun u hu ↦ New.locIdele_apply_of_ne (by rintro rfl; exact hv hu) _
  have hε_Q_O : ε_Q_raw.val ∈ New.Ô ℚ ∧ ε_Q_raw⁻¹.val ∈ New.Ô ℚ := by
    refine ⟨New.mem_Ô.mpr fun v ↦ ?_, New.mem_Ô.mpr fun v ↦ ?_⟩
    · rw [hε_Q_val]; split_ifs
      · exact New.mem_Ô.mp ε.val.2 v
      · simp
    · have hinv : ε_Q_raw⁻¹.val v = (ε_Q_raw.val v)⁻¹ := by
        have h1 : ε_Q_raw⁻¹.val v * ε_Q_raw.val v = 1 :=
          congrArg (fun a : New.𝔸f ℚ ↦ a v) ε_Q_raw.inv_val
        exact eq_inv_of_mul_eq_one_left h1
      rw [hinv, hε_Q_val]; split_ifs
      · have h2 : ((ε.val : New.𝔸f ℚ) v)⁻¹ = ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) v := by
          have h1 : ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) v * (ε.val : New.𝔸f ℚ) v = 1 := by
            have h0 : ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) * (ε.val : New.𝔸f ℚ) = 1 := by
              exact_mod_cast (show (ε⁻¹ * ε : (New.Ô ℚ)ˣ).val.val = 1 by simp)
            exact congrArg (fun a : New.𝔸f ℚ ↦ a v) h0
          exact (eq_inv_of_mul_eq_one_left h1).symm
        rw [h2]; exact New.mem_Ô.mp (ε⁻¹ : (New.Ô ℚ)ˣ).val.2 v
      · simp
  let ε_Q : (New.Ô ℚ)ˣ := ⟨⟨ε_Q_raw.val, hε_Q_O.1⟩, ⟨ε_Q_raw⁻¹.val, hε_Q_O.2⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩
  let u_raw : carayolAdelicUnits D E := Units.map (carayolCMInclAdelic D E).toMonoidHom e_Q
  have h_u_rel : u_raw.val * carayolStarAdelic u_raw.val =
      carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (algebraMap ℚ (New.𝔸f ℚ) 1 * (ε_Q.val : New.𝔸f ℚ))) := by
    refine carayolAdelicAlg_ext fun w ↦ ?_
    have hst : (star e_Q.val) w = New.conjLoc (star_star w) (e_Q.val (star w)) :=
      (New.star_eq_adeleMap e_Q.val).symm ▸
        New.adeleMap_apply (starRingEnd E) (star_eq_iff_star_eq.mp (star_star w)) e_Q.val
    have hconj_eps (w' : New.FinPlace E) :
        New.conjLoc (star_star w') (epsAt (star w')).val = (epsAt w').val := by
      have h1 : star (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) =
          New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ) := by
        rw [New.star_eq_adeleMap, New.finAdeleIncl, New.adeleMap_adeleMap,
          Subsingleton.elim ((starRingEnd E).comp (algebraMap ℚ E)) (algebraMap ℚ E)]
      have h2 := congrArg (fun a : New.𝔸f E ↦ a w') h1
      rw [New.star_eq_adeleMap, New.adeleMap_apply (starRingEnd E) (star_eq_iff_star_eq.mp (star_star w'))] at h2
      exact h2
    refine QuaternionAlgebra.ext ?_
      (by simp [u_raw, carayolCMInclAdelic, carayolStarAdelic, carayolEvalAtE, quatMap]; rfl)
      (by simp [u_raw, carayolCMInclAdelic, carayolStarAdelic, carayolEvalAtE, quatMap]; rfl)
      (by simp [u_raw, carayolCMInclAdelic, carayolStarAdelic, carayolEvalAtE, quatMap]; rfl)
    have hlhs : (carayolEvalAtE D E w (u_raw.val * carayolStarAdelic u_raw.val)).re =
        e_Q.val w * (star e_Q.val) w := by
      simp [u_raw, carayolCMInclAdelic, carayolStarAdelic, carayolEvalAtE, quatMap, New.evalAt_apply]; rfl
    have hrhs : (carayolEvalAtE D E w (carayolCMInclAdelic D E
        (New.finAdeleIncl ℚ E (algebraMap ℚ (New.𝔸f ℚ) 1 * (ε_Q.val : New.𝔸f ℚ))))).re =
        New.evalAt w (New.finAdeleIncl ℚ E (ε_Q.val : New.𝔸f ℚ)) := by
      simp [carayolCMInclAdelic, carayolEvalAtE, quatMap, New.evalAt_apply]; rfl
    rw [hlhs, hrhs, hst, he_Q_val w, he_Q_val (star w), New.evalAt_apply,
      New.adeleMap_apply (algebraMap ℚ E) rfl, show (ε_Q.val : New.𝔸f ℚ) (w.below ℚ) = ε_Q_raw.val (w.below ℚ) from rfl,
      hε_Q_val (w.below ℚ)]
    by_cases hw : w ∈ S_neg
    · have hsw : star w ∉ S_neg := fun h ↦
        notMem_splitNegHalf_star_of_mem hQ (fun q hq ↦ (hb q hq).2) ((hmem_S w).mp hw) ((hmem_S _).mp h)
      obtain ⟨q, hq, hqw, -⟩ := (hmem_S w).mp hw
      have hwQ : w.below ℚ ∈ S_Q := (hmem_SQ _).mpr ⟨q, hq, Ideal.mem_comap.mpr (by simpa using hqw)⟩
      simp only [hw, hsw, hwQ, ↓reduceIte, map_one, mul_one]
      change New.evalAt w (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) = _
      rw [New.evalAt_apply, New.adeleMap_apply (algebraMap ℚ E) rfl]
    · by_cases hsw : star w ∈ S_neg
      · obtain ⟨q, hq, hqsw, -⟩ := (hmem_S _).mp hsw
        have hqw : (q : 𝓞 E) ∈ w.asIdeal := by simpa [New.mem_star_place] using hqsw
        have hwQ : w.below ℚ ∈ S_Q := (hmem_SQ _).mpr ⟨q, hq, Ideal.mem_comap.mpr (by simpa using hqw)⟩
        simp only [hw, hsw, hwQ, ↓reduceIte, one_mul, hconj_eps w]
        change New.evalAt w (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) = _
        rw [New.evalAt_apply, New.adeleMap_apply (algebraMap ℚ E) rfl]
      · have hwQ : w.below ℚ ∉ S_Q := by
          intro hmem; obtain ⟨q, hq, hqq⟩ := (hmem_SQ _).mp hmem
          have hqw : (q : 𝓞 E) ∈ w.asIdeal := by simpa [New.FinPlace.mem_comap] using hqq
          have hqsw : (q : 𝓞 E) ∈ (star w).asIdeal := by simpa [New.mem_star_place] using hqw
          obtain ⟨t, ht⟩ := (hb q hq).1
          have hprod : (carayolHalfInt F d - (b q : 𝓞 E)) * (star (carayolHalfInt F d) - (b q : 𝓞 E)) ∈ w.asIdeal := by
            rw [ht]; exact w.asIdeal.mul_mem_right t hqw
          rcases w.isPrime.mem_or_mem hprod with hpos | hneg
          · have hst_neg : star (carayolHalfInt F d) - (b q : 𝓞 E) ∈ (star w).asIdeal := by
              rw [New.mem_star_place]; simpa [map_sub, map_intCast] using hpos
            exact hsw ((hmem_S _).mpr ⟨q, hq, hqsw, hst_neg⟩)
          · exact hw ((hmem_S _).mpr ⟨q, hq, hqw, hneg⟩)
        simp only [hw, hsw, hwQ, ↓reduceIte, map_one, mul_one]
  have hu_simil : u_raw ∈ carayolSimilAdelicSet D d := ⟨1, ε_Q, one_pos, h_u_rel⟩
  let u_Q : carayolSimilAdelic D d := ⟨u_raw, hu_simil⟩
  have hu_sc : carayolSimilScaleVal u_Q = 1 :=
    rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos u_Q) one_pos
      (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re
        (u_Q.property.choose_spec.choose_spec.2.symm.trans h_u_rel)))
  have hu_mem : u_Q ∈ carayolNeatK0 𝒪 K ω_D χ_base w₁ p_neat := by
    refine ⟨hu_sc, carayolCMIncl_mem_adelicCarayolOrder 𝒪 d he_Q_off,
      carayolCMIncl_mem_adelicCarayolOrder 𝒪 d ((New.idelesUnitOff ∅).inv_mem he_Q_off),
      fun w hpw ↦ ⟨0, (localCarayolOrder 𝒪 d w).zero_mem, ?_⟩,
      e_Q, 1, he_Q_off, by simp [u_Q, u_raw]; rfl, he_Q_χ, (carayolDualLevel D K ω_D).one_mem, ?_⟩
    · have hw_not : w ∉ S_neg := by
        intro hmem; obtain ⟨q, hq, hqw, -⟩ := (hmem_S w).mp hmem
        have hcop : IsCoprime (p_neat : ℤ) (q : ℤ) :=
          Int.isCoprime_iff_nat_coprime.mpr (by simpa using ((Nat.coprime_primes hp_prime (hQ q hq)).mpr (hp_Q q hq)))
        obtain ⟨x, y, hxy⟩ := hcop
        have h1 : (1 : 𝓞 E) ∈ w.asIdeal := by
          have hc := congrArg (algebraMap ℤ (𝓞 E)) hxy
          simp only [map_add, map_mul, map_one] at hc
          rw [← hc]
          exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ (by simpa using hpw))
            (w.asIdeal.mul_mem_left _ (by simpa using hqw))
        exact (w.asIdeal.eq_top_iff_one.not.mp w.isPrime.ne_top) h1
      rw [smul_zero, add_zero]
      exact QuaternionAlgebra.ext (by change e_Q.val w = 1; rw [he_Q_val]; simp [hw_not])
        rfl rfl rfl
    · have hw1_not : w₁ ∉ S_neg := mt (hmem_S w₁).mp hw₁_not_neg
      rw [he_Q_val]; simp [hw1_not]
  refine ⟨u_Q, hu_mem, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · exact QuaternionAlgebra.ext (by change e_Q.val w = _; rw [he_Q_val]; simp [(hmem_S w).mpr hw]; rfl)
      rfl rfl rfl
  · exact QuaternionAlgebra.ext (by change e_Q.val w = 1; rw [he_Q_val]; simp [mt (hmem_S w).mp hw])
      rfl rfl rfl

end PeelCentralUnit

end Lib.HilbertGalois.Carayol
