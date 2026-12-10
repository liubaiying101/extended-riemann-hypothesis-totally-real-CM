module

public import Lib.HilbertGalois.Carayol.CarayolAdelicOrder
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeElem
public import Lib.HilbertGalois.Carayol.CarayolSplitMatIso
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeAnn
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolSimilNormOne
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower

/-!
# Exact Power Annihilator on Hecke Isogeny Elements

Proves `carayolHeckeIsogElem_inv_ann_exact`:
`(p ^ (finrank A * f)) • (carayolHeckeIsogElem ... A)⁻¹ ∈ adelicCarayolOrder 𝒪 d`
for every subspace `A ≤ (ResField (w.below F))²`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Submodule IsLocalRing
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section ExactInvAnn

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma eqRec_phi_val {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (heq : u₁ = u₂)
    (φ : D.atFinPlace u₂ ≃ₐ[New.LocField u₂] Matrix (Fin 2) (Fin 2) (New.LocField u₂))
    (q : D.atFinPlace u₂) (i j : Fin 2) :
    Valued.v (((heq.symm ▸ φ) (heq.symm ▸ q)) i j) = Valued.v (φ q i j) := by
  cases heq; rfl

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma eqRec_mul_one {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (heq : u₁ = u₂)
    (a b : D.atFinPlace u₂) (h : a * b = 1) :
    (heq.symm ▸ a) * (heq.symm ▸ b) = 1 := by
  cases heq; exact h

private lemma singleAtE_eval_same_hecke {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (u : New.FinPlace (cmCompositum F d))
    (y : (carayolLocalAlg D (cmCompositum F d) u)ˣ) :
    carayolEvalAtE D (cmCompositum F d) u (carayolSingleAtE D d u y).val = y.val :=
  QuaternionAlgebra.ext (by change (1 + New.singleAdele u (y.val.re - 1)) u = y.val.re; simp)
    (by change (New.singleAdele u y.val.imI) u = y.val.imI; simp)
    (by change (New.singleAdele u y.val.imJ) u = y.val.imJ; simp)
    (by change (New.singleAdele u y.val.imK) u = y.val.imK; simp)

private lemma singleAtE_eval_ne_hecke {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {u₁ u₂ : New.FinPlace (cmCompositum F d)} (h : u₁ ≠ u₂)
    (y : (carayolLocalAlg D (cmCompositum F d) u₂)ˣ) :
    carayolEvalAtE D (cmCompositum F d) u₁ (carayolSingleAtE D d u₂ y).val = 1 :=
  QuaternionAlgebra.ext (by change (1 + New.singleAdele u₂ (y.val.re - 1)) u₁ = 1; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele u₂ y.val.imI) u₁ = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele u₂ y.val.imJ) u₁ = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele u₂ y.val.imK) u₁ = 0; simp [New.singleAdele_of_ne h])

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma eqRec_quats_val {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (heq : u₁ = u₂)
    (x : (D.atFinPlace u₂)ˣ) :
    ((heq.symm ▸ x : (D.atFinPlace u₁)ˣ) : D.atFinPlace u₁) = heq.symm ▸ (x : D.atFinPlace u₂) := by
  cases heq; rfl

/-- Exact-degree annihilator: `(p ^ (finrank A * f)) • (carayolHeckeIsogElem ... A)⁻¹ ∈ adelicCarayolOrder 𝒪 d`. -/
lemma carayolHeckeIsogElem_inv_ann_exact {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {d p f : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (hp : p.Prime) (hf : 1 ≤ f) {b : ℤ}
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
      z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (hφ_st : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w),
      z ∈ localCarayolOrder 𝒪 d (star w) ↔ ∀ i j : Fin 2,
        carayolSplitMatIso (F := F) (D := D) d (star w) ((star_place_below_eq w).symm ▸ φ_v) z i j ∈ New.LocInt (star w))
    (A : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))) :
    let h := carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A;
    let E := cmCompositum F d;
    ∀ w' : New.FinPlace E,
      algebraMap (New.LocField w') (carayolLocalAlg D E w')
          ((p ^ (Module.finrank (New.ResField (w.below F)) A * f) : ℕ) : New.LocField w') *
        carayolEvalAtE D E w' (h⁻¹).val.val ∈ localCarayolOrder 𝒪 d w' := by
  intro h E w'
  by_cases h0 : A = ⊥
  · have hfin0 : Module.finrank (New.ResField (w.below F)) A = 0 := by rw [h0, finrank_bot]
    have hh1 : h = 1 := by dsimp [h, carayolHeckeIsogElem]; rw [dite_eq_left_of_eq_true (eq_true h0)]
    rw [hfin0, zero_mul, pow_zero, Nat.cast_one, map_one, one_mul, hh1, inv_one]
    exact (localCarayolOrder 𝒪 d w').one_mem
  · by_cases h2 : A = ⊤
    · have hfin2 : Module.finrank (New.ResField (w.below F)) A = 2 := by
        rw [h2, finrank_top, Module.finrank_fin_fun]
      rw [hfin2, mul_comm 2 f, pow_mul]
      exact (carayolHeckeIsogElem_inv_ann hp hf hdvd hcop w hw_p hβ_w hstar φ_v hφ_w hφ_st A).1 w'
    · have hfin1 : Module.finrank (New.ResField (w.below F)) A = 1 := by
        have hle : Module.finrank (New.ResField (w.below F)) A ≤ 2 := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le A
        have hne0 : Module.finrank (New.ResField (w.below F)) A ≠ 0 :=
          fun hz ↦ h0 (Submodule.finrank_eq_zero.mp hz)
        have hne2 : Module.finrank (New.ResField (w.below F)) A ≠ 2 := fun h2' ↦ h2 <|
          Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using h2')
        omega
      have hB : New.basicCosetRep A ∈ New.basicDoubleCoset (Fin 2) (w.below F) 1 := by
        simpa [hfin1] using New.basicCosetRep_mem_basicDoubleCoset A
      rw [hfin1, one_mul]
      let c := carayolCentralScalar D (f := f) hp hdvd hcop
      let xA : (D.atFinPlace (w.below F))ˣ :=
        (Units.map φ_v.symm.toMulEquiv.toMonoidHom) (New.transposeGL (New.basicCosetRep A))
      let u := carayolSplitUnitElem w hstar xA
      have hh_eq : h = c * u := by
        dsimp [h, carayolHeckeIsogElem]
        rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h2)]
        rfl
      by_cases hw' : w' = w
      · rcases hw'.symm with rfl
        rw [hφ_w, ← Algebra.smul_def, map_smul]
        let M_h := carayolSplitMatIso d w φ_v (carayolEvalAtE D E w h.val.val)
        let M_inv := carayolSplitMatIso d w φ_v (carayolEvalAtE D E w (h⁻¹).val.val)
        have hmul_id : M_h * M_inv = 1 := by
          rw [← map_mul, ← map_mul, show h.val.val * (h⁻¹).val.val = 1 from by
            rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl, map_one, map_one]
        have hw_nS : w ∉ carayolStarHalfPlaces (F := F) (d := d) p b := fun hmem ↦ by
          obtain ⟨r₁, r₂, hr⟩ := hcop
          exact w.isMaximal.ne_top ((Ideal.eq_top_of_isUnit_mem _
            (hr ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left r₁ hβ_w) (w.asIdeal.mul_mem_left r₂ hmem.2))
            isUnit_one))
        have hM_h : M_h = ((New.basicCosetRep A).val.map (carayolLocFieldIncl d w))ᵀ := by
          dsimp only [M_h]
          rw [hh_eq, Subgroup.coe_mul, Units.val_mul, map_mul, carayolCentralScalar_evalAtE]
          split_ifs
          rw [one_mul, carayolSplitUnitElem_evalAtE_w, carayolSplitMatIso_localQuatIncl]
          have hxA_val : φ_v xA.val = (New.basicCosetRep A).valᵀ := by dsimp [xA]; simp
          rw [hxA_val]; ext i j; simp
        have hM_inv : M_inv = ((New.basicCosetRep A)⁻¹.val.map (carayolLocFieldIncl d w))ᵀ := by
          let X := ((New.basicCosetRep A)⁻¹.val.map (carayolLocFieldIncl d w))ᵀ
          have hX : M_h * X = 1 := by
            dsimp only [X]; rw [hM_h, ← Matrix.transpose_mul, ← Matrix.map_mul]; simp
          calc M_inv = (X * M_h) * M_inv := by rw [mul_eq_one_comm.mp hX, Matrix.one_mul]
            _ = X := by rw [Matrix.mul_assoc, hmul_id, Matrix.mul_one]
        have hinv_bd (i j : Fin 2) : (New.uniformizer w).val * M_inv i j ∈ New.LocInt w := by
          rw [hM_inv, Matrix.transpose_apply, Matrix.map_apply, New.mem_LocInt, map_mul,
            v_carayolLocFieldIncl_of_isSplit hstar, New.v_uniformizer]
          simpa [← WithZero.exp_add] using mul_le_mul' (le_refl (WithZero.exp (-1 : ℤ))) (hB.2.1 j i)
        have hp_div : ((p ^ f : ℕ) : New.LocField w) * (New.uniformizer w).val⁻¹ ∈ New.LocInt w := by
          rw [New.mem_LocInt, map_mul, map_inv₀, New.v_uniformizer]
          have hvp : Valued.v (algebraMap E (New.LocField w) ((p : 𝓞 E) : E)) ≤ WithZero.exp (-1 : ℤ) := by
            rw [New.v_algebraMap_eq_intValuation]
            exact (w.intValuation_le_pow_iff_mem (p : 𝓞 E) 1).mpr (by simpa using hw_p)
          have hvpf : Valued.v ((p ^ f : ℕ) : New.LocField w) ≤ WithZero.exp (-1 : ℤ) := by
            have hcast : ((p ^ f : ℕ) : New.LocField w) =
                (algebraMap E (New.LocField w) ((p : 𝓞 E) : E)) ^ f := by
              push_cast; rfl
            rw [hcast, map_pow]
            calc Valued.v (algebraMap E (New.LocField w) ((p : 𝓞 E) : E)) ^ f
                ≤ (WithZero.exp (-1 : ℤ)) ^ f := pow_le_pow_left' hvp f
              _ = WithZero.exp (-(f : ℤ)) := by rw [← WithZero.exp_nsmul]; simp
              _ ≤ WithZero.exp (-1 : ℤ) := WithZero.exp_le_exp.mpr (by omega)
          have hinv_le : (WithZero.exp (-1 : ℤ))⁻¹ = WithZero.exp (1 : ℤ) := by rw [← WithZero.exp_neg]; simp
          rw [hinv_le]
          calc Valued.v ((p ^ f : ℕ) : New.LocField w) * WithZero.exp (1 : ℤ)
              ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ) := mul_le_mul' hvpf le_rfl
            _ = 1 := by rw [← WithZero.exp_add]; simp
        intro i j
        rw [Matrix.smul_apply, smul_eq_mul]
        change ((p ^ f : ℕ) : New.LocField w) * M_inv i j ∈ New.LocInt w
        rw [show ((p ^ f : ℕ) : New.LocField w) * M_inv i j =
            (((p ^ f : ℕ) : New.LocField w) * (New.uniformizer w).val⁻¹) * ((New.uniformizer w).val * M_inv i j) by
          rw [mul_assoc, inv_mul_cancel_left₀ (New.uniformizer w).ne_zero]]
        exact mul_mem hp_div (hinv_bd i j)
      · have hinv_eq : (h⁻¹).val.val = (c⁻¹).val.val * (u⁻¹).val.val := by
          rw [hh_eq, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul]
          refine carayolAdelicAlg_ext fun w'' ↦ ?_
          simp only [RingHom.map_mul]
          have hc_eval : ∃ r : New.LocField w'', carayolEvalAtE D E w'' (c⁻¹).val.val =
              algebraMap (New.LocField w'') (carayolLocalAlg D E w'') r := by
            have hm : carayolEvalAtE D E w'' c.val.val * carayolEvalAtE D E w'' (c⁻¹).val.val = 1 := by
              rw [← RingHom.map_mul, show c.val.val * (c⁻¹).val.val = 1 from by
                rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl, map_one]
            rw [carayolCentralScalar_evalAtE] at hm
            split_ifs at hm
            · refine ⟨((p ^ f : ℕ) : New.LocField w'')⁻¹, ?_⟩
              have hne : algebraMap (New.LocField w'') (carayolLocalAlg D E w'') ((p ^ f : ℕ) : New.LocField w'') ≠ 0 := by
                intro h0
                have hm0 := congrArg (· * carayolEvalAtE D E w'' (c⁻¹).val.val) h0
                rw [zero_mul] at hm0; exact one_ne_zero (hm.symm.trans hm0)
              calc carayolEvalAtE D E w'' (c⁻¹).val.val
                  = (algebraMap (New.LocField w'') (carayolLocalAlg D E w'') ((p ^ f : ℕ) : New.LocField w'')⁻¹ *
                      algebraMap (New.LocField w'') (carayolLocalAlg D E w'') ((p ^ f : ℕ) : New.LocField w'')) *
                      carayolEvalAtE D E w'' (c⁻¹).val.val := by
                    rw [← map_mul, inv_mul_cancel₀ (by push_cast; exact pow_ne_zero f (Nat.cast_ne_zero.mpr hp.ne_zero)),
                      map_one, one_mul]
                _ = algebraMap (New.LocField w'') (carayolLocalAlg D E w'') ((p ^ f : ℕ) : New.LocField w'')⁻¹ := by
                    rw [mul_assoc, hm, mul_one]
            · rw [one_mul] at hm; exact ⟨1, by rw [map_one, hm]⟩
          obtain ⟨r, hr⟩ := hc_eval
          rw [hr, Algebra.commutes]
        have hc_inv : ∀ w'', (algebraMap (New.LocField w'') (carayolLocalAlg D E w''))
              ((p ^ f : ℕ) : New.LocField w'') * carayolEvalAtE D E w'' (c⁻¹).val.val =
            if w'' ∈ carayolStarHalfPlaces (F := F) (d := d) p b then 1
            else (algebraMap (New.LocField w'') (carayolLocalAlg D E w'')) ((p ^ f : ℕ) : New.LocField w'') := by
          intro w''
          have hcmul : carayolEvalAtE D E w'' c.val.val * carayolEvalAtE D E w'' (c⁻¹).val.val = 1 := by
            rw [← RingHom.map_mul, show c.val.val * (c⁻¹).val.val = 1 from by
              rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl, map_one]
          rw [carayolCentralScalar_evalAtE] at hcmul
          split_ifs at hcmul ⊢
          · exact hcmul
          · rw [one_mul] at hcmul; rw [hcmul, mul_one]
        rw [hinv_eq, RingHom.map_mul, ← mul_assoc, hc_inv w']
        by_cases hsw' : w' = star w
        · rcases hsw' with rfl
          have hstar_in : star w ∈ carayolStarHalfPlaces (F := F) (d := d) p b :=
            ⟨by rw [New.mem_star_place]; simpa using hw_p, by rw [New.mem_star_place]; simpa [star_sub] using hβ_w⟩
          have h_one : (if star w ∈ carayolStarHalfPlaces (F := F) (d := d) p b then (1 : carayolLocalAlg D E (star w))
              else (algebraMap (New.LocField (star w)) (carayolLocalAlg D E (star w))) ((p ^ f : ℕ) : New.LocField (star w))) = 1 := by
            split_ifs; rfl
          rw [h_one, one_mul]
          have hu_ev : carayolEvalAtE D E (star w) u.val.val =
              carayolLocalQuatIncl D d (star w) ((star_place_below_eq w).symm ▸ star (xA⁻¹).val) := by
            change carayolEvalAtE D E (star w) (carayolSplitUnitRaw w xA).val = _
            rw [carayolSplitUnitRaw, Units.val_mul, map_mul,
              singleAtE_eval_ne_hecke hstar, one_mul, singleAtE_eval_same_hecke]
            exact congrArg (carayolLocalQuatIncl D d (star w)) (eqRec_quats_val (star_place_below_eq w) _)
          have hu_inv : carayolEvalAtE D E (star w) (u⁻¹).val.val =
              carayolLocalQuatIncl D d (star w) ((star_place_below_eq w).symm ▸ star xA.val) := by
            have hmul : carayolEvalAtE D E (star w) u.val.val * carayolEvalAtE D E (star w) (u⁻¹).val.val = 1 := by
              rw [← RingHom.map_mul, show u.val.val * (u⁻¹).val.val = 1 from by
                rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl, map_one]
            have hprod : carayolLocalQuatIncl D d (star w) ((star_place_below_eq w).symm ▸ star xA.val) *
                carayolEvalAtE D E (star w) u.val.val = 1 := by
              rw [hu_ev, ← map_mul]
              have hq : star xA.val * star (xA⁻¹).val = 1 := by
                rw [← star_mul, show (xA⁻¹).val * xA.val = 1 from by rw [← Units.val_mul, inv_mul_cancel]; rfl, star_one]
              rw [eqRec_mul_one (star_place_below_eq w) _ _ hq, map_one]
            calc carayolEvalAtE D E (star w) (u⁻¹).val.val
                = (carayolLocalQuatIncl D d (star w) ((star_place_below_eq w).symm ▸ star xA.val) *
                    carayolEvalAtE D E (star w) u.val.val) * carayolEvalAtE D E (star w) (u⁻¹).val.val := by
                  rw [hprod, one_mul]
              _ = carayolLocalQuatIncl D d (star w) ((star_place_below_eq w).symm ▸ star xA.val) := by
                  rw [mul_assoc, hmul, mul_one]
          rw [hu_inv, hφ_st, carayolSplitMatIso_localQuatIncl]
          intro i j
          rw [Matrix.map_apply, New.mem_LocInt, v_carayolLocFieldIncl_of_isSplit (by simpa [star_star] using hstar.symm),
            eqRec_phi_val (star_place_below_eq w) φ_v (star xA.val) i j, carayol_phi_star φ_v xA.val]
          have hxA_val : φ_v xA.val = (New.basicCosetRep A).valᵀ := by dsimp [xA]; simp
          have hxA_int (r c : Fin 2) : φ_v xA.val r c ∈ New.LocInt (w.below F) := by
            rw [hxA_val, Matrix.transpose_apply, New.mem_LocInt]; exact hB.1 c r
          have hst_mem : ((φ_v xA.val).trace • (1 : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))) - φ_v xA.val) i j ∈
              New.LocInt (w.below F) := by
            rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.trace, smul_eq_mul]
            exact sub_mem (mul_mem (sum_mem fun k _ ↦ hxA_int k k) (by
              rw [Matrix.one_apply]; split_ifs <;> [exact (New.LocInt _).one_mem; exact (New.LocInt _).zero_mem]))
              (hxA_int i j)
          exact New.mem_LocInt.mp hst_mem
        · have hu_inv : carayolEvalAtE D E w' (u⁻¹).val.val = 1 := by
            have hm : carayolEvalAtE D E w' u.val.val * carayolEvalAtE D E w' (u⁻¹).val.val = 1 := by
              rw [← RingHom.map_mul, show u.val.val * (u⁻¹).val.val = 1 from by
                rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl, map_one]
            rw [carayolSplitUnitElem_evalAtE_ne hstar hw' hsw', one_mul] at hm; exact hm
          rw [hu_inv, mul_one]; split_ifs
          · exact (localCarayolOrder 𝒪 d w').one_mem
          · exact Subring.subset_closure (Or.inl ⟨((p ^ f : ℕ) : New.LocInt w'), by
              change algebraMap (New.LocField w') (carayolLocalAlg D E w')
                (algebraMap (New.LocInt w') (New.LocField w') ((p ^ f : ℕ) : New.LocInt w')) = _
              simp only [map_natCast]⟩)

end ExactInvAnn

end Lib.HilbertGalois.Carayol
