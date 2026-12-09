module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeDefs
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeAway
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Base lemmas for center-killing Hecke operator `centerKillAway`

Provides local `singleQuatUnit` unit-embedding into `K_away_inf`, `det` valuation on `T_{q*}`,
`awayHeckeTCosetCard` positivity, and `(T_{q*} ⋆ T_{q*})(S_{q*}) = awayHeckeTCosetCard`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

private lemma quatAdelic_ext_kb {D : QuatAlg F} {x y : D.QuatAdelic}
    (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y :=
  Units.ext <| QuaternionAlgebra.ext
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w))

lemma maxCompact_singleQuatUnit_mem_K_away {D : QuatAlg F} {v₀ q : New.FinPlace F}
    (hq : q ≠ v₀) {φ : D.atFinPlace q ≃ₐ[New.LocField q] Matrix (Fin 2) (Fin 2) (New.LocField q)}
    {K₀ : Subgroup D.QuatAdelic} (hmax_q : IsMaximalCompactAt D K₀ q φ)
    {M : GL (Fin 2) (New.LocField q)} (hM : M ∈ New.localIntGL (Fin 2) q) :
    (⟨D.singleQuatUnit q (Units.map φ.symm.toMonoidHom M),
      evalAt_singleQuatUnit_ne'' D hq.symm _⟩ : quatAwaySubgroup D v₀) ∈ K_away_inf D v₀ K₀ := by
  have hm := New.mem_intGL.mp hM
  let M₁ : Matrix (Fin 2) (Fin 2) (New.LocInt q) := fun i j ↦ ⟨M.1 i j, hm.1 i j⟩
  let M₂ : Matrix (Fin 2) (Fin 2) (New.LocInt q) := fun i j ↦ ⟨M.inv i j, hm.2 i j⟩
  have hinj : Function.Injective (algebraMap (New.LocInt q) (New.LocField q)) := Subtype.coe_injective
  have h12 : M₁ * M₂ = 1 := Matrix.ext fun i j ↦ Subtype.ext <| by
    have hm1 := congrFun (congrFun (M.val_inv : M.1 * M.inv = 1) i) j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at hm1 ⊢
    change M.1 i 0 * M.inv 0 j + M.1 i 1 * M.inv 1 j =
      ((if i = j then (1 : New.LocInt q) else 0 : New.LocInt q) : New.LocField q)
    rw [hm1]; split_ifs <;> rfl
  have h21 : M₂ * M₁ = 1 := Matrix.ext fun i j ↦ Subtype.ext <| by
    have hm2 := congrFun (congrFun (M.inv_val : M.inv * M.1 = 1) i) j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at hm2 ⊢
    change M.inv i 0 * M.1 0 j + M.inv i 1 * M.1 1 j =
      ((if i = j then (1 : New.LocInt q) else 0 : New.LocInt q) : New.LocField q)
    rw [hm2]; split_ifs <;> rfl
  have hmap : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt q) (New.LocField q))
      ⟨M₁, M₂, h12, h21⟩ = M := Units.ext (Matrix.ext fun _ _ ↦ rfl)
  change D.singleQuatUnit q (Units.map φ.symm.toMonoidHom M) ∈ K₀
  rw [← hmap]
  exact hmax_q.1 ⟨M₁, M₂, h12, h21⟩

lemma det_val_eq_one_of_mem_intGL {q : New.FinPlace F} {M : GL (Fin 2) (New.LocField q)}
    (hM : M ∈ New.localIntGL (Fin 2) q) :
    Valued.v (M.det : New.LocField q) = 1 := by
  have hm := New.mem_intGL.mp hM
  have h_le (A : Matrix (Fin 2) (Fin 2) (New.LocField q))
      (hA : ∀ i j, Valued.v (A i j) ≤ 1) : Valued.v A.det ≤ 1 := by
    rw [Matrix.det_fin_two]
    exact le_trans (Valuation.map_sub _ _ _) (max_le
      (by rw [map_mul]; exact mul_le_one' (hA 0 0) (hA 1 1))
      (by rw [map_mul]; exact mul_le_one' (hA 0 1) (hA 1 0)))
  have h1 : Valued.v (M.det : New.LocField q) ≤ 1 := h_le M.1 hm.1
  have h2 : (Valued.v (M.det : New.LocField q))⁻¹ ≤ 1 := by
    rw [← map_inv₀, ← Units.val_inv_eq_inv_val, ← map_inv]
    exact h_le M.inv hm.2
  have hpos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (M.det : New.LocField q) :=
    pos_iff_ne_zero.mpr ((Valued.v.zero_iff).not.mpr (Units.ne_zero _))
  exact le_antisymm h1 (inv_le_one₀ hpos |>.mp h2)

lemma awayHeckeT_det_val {D : QuatAlg F} {v₀ q : New.FinPlace F} (hq : q ≠ v₀)
    {φ : ∀ v : New.FinPlace F, D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    {K₀ : Subgroup D.QuatAdelic} (hmax_q : IsMaximalCompactAt D K₀ q (φ q))
    {x : quatAwaySubgroup D v₀} (hx : awayHeckeT D v₀ φ K₀ q hq x ≠ 0) :
    Valued.v (Matrix.GeneralLinearGroup.det (Units.map (φ q).toMonoidHom (D.evalAt q x.1)) : New.LocField q) =
        WithZero.exp (-1) ∧
      ∃ k ∈ K_away_inf D v₀ K₀, ∀ w ≠ q, D.evalAt w x.1 = D.evalAt w k.1 := by
  have hmem : ∃ k₁ ∈ K_away_inf D v₀ K₀, ∃ k₂ ∈ K_away_inf D v₀ K₀,
      x = k₁ * awayDiagT D v₀ φ q hq * k₂ := by
    by_contra hn
    apply hx
    dsimp only [awayHeckeT, awayHeckeTAt, awayDiagT]
    split_ifs with h
    · exact (hn h).elim
    · rfl
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := hmem
  have hk_det (k : quatAwaySubgroup D v₀) (hk : k ∈ K_away_inf D v₀ K₀) :
      Valued.v (Matrix.GeneralLinearGroup.det (Units.map (φ q).toMonoidHom (D.evalAt q k.1)) : New.LocField q) = 1 := by
    obtain ⟨M, hM⟩ := hmax_q.2 k.1 hk
    rw [← hM]
    exact det_val_eq_one_of_mem_intGL (New.mem_intGL.mpr ⟨fun i j ↦ (M.1 i j).property,
      fun i j ↦ (M.inv i j).property⟩)
  have hd_det : Valued.v (Matrix.GeneralLinearGroup.det (Units.map (φ q).toMonoidHom
      (D.evalAt q (awayDiagT D v₀ φ q hq).1)) : New.LocField q) = WithZero.exp (-1) := by
    have hd_entry (i j : Fin 2) :
        (Units.map (φ q).toMonoidHom (D.evalAt q (awayDiagT D v₀ φ q hq).1)).1 i j =
          ![![(New.uniformizer q : New.LocField q), 0], ![0, 1]] i j := by
      change (Units.map (φ q).toMonoidHom (D.evalAt q (D.singleQuatUnit q _))).1 i j = _
      rw [evalAt_singleQuatUnit_eq']
      fin_cases i <;> fin_cases j <;> simp
    have hdet : (Matrix.GeneralLinearGroup.det (Units.map (φ q).toMonoidHom
        (D.evalAt q (awayDiagT D v₀ φ q hq).1)) : New.LocField q) = New.uniformizer q := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
        hd_entry 0 0, hd_entry 1 1, hd_entry 0 1, hd_entry 1 0]
      simp
    rw [hdet, New.v_uniformizer]
  refine ⟨?_, k₁ * k₂, (K_away_inf D v₀ K₀).mul_mem hk₁ hk₂, fun w hw ↦ ?_⟩
  · simp only [Subgroup.coe_mul, map_mul, Units.val_mul, hk_det k₁ hk₁, hk_det k₂ hk₂, hd_det,
      one_mul, mul_one]
  · change D.evalAt w (k₁.1 * D.singleQuatUnit q _ * k₂.1) = D.evalAt w (k₁.1 * k₂.1)
    simp only [map_mul, evalAt_singleQuatUnit_ne'' D hw, mul_one]

/-- Number of left `K_away_inf`-cosets in the support of `awayHeckeT q`. -/
def awayHeckeTCosetCard (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (K₀ : Subgroup D_inf.QuatAdelic) (q : New.FinPlace F) (hq : q ≠ v₀) : ℕ :=
  Nat.card {r : quatAwaySubgroup D_inf v₀ ⧸ K_away_inf D_inf v₀ K₀ |
    awayHeckeT D_inf v₀ φ_inf K₀ q hq r.out ≠ 0}

lemma awayHeckeTCosetCard_pos (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (m : ℕ) (K' K₀ : Subgroup D_inf.QuatAdelic)
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (q : New.FinPlace F) (hq : q ≠ v₀) :
    0 < awayHeckeTCosetCard D_inf v₀ φ_inf K₀ q hq := by
  have hT := isGrpTestFn_awayHeckeT D_inf v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt hK₀_le hK'_away
    hK₀_char hmax_v₀ q hq
  have _ : Finite {r : quatAwaySubgroup D_inf v₀ ⧸ K_away_inf D_inf v₀ K₀ |
      awayHeckeT D_inf v₀ φ_inf K₀ q hq r.out ≠ 0} := hT.2.2.to_subtype
  have _ : Nonempty {r : quatAwaySubgroup D_inf v₀ ⧸ K_away_inf D_inf v₀ K₀ |
      awayHeckeT D_inf v₀ φ_inf K₀ q hq r.out ≠ 0} := by
    refine ⟨⟨QuotientGroup.mk (awayDiagT D_inf v₀ φ_inf q hq), ?_⟩⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (K_away_inf D_inf v₀ K₀) (awayDiagT D_inf v₀ φ_inf q hq)
    rw [Set.mem_ofPred_eq,
      show (QuotientGroup.mk (s := K_away_inf D_inf v₀ K₀) (awayDiagT D_inf v₀ φ_inf q hq)).out =
        awayDiagT D_inf v₀ φ_inf q hq * u from hu, hT.2.1 u.1 u.2]
    change (if ∃ k₁ ∈ K_away_inf D_inf v₀ K₀, ∃ k₂ ∈ K_away_inf D_inf v₀ K₀,
        awayDiagT D_inf v₀ φ_inf q hq =
          k₁ * awayDiagTAt D_inf v₀ q hq (φ_inf q) * k₂ then (1 : ℂ) else 0) ≠ 0
    split_ifs with h
    · exact one_ne_zero
    · exact (h ⟨1, (K_away_inf D_inf v₀ K₀).one_mem,
        1, (K_away_inf D_inf v₀ K₀).one_mem, by simp [awayDiagT]⟩).elim
  exact Nat.card_pos

lemma awayHeckeT_sq_awayDiagS (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (m : ℕ) (K' K₀ : Subgroup D_inf.QuatAdelic)
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (q : New.FinPlace F) (hq : q ≠ v₀) (hmax_q : IsMaximalCompactAt D_inf K₀ q (φ_inf q)) :
    grpConv (K_away_inf D_inf v₀ K₀) (awayHeckeT D_inf v₀ φ_inf K₀ q hq)
        (awayHeckeT D_inf v₀ φ_inf K₀ q hq) (awayDiagS D_inf v₀ φ_inf q hq) =
      (awayHeckeTCosetCard D_inf v₀ φ_inf K₀ q hq : ℂ) := by
  let K_away := K_away_inf D_inf v₀ K₀
  let T_q := awayHeckeT D_inf v₀ φ_inf K₀ q hq
  let s_q := awayDiagS D_inf v₀ φ_inf q hq
  have hT := isGrpTestFn_awayHeckeT D_inf v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt hK₀_le hK'_away
    hK₀_char hmax_v₀ q hq
  let J_mat : Matrix (Fin 2) (Fin 2) (New.LocInt q) := !![0, 1; 1, 0]
  have hJ_inv : J_mat * J_mat = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [J_mat]
  let J : GL (Fin 2) (New.LocInt q) := ⟨J_mat, J_mat, hJ_inv, hJ_inv⟩
  let k_J : quatAwaySubgroup D_inf v₀ :=
    ⟨D_inf.singleQuatUnit q (Units.map (φ_inf q).symm.toMonoidHom
      (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt q) (New.LocField q)) J)),
      evalAt_singleQuatUnit_ne'' D_inf hq.symm _⟩
  have hkJ : k_J ∈ K_away := hmax_q.1 J
  have hconj_T : (awayDiagT D_inf v₀ φ_inf q hq)⁻¹ * s_q =
      k_J * awayDiagT D_inf v₀ φ_inf q hq * k_J⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    apply Subtype.ext; apply quatAdelic_ext_kb; intro w
    simp only [Subgroup.coe_mul, map_mul]
    by_cases hw : w = q
    · subst hw
      apply Units.map_injective (show Function.Injective (φ_inf w).toMonoidHom from (φ_inf w).injective)
      have h_lhs (i j : Fin 2) :
          ((Units.map (φ_inf w).toMonoidHom (D_inf.evalAt w s_q.1)) *
            Units.map (φ_inf w).toMonoidHom (D_inf.evalAt w k_J.1)).1 i j =
          ((Units.map (φ_inf w).toMonoidHom (D_inf.evalAt w (awayDiagT D_inf v₀ φ_inf w hq).1)) *
            (Units.map (φ_inf w).toMonoidHom (D_inf.evalAt w k_J.1) *
            Units.map (φ_inf w).toMonoidHom (D_inf.evalAt w (awayDiagT D_inf v₀ φ_inf w hq).1))).1 i j := by
        simp only [awayDiagT, awayDiagTAt, s_q, awayDiagS, awayDiagSAt, k_J, QuatAlg.diagAtPlace]
        fin_cases i <;> fin_cases j <;>
          simp [evalAt_singleQuatUnit_eq', Matrix.mul_apply, J, J_mat]
      simp only [map_mul]
      exact Units.ext (Matrix.ext h_lhs)
    · simp [awayDiagT, awayDiagTAt, s_q, awayDiagS, awayDiagSAt, QuatAlg.diagAtPlace, k_J,
        evalAt_singleQuatUnit_ne'' D_inf hw]
  have hS : Set.Finite {r : quatAwaySubgroup D_inf v₀ ⧸ K_away | T_q r.out ≠ 0} := hT.2.2
  let _ : Fintype {r : quatAwaySubgroup D_inf v₀ ⧸ K_away | T_q r.out ≠ 0} := hS.fintype
  have h_one (r : quatAwaySubgroup D_inf v₀ ⧸ K_away) (hr : T_q r.out ≠ 0) :
      T_q r.out * T_q (r.out⁻¹ * s_q) = 1 := by
    have hmem : ∃ k₁ ∈ K_away, ∃ k₂ ∈ K_away, r.out = k₁ * awayDiagT D_inf v₀ φ_inf q hq * k₂ := by
      by_contra hn
      apply hr
      dsimp only [T_q, awayHeckeT, awayHeckeTAt, awayDiagT]
      split_ifs with h
      · exact (hn h).elim
      · rfl
    obtain ⟨k₁, hk₁, k₂, hk₂, hr_eq⟩ := hmem
    have h1 : T_q r.out = 1 := by
      dsimp only [T_q, awayHeckeT, awayHeckeTAt, awayDiagT]
      split_ifs with h
      · rfl
      · exact (h ⟨k₁, hk₁, k₂, hk₂, hr_eq⟩).elim
    have h2 : T_q (r.out⁻¹ * s_q) = 1 := by
      dsimp only [T_q, awayHeckeT, awayHeckeTAt, awayDiagT]
      split_ifs with h
      · rfl
      · exfalso; apply h
        refine ⟨k₂⁻¹ * k_J, K_away.mul_mem (K_away.inv_mem hk₂) hkJ,
          k_J⁻¹ * k₁⁻¹, K_away.mul_mem (K_away.inv_mem hkJ) (K_away.inv_mem hk₁), ?_⟩
        rw [hr_eq]
        calc (k₁ * awayDiagT D_inf v₀ φ_inf q hq * k₂)⁻¹ * s_q
            = k₂⁻¹ * ((awayDiagT D_inf v₀ φ_inf q hq)⁻¹ * (k₁⁻¹ * s_q)) := by group
          _ = k₂⁻¹ * ((awayDiagT D_inf v₀ φ_inf q hq)⁻¹ * (s_q * k₁⁻¹)) := by
              rw [(awayDiagS_comm D_inf v₀ φ_inf q hq k₁⁻¹).symm]
          _ = k₂⁻¹ * (((awayDiagT D_inf v₀ φ_inf q hq)⁻¹ * s_q) * k₁⁻¹) := by simp only [mul_assoc]
          _ = k₂⁻¹ * ((k_J * awayDiagT D_inf v₀ φ_inf q hq * k_J⁻¹) * k₁⁻¹) := by rw [hconj_T]
          _ = k₂⁻¹ * k_J * awayDiagTAt D_inf v₀ q hq (φ_inf q) * (k_J⁻¹ * k₁⁻¹) := by
              dsimp only [awayDiagT]; group
    rw [h1, h2, mul_one]
  dsimp only [grpConv]
  rw [tsum_eq_sum (s := hS.toFinset) fun r hr ↦ by
    have hr0 : T_q r.out = 0 := by_contra fun hn ↦ hr (hS.mem_toFinset.mpr hn)
    show T_q r.out * T_q (r.out⁻¹ * s_q) = 0
    rw [hr0, zero_mul]]
  rw [Finset.sum_congr rfl fun r hr ↦ h_one r (hS.mem_toFinset.mp hr), Finset.sum_const, nsmul_eq_mul,
    mul_one, awayHeckeTCosetCard, Nat.card_eq_fintype_card, hS.card_toFinset]

end Lib.HilbertGalois.SJL
