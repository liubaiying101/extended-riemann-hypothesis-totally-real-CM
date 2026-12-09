module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeKillBase
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchDefs
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeAway
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeConv
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Center-killing operator `centerKillAway` at `q* ∉ S ∪ {v₀}`

Defines `centerKillAway` (either `T_{q*}` when `a_T(q*) ≠ 0`, or `T_{q*}^2 - d_{q*} • S_{q*}`
when `a_T(q*) = 0`), proves `IsGrpTestFn`, and shows that `grpConv K_away centerKillAway ψ`
vanishes on central elements `awayEmb (centerUnitsHom a)` whenever `ψ` is supported on
`AwayIntAt q*`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

private lemma quatAdelic_ext' {D : QuatAlg F} {x y : D.QuatAdelic}
    (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y :=
  Units.ext <| QuaternionAlgebra.ext
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w))

/-- Center-killing test function at `q*`: `T_{q*}` if `a_T(q*) ≠ 0`, else `T_{q*}^2 - d_{q*} • S_{q*}`. -/
def centerKillAway (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (K₀ : Subgroup D_inf.QuatAdelic) (q : New.FinPlace F) (hq : q ≠ v₀) (a_Tq : ℂ) :
    quatAwaySubgroup D_inf v₀ → ℂ :=
  if a_Tq ≠ 0 then awayHeckeT D_inf v₀ φ_inf K₀ q hq
  else fun x ↦
    grpConv (K_away_inf D_inf v₀ K₀) (awayHeckeT D_inf v₀ φ_inf K₀ q hq)
      (awayHeckeT D_inf v₀ φ_inf K₀ q hq) x -
      (awayHeckeTCosetCard D_inf v₀ φ_inf K₀ q hq : ℂ) * awayHeckeS D_inf v₀ φ_inf K₀ q hq x

lemma isGrpTestFn_centerKillAway (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (m : ℕ) (K' K₀ : Subgroup D_inf.QuatAdelic)
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (q : New.FinPlace F) (hq : q ≠ v₀) (a_Tq : ℂ) :
    IsGrpTestFn (K_away_inf D_inf v₀ K₀) (centerKillAway D_inf v₀ φ_inf K₀ q hq a_Tq) := by
  have hT := isGrpTestFn_awayHeckeT D_inf v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt hK₀_le hK'_away
    hK₀_char hmax_v₀ q hq
  by_cases ha : a_Tq ≠ 0
  · simp [centerKillAway, ha, hT]
  · simp only [centerKillAway, ha, ↓reduceIte]
    have hTT := isGrpTestFn_grpConv (K_away_inf D_inf v₀ K₀) hT hT
    have hS := isGrpTestFn_awayHeckeS D_inf v₀ φ_inf K₀ q hq
    refine ⟨fun u hu g ↦ by dsimp only; rw [hTT.1 u hu, hS.1 u hu],
      fun u hu g ↦ by dsimp only; rw [hTT.2.1 u hu, hS.2.1 u hu], ?_⟩
    refine (hTT.2.2.union hS.2.2).subset fun r hr ↦ ?_
    by_contra hn; apply hr
    simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq, not_or, Decidable.not_not] at hn
    simp [hn.1, hn.2]

private lemma centerKillAway_singleQuat_center (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (m : ℕ) (K' K₀ : Subgroup D_inf.QuatAdelic)
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (q : New.FinPlace F) (hq : q ≠ v₀) (hmax_q : IsMaximalCompactAt D_inf K₀ q (φ_inf q))
    (a_Tq : ℂ) (a : Fˣ) :
    let x_a : quatAwaySubgroup D_inf v₀ :=
      ⟨D_inf.singleQuatUnit q (D_inf.evalAt q (awayEmb D_inf v₀ (D_inf.centerUnitsHom a)).1),
        evalAt_singleQuatUnit_ne'' D_inf hq.symm _⟩
    centerKillAway D_inf v₀ φ_inf K₀ q hq a_Tq x_a = 0 := by
  intro x_a
  let α : (New.LocField q)ˣ := Units.map (algebraMap F (New.LocField q)).toMonoidHom a
  have hx_mat : Units.map (φ_inf q).toMonoidHom (D_inf.evalAt q x_a.1) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
    change Units.map (φ_inf q).toMonoidHom (D_inf.evalAt q (D_inf.singleQuatUnit q _)) = _
    rw [evalAt_singleQuatUnit_eq']
    have hev : (D_inf.evalAt q (awayEmb D_inf v₀ (D_inf.centerUnitsHom a)).1 : D_inf.atFinPlace q) =
        algebraMap (New.LocField q) (D_inf.atFinPlace q) α.1 := by
      have h1 : D_inf.evalAt q (awayEmb D_inf v₀ (D_inf.centerUnitsHom a)).1 =
          D_inf.evalAt q (D_inf.diagEmb (D_inf.centerUnitsHom a)) := by
        change D_inf.evalAt q (D_inf.diagEmb (D_inf.centerUnitsHom a) *
          (D_inf.singleQuatUnit v₀ _)⁻¹) = _
        rw [map_mul, map_inv, evalAt_singleQuatUnit_ne'' D_inf hq, inv_one, mul_one]
      rw [h1, evalAt_diagEmb_sjl]
      exact QuaternionAlgebra.ext rfl rfl rfl rfl
    apply Units.ext; apply Matrix.ext; intro i j
    have hev_ij : (φ_inf q) ((D_inf.evalAt q (awayEmb D_inf v₀ (D_inf.centerUnitsHom a)).1).1) i j =
        (φ_inf q) (algebraMap (New.LocField q) (D_inf.atFinPlace q) α.1) i j :=
      congrArg (fun x : D_inf.atFinPlace q ↦ (φ_inf q x) i j) hev
    change (φ_inf q) ((D_inf.evalAt q (awayEmb D_inf v₀ (D_inf.centerUnitsHom a)).1).1) i j =
      ((Matrix.GeneralLinearGroup.scalar (Fin 2) α).1) i j
    rw [hev_ij, (φ_inf q).commutes α.1]
    by_cases hij : i = j <;>
      simp [Algebra.algebraMap_eq_smul_one, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, hij]
  have hx_det : Valued.v (Matrix.GeneralLinearGroup.det (Units.map (φ_inf q).toMonoidHom (D_inf.evalAt q x_a.1)) : New.LocField q) =
      (Valued.v (α : New.LocField q)) ^ 2 := by
    rw [hx_mat, Matrix.GeneralLinearGroup.val_det_apply]
    simp [Matrix.GeneralLinearGroup.scalar, map_pow]
  simp only [centerKillAway]
  split_ifs with ha
  · by_contra hnz
    obtain ⟨hdet, _⟩ := awayHeckeT_det_val hq hmax_q hnz
    rw [hx_det] at hdet
    have hv_ne : Valued.v (α : New.LocField q) ≠ 0 := (Valued.v.zero_iff).not.mpr (Units.ne_zero _)
    obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.mp hv_ne
    rw [← hn, sq, ← WithZero.coe_mul] at hdet
    have hmul := WithZero.coe_inj.mp hdet
    have h2 : Multiplicative.toAdd (n * n) = Multiplicative.toAdd (Multiplicative.ofAdd (-1)) :=
      congrArg Multiplicative.toAdd hmul
    simp only [toAdd_mul, toAdd_ofAdd] at h2
    omega
  · by_cases hval : Valued.v (α : New.LocField q) = WithZero.exp (-1)
    · let u : (New.LocField q)ˣ := α * (New.uniformizer q)⁻¹
      have hu_val : Valued.v (u : New.LocField q) = 1 := by
        simp [u, map_mul, map_inv₀, hval, New.v_uniformizer, ← WithZero.exp_add]
      have hu_int : Matrix.GeneralLinearGroup.scalar (Fin 2) u ∈ New.localIntGL (Fin 2) q := by
        refine New.mem_intGL.mpr ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
        · by_cases hij : i = j
          · subst hij
            change (Matrix.GeneralLinearGroup.scalar (Fin 2) u).1 i i ∈ New.LocInt q
            rw [show (Matrix.GeneralLinearGroup.scalar (Fin 2) u).1 i i = (u : New.LocField q) from by
              simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]]
            change Valued.v (u : New.LocField q) ≤ 1
            exact le_of_eq hu_val
          · simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, hij]
        · change ((Matrix.GeneralLinearGroup.scalar (Fin 2) u)⁻¹).1 i j ∈ New.LocInt q
          rw [← map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2))]
          by_cases hij : i = j
          · subst hij
            rw [show (Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹).1 i i =
                ((u⁻¹ : (New.LocField q)ˣ) : New.LocField q) from by
              simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]]
            change Valued.v ((u⁻¹ : (New.LocField q)ˣ) : New.LocField q) ≤ 1
            rw [Units.val_inv_eq_inv_val, map_inv₀, hu_val, inv_one]
          · simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, hij]
      let k_u := (⟨D_inf.singleQuatUnit q (Units.map (φ_inf q).symm.toMonoidHom
        (Matrix.GeneralLinearGroup.scalar (Fin 2) u)), evalAt_singleQuatUnit_ne'' D_inf hq.symm _⟩ :
        quatAwaySubgroup D_inf v₀)
      have hk_u : k_u ∈ K_away_inf D_inf v₀ K₀ := maxCompact_singleQuatUnit_mem_K_away hq hmax_q hu_int
      have hx_eq : x_a = awayDiagS D_inf v₀ φ_inf q hq * k_u := by
        apply Subtype.ext; apply quatAdelic_ext'; intro w
        simp only [Subgroup.coe_mul, map_mul]
        by_cases hw : w = q
        · subst hw; apply Units.map_injective (show Function.Injective (φ_inf w).toMonoidHom from (φ_inf w).injective)
          simp only [map_mul, hx_mat]
          have h_rhs (i j : Fin 2) :
              (Matrix.GeneralLinearGroup.scalar (Fin 2) α).1 i j =
                (Units.map (φ_inf w).toMonoidHom (D_inf.evalAt w (awayDiagS D_inf v₀ φ_inf w hq).1) *
                  Units.map (φ_inf w).toMonoidHom (D_inf.evalAt w k_u.1)).1 i j := by
            simp only [awayDiagS, awayDiagSAt, k_u, QuatAlg.diagAtPlace]
            fin_cases i <;> fin_cases j <;>
              simp [evalAt_singleQuatUnit_eq', Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, u]
            all_goals field_simp
          exact Units.ext (Matrix.ext h_rhs)
        · simp [x_a, awayDiagS, awayDiagSAt, QuatAlg.diagAtPlace, k_u, evalAt_singleQuatUnit_ne'' D_inf hw]
      have hT := isGrpTestFn_awayHeckeT D_inf v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt hK₀_le hK'_away
        hK₀_char hmax_v₀ q hq
      have hTT := isGrpTestFn_grpConv (K_away_inf D_inf v₀ K₀) hT hT
      have hS := isGrpTestFn_awayHeckeS D_inf v₀ φ_inf K₀ q hq
      dsimp only
      rw [hx_eq, hTT.2.1 _ hk_u, hS.2.1 _ hk_u,
        awayHeckeT_sq_awayDiagS D_inf v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt hK₀_le hK'_away hK₀_char
          hmax_v₀ q hq hmax_q]
      have hs_val : awayHeckeS D_inf v₀ φ_inf K₀ q hq (awayDiagS D_inf v₀ φ_inf q hq) = 1 := by
        dsimp only [awayHeckeS, awayHeckeSAt, awayDiagS]
        simp only [inv_mul_cancel, (K_away_inf D_inf v₀ K₀).one_mem, ↓reduceIte]
      rw [hs_val, mul_one, sub_self]
    · have hS0 : awayHeckeS D_inf v₀ φ_inf K₀ q hq x_a = 0 := by
        by_contra hnz
        have hmem : (awayDiagS D_inf v₀ φ_inf q hq)⁻¹ * x_a ∈ K_away_inf D_inf v₀ K₀ := by
          by_contra hn
          apply hnz
          dsimp only [awayHeckeS, awayHeckeSAt, awayDiagS]
          split_ifs with h
          · exact (hn h).elim
          · rfl
        obtain ⟨M, hM⟩ := hmax_q.2 _ hmem
        have hM_int : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt q) (New.LocField q)) M ∈
            New.localIntGL (Fin 2) q :=
          New.mem_intGL.mpr ⟨fun i j ↦ (M.1 i j).property, fun i j ↦ (M.inv i j).property⟩
        have hk1 : Valued.v (Matrix.GeneralLinearGroup.det (Units.map (φ_inf q).toMonoidHom
            (D_inf.evalAt q ((awayDiagS D_inf v₀ φ_inf q hq)⁻¹ * x_a).1)) : New.LocField q) = 1 := by
          dsimp only [Subgroup.coe_subtype] at hM
          rw [← hM]; exact det_val_eq_one_of_mem_intGL hM_int
        rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, map_mul, map_inv,
          map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hx_det] at hk1
        have hs_det : Valued.v (Matrix.GeneralLinearGroup.det (Units.map (φ_inf q).toMonoidHom
            (D_inf.evalAt q (awayDiagS D_inf v₀ φ_inf q hq).1)) : New.LocField q) =
            WithZero.exp (-2) := by
          have hs_entry (i j : Fin 2) :
              (Units.map (φ_inf q).toMonoidHom
                (D_inf.evalAt q (awayDiagS D_inf v₀ φ_inf q hq).1)).1 i j =
                ![![(New.uniformizer q : New.LocField q), 0],
                  ![0, (New.uniformizer q : New.LocField q)]] i j := by
            simp only [awayDiagS, awayDiagSAt, QuatAlg.diagAtPlace]
            fin_cases i <;> fin_cases j <;> simp [evalAt_singleQuatUnit_eq']
          have hdet : (Matrix.GeneralLinearGroup.det (Units.map (φ_inf q).toMonoidHom
              (D_inf.evalAt q (awayDiagS D_inf v₀ φ_inf q hq).1)) : New.LocField q) =
              New.uniformizer q * New.uniformizer q := by
            rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
              hs_entry 0 0, hs_entry 1 1, hs_entry 0 1, hs_entry 1 0]
            simp
          rw [hdet, map_mul, New.v_uniformizer, ← WithZero.exp_add]
          norm_num
        rw [hs_det] at hk1
        have h_eq : (Valued.v (α : New.LocField q)) ^ 2 = WithZero.exp (-2) := by
          have : (WithZero.exp (-2) : WithZero (Multiplicative ℤ)) ≠ 0 := by simp
          calc (Valued.v (α : New.LocField q)) ^ 2
              = (WithZero.exp (-2))⁻¹ * WithZero.exp (-2) * (Valued.v (α : New.LocField q)) ^ 2 := by
                rw [inv_mul_cancel₀ this, one_mul]
            _ = (WithZero.exp (-2))⁻¹ * (Valued.v (α : New.LocField q)) ^ 2 * WithZero.exp (-2) := by
                rw [mul_assoc, mul_comm (WithZero.exp (-2)) ((Valued.v (α : New.LocField q)) ^ 2),
                  ← mul_assoc]
            _ = 1 * WithZero.exp (-2) := by rw [hk1]
            _ = WithZero.exp (-2) := one_mul _
        have hv_ne : Valued.v (α : New.LocField q) ≠ 0 := (Valued.v.zero_iff).not.mpr (Units.ne_zero _)
        obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.mp hv_ne
        rw [← hn, sq, ← WithZero.coe_mul] at h_eq
        have hmul := WithZero.coe_inj.mp h_eq
        have h2 : Multiplicative.toAdd (n * n) = Multiplicative.toAdd (Multiplicative.ofAdd (-2)) :=
          congrArg Multiplicative.toAdd hmul
        simp only [toAdd_mul, toAdd_ofAdd] at h2
        have heq : n = Multiplicative.ofAdd (-1) :=
          Multiplicative.toAdd.injective (by simp; omega)
        exact hval (hn.symm.trans (congrArg WithZero.coe heq))
      have hTT0 : grpConv (K_away_inf D_inf v₀ K₀) (awayHeckeT D_inf v₀ φ_inf K₀ q hq)
          (awayHeckeT D_inf v₀ φ_inf K₀ q hq) x_a = 0 := by
        have h_term : ∀ r : quatAwaySubgroup D_inf v₀ ⧸ K_away_inf D_inf v₀ K₀,
            awayHeckeT D_inf v₀ φ_inf K₀ q hq r.out *
              awayHeckeT D_inf v₀ φ_inf K₀ q hq (r.out⁻¹ * x_a) = 0 := by
          intro r
          by_contra hnz
          obtain ⟨hr1, hr2⟩ := mul_ne_zero_iff.mp hnz
          obtain ⟨hd1, _⟩ := awayHeckeT_det_val hq hmax_q hr1
          obtain ⟨hd2, _⟩ := awayHeckeT_det_val hq hmax_q hr2
          have hprod := congrArg₂ (· * ·) hd1 hd2
          have h12 : Units.map (φ_inf q).toMonoidHom (D_inf.evalAt q r.out.1) *
              Units.map (φ_inf q).toMonoidHom (D_inf.evalAt q (r.out⁻¹ * x_a).1) =
              Units.map (φ_inf q).toMonoidHom (D_inf.evalAt q x_a.1) := by
            rw [← map_mul, ← map_mul, ← Subgroup.coe_mul, mul_inv_cancel_left]
          rw [← map_mul, ← Units.val_mul, ← map_mul, h12, hx_det, ← WithZero.exp_add] at hprod
          have hv_ne : Valued.v (α : New.LocField q) ≠ 0 := (Valued.v.zero_iff).not.mpr (Units.ne_zero _)
          obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.mp hv_ne
          rw [← hn, sq, ← WithZero.coe_mul] at hprod
          have hmul := WithZero.coe_inj.mp hprod
          have h2 : Multiplicative.toAdd (n * n) = Multiplicative.toAdd (Multiplicative.ofAdd (-2)) :=
            congrArg Multiplicative.toAdd hmul
          simp only [toAdd_mul, toAdd_ofAdd] at h2
          have heq : n = Multiplicative.ofAdd (-1) :=
            Multiplicative.toAdd.injective (by simp; omega)
          exact hval (hn.symm.trans (congrArg WithZero.coe heq))
        dsimp only [grpConv]
        simp only [h_term, tsum_zero]
      dsimp only
      rw [hTT0, hS0, mul_zero, sub_zero]

lemma centerKillAway_grpConv_vanishes_center (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (m : ℕ) (K' K₀ : Subgroup D_inf.QuatAdelic)
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (q : New.FinPlace F) (hq : q ≠ v₀) (hmax_q : IsMaximalCompactAt D_inf K₀ q (φ_inf q))
    (a_Tq : ℂ) {ψ : quatAwaySubgroup D_inf v₀ → ℂ}
    (hψ : ∀ x, ψ x ≠ 0 → AwayIntAt D_inf v₀ φ_inf q x) (a : Fˣ) :
    grpConv (K_away_inf D_inf v₀ K₀) (centerKillAway D_inf v₀ φ_inf K₀ q hq a_Tq) ψ
      (awayEmb D_inf v₀ (D_inf.centerUnitsHom a)) = 0 := by
  let K_away := K_away_inf D_inf v₀ K₀
  let φ_B := centerKillAway D_inf v₀ φ_inf K₀ q hq a_Tq
  let z := awayEmb D_inf v₀ (D_inf.centerUnitsHom a)
  have hB := isGrpTestFn_centerKillAway D_inf v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt hK₀_le hK'_away
    hK₀_char hmax_v₀ q hq a_Tq
  have h_term : ∀ r : quatAwaySubgroup D_inf v₀ ⧸ K_away,
      φ_B r.out * ψ (r.out⁻¹ * z) = 0 := by
    intro r
    by_contra hnz
    obtain ⟨hr1, hr2⟩ := mul_ne_zero_iff.mp hnz
    have h_away : ∃ k ∈ K_away, ∀ w ≠ q, D_inf.evalAt w r.out.1 = D_inf.evalAt w k.1 := by
      by_cases ha : a_Tq ≠ 0
      · simp only [φ_B, centerKillAway] at hr1; split_ifs at hr1
        exact (awayHeckeT_det_val hq hmax_q hr1).2
      · simp only [φ_B, centerKillAway] at hr1; split_ifs at hr1
        by_cases hS0 : awayHeckeS D_inf v₀ φ_inf K₀ q hq r.out = 0
        · dsimp only at hr1; rw [hS0, mul_zero, sub_zero] at hr1
          obtain ⟨s, hs⟩ : ∃ s : quatAwaySubgroup D_inf v₀ ⧸ K_away,
              awayHeckeT D_inf v₀ φ_inf K₀ q hq s.out *
                awayHeckeT D_inf v₀ φ_inf K₀ q hq (s.out⁻¹ * r.out) ≠ 0 := by
            by_contra h; push Not at h; exact hr1 (by simp [grpConv, h])
          obtain ⟨hs1, hs2⟩ := mul_ne_zero_iff.mp hs
          obtain ⟨_, k₁, hk₁, hk₁_eq⟩ := awayHeckeT_det_val hq hmax_q hs1
          obtain ⟨_, k₂, hk₂, hk₂_eq⟩ := awayHeckeT_det_val hq hmax_q hs2
          refine ⟨k₁ * k₂, K_away.mul_mem hk₁ hk₂, fun w hw ↦ ?_⟩
          have h_mul := congrArg₂ (· * ·) (hk₁_eq w hw) (hk₂_eq w hw)
          simpa [map_mul, ← mul_assoc] using h_mul
        · have hmem : (awayDiagS D_inf v₀ φ_inf q hq)⁻¹ * r.out ∈ K_away := by
            by_contra hn
            apply hS0
            dsimp only [awayHeckeS, awayHeckeSAt, awayDiagS]
            split_ifs with h
            · exact (hn h).elim
            · rfl
          refine ⟨(awayDiagS D_inf v₀ φ_inf q hq)⁻¹ * r.out, hmem, fun w hw ↦ ?_⟩
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
          change D_inf.evalAt w r.out.1 = (D_inf.evalAt w (D_inf.singleQuatUnit q _))⁻¹ * D_inf.evalAt w r.out.1
          rw [evalAt_singleQuatUnit_ne'' D_inf hw, inv_one, one_mul]
    obtain ⟨k, hk, hk_eq⟩ := h_away
    obtain ⟨Mk, hMk⟩ := hmax_q.2 k.1 hk
    have hMk_int : Units.map (φ_inf q).toMonoidHom (D_inf.evalAt q k.1) ∈ New.localIntGL (Fin 2) q :=
      hMk ▸ New.mem_intGL.mpr ⟨fun i j ↦ (Mk.1 i j).property, fun i j ↦ (Mk.inv i j).property⟩
    let k_q : quatAwaySubgroup D_inf v₀ :=
      ⟨D_inf.singleQuatUnit q (D_inf.evalAt q k.1), evalAt_singleQuatUnit_ne'' D_inf hq.symm _⟩
    have hk_q : k_q ∈ K_away := by
      have heq := maxCompact_singleQuatUnit_mem_K_away hq hmax_q hMk_int
      have hsub : (⟨D_inf.singleQuatUnit q (Units.map (φ_inf q).symm.toMonoidHom
          (Units.map (φ_inf q).toMonoidHom (D_inf.evalAt q k.1))),
          evalAt_singleQuatUnit_ne'' D_inf hq.symm _⟩ : quatAwaySubgroup D_inf v₀) = k_q :=
        Subtype.ext (congrArg (D_inf.singleQuatUnit q) (Units.ext (by simp)))
      exact hsub ▸ heq
    let k' := k * k_q⁻¹
    have hk' : k' ∈ K_away := K_away.mul_mem hk (K_away.inv_mem hk_q)
    let M_word : GL (Fin 2) (New.LocField q) := Units.map (φ_inf q).toMonoidHom (D_inf.evalAt q (r.out⁻¹ * z).1)
    have hMw : M_word ∈ New.localIntGL (Fin 2) q := hψ (r.out⁻¹ * z) hr2
    let k_w : quatAwaySubgroup D_inf v₀ :=
      ⟨D_inf.singleQuatUnit q (D_inf.evalAt q (r.out⁻¹ * z).1), evalAt_singleQuatUnit_ne'' D_inf hq.symm _⟩
    have hk_w : k_w ∈ K_away := by
      have heq := maxCompact_singleQuatUnit_mem_K_away hq hmax_q hMw
      have hsub : (⟨D_inf.singleQuatUnit q (Units.map (φ_inf q).symm.toMonoidHom M_word),
          evalAt_singleQuatUnit_ne'' D_inf hq.symm _⟩ : quatAwaySubgroup D_inf v₀) = k_w :=
        Subtype.ext (congrArg (D_inf.singleQuatUnit q) (Units.ext (by simp [M_word])))
      exact hsub ▸ heq
    let x_a : quatAwaySubgroup D_inf v₀ :=
      ⟨D_inf.singleQuatUnit q (D_inf.evalAt q z.1), evalAt_singleQuatUnit_ne'' D_inf hq.symm _⟩
    have h_eq : r.out * k_w = k' * x_a := by
      apply Subtype.ext; apply quatAdelic_ext'; intro w
      simp only [Subgroup.coe_mul, map_mul]
      by_cases hw : w = q
      · subst hw
        dsimp only [k', k_q, k_w, x_a]
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv,
          evalAt_singleQuatUnit_eq']
        group
      · rw [hk_eq w hw]
        dsimp only [k', k_q, k_w, x_a]
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv,
          evalAt_singleQuatUnit_ne'' D_inf hw, inv_one, mul_one]
    have h0 : φ_B r.out = 0 := by
      calc φ_B r.out = φ_B (r.out * k_w) := (hB.2.1 k_w hk_w r.out).symm
        _ = φ_B (k' * x_a) := by rw [h_eq]
        _ = φ_B x_a := hB.1 k' hk' x_a
        _ = 0 := centerKillAway_singleQuat_center D_inf v₀ φ_inf m K' K₀ hK₀_open hK₀_cpt
            hK₀_le hK'_away hK₀_char hmax_v₀ q hq hmax_q a_Tq a
    exact hr1 h0
  change ∑' r : quatAwaySubgroup D_inf v₀ ⧸ K_away, φ_B r.out * ψ (r.out⁻¹ * z) = 0
  simp only [h_term, tsum_zero]

end Lib.HilbertGalois.SJL
