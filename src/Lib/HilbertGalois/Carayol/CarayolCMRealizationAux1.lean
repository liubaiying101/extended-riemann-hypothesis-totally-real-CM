module

public import Lib.ClassField.HeckeL.EulerProduct
public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolRealSplitting
import Lib.ClassField.HeckeCharacter.Basic
import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
import Lib.HilbertGalois.Carayol.CarayolSimilCharExtAux
import Lib.HilbertGalois.Carayol.CarayolSimilHilbert90Congr
import Lib.HilbertGalois.Carayol.CarayolSplitSimilHecke
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# Carayol CM Realization Helpers (Part 1): Cofinite CM Character Extension

`exists_cmAlgHeckeChar_extend_unr_cofin_sheet`: extends `ω_D : New.AlgHeckeChar F` (unramified
outside a finite set `S_ω`) to `χ_base : New.AlgHeckeChar (cmCompositum F d)` unramified
outside a finite set `S_χ ⊇ S_ω` AND on any star-disjoint sheet `T_sheet`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section CofiniteCharExtension

private lemma finIdele_inv_mul_at' {E : Type} [Field E] [NumberField E]
    (u : (New.𝔸f E)ˣ) (w : New.FinPlace E) : u⁻¹.val w * u.val w = 1 := by
  simp only [← New.evalAt_apply, ← map_mul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, map_one]

private lemma isUnit_cast_int_locField' {E : Type} [Field E] [NumberField E]
    {N : ℕ} (hN : N ≠ 0) (w : New.FinPlace E) : (N : New.LocField w) ≠ 0 :=
  Nat.cast_ne_zero.mpr hN

/-- Extends `ω_D : New.AlgHeckeChar F` (unramified outside `S_ω`) to `χ : New.AlgHeckeChar E_d`
with prescribed infinity types `(n₁, n₂)`, unramified at EVERY `w` with `w.below F ∉ S_χ` (for some
finite `S_χ ⊇ S_ω`) OR `w ∈ T_sheet` (for any star-disjoint sheet `T_sheet`). -/
theorem exists_cmAlgHeckeChar_extend_unr_cofin_sheet {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)]
    (ω_D : New.AlgHeckeChar F) (S_ω : Finset (New.FinPlace F))
    (hω_unr : ∀ v : New.FinPlace F, v ∉ S_ω → New.CharUnramifiedAt ω_D.val.1 v)
    (T_sheet : Finset (New.FinPlace (cmCompositum F d)))
    (h_sheet : ∀ w ∈ T_sheet, star w ∉ T_sheet)
    (n₁ n₂ : InfinitePlace F → ℤ)
    (hω_type : ∀ τ : InfinitePlace F, n₁ τ + n₂ τ = ω_D.val.2.toAdd τ.embedding) :
    ∃ (χ : New.AlgHeckeChar (cmCompositum F d)) (S_χ : Finset (New.FinPlace F)),
      S_ω ⊆ S_χ ∧
      (∀ a : (New.𝔸f F)ˣ,
        χ.val.1 (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D.val.1 a) ∧
      (∀ τ : InfinitePlace F, χ.val.2.toAdd (cmEmbAt F d τ) = n₁ τ) ∧
      (∀ τ : InfinitePlace F, χ.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = n₂ τ) ∧
      (∀ w : New.FinPlace (cmCompositum F d),
        w.below F ∉ S_χ ∨ w ∈ T_sheet → New.CharUnramifiedAt χ.val.1 w) := by
  classical
  let E := cmCompositum F d
  obtain ⟨N, hN_ne, hN_le⟩ := exists_finAdeleCongr_le_open F ω_D.property.1
  have : NeZero N := ⟨hN_ne⟩
  let T : Finset (New.FinPlace F) := ((New.finite_natCast_mem (K := F) N).toFinset).filter (· ∉ S_ω)
  let S_E : Finset (New.FinPlace E) :=
    ((New.finite_natCast_mem (K := E) N).toFinset).filter (fun w ↦ w.below F ∉ T ∧ w ∉ T_sheet)
  let m : ℕ := NumberField.Units.torsionOrder E
  have hm_pos : 0 < m := NumberField.Units.torsionOrder_pos E
  have : NeZero m := ⟨hm_pos.ne'⟩
  let Q_S : ℕ := ∏ v ∈ S_ω, v.q
  have hQ_pos : 0 < Q_S := Finset.prod_pos fun v _ ↦ lt_trans zero_lt_one v.one_lt_q
  have : NeZero Q_S := ⟨hQ_pos.ne'⟩
  let bad_E : Set (New.FinPlace E) :=
    ({w | (m : 𝓞 E) ∈ w.asIdeal} ∪ {w | (Q_S : 𝓞 E) ∈ w.asIdeal}) ∪
      ((T_sheet : Set (New.FinPlace E)) ∪ (star '' (T_sheet : Set (New.FinPlace E))))
  have hbad_fin : bad_E.Finite :=
    ((New.finite_natCast_mem m).union (New.finite_natCast_mem Q_S)).union
      (T_sheet.finite_toSet.union (T_sheet.finite_toSet.image star))
  have : Infinite (New.FinPlace E) := infinite_finPlace_charExt E
  obtain ⟨w₁, hw₁_not⟩ := hbad_fin.exists_notMem
  have hw₁_m : (m : 𝓞 E) ∉ w₁.asIdeal := fun h ↦ hw₁_not (Or.inl (Or.inl h))
  have hw₁_Sω : w₁.below F ∉ S_ω := fun hS ↦ hw₁_not <| Or.inl <| Or.inr <| by
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem New.FinPlace.q hS
    have hQ : (Q_S : 𝓞 F) ∈ (w₁.below F).asIdeal := by
      rw [show Q_S = (w₁.below F).q * r from hr, Nat.cast_mul]
      exact (w₁.below F).asIdeal.mul_mem_right _ (Ideal.absNorm_mem _)
    simpa [New.FinPlace.below] using hQ
  have hw₁_sheet : w₁ ∉ T_sheet := fun h ↦ hw₁_not (Or.inr (Or.inl h))
  have hsw₁_sheet : star w₁ ∉ T_sheet := fun h ↦ hw₁_not (Or.inr (Or.inr ⟨star w₁, h, star_star w₁⟩))
  obtain ⟨U₁, hU₁_open, hU₁⟩ := isOpen_unitCongrAt w₁ zero_lt_one
  obtain ⟨U₂, hU₂_open, hU₂⟩ := isOpen_unitCongrAt (star w₁) zero_lt_one
  have hN_pos (w : New.FinPlace E) : (0 : WithZero (Multiplicative ℤ)) < Valued.v (N : New.LocField w) :=
    pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff Valued.v).mpr (Nat.cast_ne_zero.mpr hN_ne))
  choose Uw hUw_open hUw using fun w : S_E ↦ isOpen_unitCongrAt w.1 (hN_pos w.1)
  let U_E : Subgroup (New.𝔸f E)ˣ := (U₁ ⊓ U₂) ⊓ ⨅ w : S_E, Uw w
  have hU_open : IsOpen (U_E : Set (New.𝔸f E)ˣ) :=
    (hU₁_open.inter hU₂_open).inter
      (show IsOpen ((⨅ w : S_E, Uw w : Subgroup (New.𝔸f E)ˣ) : Set (New.𝔸f E)ˣ) by
        rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun w ↦ hUw_open w)
  have hmem_U {u : (New.𝔸f E)ˣ} : u ∈ U_E ↔ u ∈ New.idelesUnitOff ∅ ∧
      Valued.v (u.val w₁ - 1) < 1 ∧ Valued.v (u.val (star w₁) - 1) < 1 ∧
      ∀ w ∈ S_E, Valued.v (u.val w - 1) < Valued.v (N : New.LocField w) := by
    simp only [U_E, Subgroup.mem_inf, Subgroup.mem_iInf, hU₁, hU₂, hUw, Subtype.forall]
    exact ⟨fun ⟨⟨⟨h0, h1⟩, ⟨_, h2⟩⟩, h3⟩ ↦ ⟨h0, h1, h2, fun w hw ↦ (h3 w hw).2⟩,
      fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨⟨h0, h1⟩, ⟨h0, h2⟩⟩, fun w hw ↦ ⟨h0, h3 w hw⟩⟩⟩
  let inclF : (New.𝔸f F)ˣ →* (New.𝔸f E)ˣ := Units.map (New.finAdeleIncl F E).toMonoidHom
  let f : Eˣ × (New.𝔸f F)ˣ →* (New.𝔸f E)ˣ := (New.principalIdele (K := E)).coprod inclF
  let ψ_inf : Eˣ →* ℂˣ :=
    { toFun := fun e ↦ ∏ τ : InfinitePlace F,
        (Units.map (cmEmbAt F d τ).toMonoidHom e) ^ (-n₁ τ) *
          (Units.map ((starRingEnd ℂ).comp (cmEmbAt F d τ)).toMonoidHom e) ^ (-n₂ τ)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun τ _ ↦ ?_
        simp only [map_mul, mul_zpow]
        exact mul_mul_mul_comm _ _ _ _ }
  let θ : Eˣ × (New.𝔸f F)ˣ →* ℂˣ := ψ_inf.coprod ω_D.val.1
  have h_triv : ∀ p : Eˣ × (New.𝔸f F)ˣ, f p ∈ U_E → θ p = 1 := by
    rintro ⟨e, a⟩ hu
    obtain ⟨hu0, hu1, hu2, huS⟩ := hmem_U.mp hu
    let u : (New.𝔸f E)ˣ := f (e, a)
    have hstar_incl : star (inclF a).val = (inclF a).val := by
      change star (New.finAdeleIncl F E a.val) = New.finAdeleIncl F E a.val
      rw [New.star_eq_adeleMap, New.adeleMap_adeleMap]
      exact congrArg (fun φ : F →+* E ↦ New.adeleMap φ a.val)
        (RingHom.ext (cmCompositum_star_algebraMap F d))
    have hstar_u_unit : star u ∈ New.idelesUnitOff ∅ := New.mem_idelesUnitOff.mpr fun w _ ↦ by
      have hval : (star u).val w = New.conjLoc (star_star w) (u.val (star w)) := by
        simp [New.finAdele_star_apply]
      rw [hval, New.v_conjLoc]; exact New.mem_idelesUnitOff.mp hu0 (star w) (Set.notMem_empty _)
    let ζ : Eˣ := e * (star e)⁻¹
    have hζ_pr : New.principalIdele ζ = u * (star u)⁻¹ := by
      apply Units.ext
      have h1 : (New.principalIdele e).val * (inclF a).val = u.val := rfl
      have h2 : (New.principalIdele (star e)).val * (inclF a).val = (star u).val := by
        have hs := congrArg star h1; rw [star_mul', hstar_incl] at hs
        simpa [New.star_algebraMap_finAdele, mul_comm] using hs
      have hmul : (New.principalIdele ζ).val * (star u).val = u.val := by
        calc (New.principalIdele ζ).val * (star u).val
            = algebraMap E (New.𝔸f E) (e.val * (star e)⁻¹.val) *
                (algebraMap E (New.𝔸f E) (star e).val * (inclF a).val) := by rw [← h2]; rfl
          _ = algebraMap E (New.𝔸f E) (e.val * ((star e)⁻¹.val * (star e).val)) * (inclF a).val := by
              rw [← mul_assoc, ← map_mul, mul_assoc e.val]
          _ = u.val := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]; exact h1
      calc (New.principalIdele ζ).val
          = ((New.principalIdele ζ).val * (star u).val) * ((star u)⁻¹).val := by
            rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = (u * (star u)⁻¹).val := by rw [hmul]; rfl
    have hζ_int : IsIntegral ℤ ζ.val := New.algebraMap_mem_Ô.mp <| New.mem_Ô.mpr fun w ↦ by
      have := New.mem_idelesUnitOff.mp ((New.idelesUnitOff ∅).mul_mem hu0
        ((New.idelesUnitOff ∅).inv_mem hstar_u_unit)) w (Set.notMem_empty _)
      rw [← hζ_pr] at this; exact this.le
    have hζ_unitary : ζ.val ∈ unitary E := by
      have hst_inv : star (star e)⁻¹.val = e⁻¹.val :=
        (eq_inv_of_mul_eq_one_left <| by
          calc star (star e)⁻¹.val * e.val = star (star e)⁻¹.val * star (star e).val := by
                rw [show (star e).val = star e.val from rfl, star_star]
            _ = star ((star e).val * (star e)⁻¹.val) := (star_mul _ _).symm
            _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, star_one]).trans
          (Units.val_inv_eq_inv_val e).symm
      have h1 : (star e).val * (star e)⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 : e⁻¹.val * e.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      refine ⟨?_, ?_⟩
      · change star (e.val * (star e)⁻¹.val) * (e.val * (star e)⁻¹.val) = 1
        rw [star_mul', hst_inv, show star e.val = (star e).val from rfl]
        calc (star e).val * e⁻¹.val * (e.val * (star e)⁻¹.val)
            = ((star e).val * (star e)⁻¹.val) * (e⁻¹.val * e.val) := by ring
          _ = 1 := by rw [h1, h2, mul_one]
      · change (e.val * (star e)⁻¹.val) * star (e.val * (star e)⁻¹.val) = 1
        rw [star_mul', hst_inv, show star e.val = (star e).val from rfl]
        calc (e.val * (star e)⁻¹.val) * ((star e).val * e⁻¹.val)
            = ((star e).val * (star e)⁻¹.val) * (e⁻¹.val * e.val) := by ring
          _ = 1 := by rw [h1, h2, mul_one]
    have hζ_pow : ζ.val ^ m = 1 := New.pow_torsionOrder_eq_one ⟨ζ.val, hζ_unitary⟩ hζ_int
    have hζ_w1 : Valued.v (algebraMap E (New.LocField w₁) (ζ.val - 1)) < 1 := by
      have hst1 : Valued.v ((star u).val w₁ - 1) < 1 := by
        have hval : (star u).val w₁ - 1 = New.conjLoc (star_star w₁) (u.val (star w₁) - 1) := by
          rw [map_sub, map_one]; rfl
        rw [hval, New.v_conjLoc]; exact hu2
      have hst_inv : Valued.v ((star u)⁻¹.val w₁ - 1) < 1 := by
        have hd : (star u)⁻¹.val w₁ - 1 = -((star u)⁻¹.val w₁) * ((star u).val w₁ - 1) := by
          linear_combination finIdele_inv_mul_at' (star u) w₁
        have hv1 : Valued.v ((star u)⁻¹.val w₁) = 1 :=
          New.mem_idelesUnitOff.mp ((New.idelesUnitOff ∅).inv_mem hstar_u_unit) w₁ (Set.notMem_empty _)
        rw [hd, map_mul, Valuation.map_neg, hv1, one_mul]; exact hst1
      have hdecomp : algebraMap E (New.LocField w₁) (ζ.val - 1) =
          u.val w₁ * ((star u)⁻¹.val w₁ - 1) + (u.val w₁ - 1) := by
        have hev : (New.principalIdele ζ).val w₁ = u.val w₁ * (star u)⁻¹.val w₁ :=
          (congrArg (New.evalAt w₁) (congrArg Units.val hζ_pr)).trans
            (map_mul (New.evalAt w₁) u.val (star u)⁻¹.val)
        rw [map_sub, map_one]
        change (New.principalIdele ζ).val w₁ - 1 = _; rw [hev]; ring
      rw [hdecomp]
      have hv1 : Valued.v (u.val w₁) = 1 := New.mem_idelesUnitOff.mp hu0 w₁ (Set.notMem_empty _)
      exact (Valuation.map_add _ _ _).trans_lt (max_lt (by rw [map_mul, hv1, one_mul]; exact hst_inv) hu1)
    have hζ_one : ζ.val = 1 := by
      by_contra hne
      let ζ_O : 𝓞 E := ⟨ζ.val, hζ_int⟩
      have hmem_w1 : ζ_O - 1 ∈ w₁.asIdeal := by
        rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem, ← New.v_algebraMap_eq_intValuation]
        exact hζ_w1
      have hsum0 : ∑ i ∈ Finset.range m, ζ_O ^ i = 0 :=
        (mul_eq_zero.mp (by rw [geom_sum_mul, show ζ_O ^ m = 1 from Subtype.ext hζ_pow, sub_self])).resolve_right
          (sub_ne_zero.mpr fun h ↦ hne (congrArg Subtype.val h))
      exact hw₁_m <| (show (m : 𝓞 E) = ∑ i ∈ Finset.range m, (1 - ζ_O ^ i) by
          simp [Finset.sum_sub_distrib, hsum0]) ▸ w₁.asIdeal.sum_mem fun i _ ↦ by
        rw [show (1 - ζ_O ^ i : 𝓞 E) = -(ζ_O - 1) * ∑ j ∈ Finset.range i, ζ_O ^ j by
          rw [neg_mul, mul_comm (ζ_O - 1), geom_sum_mul]; ring]
        exact w₁.asIdeal.mul_mem_right _ (w₁.asIdeal.neg_mem hmem_w1)
    have hstar_e : star e.val = e.val := by
      have := congrArg (· * (star e).val) hζ_one; simpa [ζ, mul_assoc] using this.symm
    have he_F : algebraMap F E (cmRealPart d e.val) = e.val := by
      have hsp := (cmPart_spec d e.val).1; rw [hstar_e] at hsp; simpa [two_mul] using hsp
    let e₀ : Fˣ := Units.mk0 (cmRealPart d e.val) fun h0 ↦ e.ne_zero (by rw [← he_F, h0, map_zero])
    let b : (New.𝔸f F)ˣ := New.principalIdele e₀ * a
    have hb_incl : inclF b = u := Units.ext <| by
      change New.finAdeleIncl F E (algebraMap F (New.𝔸f F) e₀.val * a.val) = _
      rw [map_mul, New.adeleMap_algebraMap, show algebraMap F E e₀.val = e.val from he_F]; rfl
    have hb_unit : b ∈ New.idelesUnitOff ∅ := New.mem_idelesUnitOff.mpr fun v _ ↦ by
      obtain ⟨w, -, hwv⟩ := (New.FinPlace.isPlaceOver_placeOver (K := F) v).exists_above (L := E)
      obtain ⟨r, hr0, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap F E) hwv
      exact (pow_eq_one_iff_of_nonneg zero_le hr0).mp <| by
        rw [← hr, ← New.adeleMap_apply (algebraMap F E) hwv b.val]
        have h0 : Valued.v (u.val w) = 1 := New.mem_idelesUnitOff.mp hu0 w (Set.notMem_empty _)
        rwa [← hb_incl] at h0
    let b_T : (New.𝔸f F)ˣ := ∏ v ∈ T, New.locIdele v (New.ideleAt v b)
    have hω_bT : ω_D.val.1 b_T = 1 := by
      rw [map_prod]; exact Finset.prod_eq_one fun v hv ↦
        hω_unr v (Finset.mem_filter.mp hv).2 _ (New.mem_idelesUnitOff.mp hb_unit v (Set.notMem_empty _))
    let b' : (New.𝔸f F)ˣ := b * b_T⁻¹
    have hb'_unit : b' ∈ New.idelesUnitOff ∅ :=
      (New.idelesUnitOff ∅).mul_mem hb_unit ((New.idelesUnitOff ∅).inv_mem
        ((New.idelesUnitOff ∅).prod_mem fun v _ ↦
          New.locIdele_mem_idelesUnitOff (New.mem_idelesUnitOff.mp hb_unit v (Set.notMem_empty _))))
    have hb'_val (v : New.FinPlace F) : Valued.v (b'.val v - 1) ≤ Valued.v (N : New.LocField v) := by
      have hbT_at (v : New.FinPlace F) : b_T.val v = if v ∈ T then b.val v else 1 := by
        have h : b_T.val v = ∏ v' ∈ T, (New.locIdele v' (New.ideleAt v' b)).val v := by
          change (New.evalAt v) b_T.val = _
          dsimp only [b_T]; rw [← Units.coeHom_apply, map_prod, map_prod]
          exact Finset.prod_congr rfl fun _ _ ↦ rfl
        rw [h]; by_cases hv : v ∈ T
        · rw [ite_eq_left hv, Finset.prod_eq_single v
            (fun v' _ hne ↦ New.locIdele_apply_of_ne (Ne.symm hne) (New.ideleAt v' b))
            (fun h0 ↦ absurd hv h0)]; exact New.locIdele_apply_self v (New.ideleAt v b)
        · rw [ite_eq_right hv]; exact Finset.prod_eq_one fun v' hv' ↦
            New.locIdele_apply_of_ne (show v ≠ v' from fun heq ↦ hv (heq ▸ hv')) (New.ideleAt v' b)
      have hinv_bT : (b_T⁻¹).val v = (b_T.val v)⁻¹ := eq_inv_of_mul_eq_one_left (finIdele_inv_mul_at' b_T v)
      by_cases hv : v ∈ T
      · have h1 : b'.val v = 1 := by
          change b.val v * (b_T⁻¹).val v = 1
          rw [hinv_bT, hbT_at v, ite_eq_left hv, mul_inv_cancel₀ (by
            change (New.evalAt v) b.val ≠ 0; exact (b.isUnit.map (New.evalAt v)).ne_zero)]
        rw [h1, sub_self, map_zero]; exact zero_le
      · have h1 : b'.val v = b.val v := by
          change b.val v * (b_T⁻¹).val v = b.val v
          rw [hinv_bT, hbT_at v, ite_eq_right hv, inv_one, mul_one]
        rw [h1]; by_cases hNv : (N : 𝓞 F) ∈ v.asIdeal
        · obtain ⟨w₀, -, hw₀v⟩ := (New.FinPlace.isPlaceOver_placeOver (K := F) v).exists_above (L := E)
          let w : New.FinPlace E := if w₀ ∈ T_sheet then star w₀ else w₀
          have hwv : w.below F = v := by
            dsimp only [w]; split_ifs
            · exact (star_place_below_eq w₀).trans hw₀v
            · exact hw₀v
          have hw_not_sheet : w ∉ T_sheet := by
            dsimp only [w]; split_ifs with h
            · exact h_sheet w₀ h
            · exact h
          have hNw : (N : 𝓞 E) ∈ w.asIdeal := by rw [← hwv] at hNv; simpa [New.FinPlace.below] using hNv
          have hw_SE : w ∈ S_E := Finset.mem_filter.mpr
            ⟨(New.finite_natCast_mem (K := E) N).mem_toFinset.mpr hNw, by rwa [hwv], hw_not_sheet⟩
          obtain ⟨r, hr0, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap F E) hwv
          exact (pow_le_pow_iff_left₀ zero_le zero_le hr0).mp <| by
            rw [← hr, ← hr, map_sub, map_one, map_natCast, ← New.adeleMap_apply (algebraMap F E) hwv b.val]
            have hlt : Valued.v (u.val w - 1) ≤ Valued.v (N : New.LocField w) := (huS w hw_SE).le
            rwa [← hb_incl] at hlt
        · have hvN : Valued.v (N : New.LocField v) = 1 := by
            rw [show (N : New.LocField v) = algebraMap F (New.LocField v) ((N : 𝓞 F) : F) by simp,
              New.v_algebraMap_eq_intValuation]
            exact IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hNv
          rw [hvN]; exact (Valuation.map_sub _ _ _).trans
            (max_le (New.mem_idelesUnitOff.mp hb_unit v (Set.notMem_empty _)).le (by simp))
    have hb'_congr : b' ∈ finAdeleCongr F N := by
      let uN := (New.isUnit_natCast_finAdele (E := F) hN_ne).unit
      have hmk (x : (New.𝔸f F)ˣ) (hx : ∀ v : New.FinPlace F, Valued.v (x.val v - 1) ≤ Valued.v (N : New.LocField v)) :
          ∃ s ∈ New.Ô F, x.val = 1 + (N : ℤ) • s := by
        refine ⟨uN⁻¹.val * (x.val - 1), New.mem_Ô.mpr fun v ↦ ?_, ?_⟩
        · change Valued.v (uN⁻¹.val v * (x.val v - 1)) ≤ 1
          have hinvN : Valued.v (uN⁻¹.val v) = (Valued.v (N : New.LocField v))⁻¹ := by
            have hm := congrArg Valued.v (finIdele_inv_mul_at' uN v)
            rw [map_mul, map_one] at hm; exact eq_inv_of_mul_eq_one_left (by simpa [uN] using hm)
          rw [map_mul, hinvN]
          exact (mul_le_mul_right (hx v) _).trans_eq
            (inv_mul_cancel₀ ((Valuation.ne_zero_iff Valued.v).mpr (Nat.cast_ne_zero.mpr hN_ne)))
        · rw [zsmul_eq_mul, Int.cast_natCast]
          change x.val = 1 + uN.val * (uN⁻¹.val * (x.val - 1))
          rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, add_sub_cancel]
      refine ⟨hmk b' hb'_val, hmk b'⁻¹ fun v ↦ ?_⟩
      have hd : b'⁻¹.val v - 1 = -(b'⁻¹.val v) * (b'.val v - 1) := by linear_combination finIdele_inv_mul_at' b' v
      have hv1 : Valued.v (b'⁻¹.val v) = 1 :=
        New.mem_idelesUnitOff.mp ((New.idelesUnitOff ∅).inv_mem hb'_unit) v (Set.notMem_empty _)
      rw [hd, map_mul, Valuation.map_neg, hv1, one_mul]; exact hb'_val v
    have hω_b : ω_D.val.1 b = 1 := by
      rw [show b = b' * b_T by simp [b'], map_mul, hN_le hb'_congr, hω_bT, one_mul]
    have hψ_e : ψ_inf e = ω_D.val.1 (New.principalIdele e₀) := by
      apply Units.ext; rw [ω_D.property.2 e₀]
      let eqv : InfinitePlace F ≃ (F →+* ℂ) :=
        { toFun := InfinitePlace.embedding, invFun := InfinitePlace.mk, left_inv := InfinitePlace.mk_embedding
          right_inv := fun σ ↦ by
            have hreal : InfinitePlace.IsReal (InfinitePlace.mk σ) := IsTotallyReal.isReal _
            rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ)) with h | h
            · exact h
            · exact (RingHom.ext fun x ↦ by
                change starRingEnd ℂ ((InfinitePlace.mk σ).embedding x) = _
                rw [← InfinitePlace.embedding_of_isReal_apply hreal x, Complex.conj_ofReal]).symm.trans h }
      rw [← Equiv.prod_comp eqv]
      change (Units.coeHom ℂ) (∏ τ : InfinitePlace F,
        (Units.map (cmEmbAt F d τ).toMonoidHom e) ^ (-n₁ τ) *
          (Units.map ((starRingEnd ℂ).comp (cmEmbAt F d τ)).toMonoidHom e) ^ (-n₂ τ)) = _
      rw [map_prod]; refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [map_mul, map_zpow, map_zpow]
      change cmEmbAt F d τ e.val ^ (-n₁ τ) *
          ((starRingEnd ℂ).comp (cmEmbAt F d τ)) e.val ^ (-n₂ τ) =
        τ.embedding e₀.val ^ (-ω_D.val.2.toAdd τ.embedding)
      have hre : cmEmbAt F d τ e.val = τ.embedding e₀.val := by
        rw [show e.val = algebraMap F E e₀.val from he_F.symm, (cmEmbAt_spec d τ).1,
          HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply]
      have hcj : ((starRingEnd ℂ).comp (cmEmbAt F d τ)) e.val = τ.embedding e₀.val := by
        change starRingEnd ℂ (cmEmbAt F d τ e.val) = _
        rw [hre, show τ.embedding e₀.val = (HilbertModularForms.realEmb τ e₀.val : ℂ) from by
          rw [HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply], Complex.conj_ofReal]
      have hne0 : τ.embedding e₀.val ≠ 0 := (map_ne_zero τ.embedding).mpr e₀.ne_zero
      rw [hre, hcj, ← zpow_add₀ hne0, show -n₁ τ + -n₂ τ = -(n₁ τ + n₂ τ) by ring, hω_type τ]
    change ψ_inf e * ω_D.val.1 a = 1; rw [hψ_e, ← map_mul]; exact hω_b
  obtain ⟨χ_hom, hU_ker, hχ_f⟩ := New.exists_monoidHom_extend f θ U_E h_triv
  let proj : (E →+* ℂ) → InfinitePlace F := fun σ ↦ InfinitePlace.mk (σ.comp (algebraMap F E))
  let n_E : (E →+* ℂ) → ℤ := fun σ ↦
    if σ = cmEmbAt F d (proj σ) then n₁ (proj σ) else n₂ (proj σ)
  let χ : New.AlgHeckeChar E := ⟨(χ_hom, Multiplicative.ofAdd n_E), by
    refine ⟨Subgroup.isOpen_mono hU_ker hU_open, fun e ↦ ?_⟩
    have heq : χ_hom (New.principalIdele e) = ψ_inf e := by simpa [f, θ] using hχ_f (e, 1)
    rw [heq]
    have hψ_val : (ψ_inf e : ℂ) = ∏ τ : InfinitePlace F,
        cmEmbAt F d τ e.val ^ (-n₁ τ) *
          ((starRingEnd ℂ).comp (cmEmbAt F d τ)) e.val ^ (-n₂ τ) := by
      change (Units.coeHom ℂ) (∏ τ : InfinitePlace F,
        (Units.map (cmEmbAt F d τ).toMonoidHom e) ^ (-n₁ τ) *
          (Units.map ((starRingEnd ℂ).comp (cmEmbAt F d τ)).toMonoidHom e) ^ (-n₂ τ)) = _
      rw [map_prod]; refine Finset.prod_congr rfl fun _ _ ↦ ?_; rw [map_mul, map_zpow, map_zpow]; rfl
    rw [hψ_val, Finset.prod_mul_distrib]
    change _ = ∏ σ : E →+* ℂ, σ e.val ^ (-n_E σ)
    rw [cmCompositum_emb_prod_split (F := F) (fun σ ↦ σ e.val ^ (-n_E σ))]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun τ _ ↦ by
        dsimp only [n_E]; rw [show proj (cmEmbAt F d τ) = τ from cmCompositum_proj_cmEmbAt τ, ite_eq_left rfl])
      (Finset.prod_congr rfl fun τ _ ↦ by
        dsimp only [n_E]
        rw [show proj ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = τ from cmCompositum_proj_conj_cmEmbAt τ,
          ite_eq_right (cmEmbAt_ne_conj_cmEmbAt τ τ)])⟩
  let S_χ : Finset (New.FinPlace F) := insert (w₁.below F) S_ω
  refine ⟨χ, S_χ, Finset.subset_insert _ _, fun a ↦ by
      have := hχ_f (1, a)
      simpa only [f, θ, MonoidHom.coprod_apply, map_one, one_mul] using this,
    fun τ ↦ by
      change n_E (cmEmbAt F d τ) = n₁ τ
      dsimp only [n_E]; rw [show proj (cmEmbAt F d τ) = τ from cmCompositum_proj_cmEmbAt τ, ite_eq_left rfl],
    fun τ ↦ by
      change n_E ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = n₂ τ
      dsimp only [n_E]
      rw [show proj ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = τ from cmCompositum_proj_conj_cmEmbAt τ,
        ite_eq_right (cmEmbAt_ne_conj_cmEmbAt τ τ)],
    fun w hw u hu ↦ hU_ker (hmem_U.mpr ⟨New.locIdele_mem_idelesUnitOff hu, ?_, ?_, ?_⟩)⟩
  · have hne : w₁ ≠ w := fun h ↦ hw.elim
      (fun hS ↦ hS (by rw [← h]; exact Finset.mem_insert_self _ _))
      (fun hsh ↦ hw₁_sheet (h ▸ hsh))
    rw [New.locIdele_apply_of_ne hne, sub_self, map_zero]; exact zero_lt_one
  · have hne : star w₁ ≠ w := fun h ↦ hw.elim
      (fun hS ↦ hS (by rw [← h, star_place_below_eq]; exact Finset.mem_insert_self _ _))
      (fun hsh ↦ hsw₁_sheet (h ▸ hsh))
    rw [New.locIdele_apply_of_ne hne, sub_self, map_zero]; exact zero_lt_one
  · intro w' hw'
    have hne : w' ≠ w := fun h ↦ hw.elim
      (fun hS ↦ by
        obtain ⟨hNw', hw'T, -⟩ := Finset.mem_filter.mp hw'
        have hw'F : (N : 𝓞 F) ∈ (w'.below F).asIdeal := by
          simpa [New.FinPlace.below] using (New.finite_natCast_mem (K := E) N).mem_toFinset.mp hNw'
        have hnotSω : w'.below F ∉ S_ω := fun hmem ↦ hS (h ▸ Finset.mem_insert_of_mem hmem)
        exact hw'T (Finset.mem_filter.mpr ⟨(New.finite_natCast_mem (K := F) N).mem_toFinset.mpr hw'F,
          hnotSω⟩))
      (fun hsh ↦ (Finset.mem_filter.mp hw').2.2 (h ▸ hsh))
    rw [New.locIdele_apply_of_ne hne, sub_self, map_zero]; exact hN_pos w'

end CofiniteCharExtension

end Lib.HilbertGalois.Carayol
