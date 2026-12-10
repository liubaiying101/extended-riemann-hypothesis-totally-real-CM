module

public import Lib.HilbertGalois.Interface.Rank1ColmezFontaine
import Lib.HilbertGalois.Local.CrystallineChar
import Lib.HilbertGalois.Local.CrystallineTwist
import Lib.HilbertGalois.Local.FrobFixedPeriod
import Lib.HilbertGalois.Local.HodgeFiltration
import Lib.HilbertGalois.Local.UnramifiedChar
import Lib.PadicHodge.Crystalline.Regularity
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Rank-1 slope-0 Colmez–Fontaine theorem

Proves `Lib.HilbertGalois.rank1Slope0ColmezFontaine : Rank1Slope0ColmezFontaineProp`.

Given a crystalline 2D local Galois representation `r : decompGroup Gal(New.Ω/F) A →* GL (Fin 2) K'`
with nonnegative `ℚ_ℓ`-Hodge–Tate jumps, `linearFrob(s₀)` killed by `(X - α)(X - β)` (`‖ιK α‖ = 1`,
`‖ιK β‖ = ℓ ^ (-(k - 1) fL) < 1`), and `linearFrob(s₀)` on `det r` killed by `X - α β`, we twist
by the unramified character `η⁻¹` (`η(s₀) = α`), extract a nonzero `D`-fixed period fixed by
`φ ^ fL` and then by `φ` itself (`FrobFixedPeriod`), descend it to a nonzero `D`-fixed vector in
`V'` via Hodge filtration containment over `ℚ_ℓ` and `Bmax.exists_padic_eq_of_frobEnd_fixed`
(`HodgeFiltration`), and deduce uniqueness of the resulting 1D `η`-line `V₀`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertGalois

open New New.Period New.GaloisRep Polynomial TensorProduct Matrix Filter Topology
open Lib.HilbertGalois.Local
open scoped NumberField Matrix

/-- Evaluating `(X - C a) * (X - C b)` at a commuting element of a ring. -/
private lemma eval₂_sub_C_mul_sub_C {R S : Type*} [CommRing R] [Ring S]
    (f : R →+* S) (x : S) (hcomm : ∀ c : R, Commute (f c) x) (a b : R) :
    Polynomial.eval₂ f x ((X - C a) * (X - C b)) = (x - f a) * (x - f b) := by
  rw [eval₂_mul_noncomm _ _ fun k ↦ hcomm ((X - C b).coeff k),
    eval₂_sub, eval₂_sub, eval₂_X, eval₂_C, eval₂_C]

section Proof

variable {ℓ : ℕ} [New.ThePrime ℓ]
  {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
  {v : New.FinPlace F} {A : New.ClosurePlace}
  [L : New.GaloisRep.PadicPlaceEmbedding F A ℓ]
  {K' : Type} [Field K'] [Algebra ℤ_[ℓ] K'] [Algebra ℚ_[ℓ] K']
  [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K'] [Module.Finite ℚ_[ℓ] K']

omit [NumberField F] [Algebra ℚ_[ℓ] K'] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K'] [Module.Finite ℚ_[ℓ] K'] in
/-- On `D`-fixed periods of `ρ'`, `linearFrob ρ' s₀ fL` agrees with `φ^{fL} ⊗ id`. -/
private lemma linearFrob_eq_phi_of_mem_fixedPeriods
    {ρ' : Representation K' (New.decompGroup Gal(New.Ω/F) A) (Fin 2 → K')}
    (hρ'_pcr : IsPotentiallyCrystalline ρ')
    {s₀ : New.decompGroup Gal(New.Ω/F) A} {fL : ℕ} (hs₀_weil : IsWeilPair (L.toGp s₀) fL)
    {d : Bmax ⊗[ℤ_[ℓ]] (Fin 2 → K')} (hd : d ∈ fixedPeriods ρ' Bmax ⊤) :
    linearFrob ρ' s₀ fL d =
      tensorAction (R := K') Bmax ((Multiplicative.ofAdd fL, 1) : FrobGal) 1 d := by
  have hd_pcr : d ∈ Dpcris ρ' :=
    mem_fixedPeriods_iff.mpr (Filter.Eventually.of_forall (Filter.eventually_top.mp hd))
  rw [linearFrob_apply hρ'_pcr hs₀_weil hd_pcr]
  have hs₀_fix : tensorAction Bmax ((1, L.toGp s₀) : FrobGal) (ρ' s₀) d = d :=
    Filter.eventually_top.mp hd s₀
  have hsplit : ((Multiplicative.ofAdd fL, L.toGp s₀) : FrobGal) =
      ((Multiplicative.ofAdd fL, 1) : FrobGal) * ((1, L.toGp s₀) : FrobGal) := by
    simp [Prod.mul_def]
  calc tensorAction Bmax ((Multiplicative.ofAdd fL, L.toGp s₀) : FrobGal) (ρ' s₀) d
      = tensorAction (R := K') Bmax ((Multiplicative.ofAdd fL, 1) : FrobGal) 1
          (tensorAction Bmax ((1, L.toGp s₀) : FrobGal) (ρ' s₀) d) := by
        rw [tensorAction_tensorAction, ← hsplit, one_mul]
    _ = tensorAction (R := K') Bmax ((Multiplicative.ofAdd fL, 1) : FrobGal) 1 d := by
        rw [hs₀_fix]

/-- Steps 2–5: given the unramified character `η` (`η(s₀) = α`), produce a nonzero vector
`v_vec ∈ Fin 2 → K'` fixed by `twistMatrixRep r η`. -/
private lemma exists_fixed_vec_twist
    (hAv : New.IsPlaceOver A v) {fL : ℕ} (hfL : v.q = ℓ ^ fL)
    (ιK : K' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (r : New.decompGroup Gal(New.Ω/F) A →* GL (Fin 2) K')
    (hr_crys : IsCrystalline (matrixRep r))
    (hr_nonneg : ∀ u : ℤ, New.Period.jump (overZp (matrixRep r)) (Algebra.ofId ℤ_[ℓ] ℂ_[ℓ]) u ≠ 0 → 0 ≤ u)
    {α β : K'} (hα_ne : α ≠ 0) (hβ_ne : β ≠ 0) (hα_ne_β : α ≠ β)
    {s₀ : New.decompGroup Gal(New.Ω/F) A} (hs₀ : New.IsFrob A v.q s₀.val⁻¹)
    (hs₀_weil : IsWeilPair (L.toGp s₀) fL)
    (hr_kill : IsKilledBy (matrixRep r) s₀ fL ((X - C α) * (X - C β)))
    (hdet_kill : IsKilledBy (detMatrixRep r) s₀ fL (X - C (α * β)))
    {η : New.decompGroup Gal(New.Ω/F) A →* K'ˣ}
    (hη_cont : Continuous (fun g : New.decompGroup Gal(New.Ω/F) A ↦ ιK (η g : K')))
    (hη_inert : ∀ g : New.decompGroup Gal(New.Ω/F) A, g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η g = 1)
    (hη_s₀ : (η s₀ : K') = α) :
    ∃ v_vec : Fin 2 → K', v_vec ≠ 0 ∧
      ∀ g : New.decompGroup Gal(New.Ω/F) A, matrixRep (twistMatrixRep r η) g v_vec = v_vec := by
  let D := New.decompGroup Gal(New.Ω/F) A
  let ρ := matrixRep r
  let ρ' := matrixRep (twistMatrixRep r η)
  have hηinv_s₀ : (η⁻¹ s₀ : K') = α⁻¹ := by
    change ((η s₀)⁻¹ : K'ˣ).val = α⁻¹
    rw [Units.val_inv_eq_inv_val, hη_s₀]
  obtain ⟨hρ'_crys, hρ'_frob⟩ :=
    twist_crystalline_and_linearFrob ιK r hr_crys hη_cont hη_inert hs₀_weil
  rw [hηinv_s₀] at hρ'_frob
  have h_comm : Commute (coeffEnd K' (Fin 2 → K') α⁻¹) (linearFrob ρ s₀ fL) :=
    commute_coeffEnd_linearFrob hr_crys.isPotentiallyCrystalline hs₀_weil α⁻¹
  have h_kill_ρ' :
      (linearFrob ρ' s₀ fL - 1) * (linearFrob ρ' s₀ fL - coeffEnd K' (Fin 2 → K') (β / α)) = 0 := by
    have h_kill_ρ : (linearFrob ρ s₀ fL - coeffEnd K' (Fin 2 → K') α) *
        (linearFrob ρ s₀ fL - coeffEnd K' (Fin 2 → K') β) = 0 := by
      have h1 := hr_kill.2
      rw [eval₂_sub_C_mul_sub_C (coeffEnd K' (Fin 2 → K')) (linearFrob ρ s₀ fL)
        (commute_coeffEnd_linearFrob hr_crys.isPotentiallyCrystalline hs₀_weil)] at h1
      exact h1
    have h_fac1 : linearFrob ρ' s₀ fL - 1 =
        coeffEnd K' (Fin 2 → K') α⁻¹ * (linearFrob ρ s₀ fL - coeffEnd K' (Fin 2 → K') α) := by
      rw [hρ'_frob, mul_sub, ← map_mul, inv_mul_cancel₀ hα_ne, map_one]
    have h_fac2 : linearFrob ρ' s₀ fL - coeffEnd K' (Fin 2 → K') (β / α) =
        coeffEnd K' (Fin 2 → K') α⁻¹ * (linearFrob ρ s₀ fL - coeffEnd K' (Fin 2 → K') β) := by
      rw [hρ'_frob, mul_sub, ← map_mul, div_eq_inv_mul]
    rw [h_fac1, h_fac2, mul_assoc, ← mul_assoc (linearFrob ρ s₀ fL - coeffEnd K' (Fin 2 → K') α)]
    have h_comm_sub : Commute (linearFrob ρ s₀ fL - coeffEnd K' (Fin 2 → K') α)
        (coeffEnd K' (Fin 2 → K') α⁻¹) := by
      refine Commute.sub_left h_comm.symm ?_
      change coeffEnd K' (Fin 2 → K') α * coeffEnd K' (Fin 2 → K') α⁻¹ =
        coeffEnd K' (Fin 2 → K') α⁻¹ * coeffEnd K' (Fin 2 → K') α
      rw [← map_mul, ← map_mul, mul_comm]
    rw [h_comm_sub.eq, mul_assoc, h_kill_ρ, mul_zero, mul_zero]
  have h_ne_βdivα : linearFrob ρ' s₀ fL ≠ coeffEnd K' (Fin 2 → K') (β / α) := by
    intro h_eq
    have hρ_eq : linearFrob ρ s₀ fL = coeffEnd K' (Fin 2 → K') β := by
      have h1 := congrArg (coeffEnd K' (Fin 2 → K') α * ·) hρ'_frob
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hα_ne, map_one, one_mul] at h1
      rw [← h1, h_eq, ← map_mul, mul_div_cancel₀ β hα_ne]
    have h_sq := det_pairing_eq_of_linearFrob_scalar r hs₀_weil hr_crys.isPotentiallyCrystalline
      hdet_kill hρ_eq
    exact hα_ne_β (mul_right_cancel₀ hβ_ne h_sq).symm
  obtain ⟨u, hu_fix, hw_ne⟩ : ∃ u ∈ fixedPeriods ρ' Bmax ⊤,
      (linearFrob ρ' s₀ fL - coeffEnd K' (Fin 2 → K') (β / α)) u ≠ 0 := by
    by_contra! h_all
    apply h_ne_βdivα
    rw [← sub_eq_zero]
    refine LinearMap.ext fun x ↦ ?_
    have hx : x ∈ Submodule.span Bmax (fixedPeriods ρ' Bmax ⊤) := hρ'_crys.ge Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem d hd => exact h_all d hd
    | zero => simp
    | add y z _ _ hy hz => simp [map_add, hy, hz]
    | smul a y _ hy => simp [map_smul, hy]
  set w := (linearFrob ρ' s₀ fL - coeffEnd K' (Fin 2 → K') (β / α)) u
  have hw_fix : w ∈ fixedPeriods ρ' Bmax ⊤ := by
    rw [mem_fixedPeriods_iff, Filter.eventually_top]
    intro g
    change tensorAction Bmax (L.toGp g) (ρ' g)
      (linearFrob ρ' s₀ fL u - coeffEnd K' (Fin 2 → K') (β / α) u) =
      linearFrob ρ' s₀ fL u - coeffEnd K' (Fin 2 → K') (β / α) u
    rw [map_sub, linearFrob_eq_phi_of_mem_fixedPeriods hρ'_crys.isPotentiallyCrystalline hs₀_weil hu_fix]
    have h_phi_comm : tensorAction Bmax (L.toGp g) (ρ' g)
        (tensorAction (R := K') Bmax ((Multiplicative.ofAdd fL, 1) : FrobGal) 1 u) =
        tensorAction (R := K') Bmax ((Multiplicative.ofAdd fL, 1) : FrobGal) 1 u := by
      change tensorAction Bmax ((1, L.toGp g) : FrobGal) (ρ' g) _ = _
      rw [tensorAction_tensorAction]
      have hcomm_fg : ((1, L.toGp g) : FrobGal) * (Multiplicative.ofAdd fL, 1) =
          (Multiplicative.ofAdd fL, 1) * (1, L.toGp g) := by simp [Prod.mul_def]
      rw [hcomm_fg, show ρ' g * 1 = 1 * ρ' g by simp, ← tensorAction_tensorAction]
      have hg_fix : tensorAction Bmax ((1, L.toGp g) : FrobGal) (ρ' g) u = u :=
        Filter.eventually_top.mp hu_fix g
      rw [hg_fix]
    have h_coef_comm : tensorAction Bmax (L.toGp g) (ρ' g)
        (coeffEnd K' (Fin 2 → K') (β / α) u) = coeffEnd K' (Fin 2 → K') (β / α) u := by
      have h_eq : ∀ z : Bmax ⊗[ℤ_[ℓ]] (Fin 2 → K'),
          tensorAction Bmax (L.toGp g) (ρ' g) (coeffEnd K' (Fin 2 → K') (β / α) z) =
            coeffEnd K' (Fin 2 → K') (β / α) (tensorAction Bmax (L.toGp g) (ρ' g) z) := by
        intro z
        induction z with
        | tmul b x => simp [tensorAction, coeffEnd_tmul]
        | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
      rw [h_eq u, Filter.eventually_top.mp hu_fix g]
    rw [h_phi_comm, h_coef_comm]
  have hw_frob : tensorAction (R := K') Bmax ((Multiplicative.ofAdd fL, 1) : FrobGal) 1 w = w := by
    rw [← linearFrob_eq_phi_of_mem_fixedPeriods hρ'_crys.isPotentiallyCrystalline hs₀_weil hw_fix]
    have h0 : (linearFrob ρ' s₀ fL - 1) w = 0 := by
      change ((linearFrob ρ' s₀ fL - 1) *
        (linearFrob ρ' s₀ fL - coeffEnd K' (Fin 2 → K') (β / α))) u = 0
      rw [h_kill_ρ', LinearMap.zero_apply]
    simpa [sub_eq_zero] using h0
  obtain ⟨v₀, hv₀_ne, hv₀_fix, hv₀_frob⟩ :=
    exists_frob_fixed_period hAv hfL hs₀ ρ' hw_ne hw_fix hw_frob
  have hηinv_units_cont : Continuous ((Units.map ιK.toMonoidHom).comp η⁻¹) :=
    continuous_units_inv_comp ιK hη_cont
  have hηinv_inert : ∀ g : D, g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η⁻¹ g = 1 :=
    fun g hg ↦ by simp [hη_inert g hg]
  have h_twist_act (g : D) (x : Fin 2 → K') : ρ' g x = (η⁻¹ g : K') • ρ g x :=
    twistMatrixRep_mulVec r η g x
  have hρ'_nonneg : ∀ u : ℤ,
      New.Period.jump (overQp ρ') (IsScalarTower.toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ]) u ≠ 0 → 0 ≤ u :=
    nonneg_jumps_overQp_of_twist hρ'_crys.isPotentiallyCrystalline hr_nonneg
      (jump_twist_unramifiedChar ιK hηinv_units_cont hηinv_inert h_twist_act)
  exact exists_fixed_vec_of_frob_fixed_period hρ'_crys.isPotentiallyCrystalline hρ'_nonneg
    hv₀_ne hv₀_fix hv₀_frob

/-- Step 6: uniqueness of the 1D `η`-eigenline `V₀ = K' • v_vec`. -/
private lemma unique_eigenline_of_slope0
    (hAv : New.IsPlaceOver A v) {fL : ℕ}
    (ιK : K' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (r : New.decompGroup Gal(New.Ω/F) A →* GL (Fin 2) K')
    (hr_cont : Continuous (fun g ↦ (r g : Matrix (Fin 2) (Fin 2) K').map ιK))
    (hr_crys : IsCrystalline (matrixRep r))
    {α β : K'} (hα_ne : α ≠ 0) (hα_ne_β : α ≠ β)
    {s₀ : New.decompGroup Gal(New.Ω/F) A} (hs₀ : New.IsFrob A v.q s₀.val⁻¹)
    (hs₀_weil : IsWeilPair (L.toGp s₀) fL)
    (hdet_kill : IsKilledBy (detMatrixRep r) s₀ fL (X - C (α * β)))
    {η : New.decompGroup Gal(New.Ω/F) A →* K'ˣ}
    (hη_cont : Continuous (fun g : New.decompGroup Gal(New.Ω/F) A ↦ ιK (η g : K')))
    (hη_inert : ∀ g : New.decompGroup Gal(New.Ω/F) A, g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η g = 1)
    (hη_s₀ : (η s₀ : K') = α)
    {v_vec : Fin 2 → K'} (hv_ne : v_vec ≠ 0)
    (hv_fix : ∀ g : New.decompGroup Gal(New.Ω/F) A, matrixRep (twistMatrixRep r η) g v_vec = v_vec)
    {V₁ : Submodule K' (Fin 2 → K')} (hV₁_rank : Module.finrank K' V₁ = 1)
    {η₁ : New.decompGroup Gal(New.Ω/F) A →* K'ˣ}
    (hV₁_act : ∀ g : New.decompGroup Gal(New.Ω/F) A, ∀ x ∈ V₁,
      (r g : Matrix (Fin 2) (Fin 2) K') *ᵥ x = (η₁ g : K') • x)
    (hη₁_inert : ∀ g : New.decompGroup Gal(New.Ω/F) A, g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η₁ g = 1)
    (hη₁_frob : ∀ s : New.decompGroup Gal(New.Ω/F) A, New.IsFrob A v.q s.val⁻¹ → (η₁ s : K') = α) :
    V₁ = Submodule.span K' {v_vec} := by
  let D := New.decompGroup Gal(New.Ω/F) A
  let V₀ : Submodule K' (Fin 2 → K') := Submodule.span K' {v_vec}
  have hV₀_rank : Module.finrank K' V₀ = 1 := finrank_span_singleton hv_ne
  obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ : ∃ v₁ ∈ V₁, v₁ ≠ 0 := by
    have h_nontriv : Nontrivial V₁ :=
      Module.nontrivial_of_finrank_pos (R := K') (by rw [hV₁_rank]; exact zero_lt_one)
    obtain ⟨⟨v₁, hv₁⟩, hv₁_ne⟩ := exists_ne (0 : V₁)
    exact ⟨v₁, hv₁, fun h0 ↦ hv₁_ne (Subtype.ext h0)⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, v₁ j ≠ 0 := by
    by_contra! hz; exact hv₁_ne (funext hz)
  have hη₁_cont : Continuous (fun g : D ↦ ιK (η₁ g : K')) := by
    have h_eq : (fun g : D ↦ ιK (η₁ g : K')) =
        fun g : D ↦ (((r g).val.map ιK) *ᵥ (fun i ↦ ιK (v₁ i))) j / ιK (v₁ j) := by
      ext g
      have hg := congrFun (hV₁_act g v₁ hv₁_mem) j
      have h_map : (((r g).val.map ιK) *ᵥ (fun i ↦ ιK (v₁ i))) j =
          ιK (((r g).val *ᵥ v₁) j) := by
        simp [Matrix.mulVec, dotProduct, map_mul]
      rw [h_map, hg, Pi.smul_apply, smul_eq_mul, map_mul,
        mul_div_cancel_right₀ _ ((map_ne_zero_iff ιK ιK.injective).mpr hj)]
    rw [h_eq]
    have h_entry (i : Fin 2) : Continuous (fun g : D ↦ ((r g).val.map ιK) j i * ιK (v₁ i)) :=
      ((continuous_apply i).comp ((continuous_apply j).comp hr_cont)).mul continuous_const
    have h_mul : Continuous (fun g : D ↦ (((r g).val.map ιK) *ᵥ (fun i ↦ ιK (v₁ i))) j) := by
      have h_fn : (fun g : D ↦ (((r g).val.map ιK) *ᵥ (fun i ↦ ιK (v₁ i))) j) =
          fun g : D ↦ ((r g).val.map ιK) j 0 * ιK (v₁ 0) + ((r g).val.map ιK) j 1 * ιK (v₁ 1) := by
        ext g
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h_fn]
      exact (h_entry 0).add (h_entry 1)
    exact h_mul.div_const (ιK (v₁ j))
  have hη₁_eq : η₁ = η := unramifiedChar_eq_of_continuous hAv ιK hs₀ hη₁_cont hη_cont
    hη₁_inert hη_inert (Units.ext ((hη₁_frob s₀ hs₀).trans hη_s₀.symm))
  rw [hη₁_eq] at hV₁_act
  by_contra hV_ne
  have hv₁_notMem : v₁ ∉ V₀ := by
    intro hv₁_in
    have hle : Submodule.span K' {v₁} ≤ V₀ :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁_in)
    have hV₁_eq : Submodule.span K' {v₁} = V₁ := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁_mem)) ?_
      rw [finrank_span_singleton hv₁_ne, hV₁_rank]
    rw [hV₁_eq] at hle
    exact hV_ne (Submodule.eq_of_le_of_finrank_eq hle (hV₁_rank.trans hV₀_rank.symm))
  have h_indep : LinearIndependent K' ![v_vec, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_sum : c 0 • v_vec + c 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra hc1_ne
      apply hv₁_notMem
      have h_eq : v₁ = (-(c 1)⁻¹ * c 0) • v_vec := by
        have := eq_neg_of_add_eq_zero_right h_sum
        have := congrArg ((c 1)⁻¹ • ·) this
        simpa [smul_smul, inv_mul_cancel₀ hc1_ne, neg_mul] using this
      rw [h_eq]
      exact Submodule.mem_span_singleton.mpr ⟨-(c 1)⁻¹ * c 0, rfl⟩
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero] at h_sum
      exact (smul_eq_zero.mp h_sum).resolve_right hv_ne
    intro i; fin_cases i <;> assumption
  have h_span_top : Submodule.span K' (Set.range ![v_vec, v₁]) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card h_indep, Fintype.card_fin, Module.finrank_fin_fun]
  let ρ' := matrixRep (twistMatrixRep r η)
  have hρ'_triv (g : D) (x : Fin 2 → K') : ρ' g x = x := by
    have hx : x ∈ Submodule.span K' (Set.range ![v_vec, v₁]) := h_span_top ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      fin_cases i
      · exact hv_fix g
      · dsimp
        rw [twistMatrixRep_mulVec]
        change (η⁻¹ g : K') • ((r g).val *ᵥ v₁) = v₁
        rw [hV₁_act g v₁ hv₁_mem, smul_smul]
        change ((η g)⁻¹ * η g : K'ˣ).val • v₁ = v₁
        simp
    | zero => simp
    | add y z _ _ hy hz => simp [map_add, hy, hz]
    | smul a y _ hy => simp [map_smul, hy]
  obtain ⟨hρ'_crys, hρ'_frob⟩ :=
    twist_crystalline_and_linearFrob ιK r hr_crys hη_cont hη_inert hs₀_weil
  have hηinv_s₀ : (η⁻¹ s₀ : K') = α⁻¹ := by
    change ((η s₀)⁻¹ : K'ˣ).val = α⁻¹
    rw [Units.val_inv_eq_inv_val, hη_s₀]
  rw [hηinv_s₀] at hρ'_frob
  have hρ'_frob_one : linearFrob ρ' s₀ fL = 1 := by
    refine LinearMap.ext fun z ↦ ?_
    induction z with
    | tmul b x =>
      have hx_fix : (1 : Bmax) ⊗ₜ[ℤ_[ℓ]] x ∈ fixedPeriods ρ' Bmax ⊤ := by
        rw [mem_fixedPeriods_iff, Filter.eventually_top]
        intro g
        simp [tensorAction, hρ'_triv g x]
      have h1 : linearFrob ρ' s₀ fL ((1 : Bmax) ⊗ₜ[ℤ_[ℓ]] x) = (1 : Bmax) ⊗ₜ[ℤ_[ℓ]] x := by
        rw [linearFrob_eq_phi_of_mem_fixedPeriods hρ'_crys.isPotentiallyCrystalline hs₀_weil hx_fix]
        simp [tensorAction]
      have hbt : b ⊗ₜ[ℤ_[ℓ]] x = b • ((1 : Bmax) ⊗ₜ[ℤ_[ℓ]] x) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [hbt, map_smul, h1]
      rfl
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hρ_eq_α : linearFrob (matrixRep r) s₀ fL = coeffEnd K' (Fin 2 → K') α := by
    have h1 := congrArg (coeffEnd K' (Fin 2 → K') α * ·) hρ'_frob
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hα_ne, map_one, one_mul, hρ'_frob_one,
      mul_one] at h1
    exact h1.symm
  have h_sq := det_pairing_eq_of_linearFrob_scalar r hs₀_weil hr_crys.isPotentiallyCrystalline
    hdet_kill hρ_eq_α
  exact hα_ne_β (mul_left_cancel₀ hα_ne h_sq)

end Proof

/-- **Seam `G-#4a` (`Rank1Slope0ColmezFontaineProp`)**: rank-1 slope-0 Colmez–Fontaine theorem
for a crystalline 2-dimensional local Galois representation over a finite extension `K' / ℚ_ℓ`. -/
theorem rank1Slope0ColmezFontaine : Lib.HilbertGalois.Rank1Slope0ColmezFontaineProp := by
  intro ℓ _ F _ _ _ v _ A hAv L fL hfL K' _ _ _ _ _ ιK r hr_cont hr_crys hr_nonneg
    k hk _ α β hα hβ s₀ hs₀ hr_kill hdet_kill
  have hfL_pos : 0 < fL := by
    by_contra h0
    have hzero : fL = 0 := by omega
    have hq1 : v.q = 1 := by simpa [hzero] using hfL
    exact absurd hq1 v.one_lt_q.ne'
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
  have h_norm_β_lt : ‖ιK β‖ < 1 := by
    rw [hβ]
    have h_ell_gt : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
    have h_exp_pos : 0 < (k - 1) * fL := Nat.mul_pos (by omega) hfL_pos
    rw [_root_.zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h_ell_gt h_exp_pos.ne')
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hβ
    have h_ell_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).pos
    exact (zpow_pos h_ell_pos _).ne hβ
  have hα_ne_β : α ≠ β := fun h_eq ↦ by linarith [hα, h_norm_β_lt, h_eq ▸ hα]
  have hs₀_weil : IsWeilPair (L.toGp s₀) fL := by
    rw [IsWeilPair, ← hfL, ← map_inv]
    exact L.isFrob_iff.mpr hs₀
  obtain ⟨η, hη_cont, _, hη_inert, hη_frob⟩ := exists_unramifiedChar hAv ιK hα hs₀
  have hη_s₀ : (η s₀ : K') = α := hη_frob s₀ hs₀
  obtain ⟨v_vec, hv_ne, hv_fix⟩ := exists_fixed_vec_twist hAv hfL ιK r hr_crys hr_nonneg
    hα_ne hβ_ne hα_ne_β hs₀ hs₀_weil hr_kill hdet_kill hη_cont hη_inert hη_s₀
  have hv_eigen (g : New.decompGroup Gal(New.Ω/F) A) :
      (r g : Matrix (Fin 2) (Fin 2) K') *ᵥ v_vec = (η g : K') • v_vec := by
    have h1 := hv_fix g
    rw [twistMatrixRep_mulVec] at h1
    have h2 := congrArg ((η g : K') • ·) h1
    change ((η g : K') • ((η⁻¹ g : K') • ((r g).val *ᵥ v_vec))) = (η g : K') • v_vec at h2
    rw [smul_smul] at h2
    change ((η g * (η g)⁻¹ : K'ˣ) : K') • ((r g).val *ᵥ v_vec) = (η g : K') • v_vec at h2
    rw [mul_inv_cancel, Units.val_one, one_smul] at h2
    exact h2
  refine ⟨Submodule.span K' {v_vec},
    ⟨finrank_span_singleton hv_ne, η, fun g x hx ↦ ?_, hη_inert, hη_frob⟩,
    fun V₁ ⟨hV₁_rank, η₁, hV₁_act, hη₁_inert, hη₁_frob⟩ ↦
      unique_eigenline_of_slope0 hAv ιK r hr_cont hr_crys hα_ne hα_ne_β hs₀ hs₀_weil hdet_kill
        hη_cont hη_inert hη_s₀ hv_ne hv_fix hV₁_rank hV₁_act hη₁_inert hη₁_frob⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [Matrix.mulVec_smul, hv_eigen g, smul_comm]

end Lib.HilbertGalois
