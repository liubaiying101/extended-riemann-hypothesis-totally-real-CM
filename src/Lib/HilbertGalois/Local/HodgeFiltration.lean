module

public import Lib.HilbertGalois.Local.HodgeJumpsBridge
import Lib.General.Groups.ProfiniteCharacters
import Lib.General.Measure.HaarModulus
import Lib.HilbertGalois.Local.FrobFixedPeriod
import Lib.PadicHodge.Crystalline.FixedRatios
import Lib.PadicHodge.Crystalline.HodgeTateJumps
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpanningColumns

/-!
# Hodge filtration containment over `ℚ_[ℓ]` and descent of `φ`-fixed periods

This file proves `exists_fixed_vec_of_frob_fixed_period`: if `ρ'` is potentially crystalline with
all `ℚ_[ℓ]`-Hodge–Tate jumps nonnegative, then any nonzero `D`-fixed period
`v₀ ∈ Bmax ⊗_{ℤ_[ℓ]} (Fin 2 → K')` fixed by `φ ⊗ id` lies in `B_dR⁺ ⊗ V'` (via a Hodge frame over
`ℚ_[ℓ]`), hence in `1 ⊗ V'` (via `Bmax.exists_padic_eq_of_frobEnd_fixed`), yielding a nonzero
`D`-fixed vector in `Fin 2 → K'`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertGalois.Local

open New New.Period New.GaloisRep TensorProduct Filter Topology Matrix
open scoped NumberField

section HodgeFiltration

variable {ℓ : ℕ} [New.ThePrime ℓ]
  {F : Type} [Field F] [Algebra F New.Ω]
  {A : New.ClosurePlace}
  [L : New.GaloisRep.PadicPlaceEmbedding F A ℓ]

/-- Any element of `BdR` fixed by `L.toGp g` for `g` near `1` in `D` lies in `BdRPlus`. -/
private lemma exists_bdRPlus_of_eventually_fixed (x : BdR)
    (hx : ∀ᶠ g : New.decompGroup Gal(New.Ω/F) A in nearOne (New.decompGroup Gal(New.Ω/F) A),
      L.toGp g • x = x) :
    ∃ z₀ : BdRPlus, x = algebraMap BdRPlus BdR z₀ := by
  have h_nhds : ∀ᶠ g : New.Gp ℓ in 𝓝 1, g • x = x :=
    nhds_one_le_map_nearOne (New.decompGroup Gal(New.Ω/F) A) hx
  obtain ⟨Uop, hUop⟩ : ∃ Uop : OpenSubgroup (New.Gp ℓ),
      (Uop : Set (New.Gp ℓ)) ⊆ {g | g • x = x} :=
    NonarchimedeanGroup.is_nonarchimedean _ h_nhds
  let instU : OverGp Uop.toSubgroup ℓ := ⟨Uop.toSubgroup.subtype, ⟨by simpa using Uop.isOpen⟩⟩
  obtain ⟨⟨a, _⟩, ha⟩ := BdR.exists_sub_mem_of_smul_sub_mem (Γ := Uop.toSubgroup) ⊥ (x := x)
    fun g ↦ by
      have hg : instU.toGp g • x = x := hUop g.property
      simpa [sub_eq_zero] using hg
  have hza : x = algebraMap (PadicAlgCl ℓ) BdR a := sub_eq_zero.mp (by simpa using ha)
  exact ⟨algebraMap (PadicAlgCl ℓ) BdRPlus a, by
    rw [hza, ← IsScalarTower.algebraMap_apply (PadicAlgCl ℓ) BdRPlus BdR]⟩

/-- Coordinate formula for `φ ⊗ id` under `periodBasisEquiv`. -/
private lemma periodBasisEquiv_frob {R : Type*} [CommRing R] [Algebra ℤ_[ℓ] R]
    {T : Type*} [AddCommGroup T]
    [Module ℤ_[ℓ] T] [Module ℚ_[ℓ] T] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] T]
    [Module R T] [IsScalarTower ℤ_[ℓ] R T]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ_[ℓ] T)
    (z : Bmax ⊗[ℤ_[ℓ]] T) (i : ι) :
    periodBasisEquiv b
      (tensorAction (R := R) Bmax ((Multiplicative.ofAdd 1, 1) : FrobGal) 1 z) i =
      frobEnd (periodBasisEquiv b z i) := by
  induction z with
  | tmul c x =>
    rw [tensorAction, TensorProduct.map_tmul]
    change periodBasisEquiv b ((frobEnd c) ⊗ₜ[ℤ_[ℓ]] x) i =
      frobEnd (periodBasisEquiv b (c ⊗ₜ[ℤ_[ℓ]] x) i)
    rw [periodBasisEquiv_tmul, periodBasisEquiv_tmul, map_mul]
    have hfix : frobEnd (algebraMap ℚ_[ℓ] Bmax (b.repr x i)) =
        algebraMap ℚ_[ℓ] Bmax (b.repr x i) :=
      smul_algebraMap ((Multiplicative.ofAdd 1, 1) : FrobGal) (b.repr x i)
    rw [hfix]
  | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]

variable {K' : Type} [Field K'] [Algebra ℤ_[ℓ] K'] [Algebra ℚ_[ℓ] K']
  [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K']

/-- Coordinate formula for the Galois action under `periodBasisEquiv`. -/
private lemma periodBasisEquiv_gal
    (ρ' : Representation K' (New.decompGroup Gal(New.Ω/F) A) (Fin 2 → K'))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ_[ℓ] (Fin 2 → K'))
    (g : New.decompGroup Gal(New.Ω/F) A) (z : Bmax ⊗[ℤ_[ℓ]] (Fin 2 → K')) :
    periodBasisEquiv b (tensorAction Bmax (L.toGp g) (ρ' g) z) =
      ((overQp ρ' g).toMatrix b b).map (algebraMap ℚ_[ℓ] Bmax) *ᵥ
        (L.toGp g • periodBasisEquiv b z) := by
  induction z with
  | tmul c x =>
    ext i
    rw [tensorAction, TensorProduct.map_tmul]
    change periodBasisEquiv b ((L.toGp g • c) ⊗ₜ[ℤ_[ℓ]] ρ' g x) i = _
    rw [periodBasisEquiv_tmul]
    have h_repr : b.repr (ρ' g x) i = ∑ j : ι, (overQp ρ' g).toMatrix b b i j * b.repr x j := by
      simpa [Matrix.mulVec, dotProduct] using
        (congrFun (LinearMap.toMatrix_mulVec_repr b b (overQp ρ' g) x) i).symm
    rw [h_repr, map_sum, Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply,
      periodBasisEquiv_tmul, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfix : L.toGp g • algebraMap ℚ_[ℓ] Bmax (b.repr x j) =
        algebraMap ℚ_[ℓ] Bmax (b.repr x j) :=
      smul_algebraMap ((1, L.toGp g) : FrobGal) (b.repr x j)
    rw [smul_mul', hfix]
    ring
  | add z₁ z₂ h₁ h₂ => simp [map_add, smul_add, Matrix.mulVec_add, h₁, h₂]

/-- A potentially crystalline `ρ'` with nonnegative `ℚ_[ℓ]`-Hodge–Tate jumps admits a `BdRPlus`
matrix `H_plus` whose image `H` in `Matrix ι ι BdR` is invertible and satisfies the Hodge frame
equation near `1`. -/
private lemma exists_integral_hodgeMatrix
    {ρ' : Representation K' (New.decompGroup Gal(New.Ω/F) A) (Fin 2 → K')}
    (hρ'_pcr : IsPotentiallyCrystalline ρ')
    (h_nonneg : ∀ u : ℤ,
      New.Period.jump (overQp ρ') (IsScalarTower.toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ]) u ≠ 0 → 0 ≤ u)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ_[ℓ] (Fin 2 → K')) :
    ∃ H_plus : Matrix ι ι BdRPlus,
      IsUnit (H_plus.map (algebraMap BdRPlus BdR)) ∧
      ∀ᶠ g : New.decompGroup Gal(New.Ω/F) A in nearOne (New.decompGroup Gal(New.Ω/F) A),
        ((overQp ρ' g).toMatrix b b).map (algebraMap ℚ_[ℓ] BdR) *
          (L.toGp g • H_plus.map (algebraMap BdRPlus BdR)) =
          H_plus.map (algebraMap BdRPlus BdR) := by
  classical
  let D := New.decompGroup Gal(New.Ω/F) A
  let M (g : D) : Matrix ι ι ℚ_[ℓ] := (overQp ρ' g).toMatrix b b
  let δQ : ℚ_[ℓ] →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ := IsScalarTower.toAlgHom ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)
  let γQ : ℚ_[ℓ] →ₐ[ℤ_[ℓ]] ℂ_[ℓ] := IsScalarTower.toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ]
  have hδ : ∀ a : ℚ_[ℓ], γQ a = (δQ a : ℂ_[ℓ]) := fun a ↦
    IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ] a
  have h_pcr_Q : IsPotentiallyCrystalline (overQp ρ') := hρ'_pcr
  have h_span := h_pcr_Q.top_le_span_fixed b δQ
  obtain ⟨U, hU⟩ := TauCeti.exists_gl_forall_col_mem_of_span h_span
  have hU_inv : ∀ᶠ g : D in nearOne D,
      ((M g).map δQ).map (algebraMap (PadicAlgCl ℓ) BdR) *
        U.val.map (fun x : BdR ↦ L.toGp g • x) = U.val :=
    (Filter.eventually_all.mpr hU).mono fun _ hg ↦ Matrix.ext_col hg
  obtain ⟨Y, W, k_wt, h_hodge⟩ :=
    New.Period.exists_isHodgeFrame D le_rfl U.isUnit hU_inv
  have h_jumps_k : HasJumps (overQp ρ') γQ (Finset.univ.val.map k_wt) := by
    let _ : Algebra.IsAlgebraic ℤ_[ℓ] ℚ_[ℓ] :=
      IsFractionRing.comap_isAlgebraic_iff.mpr (Algebra.IsAlgebraic.of_finite ℚ_[ℓ] ℚ_[ℓ])
    let P : GL ι ℂ_[ℓ] := Matrix.GeneralLinearGroup.map thetaBdR h_hodge.isUnit.unit
    have h_frame : ∀ᶠ g : D in nearOne D,
        IsHodgeTateFrame ((M g).map γQ) (P : Matrix ι ι ℂ_[ℓ]) k_wt (L.toGp g) := by
      refine h_hodge.eventually_mul_smul_eq.mono fun g hg ↦ ?_
      convert isHodgeTateFrame_of_hodgeMatrix hg using 1
      · ext r s
        simp only [Matrix.map_apply, Algebra.cast, hδ]
        rfl
      · rfl
    exact (hasJumps_of_rows b P⁻¹ k_wt
      (h_frame.mono fun _ ↦ inv_mul_apply_of_isHodgeTateFrame)).1
  have hk_nonneg (i : ι) : 0 ≤ k_wt i := by
    refine h_nonneg (k_wt i) ?_
    rw [h_jumps_k (k_wt i)]
    exact (Multiset.count_pos.mpr (Multiset.mem_map_of_mem k_wt (Finset.mem_univ i))).ne'
  let H_plus : Matrix ι ι BdRPlus := W * Matrix.diagonal fun i ↦ tPeriod ^ (k_wt i).toNat
  have hH_map : H_plus.map (algebraMap BdRPlus BdR) = hodgeMatrix W k_wt := by
    dsimp only [H_plus, hodgeMatrix]
    rw [Matrix.map_mul]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.diagonal_apply, apply_ite]
    split_ifs with hij
    · rw [map_pow]
      have h_eq : ((k_wt i).toNat : ℤ) = k_wt i := Int.toNat_of_nonneg (hk_nonneg i)
      rw [← h_eq, zpow_natCast]
      rfl
    · exact map_zero _
  have hH_unit : IsUnit (hodgeMatrix W k_wt) := by
    rw [← h_hodge.mul_map_eq]
    refine U.isUnit.mul ?_
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : ((algebraMap (PadicAlgCl ℓ) BdR).mapMatrix Y.1).det = 1 := by
      rw [← RingHom.map_det, Y.2, map_one]
    exact hdet ▸ isUnit_one
  refine ⟨H_plus, hH_map.symm ▸ hH_unit, ?_⟩
  rw [hH_map]
  refine h_hodge.eventually_mul_smul_eq.mono fun g hg ↦ ?_
  have hM_bdR : ((M g).map δQ).map (algebraMap (PadicAlgCl ℓ) BdR) =
      (M g).map (algebraMap ℚ_[ℓ] BdR) := by
    ext r s
    exact (IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) BdR (M g r s)).symm
  simpa only [hM_bdR] using hg

variable [Module.Finite ℚ_[ℓ] K']

/-- If `ρ'` is potentially crystalline with all `ℚ_[ℓ]`-Hodge–Tate jumps nonnegative, then any
nonzero `D`-fixed period `v₀ ∈ Bmax ⊗_{ℤ_[ℓ]} (Fin 2 → K')` fixed by `φ ⊗ id` comes from a nonzero
`D`-fixed vector in `Fin 2 → K'`. -/
lemma exists_fixed_vec_of_frob_fixed_period
    {ρ' : Representation K' (New.decompGroup Gal(New.Ω/F) A) (Fin 2 → K')}
    (hρ'_pcr : IsPotentiallyCrystalline ρ')
    (h_nonneg : ∀ u : ℤ,
      New.Period.jump (overQp ρ') (IsScalarTower.toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ]) u ≠ 0 → 0 ≤ u)
    {v₀ : Bmax ⊗[ℤ_[ℓ]] (Fin 2 → K')} (hv₀_ne : v₀ ≠ 0)
    (hv₀_fix : v₀ ∈ fixedPeriods ρ' Bmax ⊤)
    (hv₀_frob : tensorAction (R := K') Bmax ((Multiplicative.ofAdd 1, 1) : FrobGal) 1 v₀ = v₀) :
    ∃ x : Fin 2 → K', x ≠ 0 ∧ ∀ g : New.decompGroup Gal(New.Ω/F) A, ρ' g x = x := by
  classical
  let D := New.decompGroup Gal(New.Ω/F) A
  let b := Module.finBasis ℚ_[ℓ] (Fin 2 → K')
  let ι := Fin (Module.finrank ℚ_[ℓ] (Fin 2 → K'))
  let eB : Bmax ⊗[ℤ_[ℓ]] (Fin 2 → K') ≃ₗ[Bmax] (ι → Bmax) := periodBasisEquiv b
  let M (g : D) : Matrix ι ι ℚ_[ℓ] := (overQp ρ' g).toMatrix b b
  let y : ι → Bmax := eB v₀
  have hy_frob (i : ι) : frobEnd (y i) = y i := by
    rw [← periodBasisEquiv_frob (R := K') b v₀ i, hv₀_frob]
  let y_dR : ι → BdR := fun i ↦ algebraMap Bmax BdR (y i)
  have hy_dR_gal (g : D) :
      (M g).map (algebraMap ℚ_[ℓ] BdR) *ᵥ (L.toGp g • y_dR) = y_dR := by
    have hg : (M g).map (algebraMap ℚ_[ℓ] Bmax) *ᵥ (L.toGp g • y) = y := by
      rw [← periodBasisEquiv_gal ρ' b g v₀, Filter.eventually_top.mp hv₀_fix g]
    ext i
    have hgi := congrArg (algebraMap Bmax BdR) (congrFun hg i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, map_sum,
      map_mul] at hgi ⊢
    change _ = algebraMap Bmax BdR (y i)
    rw [← hgi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [IsScalarTower.algebraMap_apply ℚ_[ℓ] Bmax BdR,
      show L.toGp g • y_dR j = algebraMap Bmax BdR (L.toGp g • y j) from
        smul_algebraMap_eq_algebraMap_smul (L.toGp g) (y j)]
  obtain ⟨H_plus, hH_unit, hH_eq⟩ := exists_integral_hodgeMatrix hρ'_pcr h_nonneg b
  let H : Matrix ι ι BdR := H_plus.map (algebraMap BdRPlus BdR)
  let z : ι → BdR := hH_unit.unit⁻¹.val *ᵥ y_dR
  have hz_eq : H *ᵥ z = y_dR := by
    have hmul : H * hH_unit.unit⁻¹.val = 1 := hH_unit.mul_val_inv
    rw [show H *ᵥ z = (H * hH_unit.unit⁻¹.val) *ᵥ y_dR from Matrix.mulVec_mulVec y_dR H _,
      hmul, Matrix.one_mulVec]
  have hz_fix : ∀ᶠ g : D in nearOne D, L.toGp g • z = z := by
    refine hH_eq.mono fun g hg ↦ ?_
    have h_act : H *ᵥ (L.toGp g • z) = H *ᵥ z := by
      have h_smul_mv : L.toGp g • (H *ᵥ z) = (L.toGp g • H) *ᵥ (L.toGp g • z) := by
        ext i
        simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Finset.smul_sum, smul_mul']
        rfl
      calc H *ᵥ (L.toGp g • z)
          = ((M g).map (algebraMap ℚ_[ℓ] BdR) * (L.toGp g • H)) *ᵥ (L.toGp g • z) := by rw [hg]
        _ = (M g).map (algebraMap ℚ_[ℓ] BdR) *ᵥ ((L.toGp g • H) *ᵥ (L.toGp g • z)) :=
            (Matrix.mulVec_mulVec ..).symm
        _ = (M g).map (algebraMap ℚ_[ℓ] BdR) *ᵥ (L.toGp g • (H *ᵥ z)) := by rw [← h_smul_mv]
        _ = y_dR := by rw [hz_eq, hy_dR_gal g]
        _ = H *ᵥ z := hz_eq.symm
    have h1 := congrArg (hH_unit.unit⁻¹.val *ᵥ ·) h_act
    have hinv : hH_unit.unit⁻¹.val * H = 1 := hH_unit.val_inv_mul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
    exact h1
  have hz_in_plus (i : ι) : ∃ z₀ : BdRPlus, z i = algebraMap BdRPlus BdR z₀ :=
    exists_bdRPlus_of_eventually_fixed (z i) (hz_fix.mono fun g hg ↦ congrFun hg i)
  choose z_plus hz_plus using hz_in_plus
  have hy_in_Qp (i : ι) : ∃ c : ℚ_[ℓ], algebraMap ℚ_[ℓ] Bmax c = y i := by
    have hy_dR_eq : algebraMap Bmax BdR (y i) = algebraMap BdRPlus BdR ((H_plus *ᵥ z_plus) i) := by
      change y_dR i = _
      rw [← hz_eq]
      simp [H, Matrix.mulVec, dotProduct, hz_plus, map_sum, map_mul]
      rfl
    exact Bmax.exists_padic_eq_of_frobEnd_fixed (hy_frob i) hy_dR_eq
  choose c hc using hy_in_Qp
  let x : Fin 2 → K' := ∑ i : ι, c i • b i
  have h1_tmul_x : (1 : Bmax) ⊗ₜ[ℤ_[ℓ]] x = v₀ := by
    apply eB.injective
    ext i
    rw [periodBasisEquiv_tmul, one_mul]
    have hrepr : b.repr x i = c i := by simp [x, map_sum, map_smul, Finsupp.single_apply]
    rw [hrepr, hc i]
  have hx_ne : x ≠ 0 := by
    intro h0
    apply hv₀_ne
    rw [← h1_tmul_x, h0, tmul_zero]
  refine ⟨x, hx_ne, fun g ↦ ?_⟩
  have h_tmul_eq : (1 : Bmax) ⊗ₜ[ℤ_[ℓ]] ρ' g x = (1 : Bmax) ⊗ₜ[ℤ_[ℓ]] x := by
    calc (1 : Bmax) ⊗ₜ[ℤ_[ℓ]] ρ' g x
        = tensorAction Bmax (L.toGp g) (ρ' g) ((1 : Bmax) ⊗ₜ[ℤ_[ℓ]] x) := by
          simp [tensorAction]
      _ = tensorAction Bmax (L.toGp g) (ρ' g) v₀ := by rw [h1_tmul_x]
      _ = v₀ := Filter.eventually_top.mp hv₀_fix g
      _ = (1 : Bmax) ⊗ₜ[ℤ_[ℓ]] x := h1_tmul_x.symm
  apply b.repr.injective
  ext i
  have h_eB := congrFun (congrArg eB h_tmul_eq) i
  rw [periodBasisEquiv_tmul, periodBasisEquiv_tmul, one_mul, one_mul] at h_eB
  exact (FaithfulSMul.algebraMap_injective ℚ_[ℓ] Bmax) h_eB

end HodgeFiltration

end Lib.HilbertGalois.Local
