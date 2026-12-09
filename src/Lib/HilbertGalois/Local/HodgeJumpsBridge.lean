module

public import Lib.GaloisRep.Main.LocalConditions
import Lib.PadicHodge.Crystalline.HodgeTateJumps

/-!
# Bridging `ℤ_[ℓ]`-, `ℚ_[ℓ]`-, and `K'`-Hodge–Tate jumps

This file shows that for a `K'`-representation `ρ` (`K' / ℚ_[ℓ]` finite):
1. `jump_overQp_eq_jump_overZp`: `ℚ_[ℓ]`- and `ℤ_[ℓ]`-Hodge–Tate jumps coincide.
2. `nonneg_jumps_overQp_of_twist`: if `ρ` has all `ℤ_[ℓ]`-jumps nonnegative and a potentially
   crystalline `ρ'` has the same jumps as `ρ` at every embedding `K' →ₐ[ℤ_[ℓ]] ℂ_[ℓ]`, then all
   `ℚ_[ℓ]`-Hodge–Tate jumps of `ρ'` are nonnegative.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertGalois.Local

open New New.Period New.GaloisRep Filter Matrix
open scoped NumberField

section HodgeJumpsBridge

variable {ℓ : ℕ} [New.ThePrime ℓ]
  {F : Type} [Field F] [Algebra F New.Ω]
  {A : New.ClosurePlace}
  [L : New.GaloisRep.PadicPlaceEmbedding F A ℓ]
  {K' : Type} [Field K'] [Algebra ℤ_[ℓ] K'] [Algebra ℚ_[ℓ] K']
  [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K']

/-- View a `K'`-representation as a `ℚ_[ℓ]`-representation. -/
abbrev overQp (ρ : Representation K' (New.decompGroup Gal(New.Ω/F) A) (Fin 2 → K')) :
    Representation ℚ_[ℓ] (New.decompGroup Gal(New.Ω/F) A) (Fin 2 → K') :=
  actionRep ℚ_[ℓ] (Fin 2 → K') ρ

/-- Restricting scalars from `ℚ_[ℓ]` to `ℤ_[ℓ]` does not change Hodge–Tate jump multiplicities,
because every `ℤ_[ℓ]`-linear map between `ℚ_[ℓ]`-vector spaces is automatically `ℚ_[ℓ]`-linear. -/
lemma jump_overQp_eq_jump_overZp
    (ρ : Representation K' (New.decompGroup Gal(New.Ω/F) A) (Fin 2 → K')) (u : ℤ) :
    New.Period.jump (overQp ρ) (IsScalarTower.toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ]) u =
      New.Period.jump (New.Period.overZp ρ) (Algebra.ofId ℤ_[ℓ] ℂ_[ℓ]) u := by
  let γQ : ℚ_[ℓ] →ₐ[ℤ_[ℓ]] ℂ_[ℓ] := IsScalarTower.toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ]
  let γZ : ℤ_[ℓ] →ₐ[ℤ_[ℓ]] ℂ_[ℓ] := Algebra.ofId ℤ_[ℓ] ℂ_[ℓ]
  let toZ (f : (Fin 2 → K') →ₛₗ[RingHomClass.toRingHom γQ] ℂ_[ℓ]) :
      (Fin 2 → K') →ₛₗ[RingHomClass.toRingHom γZ] ℂ_[ℓ] :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r x ↦ by
        have h1 : r • x = (algebraMap ℤ_[ℓ] ℚ_[ℓ] r) • x := (algebraMap_smul ℚ_[ℓ] r x).symm
        rw [h1, f.map_smulₛₗ]
        rfl }
  let fromZ (f : (Fin 2 → K') →ₛₗ[RingHomClass.toRingHom γZ] ℂ_[ℓ]) :
      (Fin 2 → K') →ₛₗ[RingHomClass.toRingHom γQ] ℂ_[ℓ] :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun q x ↦ by
        obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[ℓ]) q
        have hs0 : (algebraMap ℤ_[ℓ] ℂ_[ℓ] s.val) ≠ 0 := by
          have hs_ne : (s : ℤ_[ℓ]) ≠ 0 := nonZeroDivisors.ne_zero s.property
          exact (map_ne_zero_iff (algebraMap ℤ_[ℓ] ℂ_[ℓ])
            (FaithfulSMul.algebraMap_injective ℤ_[ℓ] ℂ_[ℓ])).mpr hs_ne
        apply mul_left_cancel₀ hs0
        have h_lhs : algebraMap ℤ_[ℓ] ℂ_[ℓ] s.val * f (q • x) = f (s.val • (q • x)) := by
          simpa [γZ, Algebra.smul_def] using (f.map_smulₛₗ s.val (q • x)).symm
        have h_smul : s.val • (q • x) = a • x := by
          rw [← algebraMap_smul ℚ_[ℓ] s.val, smul_smul, mul_comm, hs, algebraMap_smul]
        have h_rhs : algebraMap ℤ_[ℓ] ℂ_[ℓ] s.val * (γQ q * f x) = f (a • x) := by
          rw [← mul_assoc]
          have h_ring : algebraMap ℤ_[ℓ] ℂ_[ℓ] s.val * γQ q = algebraMap ℤ_[ℓ] ℂ_[ℓ] a := by
            change algebraMap ℤ_[ℓ] ℂ_[ℓ] s.val * algebraMap ℚ_[ℓ] ℂ_[ℓ] q = algebraMap ℤ_[ℓ] ℂ_[ℓ] a
            rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ] s.val,
              IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ] a, ← map_mul, mul_comm, hs]
          rw [h_ring]
          simpa [γZ, Algebra.smul_def] using (f.map_smulₛₗ a x).symm
        change algebraMap ℤ_[ℓ] ℂ_[ℓ] s.val * f (q • x) =
          algebraMap ℤ_[ℓ] ℂ_[ℓ] s.val * (γQ q * f x)
        rw [h_lhs, h_smul, h_rhs] }
  let e : hodgeTateMaps (overQp ρ) γQ u ≃ₗ[PadicAlgCl ℓ] hodgeTateMaps (overZp ρ) γZ u :=
    { toFun := fun f ↦ ⟨toZ f.val, f.property⟩
      invFun := fun f ↦ ⟨fromZ f.val, f.property⟩
      left_inv := fun f ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
      right_inv := fun f ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact LinearEquiv.finrank_eq e

/-- If `ρ` has all `ℤ_[ℓ]`-Hodge–Tate jumps nonnegative and `ρ'` is potentially crystalline with the
same jumps as `ρ` at every embedding `K' →ₐ[ℤ_[ℓ]] ℂ_[ℓ]`, then all `ℚ_[ℓ]`-Hodge–Tate jumps of
`ρ'` are nonnegative. -/
lemma nonneg_jumps_overQp_of_twist [Module.Finite ℚ_[ℓ] K']
    {ρ ρ' : Representation K' (New.decompGroup Gal(New.Ω/F) A) (Fin 2 → K')}
    (hρ'_pcr : IsPotentiallyCrystalline ρ')
    (hr_nonneg : ∀ u : ℤ,
      New.Period.jump (New.Period.overZp ρ) (Algebra.ofId ℤ_[ℓ] ℂ_[ℓ]) u ≠ 0 → 0 ≤ u)
    (h_jump_eq : ∀ (γ : K' →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ),
      New.Period.jump ρ' γ u = New.Period.jump ρ γ u) :
    ∀ u : ℤ, New.Period.jump (overQp ρ') (IsScalarTower.toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ]) u ≠ 0 →
      0 ≤ u := by
  classical
  let γQ : ℚ_[ℓ] →ₐ[ℤ_[ℓ]] ℂ_[ℓ] := IsScalarTower.toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ]
  have _ : Algebra.IsAlgebraic ℤ_[ℓ] K' :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (Algebra.IsAlgebraic.of_finite ℚ_[ℓ] K')
  have _ : Algebra.IsAlgebraic ℚ_[ℓ] K' := Algebra.IsAlgebraic.of_finite ℚ_[ℓ] K'
  have _ : Algebra.IsSeparable ℚ_[ℓ] K' := inferInstance
  let _ : Fintype (K' →ₐ[ℚ_[ℓ]] ℂ_[ℓ]) := minpoly.AlgHom.fintype ℚ_[ℓ] K' ℂ_[ℓ]
  let bK := Module.finBasis ℚ_[ℓ] K'
  let bV := Module.finBasis K' (Fin 2 → K')
  let e := bK.smulTower bV
  let f (γ : K' →ₐ[ℚ_[ℓ]] ℂ_[ℓ]) :
      (Fin 2 → K') →ₛₗ[algebraMap ℚ_[ℓ] K'] (Fin 2 → K') :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by simp [algebraMap_smul] }
  let δ (γ : K' →ₐ[ℚ_[ℓ]] ℂ_[ℓ]) : K' →ₐ[ℤ_[ℓ]] ℂ_[ℓ] := γ.restrictScalars ℤ_[ℓ]
  have _ (γ : K' →ₐ[ℚ_[ℓ]] ℂ_[ℓ]) :
      RingHomCompTriple (algebraMap ℚ_[ℓ] K') (RingHomClass.toRingHom (δ γ))
        (RingHomClass.toRingHom γQ) :=
    ⟨by ext x; simp [δ, γQ]⟩
  have h_indep : LinearIndependent ℂ_[ℓ]
      fun (a : Fin (Module.finrank ℚ_[ℓ] K') × Fin (Module.finrank K' (Fin 2 → K')))
        (l : Σ γ : K' →ₐ[ℚ_[ℓ]] ℂ_[ℓ], Fin (Module.finrank K' (Fin 2 → K'))) ↦
        δ l.fst (bV.coord l.snd (f l.fst (e a))) := by
    have h_card : Fintype.card (K' →ₐ[ℚ_[ℓ]] ℂ_[ℓ]) = Module.finrank ℚ_[ℓ] K' :=
      AlgHom.card ℚ_[ℓ] K' ℂ_[ℓ]
    let e_card : (K' →ₐ[ℚ_[ℓ]] ℂ_[ℓ]) ≃ Fin (Module.finrank ℚ_[ℓ] K') :=
      Fintype.equivOfCardEq (by simp [h_card])
    let M : Matrix (Fin (Module.finrank ℚ_[ℓ] K')) (Fin (Module.finrank ℚ_[ℓ] K')) ℂ_[ℓ] :=
      Matrix.of fun r i ↦ (e_card.symm r) (bK i)
    have hM_rows : LinearIndependent ℂ_[ℓ] (fun r i ↦ M r i) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h_lin : LinearIndependent ℂ_[ℓ] (fun γ : K' →ₐ[ℚ_[ℓ]] ℂ_[ℓ] ↦ γ.toLinearMap) :=
        linearIndependent_algHom_toLinearMap ℚ_[ℓ] K' ℂ_[ℓ]
      have h_sum_zero : ∑ γ : K' →ₐ[ℚ_[ℓ]] ℂ_[ℓ], g (e_card γ) • γ.toLinearMap = 0 := by
        apply bK.ext
        intro i
        have hi := congrFun hg i
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, AlgHom.toLinearMap_apply]
          at hi ⊢
        rw [← Equiv.sum_comp e_card.symm]
        simpa [M] using hi
      intro r
      have hr := Fintype.linearIndependent_iff.mp h_lin (fun γ ↦ g (e_card γ)) h_sum_zero
        (e_card.symm r)
      simpa using hr
    have hM_unit : IsUnit M := Matrix.linearIndependent_row_iff_isUnit.mp hM_rows
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨i₀, j₀⟩
    have h_mulVec : M *ᵥ (fun i ↦ c (i, j₀)) = 0 := by
      ext r
      have h_eval := congrFun hc ⟨e_card.symm r, j₀⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h_eval
      rw [Fintype.sum_prod_type_right] at h_eval
      have h_inner (j : Fin (Module.finrank K' (Fin 2 → K'))) :
          ∑ i, c (i, j) * (δ (e_card.symm r)) (bV.coord j₀ (f (e_card.symm r) (e (i, j)))) =
            if j = j₀ then ∑ i, M r i * c (i, j₀) else 0 := by
        split_ifs with hjj
        · subst hjj
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [e, f, δ, M, bV.coord_apply, mul_comm]
        · refine Finset.sum_eq_zero fun i _ ↦ ?_
          have h0 : bV.coord j₀ (bK i • bV j) = 0 := by
            simp [bV.coord_apply, bV.repr_self, hjj]
          simp [e, f, δ, h0]
      simp_rw [h_inner, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h_eval
      simpa [Matrix.mulVec, dotProduct] using h_eval
    have h_zero_vec : (fun i ↦ c (i, j₀)) = 0 := by
      have h1 := congrArg (hM_unit.unit⁻¹.val *ᵥ ·) h_mulVec
      rw [Matrix.mulVec_mulVec] at h1
      have hinv : hM_unit.unit⁻¹.val * M = 1 := hM_unit.val_inv_mul
      rw [hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    exact congrFun h_zero_vec i₀
  intro u hu
  obtain ⟨γ, hγ_ne⟩ : ∃ γ : K' →ₐ[ℚ_[ℓ]] ℂ_[ℓ], New.Period.jump ρ' (δ γ) u ≠ 0 :=
    New.Period.exists_jump_of_linearIndependent (τ := fun _ ↦ ρ') (fun _ ↦ hρ'_pcr) e f
      (fun _ ↦ Filter.Eventually.of_forall fun _ _ ↦ rfl) h_indep hu
  rw [h_jump_eq (δ γ) u] at hγ_ne
  obtain ⟨g, hg_mem, hg_ne⟩ : ∃ g ∈ hodgeTateMaps ρ (δ γ) u, g ≠ 0 := by
    by_contra! hz
    exact hγ_ne (New.Period.jump_eq_zero_iff.mpr hz)
  have hρ_overQp_ne : New.Period.jump (overQp ρ) γQ u ≠ 0 := by
    intro h0
    have h_all := New.Period.jump_eq_zero_iff.mp h0
    let gQ : (Fin 2 → K') →ₛₗ[RingHomClass.toRingHom γQ] ℂ_[ℓ] :=
      { toFun := g
        map_add' := g.map_add
        map_smul' := fun q x ↦ by
          have h1 : q • x = (algebraMap ℚ_[ℓ] K' q) • x := (algebraMap_smul K' q x).symm
          rw [h1, g.map_smulₛₗ]
          simp [δ, γQ] }
    have hgQ_mem : gQ ∈ hodgeTateMaps (overQp ρ) γQ u := hg_mem
    have hgQ_zero : gQ = 0 := h_all gQ hgQ_mem
    exact hg_ne (LinearMap.ext fun x ↦ DFunLike.congr_fun hgQ_zero x)
  rw [jump_overQp_eq_jump_overZp ρ u] at hρ_overQp_ne
  exact hr_nonneg u hρ_overQp_ne

end HodgeJumpsBridge

end Lib.HilbertGalois.Local
