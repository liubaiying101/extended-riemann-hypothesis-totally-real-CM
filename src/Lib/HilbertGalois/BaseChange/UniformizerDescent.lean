module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
public import Lib.HilbertGalois.BaseChange.UniformizerStepDescent
public import Lib.HilbertGalois.BaseChange.UniformizerTower
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
import Lib.BrumerStark.Galois.InertiaCyclotomic
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.ClassField.Local.ArtinMap
import Lib.HilbertGalois.Rational.GlueDvrHelpers
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TotallySplit

/-!
# Uniformizer `D_x`-descent to `IsOrdinaryBasisAt` in even degree

Re-exports `UniformizerStepDescent` and proves `exists_ordinaryBasisAt_even_two_places`:
varying `x ↦ u * x` (`u ∈ 𝓞_vˣ`), if `V_{u x} ≠ V_x` then `localArtin(ker(localUnitChar Q.ω v))`
acts trivially on `K'² = V_x ⊕ V_{u x}`, forcing `det(ρ(g)) = 1` on an open subgroup of inertia and
contradicting `hdet_cyc` via `Lib.BrumerStark.Galois.infinite_range_cyclotomicChar_pow_inertia`!
Hence `V_{u x} = V_x` for all `u`, so `η_x(I_F) = 1`, and dualizing produces `IsOrdinaryBasisAt`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois Lib.BrumerStark Lib.HilbertGalois.Carayol
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section UniformizerDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Even-degree two-places `IsOrdinaryBasisAt`**: varies `x ↦ u * x` (`u ∈ 𝓞_vˣ`), rules out
`V_{u x} ≠ V_x` via `hdet_cyc` and `infinite_range_cyclotomicChar_pow_inertia` (since otherwise
`localArtin(ker(localUnitChar Q.ω v))` fixes `K'² = V_x ⊕ V_{u x}` pointwise!), deduces
`η_x(I_F) = 1`, and dualizes back to `IsOrdinaryBasisAt`. -/
theorem exists_ordinaryBasisAt_even_two_places
    (hJL : QuaternionJLProp) (hCar : Carayol.CarayolSplitPrimeShimuraProp)
    {ℓ : ℕ} [Fact ℓ.Prime] (hdeg : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    {v v₀ : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (hvv₀ : v ≠ v₀) (Q : QuatOrdinaryData ℓ F k O' ι v)
    {S_bad : Finset (New.FinPlace F)} (hS_le : Q.S ⊆ S_bad)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hρ_cont : IsAdicContinuousRep ρ)
    (hρ_ss : IsSemisimpleGalRep ρ)
    (hmatch : ∀ u : New.FinPlace F, u ∉ S_bad → u.q.Prime → (ℓ : 𝓞 F) ∉ u.asIdeal →
      ∀ B : New.ClosurePlace, New.IsPlaceOver B u →
        ∀ τ : Gal(New.Ω/F), New.IsFrob B u.q τ →
          ι (Matrix.trace (ρ τ : Matrix (Fin 2) (Fin 2) O')) = Q.a_T u ∧
          ι ((ρ τ : Matrix (Fin 2) (Fin 2) O').det) = (u.q : ℂ) * Q.a_S u)
    (hdet_cyc : ∃ M : ℕ, 0 < M ∧ ∀ g : Gal(New.Ω/F),
      (ρ g : Matrix (Fin 2) (Fin 2) O').det ^ M =
        algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]) ^ ((k - 1) * M)))
    (A : New.ClosurePlace) (hA : New.IsPlaceOver A v) :
    ∃ M : GL (Fin 2) (FractionRing O'),
      IsOrdinaryBasisAt ρ A (Ideal.absNorm v.asIdeal) Q.α_v M := by
  classical
  let K' := FractionRing O'
  let D := New.decompGroup Gal(New.Ω/F) A
  let x₀ : (New.LocField v)ˣ := New.uniformizer v
  have hx₀ : Valued.v x₀.val = WithZero.exp (-1) := New.v_uniformizer v
  obtain ⟨V₀, hV₀, -⟩ := exists_unique_decomp_invariant_line_at_uniformizer
    hJL hCar hdeg heven hk_odd hk3 hι hv hv₀ hvv₀ Q hS_le hρ_cont hρ_ss hmatch A hA x₀ hx₀
  obtain ⟨hV₀_rank, η₀, hη₀_act, hη₀_frob, hη₀_ker⟩ := hV₀
  have hV₀_ne_bot : V₀ ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hV₀_rank; exact one_ne_zero hV₀_rank.symm
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV₀_ne_bot
  have hη_eq : ∀ {η : D →* K'ˣ},
      (∀ g : D, ∀ y ∈ V₀, (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) K') *ᵥ y = (η g : K') • y) →
      η = η₀ := by
    intro η hη_act
    ext g
    have h1 := (hη_act g w₀ hw₀_mem).symm.trans (hη₀_act g w₀ hw₀_mem)
    exact congrArg Units.val (Units.ext (smul_left_injective K' hw₀_ne h1))
  have hV_eq : ∀ u : (New.LocInt v)ˣ,
      IsUniformizerOrdinaryLine ρ Q.ω Q.α_v (v := v) A
        (Units.map (New.LocInt v).subtype.toMonoidHom u * x₀) V₀ := by
    intro u
    let x₁ : (New.LocField v)ˣ := Units.map (New.LocInt v).subtype.toMonoidHom u * x₀
    have hx₁ : Valued.v x₁.val = WithZero.exp (-1) := by
      rw [Units.val_mul, Valuation.map_mul, locInt_unit_val_eq_one u, one_mul, hx₀]
    obtain ⟨V₁, hV₁, -⟩ := exists_unique_decomp_invariant_line_at_uniformizer
      hJL hCar hdeg heven hk_odd hk3 hι hv hv₀ hvv₀ Q hS_le hρ_cont hρ_ss hmatch A hA x₁ hx₁
    suffices hV_same : V₁ = V₀ from hV_same ▸ hV₁
    by_contra hV_ne
    obtain ⟨hV₁_rank, η₁, hη₁_act, -, hη₁_ker⟩ := hV₁
    have h_inf : V₀ ⊓ V₁ = ⊥ := by
      by_contra hne
      have hpos : 0 < Module.finrank K' (V₀ ⊓ V₁ : Submodule K' (Fin 2 → K')) :=
        Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
      have hle : Module.finrank K' (V₀ ⊓ V₁ : Submodule K' (Fin 2 → K')) ≤ 1 :=
        (Submodule.finrank_mono inf_le_left).trans_eq hV₀_rank
      have heq1 : Module.finrank K' (V₀ ⊓ V₁ : Submodule K' (Fin 2 → K')) = 1 := by omega
      exact hV_ne ((Submodule.eq_of_le_of_finrank_eq inf_le_right (heq1.trans hV₁_rank.symm)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq inf_le_left (heq1.trans hV₀_rank.symm)))
    have h_sup : V₀ ⊔ V₁ = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      have h := Submodule.finrank_sup_add_finrank_inf_eq V₀ V₁
      rw [h_inf, finrank_bot, add_zero, hV₀_rank, hV₁_rank] at h
      exact h.trans (Module.finrank_fin_fun K').symm
    obtain ⟨_, hχ_fin⟩ := finite_range_localUnitChar Q.ω_open v
    let _ : Fintype (localUnitChar Q.ω v).range := Fintype.ofFinite _
    let N : ℕ := Nat.card (localUnitChar Q.ω v).range
    have hN_pos : 0 < N := Nat.card_pos
    obtain ⟨M_cyc, hM_pos, hM_det⟩ := hdet_cyc
    have hpow_one : ∀ g : New.inertiaGroup Gal(New.Ω/F) A,
        (New.cyclotomicChar New.Ω ℓ g.1 : ℤ_[ℓ]) ^ (N * ((k - 1) * M_cyc)) = 1 := by
      intro g
      obtain ⟨y, hy_val, hy_art⟩ :=
        hA.exists_localArtin_eq_of_mem_inertiaGroup (Γ := Gal(New.Ω/F)) g.2
      let u_g : (New.LocInt v)ˣ := unitOfValOne y hy_val
      have hu_map : Units.map (New.LocInt v).subtype.toMonoidHom u_g = y := Units.ext rfl
      have huN_ker : localUnitChar Q.ω v (u_g ^ N) = 1 := by
        rw [map_pow]
        have hc : (⟨localUnitChar Q.ω v u_g, ⟨u_g, rfl⟩⟩ : (localUnitChar Q.ω v).range) ^
            Fintype.card (localUnitChar Q.ω v).range = 1 := pow_card_eq_one
        have hc' := congrArg Subtype.val hc
        simp only [Subgroup.coe_pow, Subgroup.coe_one] at hc'
        dsimp only [N]; rw [Nat.card_eq_fintype_card]; exact hc'
      let gN : D := ⟨g.1 ^ N, pow_mem g.2.mem_decompGroup N⟩
      have hgN_art : New.localArtin Gal(New.Ω/F) A v
          (Units.map (New.LocInt v).subtype.toMonoidHom (u_g ^ N)) = gN := by
        rw [map_pow, hu_map, map_pow, hy_art]
        rfl
      have h0_fix : ∀ z ∈ V₀, (dualDecompRepK ρ A gN : Matrix (Fin 2) (Fin 2) K') *ᵥ z = z := by
        intro z hz
        rw [hη₀_act gN z hz, hη₀_ker (u_g ^ N) gN huN_ker hgN_art, Units.val_one, one_smul]
      have h1_fix : ∀ z ∈ V₁, (dualDecompRepK ρ A gN : Matrix (Fin 2) (Fin 2) K') *ᵥ z = z := by
        intro z hz
        rw [hη₁_act gN z hz, hη₁_ker (u_g ^ N) gN huN_ker hgN_art, Units.val_one, one_smul]
      have hall_fix : ∀ z : Fin 2 → K',
          (dualDecompRepK ρ A gN : Matrix (Fin 2) (Fin 2) K') *ᵥ z = z := by
        intro z
        obtain ⟨z₀, hz₀, z₁, hz₁, rfl⟩ :=
          Submodule.mem_sup.mp (h_sup ▸ Submodule.mem_top : z ∈ V₀ ⊔ V₁)
        rw [Matrix.mulVec_add, h0_fix z₀ hz₀, h1_fix z₁ hz₁]
      have hdual_one : (dualDecompRepK ρ A gN : Matrix (Fin 2) (Fin 2) K') = 1 := by
        ext i j
        have hz := congrFun (hall_fix (Pi.single j 1)) i
        simpa [Matrix.mulVec_single, mul_one, Pi.single_apply, Matrix.one_apply] using hz
      have hmat_inv_one :
          (((Matrix.GeneralLinearGroup.map (algebraMap O' K') (ρ (g.1 ^ N)))⁻¹ : GL (Fin 2) K') :
            Matrix (Fin 2) (Fin 2) K') = 1 := by
        have hT : (((Matrix.GeneralLinearGroup.map (algebraMap O' K') (ρ (g.1 ^ N)))⁻¹ : GL (Fin 2) K') :
            Matrix (Fin 2) (Fin 2) K')ᵀ = 1 := hdual_one
        simpa using congrArg Matrix.transpose hT
      have hdet_one : (ρ (g.1 ^ N) : Matrix (Fin 2) (Fin 2) O').det = 1 := by
        have hgl : Matrix.GeneralLinearGroup.map (algebraMap O' K') (ρ (g.1 ^ N)) = 1 := by
          apply inv_injective
          apply Units.ext
          simpa using hmat_inv_one
        have hmat_one : (ρ (g.1 ^ N) : Matrix (Fin 2) (Fin 2) O') = 1 := by
          ext i j
          apply IsFractionRing.injective O' K'
          have h1 : algebraMap O' K' ((ρ (g.1 ^ N) : Matrix (Fin 2) (Fin 2) O') i j) =
              (1 : Matrix (Fin 2) (Fin 2) K') i j :=
            congrFun (congrFun
              (congrArg (fun M : GL (Fin 2) K' ↦ (M : Matrix (Fin 2) (Fin 2) K')) hgl) i) j
          rw [h1, Matrix.one_apply, Matrix.one_apply]
          split_ifs <;> simp
        rw [hmat_one, Matrix.det_one]
      have hcyc_alg : algebraMap ℤ_[ℓ] O'
          ((New.cyclotomicChar New.Ω ℓ g.1 : ℤ_[ℓ]) ^ (N * ((k - 1) * M_cyc))) =
            algebraMap ℤ_[ℓ] O' 1 := by
        rw [pow_mul, ← Units.val_pow_eq_pow_val, ← map_pow, ← hM_det (g.1 ^ N), hdet_one, one_pow,
          map_one]
      exact Ribet.algebraMap_padicInt_injective_of_dvr hcyc_alg
    have hinf := Lib.BrumerStark.Galois.infinite_range_cyclotomicChar_pow_inertia hv hA
      (m := N * ((k - 1) * M_cyc)) (Nat.mul_pos hN_pos (Nat.mul_pos (by omega) hM_pos))
    have hfin : (Set.range fun g : New.inertiaGroup Gal(New.Ω/F) A ↦
        (New.cyclotomicChar New.Ω ℓ g.1 : ℤ_[ℓ]) ^ (N * ((k - 1) * M_cyc))).Finite :=
      (Set.finite_singleton (1 : ℤ_[ℓ])).subset (by rintro _ ⟨g, rfl⟩; exact hpow_one g)
    exact hinf hfin
  have hη₀_inert : ∀ g : D, g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η₀ g = 1 := by
    intro g hg_inert
    obtain ⟨y, hy_val, hy_art⟩ :=
      hA.exists_localArtin_eq_of_mem_inertiaGroup (Γ := Gal(New.Ω/F)) hg_inert
    obtain ⟨s₀, hs₀⟩ := QuotientGroup.mk_surjective (New.localArtin Gal(New.Ω/F) A v x₀)
    have hs₀_val : (η₀ s₀ : K') = algebraMap O' K' Q.α_v := hη₀_frob s₀ hs₀.symm
    let u_g : (New.LocInt v)ˣ := unitOfValOne y hy_val
    obtain ⟨_, η₁, hη₁_act, hη₁_frob, -⟩ := hV_eq u_g
    have hη₁_eq : η₁ = η₀ := hη_eq hη₁_act
    have hgs₀_art : New.localArtin Gal(New.Ω/F) A v
        (Units.map (New.LocInt v).subtype.toMonoidHom u_g * x₀) = (g * s₀ : D) := by
      rw [map_mul, show Units.map (New.LocInt v).subtype.toMonoidHom u_g = y from Units.ext rfl,
        hy_art, ← hs₀]
      rfl
    have hprod : (η₀ (g * s₀) : K') = algebraMap O' K' Q.α_v := by
      rw [← hη₁_eq]; exact hη₁_frob (g * s₀) hgs₀_art
    rw [map_mul, Units.val_mul, hs₀_val] at hprod
    have hα_ne : algebraMap O' K' Q.α_v ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O' K')).mpr Q.α_v_unit.ne_zero
    exact Units.ext (mul_right_cancel₀ hα_ne (hprod.trans (one_mul _).symm))
  have hη₀_frob_all : ∀ s : D, New.IsFrob A v.q s.val⁻¹ →
      (η₀ s : K') = algebraMap O' K' Q.α_v := by
    intro s hs
    obtain ⟨x₁, hx₁_val, hx₁_art⟩ :=
      hA.exists_localArtin_eq_of_isFrob (Γ := Gal(New.Ω/F)) (g := s.val) hs
    have hu_val : Valued.v (x₁ * x₀⁻¹).val = 1 := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hx₁_val, hx₀,
        mul_inv_cancel₀ WithZero.exp_ne_zero]
    let u₁ : (New.LocInt v)ˣ := unitOfValOne (x₁ * x₀⁻¹) hu_val
    have hx₁_eq : Units.map (New.LocInt v).subtype.toMonoidHom u₁ * x₀ = x₁ :=
      Units.ext (by simp [u₁, unitOfValOne])
    obtain ⟨_, η₁, hη₁_act, hη₁_frob, -⟩ := hV_eq u₁
    have hη₁_eq : η₁ = η₀ := hη_eq hη₁_act
    rw [← hη₁_eq]
    exact hη₁_frob s (hx₁_eq.symm ▸ hx₁_art.trans (congrArg _ (Subtype.ext rfl)))
  have hw₀_eig : ∀ g : D, (repMatrixK ρ g.1)ᵀ *ᵥ w₀ = (η₀ g⁻¹ : K') • w₀ := by
    intro g
    have h := hη₀_act g⁻¹ w₀ hw₀_mem
    have hdual : (dualDecompRepK ρ A g⁻¹ : Matrix (Fin 2) (Fin 2) K') = (repMatrixK ρ g.1)ᵀ := by
      change ((((Matrix.GeneralLinearGroup.map (algebraMap O' K') (ρ g⁻¹.1))⁻¹ : GL (Fin 2) K') :
        Matrix (Fin 2) (Fin 2) K')ᵀ) = (repMatrixK ρ g.1)ᵀ
      congr 1
      have : (ρ g⁻¹.1)⁻¹ = ρ g.1 := by rw [← map_inv]; simp
      rw [← map_inv, this]
      rfl
    rwa [hdual] at h
  let M_inv_mat : Matrix (Fin 2) (Fin 2) K' :=
    if w₀ 0 ≠ 0 then !![0, 1; w₀ 0, w₀ 1] else !![1, 0; w₀ 0, w₀ 1]
  have hdet_inv : M_inv_mat.det ≠ 0 := by
    by_cases h0 : w₀ 0 = 0
    · have h1 : w₀ 1 ≠ 0 := fun h1 ↦ hw₀_ne (by ext i; fin_cases i; exact h0; exact h1)
      simpa [M_inv_mat, h0, Matrix.det_fin_two] using h1
    · simp [M_inv_mat, h0, Matrix.det_fin_two]
  let M_inv : GL (Fin 2) K' := Matrix.GeneralLinearGroup.mkOfDetNeZero M_inv_mat hdet_inv
  refine ⟨M_inv⁻¹, fun g hg ↦ ?_⟩
  let gD : D := ⟨g, hg⟩
  have hrow1 : ∀ j' : Fin 2, (M_inv.val * repMatrixK ρ g) 1 j' = (η₀ gD⁻¹ : K') * M_inv.val 1 j' :=
    fun j' ↦ by
      have hrow_eq : M_inv.val 1 = w₀ := by
        ext k; dsimp [M_inv, M_inv_mat]; split_ifs <;> fin_cases k <;> rfl
      have he := congrFun (hw₀_eig gD) j'
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow_eq, mul_comm] using he
  have hconj_row1 : ∀ j' : Fin 2, conjByGL M_inv⁻¹ (repMatrixK ρ g) 1 j' =
      (η₀ gD⁻¹ : K') * (1 : Matrix (Fin 2) (Fin 2) K') 1 j' := fun j' ↦ by
    simp only [conjByGL, inv_inv, Matrix.mul_apply, Fin.sum_univ_two, hrow1]
    have hmul1 : M_inv.val * M_inv⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h1 := congrFun (congrFun hmul1 1) j'
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1
    rw [mul_assoc, mul_assoc, ← mul_add, h1]
  refine ⟨by simpa using hconj_row1 0, fun hin ↦ ?_, fun hfrob ↦ ?_⟩
  · have hg_inv_inert : gD⁻¹.val ∈ New.inertiaGroup Gal(New.Ω/F) A := inv_mem hin
    have h1 := hconj_row1 1
    rw [hη₀_inert gD⁻¹ hg_inv_inert, Units.val_one, Matrix.one_apply_eq, mul_one] at h1
    exact h1
  · have hg_inv_frob : New.IsFrob A v.q gD⁻¹.val⁻¹ := by simpa [gD] using hfrob
    have h1 := hconj_row1 1
    rw [hη₀_frob_all gD⁻¹ hg_inv_frob, Matrix.one_apply_eq, mul_one] at h1
    exact h1

end UniformizerDescent

end Lib.HilbertGalois.BaseChange
