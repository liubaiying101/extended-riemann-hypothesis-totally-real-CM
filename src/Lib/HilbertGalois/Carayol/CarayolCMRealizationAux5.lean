module

public import Lib.HilbertGalois.Carayol.CarayolBergmanWoodsHoleEllipticDual
public import Lib.HilbertGalois.Carayol.CarayolGPrimeDefs
import Lib.HilbertGalois.Carayol.CarayolQuatFundSetAux
import Lib.HilbertGalois.Carayol.CarayolSimilCharExtAux
import Lib.HilbertGalois.Carayol.CarayolSimilCongrFactor
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.RingTheory.Valuation.Basic

/-!
# Carayol CM Realization Helpers (Part 5): Neat Open Subgroup `K₀` & `carayolSimilExtend ≠ 0`

1. `carayolSimilExtend_ne_zero_of_one`: if `f_D z₀ 1 ≠ 0` with central character `ω_D` and `χ`
   extending `ω_D`, then `carayolSimilExtend f_D χ ≠ 0`.
2. `carayolNeatK0`: concrete subgroup of `carayolSimilAdelic D d` of scale `1`, integral in
   `adelicCarayolOrder 𝒪 d`, locally `≡ 1 (mod p_neat)` at `w ∣ p_neat`, and factoring into
   `idelesUnitOff ∅ ∩ ker χ_base ∩ {v (e w₁ - 1) < 1}` times `carayolDualLevel D K ω_D`.
3. `carayolNeatK0_isOpen`, `carayolNeatK0_neatLevel`, `mem_carayolNeatK0_of_splitUnitElem`,
   and `mem_carayolNeatK0_proIwahori_w1`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Matrix Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SimilExtendNonzero

theorem carayolSimilExtend_ne_zero_of_one {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f_D : UpperHalfPlane → D.QuatAdelic → V} {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) (z : UpperHalfPlane) (g : D.QuatAdelic),
      f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ : ∀ a : (New.𝔸f F)ˣ,
      χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    {z₀ : UpperHalfPlane} (hf_one : f_D z₀ 1 ≠ 0) :
    carayolSimilExtend f_D χ ≠ 0 := by
  intro hzero
  have h1 : (1 : carayolSimilAdelic D d).val =
      Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom 1 *
        carayolQuatInclAdelic D (cmCompositum F d) 1 := by simp
  have happ := carayolSimilExtend_apply hω hχ z₀ (1 : carayolSimilAdelic D d) h1
  rw [hzero] at happ
  simp only [Pi.zero_apply, map_one, Units.val_one, one_smul] at happ
  exact hf_one happ.symm

end SimilExtendNonzero

section NeatK0

private lemma carayolSimilScaleVal_one' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] :
    carayolSimilScaleVal (1 : carayolSimilAdelic D d) = 1 :=
  mul_left_cancel₀ (carayolSimilScaleVal_pos (1 : carayolSimilAdelic D d)).ne' <| by
    simpa using (carayolSimilScaleVal_mul (1 : carayolSimilAdelic D d) 1).symm

/-- Concrete open neat subgroup `K₀ ≤ G'(𝔸_f)` for a fixed auxiliary prime `p_neat`,
auxiliary split place `w₁`, base character `χ_base`, and central character `ω_D`. -/
def carayolNeatK0 {D : QuatAlg F} (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (ω_D : (New.𝔸f F)ˣ →* ℂˣ) (χ_base : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (w₁ : New.FinPlace (cmCompositum F d)) (p_neat : ℕ) :
    Subgroup (carayolSimilAdelic D d) where
  carrier := { u |
    carayolSimilScaleVal u = 1 ∧
    u.val.val ∈ adelicCarayolOrder 𝒪 d ∧
    (u⁻¹).val.val ∈ adelicCarayolOrder 𝒪 d ∧
    (∀ w : New.FinPlace (cmCompositum F d), (p_neat : 𝓞 (cmCompositum F d)) ∈ w.asIdeal →
      ∃ y ∈ localCarayolOrder 𝒪 d w,
        carayolEvalAtE D (cmCompositum F d) w u.val.val = 1 + (p_neat : New.LocField w) • y) ∧
    (∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
      χ_base e_u = 1 ∧
      q_u ∈ carayolDualLevel D K ω_D ∧
      Valued.v (e_u.val w₁ - 1) < 1) }
  one_mem' := by
    refine ⟨carayolSimilScaleVal_one', (adelicCarayolOrder 𝒪 d).one_mem,
      by simp [(adelicCarayolOrder 𝒪 d).one_mem],
      fun w _ ↦ ⟨0, (localCarayolOrder 𝒪 d w).zero_mem, by simp⟩,
      ⟨1, 1, (New.idelesUnitOff ∅).one_mem, by simp, map_one _, (carayolDualLevel D K ω_D).one_mem,
        by simp⟩⟩
  mul_mem' {u₁ u₂} h₁ h₂ := by
    rcases h₁ with ⟨hs₁, ho₁, hoi₁, hp₁, e₁, q₁, he₁, hfac₁, hχ₁, hq₁, hv₁⟩
    rcases h₂ with ⟨hs₂, ho₂, hoi₂, hp₂, e₂, q₂, he₂, hfac₂, hχ₂, hq₂, hv₂⟩
    refine ⟨by rw [carayolSimilScaleVal_mul, hs₁, hs₂, mul_one],
      (adelicCarayolOrder 𝒪 d).mul_mem ho₁ ho₂,
      by simpa [_root_.mul_inv_rev] using (adelicCarayolOrder 𝒪 d).mul_mem hoi₂ hoi₁,
      fun w hpw ↦ ?_, ?_⟩
    · obtain ⟨y₁, hy₁, hy₁_eq⟩ := hp₁ w hpw
      obtain ⟨y₂, hy₂, hy₂_eq⟩ := hp₂ w hpw
      have hpn_int : algebraMap (New.LocField w) (carayolLocalAlg D (cmCompositum F d) w)
          (p_neat : New.LocField w) ∈ localCarayolOrder 𝒪 d w := by
        have hp_i : (p_neat : New.LocField w) =
            algebraMap (New.LocInt w) (New.LocField w) p_neat := by simp
        rw [hp_i]
        exact Subring.subset_closure (Or.inl ⟨(p_neat : New.LocInt w), rfl⟩)
      let y := y₁ + y₂ + (p_neat : New.LocField w) • (y₁ * y₂)
      have hy : y ∈ localCarayolOrder 𝒪 d w := by
        refine (localCarayolOrder 𝒪 d w).add_mem ((localCarayolOrder 𝒪 d w).add_mem hy₁ hy₂) ?_
        rw [Algebra.smul_def]
        exact (localCarayolOrder 𝒪 d w).mul_mem hpn_int ((localCarayolOrder 𝒪 d w).mul_mem hy₁ hy₂)
      refine ⟨y, hy, ?_⟩
      change carayolEvalAtE D (cmCompositum F d) w (u₁.val.val * u₂.val.val) = _
      rw [map_mul, hy₁_eq, hy₂_eq]
      simp only [y, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_smul]
      abel
    · refine ⟨e₁ * e₂, q₁ * q₂, (New.idelesUnitOff ∅).mul_mem he₁ he₂, ?_,
        by rw [map_mul, hχ₁, hχ₂, mul_one], (carayolDualLevel D K ω_D).mul_mem hq₁ hq₂, ?_⟩
      · change u₁.1 * u₂.1 = _
        calc (u₁.1 * u₂.1)
            = (Units.map (carayolCMInclAdelic D _).toMonoidHom e₁ * carayolQuatInclAdelic D _ q₁) *
                (Units.map (carayolCMInclAdelic D _).toMonoidHom e₂ * carayolQuatInclAdelic D _ q₂) := by
              rw [hfac₁, hfac₂]
          _ = Units.map (carayolCMInclAdelic D _).toMonoidHom e₁ *
                (carayolQuatInclAdelic D _ q₁ * Units.map (carayolCMInclAdelic D _).toMonoidHom e₂) *
                carayolQuatInclAdelic D _ q₂ := by simp only [mul_assoc]
          _ = Units.map (carayolCMInclAdelic D _).toMonoidHom (e₁ * e₂) *
                carayolQuatInclAdelic D _ (q₁ * q₂) := by
              rw [cmIncl_comm_quatIncl, map_mul, map_mul]; simp only [mul_assoc]
      · have he1_v : Valued.v (e₁.val w₁) = 1 := New.mem_idelesUnitOff.mp he₁ w₁ (Set.notMem_empty _)
        have hdecomp : (e₁ * e₂).val w₁ - 1 = e₁.val w₁ * (e₂.val w₁ - 1) + (e₁.val w₁ - 1) := by
          change e₁.val w₁ * e₂.val w₁ - 1 = _; ring
        rw [hdecomp]
        exact Valued.v.map_add_lt (by rw [map_mul, he1_v, one_mul]; exact hv₂) hv₁
  inv_mem' {u} hu := by
    rcases hu with ⟨hs, ho, hoi, hp, e_u, q_u, he_u, hfac, hχ, hq, hv⟩
    refine ⟨by rw [carayolSimilScaleVal_inv, hs, inv_one], hoi, by simpa using ho,
      fun w hpw ↦ ?_, ?_⟩
    · obtain ⟨y, hy, hy_eq⟩ := hp w hpw
      have h_ui : carayolEvalAtE D (cmCompositum F d) w (u⁻¹).val.val ∈ localCarayolOrder 𝒪 d w :=
        hoi w
      refine ⟨-(carayolEvalAtE D (cmCompositum F d) w (u⁻¹).val.val * y),
        (localCarayolOrder 𝒪 d w).neg_mem ((localCarayolOrder 𝒪 d w).mul_mem h_ui hy), ?_⟩
      have hmul : carayolEvalAtE D (cmCompositum F d) w (u⁻¹).val.val *
          carayolEvalAtE D (cmCompositum F d) w u.val.val = 1 := by
        rw [← map_mul]; change carayolEvalAtE D _ w ((u.1⁻¹ * u.1).val) = 1
        rw [inv_mul_cancel, Units.val_one, map_one]
      have hsub : carayolEvalAtE D (cmCompositum F d) w (u⁻¹).val.val - 1 =
          -(carayolEvalAtE D (cmCompositum F d) w (u⁻¹).val.val *
            (carayolEvalAtE D (cmCompositum F d) w u.val.val - 1)) := by
        rw [mul_sub, hmul, mul_one, neg_sub]
      have heq_sub : carayolEvalAtE D (cmCompositum F d) w u.val.val - 1 =
          (p_neat : New.LocField w) • y := by rw [hy_eq]; abel
      calc carayolEvalAtE D (cmCompositum F d) w (u⁻¹).val.val
          = 1 + (carayolEvalAtE D (cmCompositum F d) w (u⁻¹).val.val - 1) := by abel
        _ = 1 + (p_neat : New.LocField w) •
              -(carayolEvalAtE D (cmCompositum F d) w (u⁻¹).val.val * y) := by
            rw [hsub, heq_sub, mul_smul_comm, smul_neg]
    · refine ⟨e_u⁻¹, q_u⁻¹, (New.idelesUnitOff ∅).inv_mem he_u, ?_,
        by rw [map_inv, hχ, inv_one], (carayolDualLevel D K ω_D).inv_mem hq, ?_⟩
      · have h_inv : (u⁻¹).1 = u.1⁻¹ := rfl
        rw [h_inv, hfac, _root_.mul_inv_rev, ← map_inv, ← map_inv, cmIncl_comm_quatIncl]
      · have hev : Valued.v (e_u⁻¹.val w₁) = 1 :=
          New.mem_idelesUnitOff.mp ((New.idelesUnitOff ∅).inv_mem he_u) w₁ (Set.notMem_empty _)
        have hmul_e : e_u⁻¹.val w₁ * e_u.val w₁ = 1 := by
          rw [← New.evalAt_apply, ← New.evalAt_apply, ← map_mul, ← Units.val_mul,
            inv_mul_cancel, Units.val_one, map_one]
        have hsub : e_u⁻¹.val w₁ - 1 = -(e_u⁻¹.val w₁ * (e_u.val w₁ - 1)) := by
          rw [mul_sub, hmul_e, mul_one, neg_sub]
        rw [hsub, Valuation.map_neg, map_mul, hev, one_mul]
        exact hv

/-- `carayolNeatK0` contains an open congruence subgroup `carayolCongruenceSimil 𝒪 d (p_neat * M)`
and is therefore open in `carayolSimilAdelic D d`. -/
theorem carayolNeatK0_contains_congr_and_isOpen {D : QuatAlg F} (𝒪 : D.QuatOrder)
    {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ} (hω_open : IsOpen (ω_D.ker : Set (New.𝔸f F)ˣ))
    {χ_base : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ_open : IsOpen (χ_base.ker : Set (New.𝔸f (cmCompositum F d))ˣ))
    (w₁ : New.FinPlace (cmCompositum F d)) {p_neat : ℕ} (hp_pos : 0 < p_neat) :
    (∃ M : ℕ, 0 < M ∧
      carayolCongruenceSimil 𝒪 d (p_neat * M) ≤
        carayolNeatK0 𝒪 K ω_D χ_base w₁ p_neat) ∧
    IsOpen (carayolNeatK0 𝒪 K ω_D χ_base w₁ p_neat : Set (carayolSimilAdelic D d)) := by
  let E := cmCompositum F d
  let K_dual := carayolDualLevel D K ω_D
  have hK_dual_open : IsOpen (K_dual : Set D.QuatAdelic) := isOpen_carayolDualLevel hKo hω_open
  obtain ⟨U₁, hU₁_open, hU₁⟩ := isOpen_unitCongrAt w₁ zero_lt_one
  let U_E : Subgroup (New.𝔸f E)ˣ := New.idelesUnitOff ∅ ⊓ χ_base.ker ⊓ U₁
  have hU_E_open : IsOpen (U_E : Set (New.𝔸f E)ˣ) :=
    ((New.isOpen_idelesUnitOff ∅).inter hχ_open).inter hU₁_open
  obtain ⟨M, hM_pos, hfac⟩ := exists_congruenceSimil_factor_mem 𝒪 d hK_dual_open hU_E_open
  have hsub : carayolCongruenceSimil 𝒪 d (p_neat * M) ≤ carayolNeatK0 𝒪 K ω_D χ_base w₁ p_neat := by
    intro u hu
    obtain ⟨hs, ⟨y, hy, hy_eq⟩, ⟨y', hy', hy'_eq⟩⟩ := hu
    have hu_M : u ∈ carayolCongruenceSimil 𝒪 d M := by
      refine ⟨hs, ⟨(p_neat : ℤ) • y, (adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy _, ?_⟩,
        ⟨(p_neat : ℤ) • y', (adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy' _, ?_⟩⟩
      · rw [hy_eq, Nat.cast_mul, mul_comm (p_neat : ℤ), mul_smul]
      · rw [hy'_eq, Nat.cast_mul, mul_comm (p_neat : ℤ), mul_smul]
    obtain ⟨e_u, q_u, he_u, hq_u, hfac_u⟩ := hfac u hu_M
    refine ⟨hs, ?_, ?_, fun w _ ↦ ?_, e_u, q_u, ?_, hfac_u, ?_, hq_u, ?_⟩
    · rw [hy_eq]
      exact (adelicCarayolOrder 𝒪 d).add_mem (adelicCarayolOrder 𝒪 d).one_mem
        ((adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy _)
    · change (u.val⁻¹ : _).val ∈ adelicCarayolOrder 𝒪 d
      rw [hy'_eq]
      exact (adelicCarayolOrder 𝒪 d).add_mem (adelicCarayolOrder 𝒪 d).one_mem
        ((adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy' _)
    · refine ⟨(M : ℤ) • carayolEvalAtE D E w y,
        (localCarayolOrder 𝒪 d w).toAddSubgroup.zsmul_mem (hy w) _, ?_⟩
      rw [hy_eq, map_add, map_one, map_zsmul]
      change 1 + ((p_neat * M : ℕ) : ℤ) • carayolEvalAtE D E w y =
        1 + (p_neat : New.LocField w) • ((M : ℤ) • carayolEvalAtE D E w y)
      simp [Nat.cast_mul, Algebra.smul_def, mul_assoc]
    · exact he_u.1.1
    · exact he_u.1.2
    · exact (hU₁ e_u).mp he_u.2 |>.2
  have hopen_congr : IsOpen (carayolCongruenceSimil 𝒪 d (p_neat * M) :
      Set (carayolSimilAdelic D d)) := by
    let α : (carayolAlg D E)ˣ := 1
    let Q : Finset ℕ := ∅
    let b : ℕ → ℤ := fun _ ↦ 0
    exact (carayolCongruenceSimil_open_and_stab 𝒪 d α Q b (Nat.mul_pos hp_pos hM_pos)).1
  let _ : ContinuousMul (carayolAdelicAlg D E) := ⟨continuous_quat_mul⟩
  have h_cont_right (u : carayolSimilAdelic D d) :
      Continuous fun x : carayolSimilAdelic D d ↦ x * u⁻¹ :=
    continuous_induced_rng.mpr (continuous_induced_dom.mul continuous_const)
  have hopen_K0 : IsOpen (carayolNeatK0 𝒪 K ω_D χ_base w₁ p_neat : Set (carayolSimilAdelic D d)) :=
    isOpen_iff_forall_mem_open.mpr fun u hu ↦
      ⟨(fun x ↦ x * u⁻¹) ⁻¹' (carayolCongruenceSimil 𝒪 d (p_neat * M) : Set (carayolSimilAdelic D d)),
        fun x hx ↦ by
          rw [← inv_mul_cancel_right x u]
          exact (carayolNeatK0 𝒪 K ω_D χ_base w₁ p_neat).mul_mem (hsub hx) hu,
        hopen_congr.preimage (h_cont_right u),
        by change u * u⁻¹ ∈ carayolCongruenceSimil 𝒪 d _; rw [mul_inv_cancel]; exact Subgroup.one_mem _⟩
  exact ⟨⟨M, hM_pos, hsub⟩, hopen_K0⟩

/-- Chooses a neat prime `p_neat` avoiding `N_ord`, `torsionOrder E_d`, `2 * [F:ℚ] + 2`, `5`,
`S_avoid`, and `w₁.below F`, and proves `CarayolGPrimeNeatLevel` for `carayolNeatK0`. -/
theorem exists_carayolNeatK0_neatLevel {D : QuatAlg F} (𝒪 : D.QuatOrder)
    {K : Subgroup D.QuatAdelic} (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (ω_D : (New.𝔸f F)ˣ →* ℂˣ) (χ_base : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (w₁ : New.FinPlace (cmCompositum F d)) (S_avoid : Finset (New.FinPlace F)) :
    ∃ p_neat : ℕ,
      p_neat.Prime ∧
      (∀ v ∈ S_avoid, (p_neat : 𝓞 F) ∉ v.asIdeal) ∧
      (p_neat : 𝓞 F) ∉ (w₁.below F).asIdeal ∧
      Nonempty { hneat : CarayolGPrimeNeatLevel D 𝒪 d (carayolNeatK0 𝒪 K ω_D χ_base w₁ p_neat) //
        hneat.p_neat = p_neat } := by
  let E := cmCompositum F d
  obtain ⟨N_ord, hN_pos, hN_coords, -⟩ := exists_carayol_neat_order_denom D 𝒪 d
  let B : ℕ := max (2 * Module.finrank ℚ F + 2)
    (max 5 (max (NumberField.Units.torsionOrder E)
      (max N_ord (max (S_avoid.sup New.FinPlace.q) (w₁.below F).q))))
  obtain ⟨p_neat, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (B + 1)
  have hp_deg : 2 * Module.finrank ℚ F + 2 ≤ p_neat := by dsimp only [B] at hp_ge; omega
  have hp_5 : 5 ≤ p_neat := by dsimp only [B] at hp_ge; omega
  have hp_tor_lt : NumberField.Units.torsionOrder E < p_neat := by dsimp only [B] at hp_ge; omega
  have hp_tor : ¬ p_neat ∣ NumberField.Units.torsionOrder E := fun hdvd ↦
    (Nat.le_of_dvd (NumberField.Units.torsionOrder_pos E) hdvd).not_gt hp_tor_lt
  have hp_Nord_lt : N_ord < p_neat := by dsimp only [B] at hp_ge; omega
  have hp_not_Nord : ¬ p_neat ∣ N_ord := fun hdvd ↦
    (Nat.le_of_dvd hN_pos hdvd).not_gt hp_Nord_lt
  have : Fact p_neat.Prime := ⟨hp_prime⟩
  have hnot_place (v : New.FinPlace F) (hv : v.q < p_neat) : (p_neat : 𝓞 F) ∉ v.asIdeal := by
    intro hmem
    have hq_dvd : p_neat ∣ v.q := (v.natCast_mem_iff_dvd hmem).mp (Ideal.absNorm_mem v.asIdeal)
    exact (Nat.le_of_dvd (lt_trans zero_lt_one v.one_lt_q) hq_dvd).not_gt hv
  refine ⟨p_neat, hp_prime, fun v hv ↦ hnot_place v (by
    have h1 := Finset.le_sup (f := New.FinPlace.q) hv; dsimp only [B] at hp_ge; omega),
    hnot_place (w₁.below F) (by dsimp only [B] at hp_ge; omega),
    ⟨⟨{ p_neat := p_neat
        hp_prime := hp_prime
        hp_deg := hp_deg
        hp_5 := hp_5
        hp_tor := hp_tor
        hK_scale := fun k hk ↦ hk.1
        hK_order := fun k hk ↦ hk.2.1
        hK_fac := fun k hk ↦ by
          obtain ⟨e_u, q_u, he_u, hfac, _, hq_u, _⟩ := hk.2.2.2.2
          exact ⟨e_u, q_u, he_u, hK_le (carayolDualLevel_le K ω_D hq_u), hfac⟩
        hK_congr_p := fun k hk w hpw ↦ ?_ }, rfl⟩⟩⟩
  obtain ⟨y, hy_ord, hy_eq⟩ := hk.2.2.2.1 w hpw
  have hN_w : Valued.v (N_ord : New.LocField w) = 1 := by
    have hp_cop : Nat.Coprime p_neat N_ord := hp_prime.coprime_iff_not_dvd.mpr hp_not_Nord
    obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_nat_coprime.mpr
      (show (p_neat : ℤ).natAbs.Coprime (N_ord : ℤ).natAbs by simpa using hp_cop)
    have hp_not_dvd : (N_ord : 𝓞 E) ∉ w.asIdeal := by
      intro hmem
      have h1 : (1 : 𝓞 E) ∈ w.asIdeal := by
        have := congrArg (Int.cast : ℤ → 𝓞 E) hab
        simp only [Int.cast_add, Int.cast_mul, Int.cast_one] at this
        rw [← this]
        exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hpw) (w.asIdeal.mul_mem_left _ hmem)
      exact (w.asIdeal.eq_top_iff_one.not.mp w.isPrime.ne_top) h1
    simpa using New.v_algebraMap_eq_one hp_not_dvd
  let z_ad : carayolAdelicAlg D E :=
    ⟨New.singleAdele w y.re, New.singleAdele w y.imI, New.singleAdele w y.imJ, New.singleAdele w y.imK⟩
  have hz_ad : z_ad ∈ adelicCarayolOrder 𝒪 d := by
    intro w'
    by_cases hw' : w' = w
    · subst hw'
      have hev : carayolEvalAtE D E w' z_ad = y := QuaternionAlgebra.ext
        (by change New.singleAdele w' y.re w' = y.re; simp)
        (by change New.singleAdele w' y.imI w' = y.imI; simp)
        (by change New.singleAdele w' y.imJ w' = y.imJ; simp)
        (by change New.singleAdele w' y.imK w' = y.imK; simp)
      rw [hev]
      exact hy_ord
    · have hev : carayolEvalAtE D E w' z_ad = 0 := QuaternionAlgebra.ext
        (by change New.singleAdele w y.re w' = 0; simp [New.singleAdele_of_ne hw'])
        (by change New.singleAdele w y.imI w' = 0; simp [New.singleAdele_of_ne hw'])
        (by change New.singleAdele w y.imJ w' = 0; simp [New.singleAdele_of_ne hw'])
        (by change New.singleAdele w y.imK w' = 0; simp [New.singleAdele_of_ne hw'])
      rw [hev]; exact (localCarayolOrder 𝒪 d w').zero_mem
  obtain ⟨_, htr_z, hnr_z⟩ := hN_coords z_ad hz_ad
  have hev_z : carayolEvalAtE D E w z_ad = y := QuaternionAlgebra.ext
    (by change New.singleAdele w y.re w = y.re; simp)
    (by change New.singleAdele w y.imI w = y.imI; simp)
    (by change New.singleAdele w y.imJ w = y.imJ; simp)
    (by change New.singleAdele w y.imK w = y.imK; simp)
  have htr_ev (z : carayolAdelicAlg D E) : (quatTrd z) w = quatTrd (carayolEvalAtE D E w z) := rfl
  have hnr_ev (z : carayolAdelicAlg D E) : (quatNrd z) w = quatNrd (carayolEvalAtE D E w z) := rfl
  have htr_y : quatTrd y ∈ New.LocInt w := by
    have h1 := New.mem_Ô.mp htr_z w
    have heq : ((N_ord : New.𝔸f E) * quatTrd z_ad) w = (N_ord : New.LocField w) * quatTrd y := by
      change (N_ord : New.LocField w) * (quatTrd z_ad) w = _
      rw [htr_ev z_ad, hev_z]
    rw [heq, map_mul, hN_w, one_mul] at h1
    exact New.mem_LocInt.mpr h1
  have hnr_y : quatNrd y ∈ New.LocInt w := by
    have h1 := New.mem_Ô.mp hnr_z w
    have heq : ((N_ord : New.𝔸f E) * quatNrd z_ad) w = (N_ord : New.LocField w) * quatNrd y := by
      change (N_ord : New.LocField w) * (quatNrd z_ad) w = _
      rw [hnr_ev z_ad, hev_z]
    rw [heq, map_mul, hN_w, one_mul] at h1
    exact New.mem_LocInt.mpr h1
  have hp_ne : (p_neat : New.LocField w) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have htr_k : quatTrd k.val.val w = 2 + (p_neat : New.LocField w) * quatTrd y := by
    rw [htr_ev, hy_eq, map_add, map_smul, smul_eq_mul]
    simp only [quatTrd, LinearMap.coe_mk, AddHom.coe_mk, QuaternionAlgebra.re_one]
    ring
  have hnr_k : quatNrd k.val.val w =
      1 + (p_neat : New.LocField w) * quatTrd y + (p_neat : New.LocField w) ^ 2 * quatNrd y := by
    rw [hnr_ev, hy_eq]
    have hst : star (1 + (p_neat : New.LocField w) • y) =
        1 + (p_neat : New.LocField w) • (star y) := by
      ext <;> simp
    have hmul : (1 + (p_neat : New.LocField w) • y) * star (1 + (p_neat : New.LocField w) • y) =
        1 + (p_neat : New.LocField w) • (y + star y) +
          ((p_neat : New.LocField w) ^ 2) • (y * star y) := by
      simp only [hst, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        smul_smul, pow_two, smul_add]
      abel
    change ((1 + (p_neat : New.LocField w) • y) * star (1 + (p_neat : New.LocField w) • y)).re = _
    rw [hmul, QuaternionAlgebra.re_add, QuaternionAlgebra.re_add, QuaternionAlgebra.re_one,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.re_smul, QuaternionAlgebra.re_add]
    have hsy_re : (star y).re = y.re := by simp
    change 1 + (p_neat : New.LocField w) * (y.re + (star y).re) +
        (p_neat : New.LocField w) ^ 2 * (y * star y).re = _
    rw [hsy_re]
    simp only [quatTrd, quatNrd, LinearMap.coe_mk, AddHom.coe_mk, MonoidWithZeroHom.coe_mk,
      ZeroHom.coe_mk]
    ring
  refine ⟨?_, ?_⟩
  · rw [htr_k, add_sub_cancel_left, mul_div_cancel_left₀ _ hp_ne]; exact htr_y
  · have hd : (quatNrd k.val.val w - 1) / (p_neat : New.LocField w) =
        quatTrd y + (p_neat : New.LocField w) * quatNrd y := by
      rw [hnr_k]; field_simp [hp_ne]; ring
    rw [hd]
    exact (New.LocInt w).toSubring.add_mem htr_y
      ((New.LocInt w).toSubring.mul_mem
        (New.mem_LocInt.mpr (Valuation.map_natCast_le_one Valued.v p_neat)) hnr_y)