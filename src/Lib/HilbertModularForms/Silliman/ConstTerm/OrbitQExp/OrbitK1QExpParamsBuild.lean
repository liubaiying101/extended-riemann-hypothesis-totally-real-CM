module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParams
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1FiberInv
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence of `OrbitCuspParams` (`OrbitK1QExpParamsBuild`)

Proves `exists_orbitCuspParams` for ANY `p`-unramified cusp `g ∈ GL2Plus F`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section CuspParamsBuild

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

omit [NumberField.IsTotallyReal F] in
private lemma exists_pos_nat_forall_mem {ι : Type*} [Fintype ι]
    (L : ι → (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x : ι → F) :
    ∃ N : ℕ, 0 < N ∧ ∀ i : ι, (N : F) * x i ∈ (L i : FractionalIdeal (𝓞 F)⁰ F) := by
  let n : ι → ℕ := fun i ↦ (exists_pos_nat_mul_mem (L i) (x i)).choose
  let N : ℕ := ∏ i : ι, n i
  refine ⟨N, Finset.prod_pos fun i _ ↦ (exists_pos_nat_mul_mem (L i) (x i)).choose_spec.1, fun i ↦ ?_⟩
  obtain ⟨q, hq⟩ : n i ∣ N := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  rw [hq, Nat.cast_mul, show (n i : F) * (q : F) * x i = (q : 𝓞 F) • ((n i : F) * x i) by
    rw [Algebra.smul_def, map_natCast]; ring]
  exact Submodule.smul_mem _ _ (exists_pos_nat_mul_mem (L i) (x i)).choose_spec.2

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma nat_dvd_mul_mem {L : FractionalIdeal (𝓞 F)⁰ F} {N₁ N₂ : ℕ} (hd : N₁ ∣ N₂) {x : F}
    (hx : (N₁ : F) * x ∈ L) : (N₂ : F) * x ∈ L := by
  obtain ⟨q, rfl⟩ := hd
  rw [Nat.cast_mul, show (N₁ : F) * (q : F) * x = (q : 𝓞 F) • ((N₁ : F) * x) by
    rw [Algebra.smul_def, map_natCast]; ring]
  exact Submodule.smul_mem _ _ hx

omit [NumberField.IsTotallyReal F] in
private lemma mem_cross_of_mem {e cRat u₁ : F} (he0 : e ≠ 0) {M_W d_σ : ℕ} (r₀ : dualOneZ F)
    (h1 : (M_W : F) * (cRat * e⁻¹) ∈ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (h2 : (M_W : F) * (u₁ * cRat) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ((r₀ : F) - ((1 : ℕ) : F) * e * u₁) * (M_W : F) * ((d_σ : F) * cRat) * (((1 : ℕ) : F) * e)⁻¹ ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
  have hdd : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ = 1 :=
    mul_inv_cancel₀ (dualOneFracUnit F).ne_zero
  rw [hdd, show ((r₀ : F) - ((1 : ℕ) : F) * e * u₁) * (M_W : F) * ((d_σ : F) * cRat) * (((1 : ℕ) : F) * e)⁻¹ =
      (d_σ : 𝓞 F) • ((r₀ : F) * ((M_W : F) * (cRat * e⁻¹))) - (d_σ : 𝓞 F) • ((M_W : F) * (u₁ * cRat)) by
    rw [Algebra.smul_def, Algebra.smul_def, map_natCast]; push_cast; field_simp [he0]]
  have ht1 : (r₀ : F) * ((M_W : F) * (cRat * e⁻¹)) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← hdd]; exact FractionalIdeal.mul_mem_mul r₀.2 h1
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ht1) (Submodule.smul_mem _ _ h2)

omit [NumberField.IsTotallyReal F] in
private lemma mem_quad_of_mem {e cRat u₁ : F} (he0 : e ≠ 0) {D_half : ℕ} (r₀ : dualOneZ F)
    (h0 : (D_half : F) * (e⁻¹ * cRat) ∈ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (h1 : (D_half : F) * (2 * u₁ * cRat) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (h2 : (D_half : F) * ((e * u₁) ^ 2 / e * cRat) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    (D_half : F) * (((r₀ : F) - ((1 : ℕ) : F) * e * u₁) ^ 2 / (((1 : ℕ) : F) * e) * cRat) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  let dU := dualOneFracUnit F
  rw [show (D_half : F) * (((r₀ : F) - ((1 : ℕ) : F) * e * u₁) ^ 2 / (((1 : ℕ) : F) * e) * cRat) =
      ((r₀ : F) * (r₀ : F)) * ((D_half : F) * (e⁻¹ * cRat)) -
      (r₀ : F) * ((D_half : F) * (2 * u₁ * cRat)) + (D_half : F) * ((e * u₁) ^ 2 / e * cRat) by
    push_cast; field_simp [he0]; ring]
  have ht0 : ((r₀ : F) * (r₀ : F)) * ((D_half : F) * (e⁻¹ * cRat)) ∈ (dU : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul r₀.2 r₀.2) h0
    change _ ∈ ((dU : FractionalIdeal (𝓞 F)⁰ F) * (dU : FractionalIdeal (𝓞 F)⁰ F)) *
      (dU : FractionalIdeal (𝓞 F)⁰ F)⁻¹ at hm
    rwa [mul_assoc, mul_inv_cancel₀ dU.ne_zero, mul_one] at hm
  have ht1 : (r₀ : F) * ((D_half : F) * (2 * u₁ * cRat)) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm : (r₀ : F) * ((D_half : F) * (2 * u₁ * cRat)) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) * (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      FractionalIdeal.mul_mem_mul r₀.2 h1
    rwa [mul_one] at hm
  exact Submodule.add_mem _ (Submodule.sub_mem _ ht0 ht1) h2

/-- Existence of `OrbitCuspParams M 𝔫 c₀ g` for ANY `p`-unramified cusp `g ∈ GL2Plus F`. -/
theorem exists_orbitCuspParams (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F}
    (hg_pu : ∀ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      IsPUnramCuspMat P p 𝔫 (orbitClass 𝔫 c₀ k.2) (orbitElem M 𝔫 c₀ k.1 k.2 * g)) :
    Nonempty (OrbitCuspParams M 𝔫 c₀ g) := by
  classical
  let KIdx := OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫
  let : Fintype KIdx := Fintype.ofFinite _
  let : ∀ k : KIdx, Fintype (OrbitΩ M (orbitClass 𝔫 c₀ k.2)) := fun _ ↦ Fintype.ofFinite _
  let : ∀ k : KIdx, Fintype (OrbitT M (orbitClass 𝔫 c₀ k.2)) := fun _ ↦ Fintype.ofFinite _
  let : ∀ k : KIdx, Fintype (MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2)) := fun _ ↦ Fintype.ofFinite _
  let I_shift (k : KIdx) : FractionalIdeal (𝓞 F)⁰ F :=
    FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * orbitMOdd M (orbitClass 𝔫 c₀ k.2) : ℕ) : F) *
      (periodIdeal P (orbitClass 𝔫 c₀ k.2) : FractionalIdeal (𝓞 F)⁰ F)
  have hI_shift_ne (k : KIdx) : I_shift k ≠ 0 := mul_ne_zero
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
      (Nat.cast_ne_zero.mpr (mul_ne_zero two_ne_zero (orbitMOdd_ne_zero M _)))) (periodIdeal P _).ne_zero
  let I_shiftU (k : KIdx) : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 (I_shift k) (hI_shift_ne k)
  let m0_ex (k : KIdx) := exists_pos_nat_mul_mem (I_shiftU k) (1 : F)
  let sh_ex (k : KIdx) := exists_e12_shift_00_ne_zero (hg_pu k).1 (m0_ex k).choose_spec.1
  let m_shift (k : KIdx) : F := -((sh_ex k).choose : F)
  have hm_nat_mem (k : KIdx) : ((sh_ex k).choose : F) ∈ I_shift k := by
    have h1 : ((sh_ex k).choose : F) * (1 : F) ∈ I_shift k :=
      nat_dvd_mul_mem (sh_ex k).choose_spec.1 (m0_ex k).choose_spec.2
    simpa only [mul_one] using h1
  have hm_shift (k : KIdx) : m_shift k ∈ I_shift k := Submodule.neg_mem _ (hm_nat_mem k)
  let γ' (k : KIdx) : GL (Fin 2) F := E12 (m_shift k) * (orbitElem M 𝔫 c₀ k.1 k.2 * g)
  have hγ'_00 (k : KIdx) : ((γ' k : Matrix (Fin 2) (Fin 2) F) 0 0) ≠ 0 := (sh_ex k).choose_spec.2.2.1
  have hγ'_pu (k : KIdx) : IsPUnramCuspMat P p 𝔫 (orbitClass 𝔫 c₀ k.2) (γ' k) := by
    have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * orbitMOdd M (orbitClass 𝔫 c₀ k.2) : ℕ) : F) ≤ 1 := by
      rintro x hx; rw [FractionalIdeal.mem_spanSingleton] at hx; obtain ⟨r, rfl⟩ := hx
      exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨r * ((2 * orbitMOdd M _ : ℕ) : 𝓞 F), by
        rw [Algebra.smul_def, map_mul, map_natCast]⟩
    exact isPUnramCuspMat_e12_mul (hg_pu k)
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hle zero_le (hm_nat_mem k))
  let dU := dualOneFracUnit F
  let cRat (k : KIdx) : F := ((γ' k : Matrix (Fin 2) (Fin 2) F) 1 0) / ((γ' k : Matrix (Fin 2) (Fin 2) F) 0 0)
  let uL1 (k : KIdx) (ω : OrbitΩ M (orbitClass 𝔫 c₀ k.2)) (s : OrbitT M (orbitClass 𝔫 c₀ k.2)) : F :=
    (M.r (orbitClass 𝔫 c₀ k.2) : F) *
      (rmLevelU1 (P.t _) (M.e _) (M.r _ ^ M.i _ * (M.r _ * M.r _ * 1)) ω + rmLevelU1 (P.t _) (M.e _) (M.r _ * M.r _ * 1) s)
  let uT1 (k : KIdx) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2)) (s : OrbitT M (orbitClass 𝔫 c₀ k.2)) : F :=
    (M.r (orbitClass 𝔫 c₀ k.2) : F) * (muTorsRep t + rmLevelU1 (P.t _) (M.e _) (M.r _ * M.r _ * 1) s)
  -- Step 1: `M_W`
  obtain ⟨MW1, hMW1, h1_haL⟩ := exists_pos_nat_forall_mem
    (ι := Σ k : KIdx, OrbitΩ M (orbitClass 𝔫 c₀ k.2) × OrbitT M (orbitClass 𝔫 c₀ k.2)) (fun _ ↦ 1)
    (fun ⟨k, ω, s⟩ ↦ (M.r (orbitClass 𝔫 c₀ k.2) : F) *
      (rmLevelU0 (P.t _) (M.e _) (M.r _ ^ M.i _ * (M.r _ * M.r _ * 1)) ω + rmLevelU0 (P.t _) (M.e _) (M.r _ * M.r _ * 1) s))
  obtain ⟨MW2, hMW2, h2_haT⟩ := exists_pos_nat_forall_mem (ι := Σ k : KIdx, OrbitT M (orbitClass 𝔫 c₀ k.2))
    (fun _ ↦ 1) (fun ⟨k, s⟩ ↦ (M.r (orbitClass 𝔫 c₀ k.2) : F) * (0 + rmLevelU0 (P.t _) (M.e _) (M.r _ * M.r _ * 1) s))
  obtain ⟨MW3, hMW3, h3_c1⟩ := exists_pos_nat_forall_mem (ι := KIdx) (fun _ ↦ dU⁻¹)
    (fun k ↦ cRat k * (2 * M.e (orbitClass 𝔫 c₀ k.2))⁻¹)
  obtain ⟨MW4, hMW4, h4_cr0⟩ := exists_pos_nat_forall_mem (ι := KIdx) (fun _ ↦ dU⁻¹)
    (fun k ↦ cRat k * (M.e (orbitClass 𝔫 c₀ k.2))⁻¹)
  obtain ⟨MW5, hMW5, h5_crL⟩ := exists_pos_nat_forall_mem
    (ι := Σ k : KIdx, OrbitΩ M (orbitClass 𝔫 c₀ k.2) × OrbitT M (orbitClass 𝔫 c₀ k.2)) (fun _ ↦ 1)
    (fun ⟨k, ω, s⟩ ↦ uL1 k ω s * cRat k)
  obtain ⟨MW6, hMW6, h6_crT⟩ := exists_pos_nat_forall_mem
    (ι := Σ k : KIdx, MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2) × OrbitT M (orbitClass 𝔫 c₀ k.2)) (fun _ ↦ 1)
    (fun ⟨k, t, s⟩ ↦ uT1 k t s * cRat k)
  let mwList : List ℕ := [MW1, MW2, MW3, MW4, MW5, MW6]
  let M_W : ℕ := mwList.prod
  have hMW : 0 < M_W := List.prod_pos fun x hx ↦ by
    simp only [mwList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  -- Step 2: `M₀`
  obtain ⟨M01, hM01, h1_hbL⟩ := exists_pos_nat_forall_mem
    (ι := Σ k : KIdx, OrbitΩ M (orbitClass 𝔫 c₀ k.2) × OrbitT M (orbitClass 𝔫 c₀ k.2)) (fun _ ↦ dU)
    (fun ⟨k, ω, s⟩ ↦ M.e (orbitClass 𝔫 c₀ k.2) * uL1 k ω s)
  obtain ⟨M02, hM02, h2_hbT⟩ := exists_pos_nat_forall_mem
    (ι := Σ k : KIdx, MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2) × OrbitT M (orbitClass 𝔫 c₀ k.2)) (fun _ ↦ dU)
    (fun ⟨k, t, s⟩ ↦ M.e (orbitClass 𝔫 c₀ k.2) * uT1 k t s)
  let M₀ : ℕ := M01 * M02; have hM0 : 0 < M₀ := by positivity
  -- Step 3: `M_L` and `M_big`
  have h2MW0 : ((2 * M_W ^ 2 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  let M_L (k : KIdx) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    (toPrincipalIdeal (𝓞 F) F (Units.mk0 ((2 * M_W ^ 2 : ℕ) : F) h2MW0))⁻¹ *
      toPrincipalIdeal (𝓞 F) F (Units.mk0 (M.e (orbitClass 𝔫 c₀ k.2))
        (ne_zero_of_isTotallyPositive (M.he (orbitClass 𝔫 c₀ k.2)).2.1))
  have hm_le (k : KIdx) (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}) (m : 𝓞 F) :
      quadE21 (M.e (orbitClass 𝔫 c₀ k.2)) 1 M_W m x₀ ∈ (M_L k : FractionalIdeal (𝓞 F)⁰ F) := by
    have hq : quadE21 (M.e (orbitClass 𝔫 c₀ k.2)) 1 M_W m x₀ =
        algebraMap (𝓞 F) F (((M_W : 𝓞 F) * m + Quotient.out x₀) ^ 2) *
          (((2 * M_W ^ 2 : ℕ) : F)⁻¹ * M.e (orbitClass 𝔫 c₀ k.2)) := by
      dsimp only [quadE21]; push_cast; field_simp [Nat.cast_ne_zero.mpr hMW.ne']
    rw [hq]
    refine Submodule.smul_mem _ _ (FractionalIdeal.mul_mem_mul ?_ ?_)
    · rw [← map_inv, coe_toPrincipalIdeal, FractionalIdeal.mem_spanSingleton]; exact ⟨1, by simp⟩
    · rw [coe_toPrincipalIdeal, FractionalIdeal.mem_spanSingleton]; exact ⟨1, by simp⟩
  let scaleLat (k : KIdx) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    toPrincipalIdeal (𝓞 F) F (Units.mk0 (((γ' k : Matrix (Fin 2) (Fin 2) F) 0 0) ^ 2 / ((γ' k).det : F))
      (div_ne_zero (pow_ne_zero 2 (hγ'_00 k)) (γ' k).det.ne_zero)) * M_L k
  let levLat (k : KIdx) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    rmLevelLiftQLattice (P.t (orbitClass 𝔫 c₀ k.2)) (M.he (orbitClass 𝔫 c₀ k.2)) odd_one
      (M.hr (orbitClass 𝔫 c₀ k.2)) (M.i (orbitClass 𝔫 c₀ k.2))
  let N_sc (k : KIdx) := (exists_pos_nat_mul_le (scaleLat k) 1).choose
  let N_lv (k : KIdx) := (exists_pos_nat_mul_le (levLat k) 1).choose
  let N_big : ℕ := (∏ k : KIdx, N_sc k) * (∏ k : KIdx, N_lv k)
  have hNbig_pos : 0 < N_big := Nat.mul_pos
    (Finset.prod_pos fun k _ ↦ (exists_pos_nat_mul_le (scaleLat k) 1).choose_spec.1)
    (Finset.prod_pos fun k _ ↦ (exists_pos_nat_mul_le (levLat k) 1).choose_spec.1)
  let M_big : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    (toPrincipalIdeal (𝓞 F) F (Units.mk0 (N_big : F) (Nat.cast_ne_zero.mpr hNbig_pos.ne')))⁻¹
  have hmem_Mbig {x : F} (hx : (N_big : F) * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
      x ∈ (M_big : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hx
    dsimp only [M_big]; rw [← map_inv, coe_toPrincipalIdeal, FractionalIdeal.mem_spanSingleton]
    exact ⟨r, by rw [Algebra.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, hr,
      mul_comm, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hNbig_pos.ne')]⟩
  have hMs (k : KIdx) (ν : F) (hν : ν ∈ (M_L k : FractionalIdeal (𝓞 F)⁰ F)) :
      (((γ' k : Matrix (Fin 2) (Fin 2) F) 0 0) ^ 2 / ((γ' k).det : F)) * ν ∈ (M_big : FractionalIdeal (𝓞 F)⁰ F) :=
    hmem_Mbig (nat_dvd_mul_mem (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem N_sc (Finset.mem_univ k)) _)
      ((exists_pos_nat_mul_le (scaleLat k) 1).choose_spec.2 _
        (FractionalIdeal.mul_mem_mul (by rw [coe_toPrincipalIdeal]; exact FractionalIdeal.mem_spanSingleton_self _ _) hν)))
  have hM_lev_le (k : KIdx) : (levLat k : FractionalIdeal (𝓞 F)⁰ F) ≤ (M_big : FractionalIdeal (𝓞 F)⁰ F) := fun x hx ↦
    hmem_Mbig (nat_dvd_mul_mem (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem N_lv (Finset.mem_univ k)) _)
      ((exists_pos_nat_mul_le (levLat k) 1).choose_spec.2 x hx))
  -- Step 4: `D = 2 * D_half`
  obtain ⟨ND_t, hND_t, hDt0⟩ := exists_pos_nat_forall_mem (ι := KIdx) (fun k ↦ dU * (M_L k)⁻¹)
    (fun k ↦ ((γ' k : Matrix (Fin 2) (Fin 2) F) 0 0) * ((γ' k : Matrix (Fin 2) (Fin 2) F) 0 1) / ((γ' k).det : F))
  let clearId (k : KIdx) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    toPrincipalIdeal (𝓞 F) F (Units.mk0 ((2 * orbitMOdd M (orbitClass 𝔫 c₀ k.2) : ℕ) : F)
      (Nat.cast_ne_zero.mpr (mul_ne_zero two_ne_zero (orbitMOdd_ne_zero M _)))) *
      ((periodIdeal P (orbitClass 𝔫 c₀ k.2))⁻¹ *
        Units.mk0 (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero 𝔫.2)))
  obtain ⟨ND_cl, hND_cl, hDcl0⟩ := exists_pos_nat_forall_mem (ι := KIdx) clearId
    (fun k ↦ ((γ' k : Matrix (Fin 2) (Fin 2) F) 0 1) * ((γ' k : Matrix (Fin 2) (Fin 2) F) 1 0) ^ 2 /
      (((γ' k : Matrix (Fin 2) (Fin 2) F) 0 0) * ((γ' k).det : F)))
  obtain ⟨ND_q0, hND_q0, hDq0⟩ := exists_pos_nat_forall_mem (ι := KIdx) (fun _ ↦ dU⁻¹)
    (fun k ↦ (M.e (orbitClass 𝔫 c₀ k.2))⁻¹ * cRat k)
  obtain ⟨ND_qL1, hND_qL1, hDqL1⟩ := exists_pos_nat_forall_mem
    (ι := Σ k : KIdx, OrbitΩ M (orbitClass 𝔫 c₀ k.2) × OrbitT M (orbitClass 𝔫 c₀ k.2)) (fun _ ↦ 1)
    (fun ⟨k, ω, s⟩ ↦ 2 * uL1 k ω s * cRat k)
  obtain ⟨ND_qL2, hND_qL2, hDqL2⟩ := exists_pos_nat_forall_mem
    (ι := Σ k : KIdx, OrbitΩ M (orbitClass 𝔫 c₀ k.2) × OrbitT M (orbitClass 𝔫 c₀ k.2)) (fun _ ↦ dU)
    (fun ⟨k, ω, s⟩ ↦ (M.e (orbitClass 𝔫 c₀ k.2) * uL1 k ω s) ^ 2 / M.e (orbitClass 𝔫 c₀ k.2) * cRat k)
  obtain ⟨ND_qT1, hND_qT1, hDqT1⟩ := exists_pos_nat_forall_mem
    (ι := Σ k : KIdx, MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2) × OrbitT M (orbitClass 𝔫 c₀ k.2)) (fun _ ↦ 1)
    (fun ⟨k, t, s⟩ ↦ 2 * uT1 k t s * cRat k)
  obtain ⟨ND_qT2, hND_qT2, hDqT2⟩ := exists_pos_nat_forall_mem
    (ι := Σ k : KIdx, MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2) × OrbitT M (orbitClass 𝔫 c₀ k.2)) (fun _ ↦ dU)
    (fun ⟨k, t, s⟩ ↦ (M.e (orbitClass 𝔫 c₀ k.2) * uT1 k t s) ^ 2 / M.e (orbitClass 𝔫 c₀ k.2) * cRat k)
  obtain ⟨ND_phL, hND_phL, hDphL⟩ := exists_pos_nat_forall_mem
    (ι := Σ k : KIdx, OrbitΩ M (orbitClass 𝔫 c₀ k.2) × OrbitT M (orbitClass 𝔫 c₀ k.2)) (fun _ ↦ dU)
    (fun ⟨k, ω, s⟩ ↦
      let c_k := orbitClass 𝔫 c₀ k.2;
      let N := M.r c_k * M.r c_k * 1;
      -((((Nat.card (OrbitT M c_k) + 1) / 2 : ℕ) : F) *
        ((N : F) * M.e c_k * rmLevelU0 (P.t c_k) (M.e c_k) N s * rmLevelU1 (P.t c_k) (M.e c_k) N s) +
        (N : F) * M.e c_k * rmLevelU0 (P.t c_k) (M.e c_k) (M.r c_k ^ M.i c_k * N) ω *
          rmLevelU1 (P.t c_k) (M.e c_k) N s))
  obtain ⟨ND_phT, hND_phT, hDphT⟩ := exists_pos_nat_forall_mem
    (ι := Σ k : KIdx, OrbitT M (orbitClass 𝔫 c₀ k.2)) (fun _ ↦ dU)
    (fun ⟨k, s⟩ ↦
      let c_k := orbitClass 𝔫 c₀ k.2;
      let N := M.r c_k * M.r c_k * 1;
      -((((Nat.card (OrbitT M c_k) + 1) / 2 : ℕ) : F) *
        ((N : F) * M.e c_k * rmLevelU0 (P.t c_k) (M.e c_k) N s * rmLevelU1 (P.t c_k) (M.e c_k) N s) +
        (N : F) * M.e c_k * 0 * rmLevelU1 (P.t c_k) (M.e c_k) N s))
  let P_cards : ℕ := (∏ k : KIdx, Nat.card (OrbitT M (orbitClass 𝔫 c₀ k.2))) *
    (∏ k : KIdx, Nat.card (OrbitΩ M (orbitClass 𝔫 c₀ k.2))) *
    (∏ k : KIdx, orbitMOdd M (orbitClass 𝔫 c₀ k.2))
  have hPcards_pos : 0 < P_cards := Nat.mul_pos (Nat.mul_pos
    (Finset.prod_pos fun _ _ ↦ Nat.card_pos) (Finset.prod_pos fun _ _ ↦ Nat.card_pos))
    (Finset.prod_pos fun _ _ ↦ Nat.pos_of_ne_zero (orbitMOdd_ne_zero M _))
  let dList : List ℕ :=
    [orbitMBig M 𝔫, M₀ * M_W, M_W, P_cards, ND_t, ND_cl, ND_q0, ND_qL1, ND_qL2, ND_qT1, ND_qT2, ND_phL, ND_phT]
  let D_half : ℕ := dList.prod
  have hmb : 0 < orbitMBig M 𝔫 := Nat.pos_of_ne_zero (orbitMBig_ne_zero M 𝔫)
  have hDh_pos : 0 < D_half := List.prod_pos fun x hx ↦ by
    simp only [dList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | assumption | exact Nat.mul_pos hM0 hMW
  let D : ℕ := 2 * D_half
  have hD_half_eq : D / 2 = D_half := Nat.mul_div_right D_half two_pos
  have hDh_D : D_half ∣ D := dvd_mul_left _ _
  have hdvd_Dh {n : ℕ} (hn : n ∈ dList) : n ∣ D_half := List.dvd_prod hn
  have hdvd_D {n : ℕ} (hn : n ∈ dList) : n ∣ D := (hdvd_Dh hn).trans hDh_D
  have hdvd_MW {n : ℕ} (hn : n ∈ mwList) : n ∣ M_W := List.dvd_prod hn
  -- Step 5: `C_unit`
  let Cu (k : KIdx) : ℕ := (exists_unitSq_fiber_invariance M 𝔫 (orbitClass 𝔫 c₀ k.2) (hg_pu k).1).choose
  let C_unit : ℕ := ∏ k : KIdx, Cu k
  have hC_unit : 0 < C_unit := Finset.prod_pos fun k _ ↦
    (exists_unitSq_fiber_invariance M 𝔫 (orbitClass 𝔫 c₀ k.2) (hg_pu k).1).choose_spec.1
  have hPcards_D : P_cards ∣ D := hdvd_D (by simp only [dList, List.mem_cons, true_or, or_true])
  have hdU : (dU : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.dual ℤ ℚ 1 := Units.val_mk0 _
  refine ⟨⟨m_shift, hm_shift, hγ'_pu, hγ'_00, M_W, hMW, M₀, hM0, M_L, hm_le, M_big, hMs, hM_lev_le,
    D, by positivity, ⟨D_half, by dsimp only [D]; ring⟩,
    hdvd_D (by simp only [dList, List.mem_cons, true_or]),
    by rw [hD_half_eq]; exact hdvd_Dh (by simp only [dList, List.mem_cons, true_or, or_true]),
    hdvd_D (by simp only [dList, List.mem_cons, true_or, or_true]),
    fun k ↦ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem
      (fun l : KIdx ↦ Nat.card (OrbitT M (orbitClass 𝔫 c₀ l.2))) (Finset.mem_univ k)) _) _).trans hPcards_D,
    fun k ↦ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem
      (fun l : KIdx ↦ Nat.card (OrbitΩ M (orbitClass 𝔫 c₀ l.2))) (Finset.mem_univ k)) _) _).trans hPcards_D,
    fun k ↦ (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem
      (fun l : KIdx ↦ orbitMOdd M (orbitClass 𝔫 c₀ l.2)) (Finset.mem_univ k)) _).trans hPcards_D,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, C_unit, hC_unit, ?_⟩⟩
  · intro k ν hν
    have h1 := nat_dvd_mul_mem (hdvd_D (by simp only [dList, List.mem_cons, true_or, or_true])) (hDt0 k)
    have hm := FractionalIdeal.mul_mem_mul h1 hν
    rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, inv_mul_cancel₀ (M_L k).ne_zero, mul_one, hdU] at hm
    dsimp only [γ'] at hm ⊢
    simpa only [mul_assoc, mul_comm ν] using hm
  · intro k
    have h1 := nat_dvd_mul_mem (hdvd_D (by simp only [dList, List.mem_cons, true_or, or_true])) (hDcl0 k)
    dsimp only [clearId] at h1
    rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, coe_toPrincipalIdeal, Units.val_mk0, Units.val_mk0] at h1
    exact (mem_spanSingleton_mul_iff (Nat.cast_ne_zero.mpr (mul_ne_zero two_ne_zero (orbitMOdd_ne_zero M _)))).mp h1
  · intro k d_σ
    have h1 := nat_dvd_mul_mem (hdvd_MW (by simp only [mwList, List.mem_cons, true_or, or_true])) (h3_c1 k)
    rw [Units.val_inv_eq_inv_val, hdU] at h1
    dsimp only
    rw [show (M_W : F) ^ 2 * ((d_σ : F) * (((γ' k : Matrix (Fin 2) (Fin 2) F) 1 0) /
        ((γ' k : Matrix (Fin 2) (Fin 2) F) 0 0))) * (2 * ((1 : ℕ) : F) * M.e (orbitClass 𝔫 c₀ k.2))⁻¹ * 1 =
        ((M_W * d_σ : ℕ) : 𝓞 F) • ((M_W : F) * (cRat k * (2 * M.e (orbitClass 𝔫 c₀ k.2))⁻¹)) by
      dsimp only [cRat]; rw [Algebra.smul_def, map_natCast]; push_cast; ring]
    exact Submodule.smul_mem _ _ h1
  · intro k ω s
    have h1 := nat_dvd_mul_mem (⟨M02, rfl⟩ : M01 ∣ M₀) (h1_hbL ⟨k, ω, s⟩)
    rw [hdU] at h1; simpa only [Nat.cast_one, one_mul] using h1
  · intro k ω s; exact nat_dvd_mul_mem (hdvd_MW (by simp only [mwList, List.mem_cons, true_or])) (h1_haL ⟨k, ω, s⟩)
  · intro k d_σ ω s r₀
    exact mem_cross_of_mem (ne_zero_of_isTotallyPositive (M.he _).2.1) r₀
      (nat_dvd_mul_mem (hdvd_MW (by simp only [mwList, List.mem_cons, true_or, or_true])) (h4_cr0 k))
      (nat_dvd_mul_mem (hdvd_MW (by simp only [mwList, List.mem_cons, true_or, or_true])) (h5_crL ⟨k, ω, s⟩))
  · intro k ω s r₀; rw [hD_half_eq]
    exact mem_quad_of_mem (ne_zero_of_isTotallyPositive (M.he _).2.1) r₀
      (nat_dvd_mul_mem (hdvd_Dh (by simp only [dList, List.mem_cons, true_or, or_true])) (hDq0 k))
      (nat_dvd_mul_mem (hdvd_Dh (by simp only [dList, List.mem_cons, true_or, or_true])) (hDqL1 ⟨k, ω, s⟩))
      (nat_dvd_mul_mem (hdvd_Dh (by simp only [dList, List.mem_cons, true_or, or_true])) (hDqL2 ⟨k, ω, s⟩))
  · intro k ω s; exact nat_dvd_mul_mem (hdvd_D (by simp only [dList, List.mem_cons, true_or, or_true])) (hDphL ⟨k, ω, s⟩)
  · intro k t s
    have h1 := nat_dvd_mul_mem (⟨M01, by dsimp only [M₀]; ring⟩ : M02 ∣ M₀) (h2_hbT ⟨k, t, s⟩)
    rw [hdU] at h1; simpa only [Nat.cast_one, one_mul] using h1
  · intro k s; exact nat_dvd_mul_mem (hdvd_MW (by simp only [mwList, List.mem_cons, true_or, or_true])) (h2_haT ⟨k, s⟩)
  · intro k d_σ t s r₀
    exact mem_cross_of_mem (ne_zero_of_isTotallyPositive (M.he _).2.1) r₀
      (nat_dvd_mul_mem (hdvd_MW (by simp only [mwList, List.mem_cons, true_or, or_true])) (h4_cr0 k))
      (nat_dvd_mul_mem (hdvd_MW (by simp only [mwList, List.mem_cons, true_or, or_true])) (h6_crT ⟨k, t, s⟩))
  · intro k t s r₀; rw [hD_half_eq]
    exact mem_quad_of_mem (ne_zero_of_isTotallyPositive (M.he _).2.1) r₀
      (nat_dvd_mul_mem (hdvd_Dh (by simp only [dList, List.mem_cons, true_or, or_true])) (hDq0 k))
      (nat_dvd_mul_mem (hdvd_Dh (by simp only [dList, List.mem_cons, true_or, or_true])) (hDqT1 ⟨k, t, s⟩))
      (nat_dvd_mul_mem (hdvd_Dh (by simp only [dList, List.mem_cons, true_or, or_true])) (hDqT2 ⟨k, t, s⟩))
  · intro k s; exact nat_dvd_mul_mem (hdvd_D (by simp only [dList, List.mem_cons, true_or, or_true])) (hDphT ⟨k, s⟩)
  · intro k u hu τ
    refine (exists_unitSq_fiber_invariance M 𝔫 (orbitClass 𝔫 c₀ k.2) (hg_pu k).1).choose_spec.2 u ?_ τ
    obtain ⟨q, hq⟩ : Cu k ∣ C_unit := Finset.dvd_prod_of_mem Cu (Finset.mem_univ k)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hu
    exact Ideal.mem_span_singleton.mpr ⟨(q : 𝓞 F) * r, by rw [hr, hq, Nat.cast_mul]; ring⟩

end CuspParamsBuild

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
