module

public import Lib.HilbertGalois.Carayol.CarayolSimilCongr
import Lib.HilbertGalois.Carayol.CarayolSimilFactor
import Lib.HilbertGalois.Carayol.CarayolSimilHilbert90Congr
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Congruence-Level Factorization of `carayolCongruenceSimil 𝒪 d M`

Proves `exists_congruenceSimil_factor_mem`: for any open subgroup `K ≤ Dˣ(𝔸_F^f)` and open
subgroup `U_E ≤ (𝔸_{E_d}^f)ˣ`, there exists `M > 0` such that every `k ∈ carayolCongruenceSimil 𝒪 d M`
factors as `k.val = ι_E(e) * ι_D(q)` with `e ∈ U_E` and `q ∈ K`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma quat_qconj_mul_eq_nrd {R : Type*} [CommRing R] {a b : R} (q : ℍ[R, a, b]) :
    (⟨q.re, -q.imI, -q.imJ, -q.imK⟩ : ℍ[R, a, b]) * q = ⟨quatNrd q, 0, 0, 0⟩ := by
  rcases q with ⟨_, _, _, _⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatNrd] <;> ring

omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma quatNrd_one_add_zsmul {R : Type*} [CommRing R] {a b : R} (m : ℤ) (y : ℍ[R, a, b]) :
    quatNrd (1 + m • y) = 1 + 2 * (m : R) * y.re + (m : R) ^ 2 * quatNrd y := by
  rcases y with ⟨_, _, _, _⟩; simp [quatNrd, zsmul_eq_mul]; ring

omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma quat_central_mul_one_add_zsmul {R : Type*} [CommRing R] {a b : R}
    (e : R) (m : ℤ) (y : ℍ[R, a, b]) :
    (⟨e, 0, 0, 0⟩ : ℍ[R, a, b]) * (1 + m • y) =
      ⟨e * (1 + (m : R) * y.re), e * ((m : R) * y.imI),
       e * ((m : R) * y.imJ), e * ((m : R) * y.imK)⟩ := by
  rcases y with ⟨_, _, _, _⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [zsmul_eq_mul]

/-- **Congruence-level factorization**: for any open `K ≤ Dˣ(𝔸_F^f)` and open `U_E ≤ (𝔸_{E_d}^f)ˣ`,
there exists `M > 0` such that every `k ∈ carayolCongruenceSimil 𝒪 d M` factors as
`k.val = ι_E(e) * ι_D(q)` with `e ∈ U_E` and `q ∈ K`. -/
theorem exists_congruenceSimil_factor_mem {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup D.QuatAdelic} (hK : IsOpen (K : Set D.QuatAdelic))
    {U_E : Subgroup (New.𝔸f (cmCompositum F d))ˣ}
    (hU_E : IsOpen (U_E : Set (New.𝔸f (cmCompositum F d))ˣ)) :
    ∃ M : ℕ, 0 < M ∧ ∀ k ∈ carayolCongruenceSimil 𝒪 d M,
      ∃ (e : (New.𝔸f (cmCompositum F d))ˣ) (q : D.QuatAdelic),
        e ∈ U_E ∧ q ∈ K ∧
        k.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e *
          carayolQuatInclAdelic D (cmCompositum F d) q := by
  let E := cmCompositum F d
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  obtain ⟨N_E, hNE_ne, hNE_le⟩ := exists_finAdeleCongr_le_open E hU_E
  obtain ⟨N_D, hND_ne, hND_le⟩ := exists_quatBox_le_open hK
  let eqv := QuaternionAlgebra.equivTuple
    (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
    (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b)
  have hcomp_ord : IsCompact (adelicCarayolOrder 𝒪 d : Set (carayolAdelicAlg D E)) :=
    isCompact_adelicCarayolOrder 𝒪 d
  have hre_c : Continuous (fun z : carayolAdelicAlg D E ↦ z.re) :=
    (continuous_apply 0).comp (continuous_induced_dom : Continuous eqv)
  have hi_c : Continuous (fun z : carayolAdelicAlg D E ↦ z.imI) :=
    (continuous_apply 1).comp (continuous_induced_dom : Continuous eqv)
  have hj_c : Continuous (fun z : carayolAdelicAlg D E ↦ z.imJ) :=
    (continuous_apply 2).comp (continuous_induced_dom : Continuous eqv)
  have hk_c : Continuous (fun z : carayolAdelicAlg D E ↦ z.imK) :=
    (continuous_apply 3).comp (continuous_induced_dom : Continuous eqv)
  let cA : New.𝔸f E := algebraMap E (New.𝔸f E) (algebraMap F E D.a)
  let cB : New.𝔸f E := algebraMap E (New.𝔸f E) (algebraMap F E D.b)
  have hnrd_c : Continuous (quatNrd : carayolAdelicAlg D E → New.𝔸f E) := by
    have h1 : Continuous fun z : carayolAdelicAlg D E ↦
        z.re * z.re - cA * (z.imI * z.imI) - cB * (z.imJ * z.imJ) + cA * cB * (z.imK * z.imK) :=
      (((hre_c.mul hre_c).sub (continuous_const.mul (hi_c.mul hi_c))).sub
        (continuous_const.mul (hj_c.mul hj_c))).add (continuous_const.mul (hk_c.mul hk_c))
    refine h1.congr fun z ↦ ?_
    rcases z with ⟨_, _, _, _⟩; simp [quatNrd, cA, cB]; ring
  let g5 (z : carayolAdelicAlg D E) : Fin 5 → New.𝔸f E := ![z.re, z.imI, z.imJ, z.imK, quatNrd z]
  have hg5_c : Continuous g5 := continuous_pi fun i ↦ by fin_cases i <;> assumption
  have hO5 : Set.pi Set.univ (fun _ : Fin 5 ↦ (New.Ô E : Set (New.𝔸f E))) ∈ nhds (0 : Fin 5 → New.𝔸f E) :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ New.isOpen_Ô).mem_nhds fun _ _ ↦ (New.Ô E).zero_mem
  obtain ⟨N₀, hN₀_ne, hN₀⟩ := New.exists_natCast_smul_mem_of_isCompact E (hcomp_ord.image hg5_c) hO5
  have hN₀_coords (z : carayolAdelicAlg D E) (hz : z ∈ adelicCarayolOrder 𝒪 d) :
      ((N₀ : ℤ) • z).re ∈ New.Ô E ∧ ((N₀ : ℤ) • z).imI ∈ New.Ô E ∧
      ((N₀ : ℤ) • z).imJ ∈ New.Ô E ∧ ((N₀ : ℤ) • z).imK ∈ New.Ô E ∧
      (N₀ : New.𝔸f E) * quatNrd z ∈ New.Ô E := by
    have hm := hN₀ (g5 z) ⟨z, hz, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [g5, zsmul_eq_mul, smul_eq_mul] using hm 0 (Set.mem_univ _)
    · simpa [g5, zsmul_eq_mul, smul_eq_mul] using hm 1 (Set.mem_univ _)
    · simpa [g5, zsmul_eq_mul, smul_eq_mul] using hm 2 (Set.mem_univ _)
    · simpa [g5, zsmul_eq_mul, smul_eq_mul] using hm 3 (Set.mem_univ _)
    · simpa [g5, smul_eq_mul] using hm 4 (Set.mem_univ _)
  let L : ℕ := 2 * d * N_E * N_D
  let M : ℕ := 2 * L * N₀
  have hL_pos : 0 < L := by positivity
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (by positivity)
  refine ⟨M, hM_pos, fun k hk ↦ ?_⟩
  obtain ⟨_, ⟨y, hy, hy_eq⟩, ⟨y', hy', hy'_eq⟩⟩ := hk
  obtain ⟨c, ε, hc_pos, hspec⟩ := k.property
  have hc_u : IsUnit (c : New.𝔸f ℚ) := (Ne.isUnit hc_pos.ne').map (algebraMap ℚ (New.𝔸f ℚ))
  let lamU : (New.𝔸f E)ˣ :=
    (hc_u.mul (ε.isUnit.map (New.Ô ℚ).subtype.toMonoidHom)).unit.map (New.finAdeleIncl ℚ E).toMonoidHom
  let nrd_k : (New.𝔸f E)ˣ := Units.map (quatNrd : carayolAdelicAlg D E →*₀ New.𝔸f E).toMonoidHom k.val
  let u : (New.𝔸f E)ˣ := lamU * nrd_k⁻¹
  let σB : carayolAdelicAlg D E →+* carayolAdelicAlg D E :=
    { toFun x := ⟨star x.re, star x.imI, star x.imJ, star x.imK⟩
      map_one' := by ext <;> simp
      map_mul' a b := by
        have hst (r : F) : star (algebraMap E (New.𝔸f E) (algebraMap F E r)) =
            algebraMap E (New.𝔸f E) (algebraMap F E r) := by
          rw [New.star_algebraMap_finAdele, cmCompositum_star_algebraMap F d]
        rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [hst D.a, hst D.b]
      map_zero' := by ext <;> simp
      map_add' a b := by rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩; ext <;> simp }
  let qConj (x : carayolAdelicAlg D E) : carayolAdelicAlg D E := ⟨x.re, -x.imI, -x.imJ, -x.imK⟩
  have hσ_g : σB k.val.val = u.val • k.val.val := by
    have hsmul (a : New.𝔸f E) (x : carayolAdelicAlg D E) : a • x = ⟨a, 0, 0, 0⟩ * x := by
      rcases x with ⟨_, _, _, _⟩; ext <;> simp [smul_eq_mul]
    have hcent (a : New.𝔸f E) (x : carayolAdelicAlg D E) : x * ⟨a, 0, 0, 0⟩ = ⟨a, 0, 0, 0⟩ * x := by
      rcases x with ⟨_, _, _, _⟩; ext <;> simp <;> ring
    have hsn : qConj k.val.val * k.val.val = ⟨quatNrd k.val.val, 0, 0, 0⟩ :=
      quat_qconj_mul_eq_nrd k.val.val
    have hstep : nrd_k.val • carayolStarAdelic k.val.val = lamU.val • qConj k.val.val := by
      calc nrd_k.val • carayolStarAdelic k.val.val
          = ⟨quatNrd k.val.val, 0, 0, 0⟩ * carayolStarAdelic k.val.val := hsmul _ _
        _ = qConj k.val.val * (k.val.val * carayolStarAdelic k.val.val) := by rw [← mul_assoc, hsn]
        _ = lamU.val • qConj k.val.val := by
            rw [hspec]; change _ * (⟨lamU.val, 0, 0, 0⟩ : carayolAdelicAlg D E) = _
            rw [hcent, ← hsmul]
    have hconj : nrd_k.val • σB k.val.val = lamU.val • k.val.val := by
      have h := congrArg qConj hstep
      have h1 (a : New.𝔸f E) (x : carayolAdelicAlg D E) : qConj (a • x) = a • qConj x := by
        rcases x with ⟨_, _, _, _⟩; ext <;> simp [qConj, smul_eq_mul]
      have h2 (x : carayolAdelicAlg D E) : qConj (carayolStarAdelic x) = σB x := by
        rcases x with ⟨_, _, _, _⟩; ext <;> simp [qConj, carayolStarAdelic, σB]
      have h3 (x : carayolAdelicAlg D E) : qConj (qConj x) = x := by
        rcases x with ⟨_, _, _, _⟩; ext <;> simp [qConj]
      simpa [h1, h2, h3] using h
    calc σB k.val.val = (nrd_k⁻¹.val * nrd_k.val) • σB k.val.val := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = nrd_k⁻¹.val • (lamU.val • k.val.val) := by rw [← smul_smul, hconj]
      _ = u.val • k.val.val := by rw [smul_smul]; congr 1; simp [u, mul_comm]
  have hu_norm : star u.val * u.val = 1 := by
    have hσ_sm (a : New.𝔸f E) (x : carayolAdelicAlg D E) : σB (a • x) = star a • σB x := by
      rcases x with ⟨_, _, _, _⟩; ext <;> simp [σB, smul_eq_mul]
    have h1 : (star u.val * u.val) • k.val.val = k.val.val := by
      rw [← smul_smul, ← hσ_g, ← hσ_sm, ← hσ_g]
      rcases k.val.val with ⟨_, _, _, _⟩; ext <;> simp [σB]
    have h2 := congrArg (· * (k.val⁻¹ : carayolAdelicUnits D E).val) h1
    rw [smul_mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one] at h2
    simpa using congrArg QuaternionAlgebra.re h2
  have hlam_r : ∃ r₁ ∈ New.Ô E, lamU.val = 1 + ((2 * L : ℕ) : ℤ) • r₁ := by
    let z₁ := y + carayolStarAdelic y + (M : ℤ) • (y * carayolStarAdelic y)
    have hz₁ : z₁ ∈ adelicCarayolOrder 𝒪 d := (adelicCarayolOrder 𝒪 d).add_mem
      ((adelicCarayolOrder 𝒪 d).add_mem hy (star_mem_adelicCarayolOrder 𝒪 d hy))
      ((adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem
        ((adelicCarayolOrder 𝒪 d).mul_mem hy (star_mem_adelicCarayolOrder 𝒪 d hy)) _)
    have hst : carayolStarAdelic k.val.val = 1 + (M : ℤ) • carayolStarAdelic y := by
      rw [hy_eq]; rcases y with ⟨_, _, _, _⟩; ext <;> simp [carayolStarAdelic]
    have hmul : k.val.val * carayolStarAdelic k.val.val = 1 + (M : ℤ) • z₁ := by
      rw [hst, hy_eq, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul]
      simp only [z₁, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]; abel
    refine ⟨((N₀ : ℤ) • z₁).re, (hN₀_coords z₁ hz₁).1, ?_⟩
    have hre : lamU.val = (k.val.val * carayolStarAdelic k.val.val).re := by rw [hspec]; rfl
    rw [hre, hmul]; change 1 + (M : ℤ) • z₁.re = 1 + ((2 * L : ℕ) : ℤ) • ((N₀ : ℤ) • z₁.re)
    simp only [M, zsmul_eq_mul]; push_cast; ring
  have hnrd_r : ∃ r₂ ∈ New.Ô E, nrd_k⁻¹.val = 1 + ((2 * L : ℕ) : ℤ) • r₂ := by
    have h1 : nrd_k⁻¹.val = quatNrd (k.val⁻¹ : carayolAdelicUnits D E).val := rfl
    have hc' := hN₀_coords y' hy'
    let r₂ : New.𝔸f E :=
      2 * ((N₀ : ℤ) • y').re + ((2 * L * N₀ : ℕ) : New.𝔸f E) * ((N₀ : New.𝔸f E) * quatNrd y')
    have hr₂ : r₂ ∈ New.Ô E := (New.Ô E).add_mem
      ((New.Ô E).mul_mem (natCast_mem (New.Ô E) 2) hc'.1)
      ((New.Ô E).mul_mem (natCast_mem (New.Ô E) (2 * L * N₀)) hc'.2.2.2.2)
    refine ⟨r₂, hr₂, ?_⟩
    rw [h1, hy'_eq, quatNrd_one_add_zsmul]
    have hre_N0 : ((N₀ : ℤ) • y').re = (N₀ : New.𝔸f E) * y'.re := by
      change ((N₀ : ℤ) • y'.re) = _; simp [zsmul_eq_mul]
    dsimp only [r₂, M]; rw [hre_N0]; simp only [zsmul_eq_mul]; push_cast; ring
  obtain ⟨r₁, hr₁, hlam_eq⟩ := hlam_r
  obtain ⟨r₂, hr₂, hnrd_eq⟩ := hnrd_r
  let r₃ := r₁ + r₂ + ((2 * L : ℕ) : ℤ) • (r₁ * r₂)
  have hr₃ : r₃ ∈ New.Ô E := (New.Ô E).add_mem ((New.Ô E).add_mem hr₁ hr₂)
    ((New.Ô E).toAddSubgroup.zsmul_mem ((New.Ô E).mul_mem hr₁ hr₂) _)
  have hu_eq : u.val = 1 + ((2 * L : ℕ) : ℤ) • r₃ := by
    change lamU.val * nrd_k⁻¹.val = _; rw [hlam_eq, hnrd_eq]
    simp only [r₃, zsmul_eq_mul]; push_cast; ring
  obtain ⟨e₀, he₀_congr, he₀_star⟩ := exists_hilbert90_finAdele_congr
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 d) N_E) N_D)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left d 2) N_E) N_D) u hu_norm hr₃ hu_eq
  let x : carayolAdelicUnits D E := Units.map (carayolCMInclAdelic D E).toMonoidHom e₀ * k.val
  have hσ_x : σB x.val = x.val := by
    have hσ_sm (a : New.𝔸f E) (z : carayolAdelicAlg D E) : σB (a • z) = star a • σB z := by
      rcases z with ⟨_, _, _, _⟩; ext <;> simp [σB, smul_eq_mul]
    have hx_val : x.val = e₀.val • k.val.val := by
      change (⟨e₀.val, 0, 0, 0⟩ : carayolAdelicAlg D E) * k.val.val = e₀.val • k.val.val
      rcases k.val.val with ⟨_, _, _, _⟩; ext <;> simp [smul_eq_mul]
    rw [hx_val, hσ_sm, hσ_g, smul_smul, he₀_star, mul_right_comm u⁻¹.val e₀.val u.val,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hσ_xinv : σB (x⁻¹ : carayolAdelicUnits D E).val = (x⁻¹ : carayolAdelicUnits D E).val := by
    have hm : x.val * (x⁻¹ : carayolAdelicUnits D E).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h1 := congrArg σB hm; rw [map_mul, map_one, hσ_x] at h1
    simpa [← mul_assoc, ← Units.val_mul] using congrArg ((x⁻¹ : carayolAdelicUnits D E).val * ·) (h1.trans hm.symm)
  have hζ_ne : sqrtNegDGen F d ≠ 0 := fun h ↦
    (Nat.cast_ne_zero.mpr hd : (d : E) ≠ 0) (neg_eq_zero.mp (by simpa [h] using (sqrtNegDGen_sq F d).symm))
  have hlin : LinearIndependent F ![1, sqrtNegDGen F d] := Fintype.linearIndependent_iff.mpr fun a ha ↦ by
    have h0 : algebraMap F E (a 0) + algebraMap F E (a 1) * sqrtNegDGen F d = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using ha
    have h0s := congrArg star h0
    rw [star_add, star_mul', star_zero, cmCompositum_star_algebraMap, cmCompositum_star_algebraMap,
      cmCompositum_star_sqrtNegDGen] at h0s
    have h2a1 : (2 : E) * (algebraMap F E (a 1) * sqrtNegDGen F d) = 0 := by linear_combination h0 - h0s
    have ha1 : a 1 = 0 := (algebraMap F E).injective (by
      rcases mul_eq_zero.mp h2a1 with h2 | hm
      · norm_num at h2
      · simpa using (mul_eq_zero.mp hm).resolve_right hζ_ne)
    have ha0 : a 0 = 0 := (algebraMap F E).injective (by simpa [ha1] using h0)
    intro i; fin_cases i <;> assumption
  let bF : Module.Basis (Fin 2) F E := Module.Basis.mk hlin
    (hlin.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, cmCompositum_finrank_eq_two F hd])).ge
  have lift_coord {z : New.𝔸f E} (hz : star z = z) : z ∈ (New.finAdeleIncl F E).range := by
    obtain ⟨a, ha⟩ := (New.isHomeomorph_adeleCombination bF).surjective z
    have hcomb (y : Fin 2 → New.𝔸f F) : New.adeleCombination bF y =
        New.finAdeleIncl F E (y 0) + New.finAdeleIncl F E (y 1) * (sqrtNegDGen F d : New.𝔸f E) := by
      simp [New.adeleCombination, Fintype.linearCombination_apply, Fin.sum_univ_two, Algebra.smul_def, bF]
      rfl
    have ha' := hcomb a ▸ ha
    have has := congrArg star ha'
    have hst (r : New.𝔸f F) : star (New.finAdeleIncl F E r) = New.finAdeleIncl F E r := by
      rw [New.star_eq_adeleMap, New.adeleMap_adeleMap]
      exact congrArg (fun φ : F →+* E ↦ New.adeleMap φ r) (RingHom.ext (cmCompositum_star_algebraMap F d))
    rw [star_add, star_mul', hst, hst, New.star_algebraMap_finAdele, cmCompositum_star_sqrtNegDGen, map_neg, hz] at has
    have hsub : 2 * (New.finAdeleIncl F E (a 1) * (sqrtNegDGen F d : New.𝔸f E)) = 0 := by linear_combination ha' - has
    have h1 : New.finAdeleIncl F E (a 1) = 0 :=
      ((Ne.isUnit hζ_ne).map (algebraMap E (New.𝔸f E))).mul_left_eq_zero.mp
        ((New.isUnit_natCast_finAdele two_ne_zero).mul_right_eq_zero.mp hsub)
    exact ⟨a 0, by rw [← ha', h1, zero_mul, add_zero]⟩
  have lift_quat {z : carayolAdelicAlg D E} (hz : σB z = z) : ∃ q₀ : D.AdelicRing, carayolQuatInclRing D E q₀ = z := by
    obtain ⟨q0, h0⟩ := lift_coord (congrArg QuaternionAlgebra.re hz)
    obtain ⟨q1, h1⟩ := lift_coord (congrArg QuaternionAlgebra.imI hz)
    obtain ⟨q2, h2⟩ := lift_coord (congrArg QuaternionAlgebra.imJ hz)
    obtain ⟨q3, h3⟩ := lift_coord (congrArg QuaternionAlgebra.imK hz)
    exact ⟨⟨q0, q1, q2, q3⟩, QuaternionAlgebra.ext h0 h1 h2 h3⟩
  obtain ⟨q0, hq0⟩ := lift_quat hσ_x
  obtain ⟨q1, hq1⟩ := lift_quat hσ_xinv
  have hinj : Function.Injective (carayolQuatInclRing D E) := fun a b hab ↦
    QuaternionAlgebra.ext
      (New.adeleMap_injective (algebraMap F E) (congrArg QuaternionAlgebra.re hab))
      (New.adeleMap_injective (algebraMap F E) (congrArg QuaternionAlgebra.imI hab))
      (New.adeleMap_injective (algebraMap F E) (congrArg QuaternionAlgebra.imJ hab))
      (New.adeleMap_injective (algebraMap F E) (congrArg QuaternionAlgebra.imK hab))
  let q : D.QuatAdelic := ⟨q0, q1,
    hinj (by rw [map_mul, map_one, hq0, hq1, ← Units.val_mul, mul_inv_cancel, Units.val_one]),
    hinj (by rw [map_mul, map_one, hq0, hq1, ← Units.val_mul, inv_mul_cancel, Units.val_one])⟩
  have he_mem : e₀⁻¹ ∈ U_E := by
    apply hNE_le; apply (finAdeleCongr E N_E).inv_mem
    obtain ⟨m, hm⟩ := dvd_mul_of_dvd_left (dvd_mul_left N_E (2 * d)) N_D
    have hsh {z : New.𝔸f E} (hz : ∃ s ∈ New.Ô E, z = 1 + (L : ℤ) • s) :
        ∃ s' ∈ New.Ô E, z = 1 + (N_E : ℤ) • s' := by
      obtain ⟨s, hs, rfl⟩ := hz
      refine ⟨(m : ℤ) • s, (New.Ô E).toAddSubgroup.zsmul_mem hs _, ?_⟩
      dsimp only [L]; rw [hm]; simp [zsmul_eq_mul]; ring
    exact ⟨hsh he₀_congr.1, hsh he₀_congr.2⟩
  have hbox_step (zF : D.AdelicRing) (e_z : (New.𝔸f E)ˣ) (y_z : carayolAdelicAlg D E)
      (he_z : ∃ s ∈ New.Ô E, e_z.val = 1 + (L : ℤ) • s) (hy_z : y_z ∈ adelicCarayolOrder 𝒪 d)
      (heq : carayolQuatInclRing D E zF = (⟨e_z.val, 0, 0, 0⟩ : carayolAdelicAlg D E) * (1 + (M : ℤ) • y_z)) :
      ∃ wF : D.AdelicRing, wF.re ∈ New.Ô F ∧ wF.imI ∈ New.Ô F ∧ wF.imJ ∈ New.Ô F ∧ wF.imK ∈ New.Ô F ∧
        zF = 1 + (N_D : ℤ) • wF := by
    obtain ⟨s, hs, hs_eq⟩ := he_z
    have hc := hN₀_coords y_z hy_z
    let uND := (New.isUnit_natCast_finAdele (E := F) hND_ne).unit
    let wF : D.AdelicRing := ⟨uND⁻¹.val * (zF.re - 1), uND⁻¹.val * zF.imI, uND⁻¹.val * zF.imJ, uND⁻¹.val * zF.imK⟩
    have hmul_u (a : New.𝔸f F) : (N_D : New.𝔸f F) * (uND⁻¹.val * a) = a := by
      change uND.val * (uND⁻¹.val * a) = a
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have hcoeff (a : New.𝔸f F) (b : New.𝔸f E) (hb : b ∈ New.Ô E)
        (hab : New.finAdeleIncl F E a = (L : New.𝔸f E) * b) : uND⁻¹.val * a ∈ New.Ô F := by
      refine (New.adeleMap_mem_Ô (f := algebraMap F E)).mp ?_
      have hL_fac : (L : New.𝔸f E) = (N_D : New.𝔸f E) * ((2 * d * N_E : ℕ) : New.𝔸f E) := by
        dsimp only [L]; push_cast; ring
      have h1 : New.finAdeleIncl F E (uND⁻¹.val * a) = ((2 * d * N_E : ℕ) : New.𝔸f E) * b := by
        apply (New.isUnit_natCast_finAdele (E := E) hND_ne).mul_left_cancel
        rw [← map_natCast (New.finAdeleIncl F E) N_D, ← map_mul, hmul_u, hab, hL_fac, mul_assoc, map_natCast]
      rw [h1]; exact (New.Ô E).mul_mem (natCast_mem (New.Ô E) _) hb
    rw [quat_central_mul_one_add_zsmul, hs_eq] at heq
    have hreN (c : New.𝔸f E) : (N₀ : ℤ) • c = (N₀ : New.𝔸f E) * c := by simp [zsmul_eq_mul]
    have h0 : New.finAdeleIncl F E (zF.re - 1) = (L : New.𝔸f E) * (s + 2 * ((N₀ : ℤ) • y_z).re +
        (L : New.𝔸f E) * (2 * s * ((N₀ : ℤ) • y_z).re)) := by
      have h := congrArg QuaternionAlgebra.re heq
      change New.finAdeleIncl F E zF.re = _ at h
      rw [map_sub, map_one, h]
      change (1 + (L : ℤ) • s) * (1 + ((M : ℤ) : New.𝔸f E) * y_z.re) - 1 =
        (L : New.𝔸f E) * (s + 2 * ((N₀ : ℤ) • y_z.re) + (L : New.𝔸f E) * (2 * s * ((N₀ : ℤ) • y_z.re)))
      rw [hreN]; simp only [M, zsmul_eq_mul]; push_cast; ring
    have h1 : New.finAdeleIncl F E zF.imI = (L : New.𝔸f E) * (2 * ((N₀ : ℤ) • y_z).imI +
        (L : New.𝔸f E) * (2 * s * ((N₀ : ℤ) • y_z).imI)) := by
      have h := congrArg QuaternionAlgebra.imI heq
      change New.finAdeleIncl F E zF.imI = _ at h
      rw [h]
      change (1 + (L : ℤ) • s) * (((M : ℤ) : New.𝔸f E) * y_z.imI) =
        (L : New.𝔸f E) * (2 * ((N₀ : ℤ) • y_z.imI) + (L : New.𝔸f E) * (2 * s * ((N₀ : ℤ) • y_z.imI)))
      rw [hreN]; simp only [M, zsmul_eq_mul]; push_cast; ring
    have h2 : New.finAdeleIncl F E zF.imJ = (L : New.𝔸f E) * (2 * ((N₀ : ℤ) • y_z).imJ +
        (L : New.𝔸f E) * (2 * s * ((N₀ : ℤ) • y_z).imJ)) := by
      have h := congrArg QuaternionAlgebra.imJ heq
      change New.finAdeleIncl F E zF.imJ = _ at h
      rw [h]
      change (1 + (L : ℤ) • s) * (((M : ℤ) : New.𝔸f E) * y_z.imJ) =
        (L : New.𝔸f E) * (2 * ((N₀ : ℤ) • y_z.imJ) + (L : New.𝔸f E) * (2 * s * ((N₀ : ℤ) • y_z.imJ)))
      rw [hreN]; simp only [M, zsmul_eq_mul]; push_cast; ring
    have h3 : New.finAdeleIncl F E zF.imK = (L : New.𝔸f E) * (2 * ((N₀ : ℤ) • y_z).imK +
        (L : New.𝔸f E) * (2 * s * ((N₀ : ℤ) • y_z).imK)) := by
      have h := congrArg QuaternionAlgebra.imK heq
      change New.finAdeleIncl F E zF.imK = _ at h
      rw [h]
      change (1 + (L : ℤ) • s) * (((M : ℤ) : New.𝔸f E) * y_z.imK) =
        (L : New.𝔸f E) * (2 * ((N₀ : ℤ) • y_z.imK) + (L : New.𝔸f E) * (2 * s * ((N₀ : ℤ) • y_z.imK)))
      rw [hreN]; simp only [M, zsmul_eq_mul]; push_cast; ring
    have hO_t (c : New.𝔸f E) (hc_m : c ∈ New.Ô E) : 2 * c + (L : New.𝔸f E) * (2 * s * c) ∈ New.Ô E :=
      (New.Ô E).add_mem ((New.Ô E).mul_mem (natCast_mem (New.Ô E) 2) hc_m)
        ((New.Ô E).mul_mem (natCast_mem (New.Ô E) L) ((New.Ô E).mul_mem
          ((New.Ô E).mul_mem (natCast_mem (New.Ô E) 2) hs) hc_m))
    refine ⟨wF, hcoeff _ _ ((New.Ô E).add_mem ((New.Ô E).add_mem hs
        ((New.Ô E).mul_mem (natCast_mem (New.Ô E) 2) hc.1))
        ((New.Ô E).mul_mem (natCast_mem (New.Ô E) L) ((New.Ô E).mul_mem
          ((New.Ô E).mul_mem (natCast_mem (New.Ô E) 2) hs) hc.1))) h0,
      hcoeff _ _ (hO_t _ hc.2.1) h1, hcoeff _ _ (hO_t _ hc.2.2.1) h2,
      hcoeff _ _ (hO_t _ hc.2.2.2.1) h3,
      QuaternionAlgebra.ext (by simp [wF, zsmul_eq_mul, hmul_u])
        (by simp [wF, zsmul_eq_mul, hmul_u]) (by simp [wF, zsmul_eq_mul, hmul_u])
        (by simp [wF, zsmul_eq_mul, hmul_u])⟩
  have hq_mem : q ∈ K := hND_le q
    (hbox_step q0 e₀ y he₀_congr.1 hy (by rw [hq0, ← hy_eq]; rfl))
    (hbox_step q1 e₀⁻¹ y' he₀_congr.2 hy' (by
      rw [hq1, ← hy'_eq]
      have hcomm : (k.val⁻¹ : carayolAdelicUnits D E) * Units.map (carayolCMInclAdelic D E).toMonoidHom e₀⁻¹ =
          Units.map (carayolCMInclAdelic D E).toMonoidHom e₀⁻¹ * (k.val⁻¹ : carayolAdelicUnits D E) := by
        ext1; rcases (k.val⁻¹ : carayolAdelicUnits D E).val with ⟨_, _, _, _⟩
        ext <;> simp [carayolCMInclAdelic] <;> ring
      have hxinv : x⁻¹ = Units.map (carayolCMInclAdelic D E).toMonoidHom e₀⁻¹ * k.val⁻¹ := by
        dsimp only [x]; rw [mul_inv_rev, ← map_inv, hcomm]
      rw [hxinv]; rfl))
  refine ⟨e₀⁻¹, q, he_mem, hq_mem, Units.ext ?_⟩
  have hq_eq : carayolQuatInclAdelic D E q = x := Units.ext hq0
  rw [hq_eq]
  change k.val.val = (Units.map (carayolCMInclAdelic D E).toMonoidHom e₀⁻¹ *
    (Units.map (carayolCMInclAdelic D E).toMonoidHom e₀ * k.val)).val
  rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

end Lib.HilbertGalois.Carayol
