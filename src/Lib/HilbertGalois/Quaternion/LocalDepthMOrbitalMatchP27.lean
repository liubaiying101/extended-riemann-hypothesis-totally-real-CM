module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP16
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP26
public import Mathlib.RingTheory.LittleWedderburn
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP12
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP13
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP24
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section OrbitalMatching

omit [IsTotallyReal F] in
lemma divRing_mul_comm_of_finite {D : Type*} [DivisionRing D] [Finite D] (a b : D) :
    a * b = b * a := by
  let _ : Field D := littleWedderburn D
  exact mul_comm a b

omit [IsTotallyReal F] in
lemma ell_companion_d0_eval (D : QuatAlg F)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) [Fintype (New.ResField v₀)]
    (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu_ne : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    (c₀ : New.ResField v₀) (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0)
    (b_D : maxLocalOrder D v₀ hram) (hb_trd : quatTrd b_D.1 = 1)
    {c₀_int : New.LocInt v₀} (hc₀_res : IsLocalRing.residue (New.LocInt v₀) c₀_int = c₀)
    (hb_poly : b_D.1 ^ 2 - b_D.1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀) (c₀_int : New.LocField v₀) = 0)
    (y : maxLocalOrder D v₀ hram)
    (hy_irr : ∀ r : New.ResField v₀,
      r ^ 2 - (IsLocalRing.residue (New.LocInt v₀) ⟨quatTrd y.1,
        New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram y.2)⟩) * r +
        (IsLocalRing.residue (New.LocInt v₀) ⟨quatNrd y.1, New.mem_LocInt.mpr y.2⟩) ≠ 0) :
    let R := New.LocInt v₀
    let ht1 : Valued.v (quatTrd y.1) ≤ 1 := v_quatTrd_le_of_v_quatNrd_le D v₀ hram y.2
    let hn1 : Valued.v (quatNrd y.1) ≤ 1 := y.2
    let S₁ : New.ResField v₀ := IsLocalRing.residue R ⟨quatTrd (b_D.1 * y.1),
      New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y.2))⟩
    let S₂ : New.ResField v₀ := IsLocalRing.residue R ⟨quatTrd ((1 - b_D.1) * y.1),
      New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
        ((maxLocalOrder D v₀ hram).mul_mem ((maxLocalOrder D v₀ hram).sub_mem
          (maxLocalOrder D v₀ hram).one_mem b_D.2) y.2))⟩
    ((v₀.q : ℂ) * ((v₀.q : ℂ) - 1))⁻¹ *
      obSum v₀ u c₀ !![0, -(IsLocalRing.residue R ⟨quatNrd y.1, New.mem_LocInt.mpr hn1⟩);
        1, IsLocalRing.residue R ⟨quatTrd y.1, New.mem_LocInt.mpr ht1⟩] =
      -((v₀.q : ℂ) - 1)⁻¹ * (((u S₁).toMul : ℂ)⁻¹ + ((u S₂).toMul : ℂ)⁻¹) := by
  intro R ht1 hn1 S₁ S₂
  let K := New.LocField v₀
  let t := quatTrd y.1
  let n := quatNrd y.1
  let t_bar := IsLocalRing.residue R ⟨t, New.mem_LocInt.mpr ht1⟩
  let n_bar := IsLocalRing.residue R ⟨n, New.mem_LocInt.mpr hn1⟩
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C t_bar * Polynomial.X + Polynomial.C n_bar :
      Polynomial (New.ResField v₀)) :=
    irred_quad_of_no_root hy_irr
  obtain ⟨T₁, T₂, hTs, hTp, hob⟩ := obSum_ell v₀ u hu_ne c₀ hc₀ hirr
  let ι := resFieldToResDiv D v₀ hram
  have hι_inj : Function.Injective ι := RingHom.injective ι
  let b_bar : ResDiv D v₀ hram := QuotientAddGroup.mk b_D
  let y_bar : ResDiv D v₀ hram := QuotientAddGroup.mk y
  have hb_eq : b_bar ^ 2 - b_bar + ι c₀ = 0 := by
    have hev : b_bar ^ 2 - b_bar + ι c₀ =
        QuotientAddGroup.mk ⟨b_D.1 ^ 2 - b_D.1 + algebraMap K (D.atFinPlace v₀) (c₀_int : K), by
          rw [hb_poly]; exact (maxLocalOrder D v₀ hram).zero_mem⟩ := by
      rw [← hc₀_res]; rfl
    rw [hev, show (⟨b_D.1 ^ 2 - b_D.1 + algebraMap K (D.atFinPlace v₀) (c₀_int : K), _⟩ :
      maxLocalOrder D v₀ hram) = 0 from Subtype.ext hb_poly, QuotientAddGroup.mk_zero]
  have hy_eq : y_bar ^ 2 - ι t_bar * y_bar + ι n_bar = 0 := by
    have hev : y_bar ^ 2 - ι t_bar * y_bar + ι n_bar =
        QuotientAddGroup.mk ⟨y.1 ^ 2 - algebraMap K (D.atFinPlace v₀) t * y.1 +
          algebraMap K (D.atFinPlace v₀) n, by
          rw [quat_charpoly_eval]; exact (maxLocalOrder D v₀ hram).zero_mem⟩ := rfl
    rw [hev, show (⟨y.1 ^ 2 - algebraMap K (D.atFinPlace v₀) t * y.1 +
      algebraMap K (D.atFinPlace v₀) n, _⟩ : maxLocalOrder D v₀ hram) = 0 from
      Subtype.ext (quat_charpoly_eval y.1), QuotientAddGroup.mk_zero]
  have hι_mk (r : R) : ι (IsLocalRing.residue R r) = QuotientAddGroup.mk (locIntToMaxOrder D v₀ hram r) :=
    Ideal.Quotient.lift_mk _ _ _
  have hty_mem : algebraMap K (D.atFinPlace v₀) t - y.1 ∈ maxLocalOrder D v₀ hram :=
    (maxLocalOrder D v₀ hram).sub_mem
      (locIntToMaxOrder D v₀ hram ⟨t, New.mem_LocInt.mpr ht1⟩).2 y.2
  have hty_mk : ι t_bar - y_bar = QuotientAddGroup.mk ⟨algebraMap K (D.atFinPlace v₀) t - y.1, hty_mem⟩ := by
    dsimp only [t_bar, y_bar]; rw [hι_mk]; rfl
  have hS1_eq : b_bar * y_bar + (1 - b_bar) * (ι t_bar - y_bar) = ι S₁ := by
    have heq_mul : (algebraMap K (D.atFinPlace v₀) (quatTrd (b_D.1 * y.1))) -
        b_D.1 * y.1 = (algebraMap K (D.atFinPlace v₀) t - y.1) * (1 - b_D.1) := by
      have h1 := quatStar_mul b_D.1 y.1; rwa [hb_trd, map_one] at h1
    have hmk_eq : ι S₁ = QuotientAddGroup.mk ⟨b_D.1 * y.1 +
        (algebraMap K (D.atFinPlace v₀) t - y.1) * (1 - b_D.1), by
          rw [← heq_mul, add_sub_cancel]
          exact (locIntToMaxOrder D v₀ hram ⟨quatTrd (b_D.1 * y.1),
            New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
              ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y.2))⟩).2⟩ := by
      dsimp only [S₁]; rw [hι_mk]
      congr 1; apply Subtype.ext
      change algebraMap K (D.atFinPlace v₀) (quatTrd (b_D.1 * y.1)) =
        b_D.1 * y.1 + (algebraMap K (D.atFinPlace v₀) t - y.1) * (1 - b_D.1)
      rw [← heq_mul, add_sub_cancel]
    rw [hmk_eq]
    have hcomm : QuotientAddGroup.mk ⟨algebraMap K (D.atFinPlace v₀) t - y.1, hty_mem⟩ *
        (1 - b_bar) = (1 - b_bar) * (ι t_bar - y_bar) := by
      rw [hty_mk, divRing_mul_comm_of_finite]
    change b_bar * y_bar + (1 - b_bar) * (ι t_bar - y_bar) =
      b_bar * y_bar + QuotientAddGroup.mk ⟨algebraMap K (D.atFinPlace v₀) t - y.1, hty_mem⟩ * (1 - b_bar)
    rw [hcomm]
  have hS2_eq : (1 - b_bar) * y_bar + b_bar * (ι t_bar - y_bar) = ι S₂ := by
    have heq_mul : (algebraMap K (D.atFinPlace v₀) (quatTrd ((1 - b_D.1) * y.1))) -
        (1 - b_D.1) * y.1 = (algebraMap K (D.atFinPlace v₀) t - y.1) * b_D.1 := by
      have h1 := quatStar_mul (1 - b_D.1) y.1
      have htr_1b : quatTrd (1 - b_D.1) = 1 := by
        rw [map_sub, show quatTrd (1 : D.atFinPlace v₀) = 2 from by simp [quatTrd], hb_trd]; ring
      rw [htr_1b, map_one] at h1
      have h2 : (1 : D.atFinPlace v₀) - (1 - b_D.1) = b_D.1 := by abel
      rwa [h2] at h1
    have hmk_eq : ι S₂ = QuotientAddGroup.mk ⟨(1 - b_D.1) * y.1 +
        (algebraMap K (D.atFinPlace v₀) t - y.1) * b_D.1, by
          rw [← heq_mul, add_sub_cancel]
          exact (locIntToMaxOrder D v₀ hram ⟨quatTrd ((1 - b_D.1) * y.1),
            New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
              ((maxLocalOrder D v₀ hram).mul_mem ((maxLocalOrder D v₀ hram).sub_mem
                (maxLocalOrder D v₀ hram).one_mem b_D.2) y.2))⟩).2⟩ := by
      dsimp only [S₂]; rw [hι_mk]
      congr 1; apply Subtype.ext
      change algebraMap K (D.atFinPlace v₀) (quatTrd ((1 - b_D.1) * y.1)) =
        (1 - b_D.1) * y.1 + (algebraMap K (D.atFinPlace v₀) t - y.1) * b_D.1
      rw [← heq_mul, add_sub_cancel]
    rw [hmk_eq]
    have hcomm : QuotientAddGroup.mk ⟨algebraMap K (D.atFinPlace v₀) t - y.1, hty_mem⟩ *
        b_bar = b_bar * (ι t_bar - y_bar) := by
      rw [hty_mk, divRing_mul_comm_of_finite]
    change (1 - b_bar) * y_bar + b_bar * (ι t_bar - y_bar) =
      (1 - b_bar) * y_bar + QuotientAddGroup.mk ⟨algebraMap K (D.atFinPlace v₀) t - y.1, hty_mem⟩ * b_bar
    rw [hcomm]
  let instR : Ring (ResDiv D v₀ hram) := inferInstance
  let _ : CommRing (ResDiv D v₀ hram) :=
    { instR with mul_comm := divRing_mul_comm_of_finite }
  let _ : Algebra (New.ResField v₀) (ResDiv D v₀ hram) := ι.toAlgebra
  have h_inj' : Function.Injective (algebraMap (New.ResField v₀) (ResDiv D v₀ hram)) := hι_inj
  have hpair := quad_trace_pair_roots h_inj' hb_eq hy_eq hS1_eq hS2_eq hTs hTp
  rw [hob]
  have hq0 : (v₀.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr v₀.q_ne_zero
  have hqm1 : (v₀.q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast v₀.one_lt_q.ne')
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · field_simp [hq0, hqm1]
  · field_simp [hq0, hqm1]; ring

omit [IsTotallyReal F] in
lemma quat_star_algebraMap_mul (D : QuatAlg F) (v₀ : New.FinPlace F)
    (a : New.LocField v₀) (y : D.atFinPlace v₀) :
    star (algebraMap (New.LocField v₀) (D.atFinPlace v₀) a * y) =
      algebraMap (New.LocField v₀) (D.atFinPlace v₀) a * star y := by
  change star (⟨a, 0, 0, 0⟩ * y) = ⟨a, 0, 0, 0⟩ * star y
  rcases y with ⟨y₀, y₁, y₂, y₃⟩
  apply QuaternionAlgebra.ext <;> simp

omit [IsTotallyReal F] in
lemma ell_companion_div_eval (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) [Fintype (New.ResField v₀)]
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (b_D πD : maxLocalOrder D v₀ hram)
    (hb_trd : quatTrd b_D.1 = 1) (hπD : Valued.v (quatNrd πD.1) = WithZero.exp (-1 : ℤ))
    (hπ_rel : πD.1 * b_D.1 = (1 - b_D.1) * πD.1)
    (y : maxLocalOrder D v₀ hram) (δ : (D.atFinPlace v₀)ˣ)
    (hδ_val : δ.1 = 1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀)
      ((New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ)) * y.1) :
    let R := New.LocInt v₀
    let S₁ : New.ResField v₀ := IsLocalRing.residue R ⟨quatTrd (b_D.1 * y.1),
      New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y.2))⟩
    let S₂ : New.ResField v₀ := IsLocalRing.residue R ⟨quatTrd ((1 - b_D.1) * y.1),
      New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
        ((maxLocalOrder D v₀ hram).mul_mem ((maxLocalOrder D v₀ hram).sub_mem
          (maxLocalOrder D v₀ hram).one_mem b_D.2) y.2))⟩
    (-localDivTreeOrbitalFn D 𝒪 v₀ (fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd) δ) =
      -((v₀.q : ℂ) - 1)⁻¹ * (((u S₁).toMul : ℂ)⁻¹ + ((u S₂).toMul : ℂ)⁻¹) := by
  intro R S₁ S₂
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  let t := quatTrd y.1
  let n := quatNrd y.1
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  have ht1 : Valued.v t ≤ 1 := v_quatTrd_le_of_v_quatNrd_le D v₀ hram y.2
  have hn1 : Valued.v n ≤ 1 := y.2
  have h_loc := localOrder_eq_maxLocalOrder D 𝒪 hmax v₀ hram
  have hδ_nrd1 : Valued.v (quatNrd δ.1) = 1 := by
    have h1 : quatNrd δ.1 = 1 + (ϖ ^ (m : ℤ) * t + (ϖ ^ (m : ℤ)) ^ 2 * n) := by
      have hchar := quatNrd_add (1 : D.atFinPlace v₀)
        (algebraMap K (D.atFinPlace v₀) (ϖ ^ (m : ℤ)) * y.1)
      change quatNrd (1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ (m : ℤ)) * y.1) = _ at hchar
      rw [map_one, map_mul, quatNrd_algebraMap, one_mul, quat_star_algebraMap_mul,
        quatNrd_sub_algebraMap_mul, quatTrd_star] at hchar
      rw [hδ_val, hchar]; ring
    rw [h1]
    have hlt : Valued.v (ϖ ^ (m : ℤ) * t + (ϖ ^ (m : ℤ)) ^ 2 * n) < 1 := by
      have hm1 : WithZero.exp (-(m : ℤ)) < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul, v_varpi_zpow]; exact (mul_le_of_le_one_right zero_le ht1).trans_lt hm1
      · rw [map_mul, map_pow, v_varpi_zpow]
        exact (mul_le_of_le_one_right zero_le hn1).trans_lt (pow_lt_one₀ zero_le hm1 two_ne_zero)
    exact Valued.v.map_one_add_of_lt hlt
  have hδ_unit : δ ∈ divOrderUnits D 𝒪 v₀ :=
    (divOrderUnits_mem_iff_maxLocalOrder D 𝒪 hmax v₀ hram δ).mpr hδ_nrd1
  have hδ_cong : δ ∈ divCongruence D 𝒪 v₀ (m - 1) := by
    refine ⟨hδ_unit, y.1, h_loc.symm ▸ y.2, ?_⟩
    rw [hδ_val, add_sub_cancel_left, show (m - 1) + 1 = m by omega, zpow_natCast]
  have hπ_ne : πD.1 ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (hπD.symm.trans (by simp [h0]))
  let πD_u : (D.atFinPlace v₀)ˣ :=
    ⟨πD.1, quatInv πD.1, quat_mul_inv D v₀ hram hπ_ne, quat_inv_mul D v₀ hram hπ_ne⟩
  let y_conj : D.atFinPlace v₀ := (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 * y.1 * πD_u.1
  have hinv_val : (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 * πD_u.1 = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hy_conj_mem : y_conj ∈ maxLocalOrder D v₀ hram := by
    change Valued.v (quatNrd y_conj) ≤ 1
    dsimp [y_conj]
    have hpn : Valued.v (quatNrd (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1) * Valued.v (quatNrd πD_u.1) = 1 := by
      rw [← map_mul, ← map_mul, hinv_val, map_one, map_one]
    rw [map_mul, map_mul, map_mul, map_mul, mul_right_comm _ (Valued.v (quatNrd y.1)), hpn, one_mul]
    exact y.2
  have hδ_conj_cong : πD_u⁻¹ * δ * πD_u ∈ divCongruence D 𝒪 v₀ (m - 1) := by
    have hπ_nrd_eq : Valued.v (quatNrd (πD_u⁻¹ * δ * πD_u).1) = 1 := by
      have hpn : Valued.v (quatNrd (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1) * Valued.v (quatNrd πD_u.1) = 1 := by
        rw [← map_mul, ← map_mul, hinv_val, map_one, map_one]
      rw [Units.val_mul, Units.val_mul, map_mul, map_mul, map_mul, map_mul, hδ_nrd1, mul_one, hpn]
    refine ⟨(divOrderUnits_mem_iff_maxLocalOrder D 𝒪 hmax v₀ hram _).mpr hπ_nrd_eq,
      y_conj, h_loc.symm ▸ hy_conj_mem, ?_⟩
    have hcomm : (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 * algebraMap K (D.atFinPlace v₀) (ϖ ^ m) =
        algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 := (Algebra.commutes _ _).symm
    change (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 * δ.1 * πD_u.1 - 1 =
      algebraMap K (D.atFinPlace v₀) ((New.uniformizer v₀ : K) ^ ((m - 1) + 1)) * y_conj
    rw [hδ_val, show (m - 1) + 1 = m by omega, zpow_natCast]
    calc (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 * (1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * y.1) * πD_u.1 - 1
        = ((πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 * πD_u.1 - 1) +
            (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 * algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * y.1 * πD_u.1 := by
            noncomm_ring
      _ = (1 - 1) + algebraMap K (D.atFinPlace v₀) (ϖ ^ m) *
            ((πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 * y.1 * πD_u.1) := by
            rw [hinv_val, hcomm]; noncomm_ring
      _ = algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * y_conj := by simp [y_conj]
  have hfDiv_δ : fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd δ =
      ((v₀.q : ℂ) - 1)⁻¹ * (((u S₁).toMul : ℂ)⁻¹) := by
    have hmem : δ ∈ H_Div D 𝒪 v₀ m := Subgroup.mem_sup_right hδ_cong
    let kδ : divCongruence D 𝒪 v₀ (m - 1) := ⟨δ, hδ_cong⟩
    have heq : (⟨δ, hmem⟩ : H_Div D 𝒪 v₀ m) =
        ⟨scalarDivMap D v₀ 1 * kδ.1, (H_Div D 𝒪 v₀ m).mul_mem (Subgroup.mem_sup_left ⟨1, rfl⟩)
          (Subgroup.mem_sup_right hδ_cong)⟩ := Subtype.ext (by simp [kδ])
    have hyc : (congDivVal D 𝒪 hmax v₀ hram m hm kδ).1 = y.1 := by
      have h1 := congDivVal_eq D 𝒪 hmax v₀ hram m hm kδ
      have h2 : kδ.1.1 = 1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀)
          ((New.uniformizer v₀ : New.LocField v₀) ^ m) * y.1 := by
        change δ.1 = _; rw [hδ_val, ← zpow_natCast]
      rw [h2] at h1
      have h3 := add_left_cancel h1
      have h4 := congrArg (algebraMap (New.LocField v₀) (D.atFinPlace v₀)
        ((New.uniformizer v₀ : New.LocField v₀) ^ m)⁻¹ * ·) h3
      simpa only [← mul_assoc, ← (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).map_mul,
        inv_mul_cancel₀ (pow_ne_zero m (show (New.uniformizer v₀ : New.LocField v₀) ≠ 0 from hϖ_ne)),
        map_one, one_mul] using h4.symm
    rw [fDiv, dite_eq_left hmem, heq, psiDiv_apply, map_one, one_mul]
    simp only [Units.val_inv_eq_inv_val]
    congr 1
    exact congrArg (fun r : R ↦ ((u (IsLocalRing.residue R r)).toMul : ℂ)⁻¹) (Subtype.ext (by simp [hyc]))
  have hfDiv_conj : fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd (πD_u⁻¹ * δ * πD_u) =
      ((v₀.q : ℂ) - 1)⁻¹ * (((u S₂).toMul : ℂ)⁻¹) := by
    have hmem : πD_u⁻¹ * δ * πD_u ∈ H_Div D 𝒪 v₀ m := Subgroup.mem_sup_right hδ_conj_cong
    let kδc : divCongruence D 𝒪 v₀ (m - 1) := ⟨πD_u⁻¹ * δ * πD_u, hδ_conj_cong⟩
    have heq : (⟨πD_u⁻¹ * δ * πD_u, hmem⟩ : H_Div D 𝒪 v₀ m) =
        ⟨scalarDivMap D v₀ 1 * kδc.1,
          (H_Div D 𝒪 v₀ m).mul_mem (Subgroup.mem_sup_left ⟨1, rfl⟩)
            (Subgroup.mem_sup_right hδ_conj_cong)⟩ := Subtype.ext (by simp [kδc])
    have hyc : (congDivVal D 𝒪 hmax v₀ hram m hm kδc).1 = y_conj := by
      have h1 := congDivVal_eq D 𝒪 hmax v₀ hram m hm kδc
      have hcomm : (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 * algebraMap K (D.atFinPlace v₀) (ϖ ^ m) =
          algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 := (Algebra.commutes _ _).symm
      have h2 : kδc.1.1 =
          1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀) ((New.uniformizer v₀ : New.LocField v₀) ^ m) * y_conj := by
        change (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 * δ.1 * πD_u.1 = _
        rw [hδ_val, zpow_natCast]
        calc (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 * (1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * y.1) * πD_u.1
            = (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 * πD_u.1 +
                (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 * algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * y.1 * πD_u.1 := by
                noncomm_ring
          _ = 1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * y_conj := by
                rw [hinv_val, hcomm]; dsimp [y_conj]; noncomm_ring
      rw [h2] at h1
      have h3 := add_left_cancel h1
      have h4 := congrArg (algebraMap (New.LocField v₀) (D.atFinPlace v₀)
        ((New.uniformizer v₀ : New.LocField v₀) ^ m)⁻¹ * ·) h3
      simpa only [← mul_assoc, ← (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).map_mul,
        inv_mul_cancel₀ (pow_ne_zero m (show (New.uniformizer v₀ : New.LocField v₀) ≠ 0 from hϖ_ne)),
        map_one, one_mul] using h4.symm
    have htr_eq : quatTrd (b_D.1 * y_conj) = quatTrd ((1 - b_D.1) * y.1) := by
      dsimp [y_conj]
      rw [show b_D.1 * ((πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 * y.1 * πD_u.1) =
          (b_D.1 * (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 * y.1) * πD_u.1 from by simp only [mul_assoc],
        quatTrd_mul_comm]
      have hπ_conj : πD_u.1 * b_D.1 * (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 = 1 - b_D.1 := by
        change πD.1 * b_D.1 * (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 = 1 - b_D.1
        rw [hπ_rel, mul_assoc, show πD.1 * (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 = 1 from by
          change πD_u.1 * (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 = 1; rw [← Units.val_mul, mul_inv_cancel, Units.val_one],
          mul_one]
      rw [← mul_assoc, ← mul_assoc, hπ_conj]
    rw [fDiv, dite_eq_left hmem, heq, psiDiv_apply, map_one, one_mul]
    simp only [Units.val_inv_eq_inv_val]
    congr 1
    exact congrArg (fun r : R ↦ ((u (IsLocalRing.residue R r)).toMul : ℂ)⁻¹) (Subtype.ext (by simp [hyc, htr_eq]))
  rw [localDivTreeOrbitalFn_eq D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd πD hπD δ,
    hfDiv_δ, hfDiv_conj]
  ring

end OrbitalMatching

end Lib.HilbertGalois.LDM
