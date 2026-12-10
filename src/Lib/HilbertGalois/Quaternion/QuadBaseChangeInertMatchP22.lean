module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP21
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP19
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityElliptic

lemma ellToMat_one {E : Type*} [CommRing E] (t n : E) :
    ellToMat t n 1 = 1 := by
  ext i j
  rw [Matrix.one_apply]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp [ellToMat]
  · obtain rfl := Fin.eq_zero j'; simp [ellToMat]
  · obtain rfl := Fin.eq_zero i'; simp [ellToMat]
  · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'; simp [ellToMat]

noncomputable def ellCentSubgroup {E : Type*} [Field E] {t n : E}
    (hirred : ¬ ∃ α : E, α ^ 2 - t * α + n = 0) : Subgroup (GL (Fin 2) E) where
  carrier := {g | ∃ x : EllAlg t n, ∃ hx : x ≠ 0, g = ellToMatGL hirred x hx}
  one_mem' := ⟨1, fun h0 ↦ one_ne_zero (congrArg EllAlg.re h0), Units.ext (ellToMat_one t n).symm⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, _, (ellToMatGL_mul hirred hx hy).symm⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hyx, _⟩ := ellInv_exists hirred hx
    have hy : y ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hyx
      exact one_ne_zero (congrArg EllAlg.re hyx.symm)
    refine ⟨y, hy, (eq_inv_of_mul_eq_one_left ?_).symm⟩
    rw [← ellToMatGL_mul hirred hy hx]
    apply Units.ext
    change ellToMat t n (y * x) = 1
    rw [hyx]
    exact ellToMat_one t n

lemma ell_conj_basis_mat {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (δ : GL (Fin 2) (New.LocField v))
    (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - δ.1.trace * α + (δ.det : New.LocField v) = 0)
    (η : EllAlg δ.1.trace (δ.det : New.LocField v)) (hη_im : η.im ≠ 0) :
    let E := New.LocField v
    let p₀ := ellTr η
    let q₀ := ellNm η
    let a₀ : E := -η.re * η.im⁻¹
    let b₀ : E := η.im⁻¹
    let hirred_pq : ¬ ∃ α : E, α ^ 2 - p₀ * α + q₀ = 0 := by
      intro ⟨α, hα⟩
      let x : EllAlg p₀ q₀ := ⟨-α, 1⟩
      have hbx : ellBasisMap δ.1.trace (δ.det : E) η x ≠ 0 := by
        intro h0
        have him := congrArg EllAlg.im h0
        simp [ellBasisMap, x] at him
        exact hη_im him
      have hnm : ellNm (ellBasisMap δ.1.trace (δ.det : E) η x) = 0 := by
        rw [ellBasisMap_nm]
        change (-α) ^ 2 + p₀ * (-α) * 1 + q₀ * 1 ^ 2 = 0
        linear_combination hα
      exact ellNm_ne_zero hirred hbx hnm
    let x₀ : EllAlg p₀ q₀ := ⟨a₀, b₀⟩
    have hx₀ : x₀ ≠ 0 := fun h0 ↦ inv_ne_zero hη_im (congrArg EllAlg.im h0)
    ∃ g₀ : GL (Fin 2) E,
      g₀⁻¹ * δ * g₀ = ellToMatGL hirred_pq x₀ hx₀ ∧
      Subgroup.centralizer {g₀⁻¹ * δ * g₀} = ellCentSubgroup hirred_pq := by
  intro E p₀ q₀ a₀ b₀ hirred_pq x₀ hx₀
  obtain ⟨P₀, hP₀⟩ := norm_ell_conj_companion δ hirred
  let B : Matrix (Fin 2) (Fin 2) E := !![1, η.re; 0, η.im]
  have hB_det : B.det ≠ 0 := by simpa [B, Matrix.det_fin_two] using hη_im
  let B_GL : GL (Fin 2) E := Matrix.GeneralLinearGroup.mk'' B hB_det.isUnit
  let g₀ : GL (Fin 2) E := P₀ * B_GL
  have hx₀_eq : ellBasisMap δ.1.trace (δ.det : E) η x₀ = ⟨0, 1⟩ := by
    refine EllAlg.ext ?_ ?_
    · simp only [ellBasisMap, x₀, a₀, b₀, ell_add_re, ell_mul_re, ellCoe_re, ellCoe_im,
        mul_zero, zero_mul, sub_zero]
      ring
    · simp only [ellBasisMap, x₀, a₀, b₀, ell_add_im, ell_mul_im, ellCoe_re, ellCoe_im,
        mul_zero, zero_mul, add_zero, zero_add]
      exact inv_mul_cancel₀ hη_im
  have hδ' : g₀⁻¹ * δ * g₀ = ellToMatGL hirred_pq x₀ hx₀ := by
    have hcomp : P₀⁻¹ * δ * P₀ =
        Matrix.GeneralLinearGroup.mk'' (ellToMat δ.1.trace (δ.det : E) ⟨0, 1⟩)
          (by rw [ellToMat_det]; exact (ellNm_ne_zero hirred (fun h0 ↦ one_ne_zero (congrArg EllAlg.im h0))).isUnit) := by
      convert hP₀ using 2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ellToMat, ellCompanion]
    have h1 : g₀⁻¹ * δ * g₀ = B_GL⁻¹ * (P₀⁻¹ * δ * P₀) * B_GL := by dsimp only [g₀]; group
    rw [h1, hcomp, mul_assoc, inv_mul_eq_iff_eq_mul]
    apply Units.ext
    change ellToMat δ.1.trace (δ.det : E) ⟨0, 1⟩ * B = B * ellToMat p₀ q₀ x₀
    rw [← hx₀_eq]
    exact ellBasisMap_toMat η x₀
  refine ⟨g₀, hδ', ?_⟩
  ext g
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, ellCentSubgroup,
    Subgroup.mem_mk]
  constructor
  · intro hg
    have hmat : g.1 * ellToMat p₀ q₀ x₀ = ellToMat p₀ q₀ x₀ * g.1 := by
      have h := congrArg Units.val hg
      rw [hδ'] at h
      exact h.symm
    have hC : g.1 * ellCompanion p₀ q₀ = ellCompanion p₀ q₀ * g.1 := by
      have hx₀_mat : ellToMat p₀ q₀ x₀ = a₀ • (1 : Matrix (Fin 2) (Fin 2) E) + b₀ • ellCompanion p₀ q₀ := by
        refine Matrix.ext fun i j ↦ ?_
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simp only [ellToMat, ellCompanion, x₀, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, mul_zero, add_zero, ↓reduceIte, mul_one,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero]
        · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          simp only [ellToMat, ellCompanion, x₀, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          split_ifs with h
          · exact absurd h (by decide)
          · ring
        · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          simp only [ellToMat, ellCompanion, x₀, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, mul_one,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          split_ifs with h
          · exact absurd h (by decide)
          · ring
        · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
          rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          simp only [ellToMat, ellCompanion, x₀, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, mul_one, ↓reduceIte,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one]
          ring
      rw [hx₀_mat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul] at hmat
      have hsmul : b₀ • (g.1 * ellCompanion p₀ q₀) = b₀ • (ellCompanion p₀ q₀ * g.1) :=
        add_left_cancel hmat
      have hsmul2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) E ↦ b₀⁻¹ • M) hsmul
      rw [smul_smul, smul_smul, inv_mul_cancel₀ (inv_ne_zero hη_im), one_smul, one_smul] at hsmul2
      exact hsmul2
    obtain ⟨x, hx, hgx⟩ := centralizer_companion g hC
    exact ⟨x, hx, Units.ext hgx⟩
  · rintro ⟨x, hx, rfl⟩
    apply Units.ext
    rw [hδ']
    change ellToMat p₀ q₀ x₀ * ellToMat p₀ q₀ x = ellToMat p₀ q₀ x * ellToMat p₀ q₀ x₀
    rw [← ellToMat_mul, ← ellToMat_mul, mul_comm]

lemma ell_Z_closed_and_maxCompact {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {p₀ q₀ : New.LocField v} {e_ram : ℕ}
    (he_ram : e_ram = 1 ∨ e_ram = 2)
    (hq₀ : Valued.v q₀ = if e_ram = 1 then 1 else WithZero.exp (-1))
    (hp₀ : Valued.v p₀ ≤ if e_ram = 1 then 1 else WithZero.exp (-1))
    (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - p₀ * α + q₀ = 0)
    (hnorm : ∀ x : EllAlg p₀ q₀,
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2)
        ((if e_ram = 1 then 1 else WithZero.exp (-1)) * Valued.v x.im ^ 2)) :
    let E := New.LocField v
    let K_v := New.localIntGL (Fin 2) v
    let Z := ellCentSubgroup hirred
    IsClosed (Z : Set (GL (Fin 2) E)) ∧
    IsCompact ((Z ⊓ K_v : Subgroup (GL (Fin 2) E)) : Set (GL (Fin 2) E)) ∧
    (∀ V : Subgroup (GL (Fin 2) E), V ≤ Z → IsCompact (V : Set (GL (Fin 2) E)) → V ≤ Z ⊓ K_v) ∧
    maxCompactSubgroup Z = Z ⊓ K_v ∧
    (∀ x : EllAlg p₀ q₀, ∀ hx : x ≠ 0,
      ellToMatGL hirred x hx ∈ K_v ↔ Valued.v (ellNm x) = 1) := by
  intro E K_v Z
  have hk_le : (if e_ram = 1 then (1 : WithZero (Multiplicative ℤ)) else WithZero.exp (-1)) ≤ 1 := by
    rcases he_ram with rfl | rfl <;> simp
  have hmem_Kv : ∀ (x : EllAlg p₀ q₀) (hx : x ≠ 0),
      ellToMatGL hirred x hx ∈ K_v ↔ Valued.v (ellNm x) = 1 := by
    intro x hx
    change ellToMatGL hirred x hx ∈ New.localIntGL (Fin 2) v ↔ Valued.v (ellNm x) = 1
    rw [mem_intGL_iff_det_fin2]
    constructor
    · rintro ⟨h_int, hdet⟩
      have hdet' : (ellToMatGL hirred x hx).1.det = ellNm x := ellToMat_det x
      rwa [hdet'] at hdet
    · intro h1
      have hmax := hnorm x
      rw [h1] at hmax
      have hre_sq : Valued.v x.re ^ 2 ≤ 1 := hmax ▸ le_max_left _ _
      have him_k : (if e_ram = 1 then (1 : WithZero (Multiplicative ℤ)) else WithZero.exp (-1)) *
          Valued.v x.im ^ 2 ≤ 1 := by
        have hk := le_max_right (Valued.v x.re ^ 2)
          ((if e_ram = 1 then (1 : WithZero (Multiplicative ℤ)) else WithZero.exp (-1)) * Valued.v x.im ^ 2)
        rw [← hnorm x, h1] at hk
        exact hk
      have hre : Valued.v x.re ≤ 1 := le_of_sq_le_withZero hre_sq
      have him : Valued.v x.im ≤ 1 := by
        rcases he_ram with rfl | rfl
        · simp only [↓reduceIte, one_mul] at him_k
          exact le_of_sq_le_withZero him_k
        · simp only [OfNat.ofNat_ne_one, ↓reduceIte] at him_k
          rcases eq_or_ne (Valued.v x.im) 0 with h0 | hne0
          · rw [h0]; exact zero_le
          · obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp hne0
            rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
              ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add, ← WithZero.exp_zero,
              WithZero.exp_le_exp] at him_k
            rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
              ← WithZero.exp_zero, WithZero.exp_le_exp]
            omega
      refine ⟨fun i j ↦ ?_, ?_⟩
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simpa [ellToMatGL, ellToMat] using hre
        · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          change Valued.v (-q₀ * x.im) ≤ 1
          rw [map_mul, Valuation.map_neg Valued.v, hq₀]
          exact mul_le_one' hk_le him
        · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          simpa [ellToMatGL, ellToMat] using him
        · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
          rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          change Valued.v (x.re + p₀ * x.im) ≤ 1
          exact Valued.v.map_add_le hre (by rw [map_mul]; exact mul_le_one' (le_trans hp₀ hk_le) him)
      · change Valued.v (ellToMat p₀ q₀ x).det = 1
        rw [ellToMat_det]; exact h1
  have hZ_eq : (Z : Set (GL (Fin 2) E)) =
      ((fun g : GL (Fin 2) E ↦ g 0 1 + q₀ * g 1 0) ⁻¹' {0}) ∩
      ((fun g : GL (Fin 2) E ↦ g 1 1 - g 0 0 - p₀ * g 1 0) ⁻¹' {0}) := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h01 : (ellToMatGL hirred x hx) 0 1 = -q₀ * x.im := rfl
      have h10 : (ellToMatGL hirred x hx) 1 0 = x.im := rfl
      have h00 : (ellToMatGL hirred x hx) 0 0 = x.re := rfl
      have h11 : (ellToMatGL hirred x hx) 1 1 = x.re + p₀ * x.im := rfl
      rw [h01, h10, h00, h11]
      exact ⟨by ring, by ring⟩
    · rintro ⟨h01, h11⟩
      have h01' : g 0 1 = -q₀ * g 1 0 := by linear_combination h01
      have h11' : g 1 1 = g 0 0 + p₀ * g 1 0 := by linear_combination h11
      let x : EllAlg p₀ q₀ := ⟨g 0 0, g 1 0⟩
      have hx : x ≠ 0 := fun h0 ↦ g.det.ne_zero (by
        have hre : g 0 0 = 0 := congrArg EllAlg.re h0
        have him : g 1 0 = 0 := congrArg EllAlg.im h0
        change g.1.det = 0
        rw [Matrix.det_fin_two, hre, him, h01', h11']; simp)
      refine ⟨x, hx, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rfl
      · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; exact h01'
      · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; rfl
      · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
        rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; exact h11'
  have hcont (i j : Fin 2) : Continuous (fun g : GL (Fin 2) E ↦ g i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) E)))
  have hZ_closed : IsClosed (Z : Set (GL (Fin 2) E)) := by
    rw [hZ_eq]
    exact (isClosed_singleton.preimage ((hcont 0 1).add (continuous_const.mul (hcont 1 0)))).inter
      (isClosed_singleton.preimage (((hcont 1 1).sub (hcont 0 0)).sub (continuous_const.mul (hcont 1 0))))
  have hU_cpt : IsCompact ((Z ⊓ K_v : Subgroup (GL (Fin 2) E)) : Set (GL (Fin 2) E)) := by
    change IsCompact ((Z : Set (GL (Fin 2) E)) ∩ (K_v : Set (GL (Fin 2) E)))
    exact (New.isCompact_localIntGL (n := Fin 2) v).inter_left hZ_closed
  have hmax : ∀ V : Subgroup (GL (Fin 2) E), V ≤ Z → IsCompact (V : Set (GL (Fin 2) E)) → V ≤ Z ⊓ K_v := by
    intro V hVZ hVcpt g hg
    refine ⟨hVZ hg, ?_⟩
    obtain ⟨x, hx, rfl⟩ := hVZ hg
    change ellToMatGL hirred x hx ∈ K_v
    rw [hmem_Kv x hx]
    have hdet_cpt : IsCompact ((fun h : GL (Fin 2) E ↦ h.1.det) '' (V : Set (GL (Fin 2) E))) := by
      have hcdet : Continuous (fun h : GL (Fin 2) E ↦ h.1.det) := by
        simp only [Matrix.det_fin_two]
        exact ((hcont 0 0).mul (hcont 1 1)).sub ((hcont 0 1).mul (hcont 1 0))
      exact hVcpt.image hcdet
    obtain ⟨N, hN⟩ := v_bounded_of_isCompact hdet_cpt
    have h_pow_le (h : GL (Fin 2) E) (hh : h ∈ V) (k : ℕ) :
        Valued.v (h.1.det) ^ k ≤ WithZero.exp N := by
      have hmem : (h ^ k).1.det ∈ (fun u : GL (Fin 2) E ↦ u.1.det) '' (V : Set (GL (Fin 2) E)) :=
        ⟨h ^ k, V.pow_mem hh k, rfl⟩
      have hle := hN _ hmem
      rwa [Units.val_pow_eq_pow_val, Matrix.det_pow, map_pow] at hle
    have hdet_le1 (h : GL (Fin 2) E) (hh : h ∈ V) : Valued.v (h.1.det) ≤ 1 := by
      by_contra hgt; rw [not_le] at hgt
      have hdet_ne : Valued.v (h.1.det) ≠ 0 := Valued.v.ne_zero_iff.mpr h.det.ne_zero
      obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp hdet_ne
      have hea_pos : 0 < Multiplicative.toAdd ea := by
        rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
          ← WithZero.exp_zero, WithZero.exp_lt_exp] at hgt
        exact hgt
      let k : ℕ := N.toNat + 1
      have hk := h_pow_le h hh k
      rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
        ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.exp_le_exp] at hk
      have : (k : ℤ) ≤ (k : ℤ) * Multiplicative.toAdd ea := by nlinarith
      omega
    have hv_le := hdet_le1 (ellToMatGL hirred x hx) hg
    have hv_inv := hdet_le1 (ellToMatGL hirred x hx)⁻¹ (V.inv_mem hg)
    have hdet_eq : (ellToMatGL hirred x hx).1.det = ellNm x := ellToMat_det x
    rw [hdet_eq] at hv_le
    have hdet_inv : ((ellToMatGL hirred x hx)⁻¹).1.det = (ellNm x)⁻¹ := by
      rw [← hdet_eq]; exact det_val_inv_GL _
    rw [hdet_inv, map_inv₀] at hv_inv
    have hge : 1 ≤ Valued.v (ellNm x) :=
      (inv_le_one₀ (Valued.v.pos_iff.mpr (ellNm_ne_zero hirred hx))).mp hv_inv
    exact le_antisymm hv_le hge
  refine ⟨hZ_closed, hU_cpt, hmax, ?_, hmem_Kv⟩
  exact le_antisymm (iSup₂_le fun V hVZ ↦ iSup_le fun hVc ↦ hmax V hVZ hVc)
    (le_iSup₂_of_le (Z ⊓ K_v) inf_le_left (le_iSup_of_le hU_cpt le_rfl))

end CoreIdentityElliptic

end Lib.HilbertGalois.QBCI
