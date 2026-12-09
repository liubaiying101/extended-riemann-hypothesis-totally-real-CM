module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP16
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP29
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP13
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP18
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP20
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP24
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP27
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section OrbitalMatching

omit [IsTotallyReal F] in
lemma ell_match_depthM_in_H (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) [Fintype (New.ResField v₀)]
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (hu_ne : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    (c₀ : New.ResField v₀) (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0)
    (c₀_int : New.LocInt v₀) (hc₀_res : IsLocalRing.residue (New.LocInt v₀) c₀_int = c₀)
    (b_D πD : maxLocalOrder D v₀ hram)
    (hb_trd : quatTrd b_D.1 = 1)
    (hb_poly : b_D.1 ^ 2 - b_D.1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀) (c₀_int : New.LocField v₀) = 0)
    (hπD : Valued.v (quatNrd πD.1) = WithZero.exp (-1 : ℤ))
    (hπ_rel : πD.1 * b_D.1 = (1 - b_D.1) * πD.1)
    (γ : GL (Fin 2) (New.LocField v₀)) (δ : (D.atFinPlace v₀)ˣ)
    (hell : ∀ r₁ r₂ : New.LocField v₀,
      ¬ ((γ : Matrix (Fin 2) (Fin 2) (New.LocField v₀)).trace = r₁ + r₂ ∧
         (γ.det : New.LocField v₀) = r₁ * r₂))
    (htr : quatTrd δ.val = (γ : Matrix (Fin 2) (Fin 2) (New.LocField v₀)).trace)
    (hnrd : quatNrd δ.val = (γ.det : New.LocField v₀))
    (hδ_in : δ ∈ H_Div D 𝒪 v₀ m) :
    localGL2TreeOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) γ =
      -localDivTreeOrbitalFn D 𝒪 v₀ (fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd) δ := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  have hπ_ne : πD.1 ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (hπD.symm.trans (by simp [h0]))
  let πD_u : (D.atFinPlace v₀)ˣ :=
    ⟨πD.1, quatInv πD.1, quat_mul_inv D v₀ hram hπ_ne, quat_inv_mul D v₀ hram hπ_ne⟩
  obtain ⟨z, δ₁, hδ_eq⟩ := (H_Div_mem_iff D 𝒪 v₀ m).mp hδ_in
  obtain ⟨y₀, hy₀_loc, hy₀_eq⟩ := δ₁.2.2
  have h_loc := localOrder_eq_maxLocalOrder D 𝒪 hmax v₀ hram
  have hy₀_max : y₀ ∈ maxLocalOrder D v₀ hram := h_loc ▸ hy₀_loc
  have hδ₁_val : δ₁.1.1 = 1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ (m : ℤ)) * y₀ := by
    have h1 := eq_add_of_sub_eq' hy₀_eq
    rwa [show (m - 1) + 1 = m by omega, ← zpow_natCast] at h1
  let γ₁ : GL (Fin 2) K := (scalarIntGL v₀ z)⁻¹ * γ
  have hell₁ : ∀ r₁ r₂ : K, ¬ (γ₁.1.trace = r₁ + r₂ ∧ (γ₁.det : K) = r₁ * r₂) := by
    rintro r₁ r₂ ⟨ht₁, hd₁⟩
    apply hell ((z.1 : K) * r₁) ((z.1 : K) * r₂)
    have hγ_eq : γ = scalarIntGL v₀ z * γ₁ := by dsimp [γ₁]; group
    have hmat : γ.1 = (z.1 : K) • γ₁.1 := by rw [hγ_eq]; exact scalar_gl_mul_eq _ _
    refine ⟨?_, ?_⟩
    · rw [hmat, Matrix.trace_smul, smul_eq_mul, ht₁]; ring
    · rw [hγ_eq, map_mul, Units.val_mul, hd₁]
      have hdetz : ((scalarIntGL v₀ z).det : K) = (z.1 : K) ^ 2 := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
        change (z.1 : K) * (z.1 : K) - 0 * 0 = _; ring
      rw [hdetz]; ring
  have htr₁ : quatTrd δ₁.1.1 = γ₁.1.trace := by
    have hδ₁_eq : δ₁.1 = (scalarDivMap D v₀ z)⁻¹ * δ := by rw [hδ_eq]; group
    have hγ₁_eq : γ₁.1 = (z⁻¹.1 : K) • γ.1 := by
      dsimp [γ₁]; rw [← map_inv]; exact scalar_gl_mul_eq _ _
    rw [hδ₁_eq, hγ₁_eq, Matrix.trace_smul, smul_eq_mul]
    change quatTrd (algebraMap K (D.atFinPlace v₀) (z⁻¹.1 : K) * δ.1) = _
    rw [quatNrd_sub_algebraMap_mul, htr]
  have hnrd₁ : quatNrd δ₁.1.1 = (γ₁.det : K) := by
    have hδ₁_eq : δ₁.1 = (scalarDivMap D v₀ z)⁻¹ * δ := by rw [hδ_eq]; group
    have hdetz : (((scalarIntGL v₀ z)⁻¹).det : K) = (z⁻¹.1 : K) ^ 2 := by
      rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      change (z⁻¹.1 : K) * (z⁻¹.1 : K) - 0 * 0 = _; ring
    rw [hδ₁_eq, Units.val_mul, map_mul, map_mul, show (scalarDivMap D v₀ z)⁻¹ = scalarDivMap D v₀ z⁻¹ from (map_inv _ _).symm]
    change quatNrd (algebraMap K (D.atFinPlace v₀) (z⁻¹.1 : K)) * quatNrd δ.1 = _
    rw [quatNrd_algebraMap, hnrd, Units.val_mul, hdetz]
  have hy₀_notin : ∀ x : K, y₀ ≠ algebraMap K (D.atFinPlace v₀) x := by
    intro x hx
    let s : K := 1 + ϖ ^ (m : ℤ) * x
    have hs_eq : δ₁.1.1 = algebraMap K (D.atFinPlace v₀) s := by
      dsimp [s]; rw [hδ₁_val, hx, map_add, map_one, map_mul]
    apply hell₁ s s
    rw [← htr₁, ← hnrd₁, hs_eq, quatTrd_algebraMap, quatNrd_algebraMap]
    exact ⟨by ring, by ring⟩
  obtain ⟨d, x₀, hx₀, hy_opt_trd', hd_min⟩ :=
    ell_match_depthM_optimal_y D v₀ hram ⟨y₀, hy₀_max⟩ hy₀_notin
  let y_opt : maxLocalOrder D v₀ hram :=
    ⟨y₀ - algebraMap K (D.atFinPlace v₀) (x₀ : K),
      (maxLocalOrder D v₀ hram).sub_mem hy₀_max (locIntToMaxOrder D v₀ hram x₀).2⟩
  have hϖm_lt : Valued.v (ϖ ^ (m : ℤ) * (x₀ : K)) < 1 := by
    rw [map_mul, v_varpi_zpow]
    calc WithZero.exp (-(m : ℤ)) * Valued.v (x₀ : K)
        ≤ WithZero.exp (-(m : ℤ)) * 1 := mul_le_mul_of_nonneg_left (New.mem_LocInt.mp x₀.2) zero_le
      _ = WithZero.exp (-(m : ℤ)) := mul_one _
      _ < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
  obtain ⟨u₀, hu₀⟩ := v_pow_sub_one_lt_one_unit hϖm_lt
  let y' : maxLocalOrder D v₀ hram :=
    ⟨(u₀⁻¹.1 : K) • y_opt.1, by
      change Valued.v (quatNrd ((u₀⁻¹.1 : K) • y_opt.1)) ≤ 1
      rw [Algebra.smul_def, map_mul, quatNrd_algebraMap, map_mul, map_pow, v_unit_eq_one v₀ u₀⁻¹, one_pow, one_mul]
      exact y_opt.2⟩
  have hy'_nrd : Valued.v (quatNrd y'.1) = WithZero.exp (-(d : ℤ)) := by
    change Valued.v (quatNrd ((u₀⁻¹.1 : K) • y_opt.1)) = _
    rw [Algebra.smul_def, map_mul, quatNrd_algebraMap, map_mul, map_pow, v_unit_eq_one v₀ u₀⁻¹, one_pow, one_mul]
    exact hx₀
  have hy'_trd : Valued.v (quatTrd y'.1) ^ 2 ≤ WithZero.exp (-(d : ℤ)) := by
    change Valued.v (quatTrd ((u₀⁻¹.1 : K) • y_opt.1)) ^ 2 ≤ _
    rw [Algebra.smul_def, quatNrd_sub_algebraMap_mul, map_mul, v_unit_eq_one v₀ u₀⁻¹, one_mul]
    exact hy_opt_trd'
  have hy'_min : ∀ x : R,
      WithZero.exp (-(d : ℤ)) ≤ Valued.v (quatNrd (y'.1 - algebraMap K (D.atFinPlace v₀) (x : K))) := by
    intro x
    have heq : y'.1 - algebraMap K (D.atFinPlace v₀) (x : K) =
        algebraMap K (D.atFinPlace v₀) (u₀⁻¹.1 : K) *
          (y₀ - algebraMap K (D.atFinPlace v₀) (((x₀ + u₀.1 * x : R) : K))) := by
      have hu_inv : (u₀⁻¹.1 : K) * (u₀.1 : K) = 1 := by
        change ((u₀⁻¹ * u₀ : Rˣ) : K) = 1; rw [inv_mul_cancel]; simp
      have hcoe : ((x₀ + u₀.1 * x : R) : K) = (x₀ : K) + (u₀.1 : K) * (x : K) := by push_cast; rfl
      have h1 : y'.1 - algebraMap K (D.atFinPlace v₀) (x : K) =
          algebraMap K (D.atFinPlace v₀) (u₀⁻¹.1 : K) * y₀ -
            algebraMap K (D.atFinPlace v₀) (u₀⁻¹.1 : K) * algebraMap K (D.atFinPlace v₀) (x₀ : K) -
            algebraMap K (D.atFinPlace v₀) (x : K) := by
        change (u₀⁻¹.1 : K) • (y₀ - algebraMap K (D.atFinPlace v₀) (x₀ : K)) - _ = _
        rw [Algebra.smul_def, mul_sub]
      have h2 : algebraMap K (D.atFinPlace v₀) (u₀⁻¹.1 : K) *
            (y₀ - algebraMap K (D.atFinPlace v₀) (((x₀ + u₀.1 * x : R) : K))) =
          algebraMap K (D.atFinPlace v₀) (u₀⁻¹.1 : K) * y₀ -
            algebraMap K (D.atFinPlace v₀) (u₀⁻¹.1 : K) * algebraMap K (D.atFinPlace v₀) (x₀ : K) -
            algebraMap K (D.atFinPlace v₀) (x : K) := by
        rw [hcoe, map_add, map_mul, mul_sub, mul_add,
          ← mul_assoc (algebraMap K (D.atFinPlace v₀) (u₀⁻¹.1 : K)),
          ← (algebraMap K (D.atFinPlace v₀)).map_mul (u₀⁻¹.1 : K) (u₀.1 : K), hu_inv, map_one, one_mul]
        abel
      exact h1.trans h2.symm
    rw [heq, map_mul, quatNrd_algebraMap, map_mul, map_pow, v_unit_eq_one v₀ u₀⁻¹, one_pow, one_mul]
    exact hd_min (x₀ + u₀.1 * x)
  have hy'_irr : d = 0 → ∀ r : New.ResField v₀,
      r ^ 2 - (IsLocalRing.residue R ⟨quatTrd y'.1,
        New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram y'.2)⟩) * r +
        (IsLocalRing.residue R ⟨quatNrd y'.1, New.mem_LocInt.mpr y'.2⟩) ≠ 0 := by
    intro hd r hr
    obtain ⟨r_int, rfl⟩ := IsLocalRing.residue_surjective r
    have hsub_eq : IsLocalRing.residue R ⟨quatNrd (y'.1 - algebraMap K (D.atFinPlace v₀) (r_int : K)),
        New.mem_LocInt.mpr ((maxLocalOrder D v₀ hram).sub_mem y'.2 (locIntToMaxOrder D v₀ hram r_int).2)⟩ = 0 := by
      have h1 : (r_int : K) ^ 2 - quatTrd y'.1 * (r_int : K) + quatNrd y'.1 =
          quatNrd (y'.1 - algebraMap K (D.atFinPlace v₀) (r_int : K)) := (quatNrd_sub_algebraMap _ _).symm
      rw [← hr, ← map_pow, ← map_mul, ← map_sub, ← map_add]
      congr 1; apply Subtype.ext; exact h1.symm
    rw [residue_eq_zero_iff_v_lt_one] at hsub_eq
    have hmin := hy'_min r_int
    rw [hd, Nat.cast_zero, neg_zero, WithZero.exp_zero] at hmin
    exact not_lt_of_ge hmin hsub_eq
  let δ₂ : (D.atFinPlace v₀)ˣ := (scalarDivMap D v₀ u₀)⁻¹ * δ₁
  have hδ₂_val : δ₂.1 = 1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ (m : ℤ)) * y'.1 := by
    have hu_inv : (u₀⁻¹.1 : K) * (u₀.1 : K) = 1 := by
      change ((u₀⁻¹ * u₀ : Rˣ) : K) = 1; rw [inv_mul_cancel]; simp
    have h1 : δ₁.1.1 = algebraMap K (D.atFinPlace v₀) (u₀.1 : K) +
        algebraMap K (D.atFinPlace v₀) (ϖ ^ (m : ℤ)) * y_opt.1 := by
      rw [hδ₁_val, hu₀, map_add, map_one, map_mul]
      dsimp [y_opt]; rw [mul_sub, ← (algebraMap K (D.atFinPlace v₀)).map_mul]; abel
    change algebraMap K (D.atFinPlace v₀) (u₀⁻¹.1 : K) * δ₁.1.1 = _
    rw [h1, mul_add, ← (algebraMap K (D.atFinPlace v₀)).map_mul, hu_inv, map_one]
    congr 1
    dsimp [y']
    rw [Algebra.smul_def, ← mul_assoc, ← (algebraMap K (D.atFinPlace v₀)).map_mul,
      mul_comm (u₀⁻¹.1 : K), (algebraMap K (D.atFinPlace v₀)).map_mul, mul_assoc]
  let γ₂ : GL (Fin 2) K := (scalarIntGL v₀ u₀)⁻¹ * γ₁
  let Γmat : Matrix (Fin 2) (Fin 2) K := 1 + ϖ ^ (m : ℤ) • !![0, -quatNrd y'.1; 1, quatTrd y'.1]
  have hΓdet : IsUnit Γmat.det := by
    rw [Matrix.det_fin_two]
    have hdet_eq : Γmat 0 0 * Γmat 1 1 - Γmat 0 1 * Γmat 1 0 =
        1 + (ϖ ^ (m : ℤ) * quatTrd y'.1 + (ϖ ^ (m : ℤ)) ^ 2 * quatNrd y'.1) := by
      simp only [Γmat, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]; ring
    rw [hdet_eq]
    have hlt : Valued.v (ϖ ^ (m : ℤ) * quatTrd y'.1 + (ϖ ^ (m : ℤ)) ^ 2 * quatNrd y'.1) < 1 := by
      have hm1 : WithZero.exp (-(m : ℤ)) < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul, v_varpi_zpow]
        exact (mul_le_of_le_one_right zero_le (v_quatTrd_le_of_v_quatNrd_le D v₀ hram y'.2)).trans_lt hm1
      · rw [map_mul, map_pow, v_varpi_zpow]
        exact (mul_le_of_le_one_right zero_le y'.2).trans_lt (pow_lt_one₀ zero_le hm1 two_ne_zero)
    exact isUnit_iff_ne_zero.mpr (Valued.v.zero_iff.not.mp (Valued.v.map_one_add_of_lt hlt ▸ one_ne_zero))
  let Γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' Γmat hΓdet
  have hγ₂_tr : γ₂.1.trace = Γ.1.trace := by
    have htr₂ : quatTrd δ₂.1 = γ₂.1.trace := by
      have h1 : δ₂.1 = algebraMap K (D.atFinPlace v₀) (u₀⁻¹.1 : K) * δ₁.1.1 := rfl
      have h2 : γ₂.1 = (u₀⁻¹.1 : K) • γ₁.1 := by
        dsimp [γ₂]; rw [← map_inv]; exact scalar_gl_mul_eq _ _
      rw [h1, quatNrd_sub_algebraMap_mul, htr₁, h2, Matrix.trace_smul, smul_eq_mul]
    rw [← htr₂, hδ₂_val, map_add, show quatTrd (1 : D.atFinPlace v₀) = 2 from by simp [quatTrd],
      quatNrd_sub_algebraMap_mul]
    simp [Γ, Γmat, Matrix.trace_fin_two]
  have hγ₂_det : (γ₂.det : K) = (Γ.det : K) := by
    have hnrd₂ : quatNrd δ₂.1 = (γ₂.det : K) := by
      have hdetu : (((scalarIntGL v₀ u₀)⁻¹).det : K) = (u₀⁻¹.1 : K) ^ 2 := by
        rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
        change (u₀⁻¹.1 : K) * (u₀⁻¹.1 : K) - 0 * 0 = _; ring
      have h1 : δ₂.1 = algebraMap K (D.atFinPlace v₀) (u₀⁻¹.1 : K) * δ₁.1.1 := rfl
      rw [h1, map_mul, quatNrd_algebraMap, hnrd₁,
        show γ₂.det = (scalarIntGL v₀ u₀)⁻¹.det * γ₁.det from map_mul _ _ _, Units.val_mul, hdetu]
    rw [← hnrd₂, hδ₂_val]
    have hchar := quatNrd_add (1 : D.atFinPlace v₀)
      (algebraMap K (D.atFinPlace v₀) (ϖ ^ (m : ℤ)) * y'.1)
    change quatNrd (1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ (m : ℤ)) * y'.1) = _ at hchar
    rw [map_one, map_mul, quatNrd_algebraMap, one_mul, quat_star_algebraMap_mul,
      quatNrd_sub_algebraMap_mul, quatTrd_star] at hchar
    rw [hchar, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    simp only [Γ, Γmat, gl_mk''_val, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.reduceEq, ↓reduceIte]
    ring
  have hγ₂_ns : ¬ ∃ c : K, γ₂.1 = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rintro ⟨c, hc⟩
    apply hell₁ ((u₀.1 : K) * c) ((u₀.1 : K) * c)
    have h1 : γ₁ = scalarIntGL v₀ u₀ * γ₂ := by dsimp [γ₂]; group
    have hmat : γ₁.1 = ((u₀.1 : K) * c) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [h1, show (scalarIntGL v₀ u₀ * γ₂).1 = (u₀.1 : K) • γ₂.1 from scalar_gl_mul_eq _ _, hc, smul_smul]
    refine ⟨?_, ?_⟩
    · rw [hmat, Matrix.trace_smul, smul_eq_mul, Matrix.trace_fin_two]; simp; ring
    · rw [Matrix.GeneralLinearGroup.val_det_apply, hmat, Matrix.det_fin_two]; simp
  have hΓ_ns : ¬ ∃ c : K, Γ.1 = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rintro ⟨c, hc⟩
    have h10 := congrFun (congrFun hc 1) 0
    simp [Γ, Γmat] at h10
    exact absurd h10.1 hϖ_ne
  obtain ⟨P₁, hP₁⟩ := gl_conj_companion_local γ₂ hγ₂_ns
  obtain ⟨P₂, hP₂⟩ := gl_conj_companion_local Γ hΓ_ns
  have hγ₂_conj_Γ : (P₁ * P₂⁻¹)⁻¹ * γ₂ * (P₁ * P₂⁻¹) = Γ := by
    have hC_eq : (!![0, -(γ₂.det : K); 1, γ₂.1.trace] : Matrix (Fin 2) (Fin 2) K) =
        !![0, -(Γ.det : K); 1, Γ.1.trace] := by rw [hγ₂_tr, hγ₂_det]
    apply Units.ext; rw [Units.val_mul, Units.val_mul]
    have h1 : P₁.inv * γ₂.1 * P₁.1 = !![0, -(Γ.det : K); 1, Γ.1.trace] := by
      rw [← hC_eq, Matrix.mul_assoc, ← hP₁, ← Matrix.mul_assoc, P₁.inv_val, Matrix.one_mul]
    have h2 : P₂.inv * Γ.1 * P₂.1 = !![0, -(Γ.det : K); 1, Γ.1.trace] := by
      rw [Matrix.mul_assoc, ← hP₂, ← Matrix.mul_assoc, P₂.inv_val, Matrix.one_mul]
    have hinv1 : ((P₁ * P₂⁻¹)⁻¹ : GL (Fin 2) K).1 = P₂.1 * P₁.inv := rfl
    rw [hinv1]
    calc P₂.1 * P₁.inv * γ₂.1 * (P₁.1 * P₂.inv)
        = P₂.1 * (P₁.inv * γ₂.1 * P₁.1) * P₂.inv := by simp only [Matrix.mul_assoc]
      _ = P₂.1 * (P₂.inv * Γ.1 * P₂.1) * P₂.inv := by rw [h1, ← h2]
      _ = (P₂.1 * P₂.inv) * Γ.1 * (P₂.1 * P₂.inv) := by simp only [Matrix.mul_assoc]
      _ = Γ.1 := by simp only [P₂.val_inv, Matrix.one_mul, Matrix.mul_one]
  have hδ_ne' : δ₂.1 ≠ 0 := δ₂.ne_zero
  obtain ⟨hmatch, hsum_Γ⟩ := ell_companion_tree_match D 𝒪 hmax v₀ hram m hm ω u hu hu_ne c₀ hc₀
    b_D πD hb_trd hπD hπ_rel hc₀_res hb_poly y' d hy'_nrd hy'_trd hy'_min hy'_irr
  have hδ_ne'' : 1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀)
      ((New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ)) * y'.1 ≠ 0 := by
    change 1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ (m : ℤ)) * y'.1 ≠ 0
    rw [← hδ₂_val]; exact hδ_ne'
  have hδ₂_eq_δ' : (⟨1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀)
        ((New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ)) * y'.1,
      quatInv _, quat_mul_inv D v₀ hram hδ_ne'',
      quat_inv_mul D v₀ hram hδ_ne''⟩ : (D.atFinPlace v₀)ˣ) = δ₂ :=
    Units.ext hδ₂_val.symm
  rw [hδ₂_eq_δ'] at hmatch
  have hmatch₂ : localGL2TreeOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) γ₂ =
      -localDivTreeOrbitalFn D 𝒪 v₀ (fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd) δ₂ := by
    rw [← localGL2TreeOrbitalFn_conj v₀ m hm ω u hu c₀ (P₁ * P₂⁻¹) γ₂, hγ₂_conj_Γ]
    exact hmatch
  have hsum_γ₂ : Summable fun q : GL (Fin 2) K ⧸ K_tree v₀ ↦
      fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * γ₂ * q.out) :=
    localGL2TreeOrbitalFn_summable_conj v₀ m hm ω u hu c₀ (P₁ * P₂⁻¹) γ₂ (hγ₂_conj_Γ ▸ hsum_Γ)
  have hcent_div (w : Rˣ) (x : (D.atFinPlace v₀)ˣ) :
      localDivTreeOrbitalFn D 𝒪 v₀ (fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd) (scalarDivMap D v₀ w * x) =
        ((ω w)⁻¹ : ℂ) * localDivTreeOrbitalFn D 𝒪 v₀ (fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd) x := by
    rw [localDivTreeOrbitalFn_eq D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd πD hπD,
      localDivTreeOrbitalFn_eq D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd πD hπD]
    have hcomm : πD_u⁻¹ * (scalarDivMap D v₀ w * x) * πD_u = scalarDivMap D v₀ w * (πD_u⁻¹ * x * πD_u) := by
      have hc : πD_u * scalarDivMap D v₀ w = scalarDivMap D v₀ w * πD_u := by
        apply Units.ext; exact (Algebra.commutes _ _).symm
      have hconj_π : πD_u⁻¹ * scalarDivMap D v₀ w = scalarDivMap D v₀ w * πD_u⁻¹ := by
        calc πD_u⁻¹ * scalarDivMap D v₀ w
            = (πD_u⁻¹ * scalarDivMap D v₀ w * πD_u) * πD_u⁻¹ := by group
          _ = πD_u⁻¹ * (scalarDivMap D v₀ w * πD_u) * πD_u⁻¹ := by simp only [mul_assoc]
          _ = πD_u⁻¹ * (πD_u * scalarDivMap D v₀ w) * πD_u⁻¹ := by rw [hc]
          _ = scalarDivMap D v₀ w * πD_u⁻¹ := by group
      calc πD_u⁻¹ * (scalarDivMap D v₀ w * x) * πD_u
          = (πD_u⁻¹ * scalarDivMap D v₀ w) * x * πD_u := by group
        _ = (scalarDivMap D v₀ w * πD_u⁻¹) * x * πD_u := by rw [hconj_π]
        _ = scalarDivMap D v₀ w * (πD_u⁻¹ * x * πD_u) := by group
    rw [hcomm, fDiv_cent, fDiv_cent, mul_add]
  have hcent_gl2 (w : Rˣ) (g : GL (Fin 2) K)
      (hsum_g : Summable fun q : GL (Fin 2) K ⧸ K_tree v₀ ↦ fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * g * q.out)) :
      localGL2TreeOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) (scalarIntGL v₀ w * g) =
        ((ω w)⁻¹ : ℂ) * localGL2TreeOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) g := by
    rw [localGL2TreeOrbitalFn, localGL2TreeOrbitalFn]
    have hterm : ∀ q : GL (Fin 2) K ⧸ K_tree v₀,
        fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * (scalarIntGL v₀ w * g) * q.out) =
          ((ω w)⁻¹ : ℂ) * fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * g * q.out) := fun q ↦ by
      have hcomm : q.out⁻¹ * (scalarIntGL v₀ w * g) * q.out = scalarIntGL v₀ w * (q.out⁻¹ * g * q.out) := by
        calc q.out⁻¹ * (scalarIntGL v₀ w * g) * q.out
            = q.out⁻¹ * (scalarIntGL v₀ w * q.out) * (q.out⁻¹ * g * q.out) := by group
          _ = q.out⁻¹ * (q.out * scalarIntGL v₀ w) * (q.out⁻¹ * g * q.out) := by rw [scalarIntGL_mem_center]
          _ = scalarIntGL v₀ w * (q.out⁻¹ * g * q.out) := by group
      rw [hcomm, fGL2_cent]
    simp_rw [hterm]
    exact hsum_g.tsum_mul_left _
  have hsum_γ₁ : Summable fun q : GL (Fin 2) K ⧸ K_tree v₀ ↦
      fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * γ₁ * q.out) := by
    have h1 : γ₁ = scalarIntGL v₀ u₀ * γ₂ := by dsimp [γ₂]; group
    rw [h1]
    have hterm : (fun q : GL (Fin 2) K ⧸ K_tree v₀ ↦
        fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * (scalarIntGL v₀ u₀ * γ₂) * q.out)) =
        fun q ↦ ((ω u₀)⁻¹ : ℂ) * fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * γ₂ * q.out) := funext fun q ↦ by
      have hcomm : q.out⁻¹ * (scalarIntGL v₀ u₀ * γ₂) * q.out = scalarIntGL v₀ u₀ * (q.out⁻¹ * γ₂ * q.out) := by
        calc q.out⁻¹ * (scalarIntGL v₀ u₀ * γ₂) * q.out
            = q.out⁻¹ * (scalarIntGL v₀ u₀ * q.out) * (q.out⁻¹ * γ₂ * q.out) := by group
          _ = q.out⁻¹ * (q.out * scalarIntGL v₀ u₀) * (q.out⁻¹ * γ₂ * q.out) := by rw [scalarIntGL_mem_center]
          _ = scalarIntGL v₀ u₀ * (q.out⁻¹ * γ₂ * q.out) := by group
      rw [hcomm, fGL2_cent]
    rw [hterm]
    exact hsum_γ₂.mul_left _
  have hγ₁_eq : localGL2TreeOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) γ₁ =
      -localDivTreeOrbitalFn D 𝒪 v₀ (fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd) δ₁.1 := by
    have hg : γ₁ = scalarIntGL v₀ u₀ * γ₂ := by dsimp [γ₂]; group
    have hd' : δ₁.1 = scalarDivMap D v₀ u₀ * δ₂ := by dsimp [δ₂]; group
    rw [hg, hd', hcent_gl2 u₀ γ₂ hsum_γ₂, hcent_div u₀ δ₂, hmatch₂]; ring
  have hγ_eq : γ = scalarIntGL v₀ z * γ₁ := by dsimp [γ₁]; group
  rw [hγ_eq, hδ_eq, hcent_gl2 z γ₁ hsum_γ₁, hcent_div z δ₁.1, hγ₁_eq]; ring

end OrbitalMatching

end Lib.HilbertGalois.LDM
