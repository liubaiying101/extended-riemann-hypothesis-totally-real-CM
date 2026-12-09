module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP16
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP30
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP04
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP13
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP14
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP18
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP24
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
lemma ell_match_depthM_not_in_H (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) [Fintype (New.ResField v₀)]
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (c₀ : New.ResField v₀)
    (b_D πD : maxLocalOrder D v₀ hram)
    (hb_trd : quatTrd b_D.1 = 1)
    (hπD : Valued.v (quatNrd πD.1) = WithZero.exp (-1 : ℤ))
    (γ : GL (Fin 2) (New.LocField v₀)) (δ : (D.atFinPlace v₀)ˣ)
    (htr : quatTrd δ.val = (γ : Matrix (Fin 2) (Fin 2) (New.LocField v₀)).trace)
    (hnrd : quatNrd δ.val = (γ.det : New.LocField v₀))
    (hδ_in : δ ∉ H_Div D 𝒪 v₀ m) :
    localGL2TreeOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) γ =
      -localDivTreeOrbitalFn D 𝒪 v₀ (fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd) δ := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  have hπ_ne : πD.1 ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (hπD.symm.trans (by simp [h0]))
  let πD_u : (D.atFinPlace v₀)ˣ :=
    ⟨πD.1, quatInv πD.1, quat_mul_inv D v₀ hram hπ_ne, quat_inv_mul D v₀ hram hπ_ne⟩
  have hπ_notin : πD_u⁻¹ * δ * πD_u ∉ H_Div D 𝒪 v₀ m := by
    intro hmem
    obtain ⟨z, k, hzk⟩ := (H_Div_mem_iff D 𝒪 v₀ m).mp hmem
    obtain ⟨y, hy_loc, hy_eq⟩ := k.2.2
    have h_loc := localOrder_eq_maxLocalOrder D 𝒪 hmax v₀ hram
    have hy_max : y ∈ maxLocalOrder D v₀ hram := h_loc ▸ hy_loc
    let y' : D.atFinPlace v₀ := πD_u.1 * y * (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1
    have hpn : Valued.v (quatNrd πD_u.1) * Valued.v (quatNrd (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1) = 1 := by
      rw [← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one]
    have hy'_mem : y' ∈ maxLocalOrder D v₀ hram := by
      change Valued.v (quatNrd y') ≤ 1
      dsimp [y']
      rw [map_mul, map_mul, map_mul, map_mul, mul_right_comm _ (Valued.v (quatNrd y)), hpn, one_mul]
      exact hy_max
    have hk_val : k.1.1 = 1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ (m : ℤ)) * y := by
      have h1 := eq_add_of_sub_eq' hy_eq
      rwa [show (m - 1) + 1 = m by omega, ← zpow_natCast] at h1
    have hcomm_π : πD_u.1 * algebraMap K (D.atFinPlace v₀) (ϖ ^ m) =
        algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * πD_u.1 := (Algebra.commutes _ _).symm
    have hk'_cong : πD_u * k.1 * πD_u⁻¹ ∈ divCongruence D 𝒪 v₀ (m - 1) := by
      have hk'_nrd : Valued.v (quatNrd (πD_u * k.1 * πD_u⁻¹).1) = 1 := by
        have hk1 : Valued.v (quatNrd k.1.1) = 1 :=
          (divOrderUnits_mem_iff_maxLocalOrder D 𝒪 hmax v₀ hram k.1).mp k.2.1
        rw [Units.val_mul, Units.val_mul, map_mul, map_mul, map_mul, map_mul, hk1, mul_one, hpn]
      refine ⟨(divOrderUnits_mem_iff_maxLocalOrder D 𝒪 hmax v₀ hram _).mpr hk'_nrd,
        y', h_loc.symm ▸ hy'_mem, ?_⟩
      change πD_u.1 * k.1.1 * (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 - 1 =
        algebraMap K (D.atFinPlace v₀) ((New.uniformizer v₀ : K) ^ ((m - 1) + 1)) * y'
      have hval_inv : πD_u.1 * (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hk_val, show (m - 1) + 1 = m by omega, zpow_natCast]
      calc πD_u.1 * (1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * y) * (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 - 1
          = (πD_u.1 * (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 - 1) +
              πD_u.1 * algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * y * (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 := by
              noncomm_ring
        _ = algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * (πD_u.1 * y * (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1) := by
              rw [hval_inv, sub_self, zero_add, hcomm_π]; noncomm_ring
    have hcomm_z : πD_u * scalarDivMap D v₀ z = scalarDivMap D v₀ z * πD_u := by
      apply Units.ext; exact (Algebra.commutes _ _).symm
    have hδ_eq : δ = scalarDivMap D v₀ z * (πD_u * k.1 * πD_u⁻¹) := by
      calc δ = πD_u * (πD_u⁻¹ * δ * πD_u) * πD_u⁻¹ := by group
        _ = πD_u * (scalarDivMap D v₀ z * k.1) * πD_u⁻¹ := by rw [hzk]
        _ = (πD_u * scalarDivMap D v₀ z) * k.1 * πD_u⁻¹ := by group
        _ = (scalarDivMap D v₀ z * πD_u) * k.1 * πD_u⁻¹ := by rw [hcomm_z]
        _ = scalarDivMap D v₀ z * (πD_u * k.1 * πD_u⁻¹) := by group
    exact hδ_in (hδ_eq ▸ (H_Div D 𝒪 v₀ m).mul_mem (Subgroup.mem_sup_left ⟨z, rfl⟩)
      (Subgroup.mem_sup_right hk'_cong))
  have hdiv0 : localDivTreeOrbitalFn D 𝒪 v₀ (fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd) δ = 0 := by
    rw [localDivTreeOrbitalFn_eq D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd πD hπD δ]
    rw [show fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd δ = 0 from by rw [fDiv, dite_eq_right hδ_in],
      show fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd (πD_u⁻¹ * δ * πD_u) = 0 from by
        rw [fDiv, dite_eq_right hπ_notin], add_zero]
  have hgl0 : ∀ q : GL (Fin 2) K ⧸ K_tree v₀,
      fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * γ * q.out) = 0 := by
    intro q
    have hnotin : q.out⁻¹ * γ * q.out ∉ H_GL2 v₀ m := by
      intro hmem
      obtain ⟨z, k, hzk⟩ := (mem_H_GL2_iff v₀ m _).mp hmem
      let δ' : (D.atFinPlace v₀)ˣ := (scalarDivMap D v₀ z)⁻¹ * δ
      have hδ'_trd : quatTrd δ'.1 = k.1.1.trace := by
        have h1 : δ'.1 = algebraMap K (D.atFinPlace v₀) (z⁻¹.1 : K) * δ.1 := rfl
        have h2 : k.1.1 = (z⁻¹.1 : K) • (q.out⁻¹ * γ * q.out).1 := by
          have hk_eq : k.1 = (scalarIntGL v₀ z)⁻¹ * (q.out⁻¹ * γ * q.out) := by rw [hzk]; group
          rw [hk_eq, ← map_inv]; exact scalar_gl_mul_eq _ _
        rw [h1, quatNrd_sub_algebraMap_mul, htr, h2, Matrix.trace_smul, smul_eq_mul]
        have hqtr : (q.out⁻¹ * γ * q.out).1.trace = γ.1.trace := by
          have hi : (q.out⁻¹ : GL (Fin 2) K).1 = q.out.inv := rfl
          rw [Units.val_mul, Units.val_mul, hi, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
            q.out.val_inv, Matrix.one_mul]
        rw [hqtr]
      have hδ'_nrd : quatNrd δ'.1 = (k.1.det : K) := by
        have h1 : δ'.1 = algebraMap K (D.atFinPlace v₀) (z⁻¹.1 : K) * δ.1 := rfl
        have hdetz : (((scalarIntGL v₀ z)⁻¹).det : K) = (z⁻¹.1 : K) ^ 2 := by
          rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
          change (z⁻¹.1 : K) * (z⁻¹.1 : K) - 0 * 0 = _; ring
        have hk_eq : k.1 = (scalarIntGL v₀ z)⁻¹ * (q.out⁻¹ * γ * q.out) := by rw [hzk]; group
        have hqdet : ((q.out⁻¹ * γ * q.out).det : K) = (γ.det : K) := by
          simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
          rw [mul_right_comm, inv_mul_cancel₀ q.out.det.ne_zero, one_mul]
        rw [h1, map_mul, quatNrd_algebraMap, hnrd, hk_eq, map_mul, Units.val_mul, hdetz, hqdet]
      have hk_nrd1 : Valued.v (quatNrd δ'.1) = 1 := by
        rw [hδ'_nrd]; exact ((mem_localIntGL_iff_det v₀ k.1).mp k.2.1).2
      have hδ'_unit : δ' ∈ divOrderUnits D 𝒪 v₀ :=
        (divOrderUnits_mem_iff_maxLocalOrder D 𝒪 hmax v₀ hram δ').mpr hk_nrd1
      have hsub_nrd : quatNrd (δ'.1 - 1) = (k.1.1 - 1).det := by
        rw [show (1 : D.atFinPlace v₀) = algebraMap K (D.atFinPlace v₀) 1 from (map_one _).symm,
          quatNrd_sub_algebraMap, hδ'_trd, hδ'_nrd, Matrix.GeneralLinearGroup.val_det_apply,
          Matrix.det_fin_two, Matrix.det_fin_two]
        simp [Matrix.trace_fin_two]; ring
      let Y := congrShiftMat v₀ m hm k
      have hk_shift : k.1.1 - 1 = ϖ ^ (m : ℤ) • Y.map (algebraMap R K) := by
        refine Matrix.ext fun i j ↦ ?_
        change k.1.1 i j - (1 : Matrix (Fin 2) (Fin 2) K) i j = ϖ ^ (m : ℤ) * ((Y i j : R) : K)
        dsimp [Y, congrShiftMat]
        rw [zpow_natCast, mul_div_cancel₀ _ (pow_ne_zero m hϖ_ne)]
      have hdet_sub : (k.1.1 - 1).det = (ϖ ^ (m : ℤ)) ^ 2 * (Y.det : K) := by
        rw [hk_shift, Matrix.det_smul, Fintype.card_fin, ← RingHom.mapMatrix_apply,
          ← RingHom.map_det (algebraMap R K) Y,
          show algebraMap R K Y.det = (Y.det : K) from rfl]
      let y' : D.atFinPlace v₀ := algebraMap K (D.atFinPlace v₀) (ϖ ^ (-(m : ℤ))) * (δ'.1 - 1)
      have hy'_mem : y' ∈ maxLocalOrder D v₀ hram := by
        change Valued.v (quatNrd y') ≤ 1
        dsimp [y']
        rw [map_mul, quatNrd_algebraMap, map_mul, map_pow, v_varpi_zpow, neg_neg, hsub_nrd, hdet_sub,
          map_mul, map_pow, v_varpi_zpow, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, nsmul_eq_mul,
          nsmul_eq_mul, ← mul_assoc, ← WithZero.exp_add,
          show ((2 : ℕ) : ℤ) * (m : ℤ) + ((2 : ℕ) : ℤ) * -(m : ℤ) = 0 by ring,
          WithZero.exp_zero, one_mul]
        exact New.mem_LocInt.mp Y.det.2
      have hδ'_cong : δ' ∈ divCongruence D 𝒪 v₀ (m - 1) := by
        refine ⟨hδ'_unit, y', (localOrder_eq_maxLocalOrder D 𝒪 hmax v₀ hram) ▸ hy'_mem, ?_⟩
        rw [show (m - 1) + 1 = m by omega, ← zpow_natCast]
        change δ'.1 - 1 = algebraMap K (D.atFinPlace v₀) (ϖ ^ (m : ℤ)) * y'
        dsimp [y']
        rw [← mul_assoc, ← (algebraMap K (D.atFinPlace v₀)).map_mul,
          ← zpow_add₀ hϖ_ne, add_neg_cancel, zpow_zero, map_one, one_mul]
      have hδ_in_H : δ ∈ H_Div D 𝒪 v₀ m := by
        have heq : δ = scalarDivMap D v₀ z * δ' := by dsimp [δ']; group
        rw [heq]
        exact (H_Div D 𝒪 v₀ m).mul_mem (Subgroup.mem_sup_left ⟨z, rfl⟩) (Subgroup.mem_sup_right hδ'_cong)
      exact hδ_in hδ_in_H
    rw [fGL2, dite_eq_right hnotin]
  rw [localGL2TreeOrbitalFn, hdiv0, neg_zero]
  simp only [hgl0, tsum_zero]

omit [IsTotallyReal F] in
lemma ell_match_depthM (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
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
    (hnrd : quatNrd δ.val = (γ.det : New.LocField v₀)) :
    localGL2TreeOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) γ =
      -localDivTreeOrbitalFn D 𝒪 v₀ (fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd) δ := by
  by_cases hδ_in : δ ∈ H_Div D 𝒪 v₀ m
  · exact ell_match_depthM_in_H D 𝒪 hmax v₀ hram m hm ω u hu hu_ne c₀ hc₀ c₀_int hc₀_res
      b_D πD hb_trd hb_poly hπD hπ_rel γ δ hell htr hnrd hδ_in
  · exact ell_match_depthM_not_in_H D 𝒪 hmax v₀ hram m hm ω u hu c₀ b_D πD hb_trd hπD γ δ htr hnrd hδ_in

end OrbitalMatching

theorem exists_localSupercuspidalPair_depthM_universal (v₀ : New.FinPlace F)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m_ω : ℕ) (hm_pos : 1 ≤ m_ω)
    (hω_nontriv : ∃ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-(m_ω : ℤ)) ∧ ω u ≠ 1)
    (hω_triv : ∀ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-((m_ω + 1 : ℕ) : ℤ)) → ω u = 1) :
    ∃ (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ),
      ∀ (D : QuatAlg F) (𝒪 : D.QuatOrder), D.IsMaximalOrder 𝒪 → ¬ D.IsSplitAtFinPlace v₀ →
        ∃ f_Div : (D.atFinPlace v₀)ˣ → ℂ,
          IsLocalSupercuspidalPair D 𝒪 v₀ ω m_ω c_idemp f_GL2 f_Div := by
  have _ := ‹NumberField.IsTotallyReal F›
  let _ : Fintype (New.ResField v₀) := Fintype.ofFinite _
  obtain ⟨u, hu, hu_ne⟩ := exists_addChar_of_omega v₀ ω m_ω hm_pos hω_nontriv hω_triv
  obtain ⟨c₀, hc₀, _, _⟩ := exists_c0_irred_quad v₀
  obtain ⟨c₀_int, hc₀_res⟩ := IsLocalRing.residue_surjective c₀
  obtain ⟨c_idemp, hc_ne, hidemp⟩ := fGL2_idemp v₀ m_ω hm_pos ω u hu hu_ne c₀ hc₀
  refine ⟨c_idemp, fGL2 v₀ m_ω hm_pos ω u hu c₀, fun D 𝒪 hmax hram ↦ ?_⟩
  obtain ⟨b_D, πD, hb_trd, _, hb_poly, hπD, hπ_rel⟩ := exists_bD_lift D v₀ hram hc₀ c₀_int hc₀_res
  refine ⟨fDiv D 𝒪 hmax v₀ hram m_ω hm_pos ω u hu b_D hb_trd,
    { c_ne_zero := hc_ne
      eval_one_ne_zero := (fGL2_eval_one v₀ m_ω hm_pos ω u hu c₀ hc₀).symm ▸ one_ne_zero
      supp_gl2 := fun g hg ↦ by
        by_contra hnot
        exact hg (by rw [fGL2, dite_eq_right (fun hmem ↦ hnot (H_GL2_le_localIntGL v₀ m_ω hmem))])
      biinv_gl2 := fun _ hk g ↦ fGL2_biinv v₀ m_ω hm_pos ω u hu c₀ hk g
      conj_gl2 := fun _ hk g ↦ fGL2_conj v₀ m_ω hm_pos ω u hu c₀ hk g
      cent_gl2 := fun z g ↦ fGL2_cent v₀ m_ω hm_pos ω u hu c₀ z g
      idemp_gl2 := hidemp
      supp_div := fDiv_supp D 𝒪 hmax v₀ hram m_ω hm_pos ω u hu b_D hb_trd
      biinv_div := fun _ hk x ↦ fDiv_biinv D 𝒪 hmax v₀ hram m_ω hm_pos ω u hu b_D hb_trd hk x
      conj_div := fun _ hk x ↦ fDiv_conj D 𝒪 hmax v₀ hram m_ω hm_pos ω u hu b_D hb_trd hk x
      cent_div := fDiv_cent D 𝒪 hmax v₀ hram m_ω hm_pos ω u hu b_D hb_trd
      split_vanish := split_vanish_depthM v₀ m_ω hm_pos ω u hu hu_ne c₀ hc₀
      ell_match := ell_match_depthM D 𝒪 hmax v₀ hram m_ω hm_pos ω u hu hu_ne c₀ hc₀ c₀_int hc₀_res
        b_D πD hb_trd hb_poly hπD hπ_rel }⟩

theorem exists_localSupercuspidalPair_depthM (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (hmax : D.IsMaximalOrder 𝒪) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m_ω : ℕ) (hm_pos : 1 ≤ m_ω)
    (hω_nontriv : ∃ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-(m_ω : ℤ)) ∧ ω u ≠ 1)
    (hω_triv : ∀ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-((m_ω + 1 : ℕ) : ℤ)) → ω u = 1) :
    ∃ (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D.atFinPlace v₀)ˣ → ℂ),
      IsLocalSupercuspidalPair D 𝒪 v₀ ω m_ω c_idemp f_GL2 f_Div := by
  obtain ⟨c_idemp, f_GL2, hall⟩ :=
    exists_localSupercuspidalPair_depthM_universal v₀ ω m_ω hm_pos hω_nontriv hω_triv
  obtain ⟨f_Div, hpair⟩ := hall D 𝒪 hmax hram
  exact ⟨c_idemp, f_GL2, f_Div, hpair⟩

end Lib.HilbertGalois.LDM
