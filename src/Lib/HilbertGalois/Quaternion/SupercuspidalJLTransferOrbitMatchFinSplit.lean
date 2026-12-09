module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferEmbed
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinSplitAway
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfold
import Lib.HilbertGalois.Quaternion.MaximalOrders
import Lib.HilbertGalois.Quaternion.QuatOrbitalFiber
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchConj
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinGL
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinScalar
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinSplitBase
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinSplitDiag
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinSplitFieldBase

/-!
# Split non-elliptic local centralizer quotient finiteness (`finGL_LU_split`)

Combines `exists_split_quat_alg_elt`, `pow_awayEmb_in_compact_sub`,
and `finite_split_torus_quot_of_two_vecs` to prove `finGL_LU_split`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Split non-elliptic local centralizer quotient finiteness (`¬ IsEllipticAtPlace`). -/
theorem finGL_LU_split (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (K_away : Subgroup (quatAwaySubgroup D v₀))
    (hK_open : IsOpen (K_away : Set (quatAwaySubgroup D v₀)))
    {δ : D.Carrierˣ} (hnc : δ ∉ D.centerUnits) (hnell : ¬ IsEllipticAtPlace D v₀ δ)
    (g₁ : quatAwaySubgroup D v₀) (g : GL (Fin 2) (New.LocField v₀)) :
    Finite (glCent D v₀ φ_v₀ δ ⧸
      (sjlLocImage (locEmbGL D v₀ φ_v₀) (glCent D v₀ φ_v₀ δ)
          (sjlStab (awayEmb D v₀) K_away (elemCentralizer δ) g₁) ⊔
        sjlU (glCent D v₀ φ_v₀ δ) (New.localIntGL (Fin 2) v₀) g)) := by
  let γ := locEmbGL D v₀ φ_v₀ δ
  let T_loc := glCent D v₀ φ_v₀ δ
  let U := sjlU T_loc (New.localIntGL (Fin 2) v₀) g
  let L_loc := sjlLocImage (locEmbGL D v₀ φ_v₀) T_loc (sjlStab (awayEmb D v₀) K_away (elemCentralizer δ) g₁)
  have hU_open : IsOpen (U : Set T_loc) := (sjlU_localIntGL_open_compact v₀ γ g).1
  obtain ⟨r₁, r₂, u, c, d, hr12, htr_δ, hnrd_δ, hu_cent, hu_lin, hv_ne, hu_away⟩ :=
    exists_split_quat_alg_elt D hdef v₀ hnc hnell
  obtain ⟨htr_γ, hnrd_γ⟩ := locEmbGL_trace_det D v₀ φ_v₀ δ
  have htr : Matrix.trace γ.val = r₁ + r₂ := htr_γ.trans htr_δ
  have hnrd : (γ.det : New.LocField v₀) = r₁ * r₂ := hnrd_γ.trans hnrd_δ
  obtain ⟨𝒪_d⟩ := D.exists_order
  obtain ⟨a, ha_away, ha_v₀⟩ := exists_v0_power_scalar v₀
  have hca_n : ∃ n_a : ℕ, 0 < n_a ∧
      awayEmb D v₀ (D.centerUnitsHom a ^ n_a) ∈ K_away.map (MulAut.conj g₁).toMonoidHom := by
    refine pow_awayEmb_in_compact_sub D 𝒪_d v₀ (D.centerUnitsHom a) (fun w hw ↦ ?_) K_away hK_open g₁
    have ha_nrd : D.nrd (D.centerUnitsHom a).1 = (a : F) ^ 2 := by
      simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, Algebra.algebraMap_eq_smul_one, sq]
    have ha_trd : D.trd (D.centerUnitsHom a).1 = 2 * (a : F) := by
      simp [QuatAlg.centerUnitsHom, QuatAlg.trd, quatTrd, Algebra.algebraMap_eq_smul_one,
        smul_eq_mul, mul_comm]
    rw [ha_nrd, ha_trd, map_pow, map_pow, ha_away w hw, one_pow]
    refine ⟨rfl, ?_⟩
    rw [map_mul, map_ofNat]
    have h2a := ((2 : New.LocInt w) * ⟨_, New.mem_LocInt.mpr (ha_away w hw).le⟩).2
    norm_cast at h2a
  obtain ⟨n_a, hn_a_pos, hca_conj⟩ := hca_n
  let an : Fˣ := a ^ n_a
  have han_stab : D.centerUnitsHom an ∈ sjlStab (awayEmb D v₀) K_away (elemCentralizer δ) g₁ := by
    refine (mem_sjlStab_iff (awayEmb D v₀) K_away (elemCentralizer δ) g₁ _).mpr ⟨?_, ?_⟩
    · exact (quat_center_comm D ⟨an, rfl⟩ δ).symm
    · obtain ⟨k, hk, hka⟩ := hca_conj
      rw [show awayEmb D v₀ (D.centerUnitsHom an) = awayEmb D v₀ (D.centerUnitsHom a ^ n_a) by
        rw [map_pow], ← hka]
      simpa [mul_assoc] using hk
  let z₀ : T_loc := ⟨locEmbGL D v₀ φ_v₀ (D.centerUnitsHom an),
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy, ← map_mul, quat_center_comm D ⟨an, rfl⟩ δ, map_mul]⟩
  have hz₀_L : z₀ ∈ L_loc := ⟨D.centerUnitsHom an, han_stab, rfl⟩
  let can : (New.LocField v₀)ˣ := Units.map (algebraMap F (New.LocField v₀)).toMonoidHom an
  have hz₀_sc : z₀.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) can := Units.ext <| by
    change (φ_v₀ (D.evalAt v₀ (D.diagEmb (D.centerUnitsHom an))).1) = _
    have han_eq : ((D.centerUnitsHom an : D.Carrierˣ) : D.Carrier) = (an : F) • (1 : D.Carrier) :=
      Algebra.algebraMap_eq_smul_one (an : F)
    have hre : (D.centerUnitsHom an : D.Carrierˣ).val.re = (an : F) := by simp [han_eq]
    have himI : (D.centerUnitsHom an : D.Carrierˣ).val.imI = 0 := by simp [han_eq]
    have himJ : (D.centerUnitsHom an : D.Carrierˣ).val.imJ = 0 := by simp [han_eq]
    have himK : (D.centerUnitsHom an : D.Carrierˣ).val.imK = 0 := by simp [han_eq]
    rw [evalAt_diagEmb_sjl]
    have h_alg : (quatMap (algebraMap F (New.LocField v₀)) (D.centerUnitsHom an).1) =
        algebraMap (New.LocField v₀) (D.atFinPlace v₀) (can : New.LocField v₀) := by
      ext <;> simp [quatMap, can, hre, himI, himJ, himK]
    rw [h_alg, φ_v₀.commutes, Matrix.algebraMap_eq_diagonal]; rfl
  have hcan_v : Valued.v (can : New.LocField v₀) ≠ 1 := by
    have hlt : Valued.v (can : New.LocField v₀) < 1 := by
      change Valued.v (algebraMap F (New.LocField v₀) ((a : F) ^ n_a)) < 1
      rw [map_pow, map_pow]; exact pow_lt_one₀ zero_le ha_v₀ hn_a_pos.ne'
    exact hlt.ne
  obtain ⟨n_u, hn_u_pos, hu_conj⟩ := pow_awayEmb_in_compact_sub D 𝒪_d v₀ u hu_away K_away hK_open g₁
  have hun_stab : u ^ n_u ∈ sjlStab (awayEmb D v₀) K_away (elemCentralizer δ) g₁ := by
    refine (mem_sjlStab_iff (awayEmb D v₀) K_away (elemCentralizer δ) g₁ _).mpr ⟨?_, ?_⟩
    · exact Subgroup.pow_mem (elemCentralizer δ) hu_cent n_u
    · obtain ⟨k, hk, hka⟩ := hu_conj; rw [← hka]; simpa [mul_assoc] using hk
  let tu : T_loc := ⟨locEmbGL D v₀ φ_v₀ (u ^ n_u),
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy, ← map_mul, ← map_mul,
        Subgroup.pow_mem (elemCentralizer δ) hu_cent n_u]⟩
  have htu_L : tu ∈ L_loc := ⟨u ^ n_u, hun_stab, rfl⟩
  let u_loc : T_loc := ⟨locEmbGL D v₀ φ_v₀ u,
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy, ← map_mul, ← map_mul, hu_cent]⟩
  have hu_loc_lin : u_loc.1.val =
      algebraMap F (New.LocField v₀) c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) +
      algebraMap F (New.LocField v₀) d • γ.val := by
    change φ_v₀ (D.evalAt v₀ (D.diagEmb u)).1 = _
    rw [evalAt_diagEmb_sjl]
    have hqm : quatMap (algebraMap F (New.LocField v₀)) u.1 =
        algebraMap F (New.LocField v₀) c • (1 : D.atFinPlace v₀) +
        algebraMap F (New.LocField v₀) d • (quatMap (algebraMap F (New.LocField v₀)) δ.1) := by
      rw [hu_lin]
      exact QuaternionAlgebra.ext (by simp [quatMap, Algebra.smul_def, map_mul])
        (by simp [quatMap, Algebra.smul_def, map_mul])
        (by simp [quatMap, Algebra.smul_def, map_mul])
        (by simp [quatMap, Algebra.smul_def, map_mul])
    rw [hqm, map_add, map_smul, map_smul, map_one]; rfl
  have htu_eq : tu = u_loc ^ n_u := Subtype.ext (map_pow (locEmbGL D v₀ φ_v₀) u n_u)
  have htu_pow_ne : ∃ a_u b_u : New.LocField v₀,
      tu.1.val = a_u • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) + b_u • γ.val ∧
      Valued.v (a_u + b_u * r₁) ≠ Valued.v (a_u + b_u * r₂) := by
    have hγ_sq : γ.val * γ.val =
        (r₁ + r₂) • γ.val - (r₁ * r₂) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) := by
      rw [← htr, ← hnrd, show (γ.det : New.LocField v₀) = γ.val.det from rfl, mat_sq_eq]
    have hpow_lin (x y : New.LocField v₀) : ∀ k : ℕ, ∃ xk yk : New.LocField v₀,
        (x • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) + y • γ.val) ^ k = xk • 1 + yk • γ.val ∧
        xk + yk * r₁ = (x + y * r₁) ^ k ∧ xk + yk * r₂ = (x + y * r₂) ^ k := by
      intro k
      induction k with
      | zero => exact ⟨1, 0, by simp, by simp, by simp⟩
      | succ k ih =>
        obtain ⟨xk, yk, hM, hr1k, hr2k⟩ := ih
        refine ⟨xk * x - yk * y * (r₁ * r₂), xk * y + yk * x + yk * y * (r₁ + r₂), ?_, ?_, ?_⟩
        · rw [pow_succ, hM, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
            smul_mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one, one_mul, hγ_sq, smul_sub,
            smul_smul, smul_smul]
          simp only [sub_smul, add_smul, mul_smul]; abel
        · calc (xk * x - yk * y * (r₁ * r₂)) + (xk * y + yk * x + yk * y * (r₁ + r₂)) * r₁
              = (xk + yk * r₁) * (x + y * r₁) := by ring
            _ = (x + y * r₁) ^ (k + 1) := by rw [hr1k, pow_succ]
        · calc (xk * x - yk * y * (r₁ * r₂)) + (xk * y + yk * x + yk * y * (r₁ + r₂)) * r₂
              = (xk + yk * r₂) * (x + y * r₂) := by ring
            _ = (x + y * r₂) ^ (k + 1) := by rw [hr2k, pow_succ]
    obtain ⟨xk, yk, hM_pow, hr1k, hr2k⟩ := hpow_lin (algebraMap F (New.LocField v₀) c)
      (algebraMap F (New.LocField v₀) d) n_u
    have htu_val : tu.1.val = xk • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) + yk • γ.val := by
      calc tu.1.val = (u_loc ^ n_u).1.val := by rw [htu_eq]
        _ = (u_loc.1.val) ^ n_u := by simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
        _ = xk • 1 + yk • γ.val := by rw [hu_loc_lin, hM_pow]
    refine ⟨xk, yk, htu_val, fun h_eq ↦ hv_ne ?_⟩
    rw [hr1k, hr2k, map_pow, map_pow] at h_eq
    exact withZero_pow_inj hn_u_pos h_eq
  obtain ⟨a_u, b_u, htu_lin, htu_v⟩ := htu_pow_ne
  exact finite_split_torus_quot_of_two_vecs v₀ hr12 htr hnrd L_loc U hU_open
    ⟨z₀, hz₀_L, can, hz₀_sc, hcan_v⟩ ⟨tu, htu_L, a_u, b_u, htu_lin, htu_v⟩

end Lib.HilbertGalois.SJL
