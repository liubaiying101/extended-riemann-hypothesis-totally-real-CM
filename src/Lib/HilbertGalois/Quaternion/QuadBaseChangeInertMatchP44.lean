module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP02
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP21
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP27
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP43
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP10
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP23
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP42
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityEllipticW

lemma ell_e2_TO_eval {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (m s₀ : ℕ) (γ : GL (Fin 2) (New.LocField w)) (δ g₀ : GL (Fin 2) (New.LocField (w.below F)))
    (p₀ q₀ a₀ b₀ : New.LocField (w.below F))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (hirred_pq : ¬ ∃ α : New.LocField (w.below F), α ^ 2 - p₀ * α + q₀ = 0)
    (hx₀ : (⟨a₀, b₀⟩ : EllAlg p₀ q₀) ≠ 0)
    (hg₀ : g₀⁻¹ * δ * g₀ = ellToMatGL hirred_pq ⟨a₀, b₀⟩ hx₀)
    (hq₀ : Valued.v q₀ = WithZero.exp (-1)) (hp₀ : Valued.v p₀ ≤ WithZero.exp (-1))
    (ha₀_le : Valued.v a₀ ≤ WithZero.exp (-(m : ℤ)))
    (hb₀_v : Valued.v b₀ = WithZero.exp (-((m + s₀ : ℕ) : ℤ)))
    (hδ'_nm : Valued.v (ellNm (⟨a₀, b₀⟩ : EllAlg p₀ q₀)) = WithZero.exp (-((2 * m : ℕ) : ℤ))) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCent σ_loc γ
    Summable (fun q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) ↦
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) ∧
    (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) =
      if m % 2 = 1 then ∑ r ∈ Finset.range (m / 2 + 1), ((w.below F).q : ℂ) ^ (2 * r)
      else ∑ r ∈ Finset.range (m / 2 + 1), ((w.below F).q : ℂ) ^ (2 * r) +
        ∑ r ∈ Finset.Ico (m + 1) (m + s₀ + 1), ((w.below F).q : ℂ) ^ r := by
  intro σ_loc K_w Z_γ
  have _ := ha₀_le
  let v := w.below F
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let ι_GL : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hιq₀ : Valued.v (ι q₀) = WithZero.exp (-1) := by
    rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  have hιp₀ : Valued.v (ι p₀) ≤ WithZero.exp (-1) := by
    rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  obtain ⟨hirred_w, hnorm_w⟩ := ell_e2_irred_norm_w hd h2 hσ hwσ hinert hq₀ hp₀
  let δ' := g₀⁻¹ * δ * g₀
  let γ' := (ι_GL g₀)⁻¹ * γ * ι_GL g₀
  have hσ_g₀ : σ_loc (ι_GL g₀) = ι_GL g₀ := by
    apply Units.ext; exact Matrix.ext fun i j ↦ locSigma_comp_locIncl F hwσ (g₀.1 i j)
  have hnorm' : ι_GL δ' = γ' * σ_loc γ' := by
    have hσγ' : σ_loc γ' = (ι_GL g₀)⁻¹ * σ_loc γ * ι_GL g₀ := by
      dsimp only [γ']; rw [map_mul, map_mul, map_inv, hσ_g₀]
    dsimp only [δ', σ_loc]
    rw [map_mul, map_mul, map_inv, hnorm, hσγ']
    dsimp only [γ', σ_loc]; group
  have hreg' : (δ' : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠
      4 * (δ'.det : New.LocField v) := by
    have htr' : (δ' : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace =
        (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace := by
      dsimp only [δ']
      rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm ((g₀⁻¹).1 * δ.1) g₀.1,
        ← Matrix.mul_assoc, show g₀.1 * (g₀⁻¹).1 = 1 from congrArg Units.val (mul_inv_cancel g₀),
        Matrix.one_mul]
    have hdet' : (δ'.det : New.LocField v) = (δ.det : New.LocField v) := by
      congr 1; dsimp only [δ']
      rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
    rwa [htr', hdet']
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hb₀_v; exact WithZero.exp_ne_zero hb₀_v.symm
  have hιb₀_ne : ι b₀ ≠ 0 := (map_ne_zero ι).mpr hb₀_ne
  have hx₀_w : (⟨ι a₀, ι b₀⟩ : EllAlg (ι p₀) (ι q₀)) ≠ 0 :=
    fun h0 ↦ hιb₀_ne (congrArg EllAlg.im h0)
  have hιδ'_eq : ι_GL δ' = ellToMatGL hirred_w ⟨ι a₀, ι b₀⟩ hx₀_w := by
    rw [show δ' = ellToMatGL hirred_pq ⟨a₀, b₀⟩ hx₀ from hg₀]
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [ι_GL, ellToMatGL, ellToMat, ι]
  have h_inv_σ : ∀ x : GL (Fin 2) (New.LocField w), σ_loc (σ_loc x) = x := fun x ↦ by
    apply Units.ext; exact Matrix.ext fun i j ↦ locSigma_involutive F hσ hwσ (x.1 i j)
  have hcomm_γ' : γ' * ι_GL δ' = ι_GL δ' * γ' := by
    have h1 : σ_loc (γ' * σ_loc γ') = σ_loc γ' * γ' := by rw [map_mul, h_inv_σ]
    have hσδ' : σ_loc (ι_GL δ') = ι_GL δ' := by
      apply Units.ext; exact Matrix.ext fun i j ↦ locSigma_comp_locIncl F hwσ (δ'.1 i j)
    rw [← hnorm', hσδ'] at h1
    calc γ' * ι_GL δ' = γ' * (σ_loc γ' * γ') := by rw [← h1]
      _ = (γ' * σ_loc γ') * γ' := (mul_assoc _ _ _).symm
      _ = ι_GL δ' * γ' := by rw [← hnorm']
  let Z_w := ellCentSubgroup hirred_w
  let U_w := Z_w ⊓ K_w
  have hγ'_mem_Zw : γ' ∈ Z_w := by
    dsimp only [Z_w]
    rw [← ell_centralizer_of_im_ne_zero hirred_w (ι a₀) (ι b₀) hιb₀_ne hx₀_w,
      Subgroup.mem_centralizer_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
    rw [hιδ'_eq] at hcomm_γ'
    exact hcomm_γ'.symm
  obtain ⟨y_γ, hy_γ, hγ'_eq⟩ := hγ'_mem_Zw
  have hy_norm : y_γ * ellSigma hwσ y_γ = ⟨ι a₀, ι b₀⟩ := by
    have hmat : ellToMatGL hirred_w (y_γ * ellSigma hwσ y_γ) (fun h0 ↦ by
        have hm := congrArg ellNm h0
        rw [ellNm_mul, show ellNm (0 : EllAlg (ι p₀) (ι q₀)) = 0 from by simp [ellNm]] at hm
        rcases mul_eq_zero.mp hm with h1 | h2'
        · exact ellNm_ne_zero hirred_w hy_γ h1
        · exact ellNm_ne_zero hirred_w (ellSigma_ne_zero hσ hwσ hy_γ) h2') =
        ellToMatGL hirred_w ⟨ι a₀, ι b₀⟩ hx₀_w := by
      rw [ellToMatGL_mul hirred_w hy_γ (ellSigma_ne_zero hσ hwσ hy_γ),
        ← ellSigma_toMatGL hσ hwσ hirred_w y_γ hy_γ, ← hγ'_eq]
      exact hnorm'.symm.trans hιδ'_eq
    have h00 := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.1 0 0) hmat
    have h10 := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.1 1 0) hmat
    exact EllAlg.ext h00 h10
  have hy_nm : Valued.v (ellNm y_γ) = WithZero.exp (-(m : ℤ)) := by
    have hsq : Valued.v (ellNm y_γ) ^ 2 = WithZero.exp (-((2 * m : ℕ) : ℤ)) := by
      calc Valued.v (ellNm y_γ) ^ 2
          = Valued.v (ellNm y_γ) * Valued.v (ellNm (ellSigma hwσ y_γ)) := by
              rw [ellSigma_nm, v_locSigma F hwσ, sq]
        _ = Valued.v (ellNm (y_γ * ellSigma hwσ y_γ)) := by rw [ellNm_mul, map_mul]
        _ = Valued.v (ellNm (⟨ι a₀, ι b₀⟩ : EllAlg (ι p₀) (ι q₀))) := by rw [hy_norm]
        _ = Valued.v (ι (ellNm (⟨a₀, b₀⟩ : EllAlg p₀ q₀))) := by
              congr 1; simp [ellNm, map_add, map_mul, map_pow]
        _ = WithZero.exp (-((2 * m : ℕ) : ℤ)) := by
              rw [v_locIncl_inert F hd h2 hσ hwσ hinert, hδ'_nm]
    have hne0 : Valued.v (ellNm y_γ) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hsq; exact WithZero.exp_ne_zero hsq.symm
    obtain ⟨ey, hey⟩ := WithZero.ne_zero_iff_exists.mp hne0
    rw [← hey, show (ey : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ey) from rfl,
      ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.exp_inj] at hsq
    rw [← hey, show (ey : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ey) from rfl,
      WithZero.exp_inj]
    omega
  have hmc_w := ell_Z_closed_and_maxCompact w (Or.inr rfl) hιq₀ hιp₀ hirred_w hnorm_w
  let Z_γ' := twistedCent σ_loc γ'
  let U_γ' := Z_γ' ⊓ K_w
  have hZγ'_eq : Z_γ' = (ellCentSubgroup hirred_pq).map ι_GL := by
    dsimp only [Z_γ', σ_loc, twistedCent]
    rw [Z_gamma_eq_map F hd h2 hσ hwσ γ' δ' hreg' hnorm']
    dsimp only [δ']
    rw [hg₀, ell_centralizer_of_im_ne_zero hirred_pq a₀ b₀ hb₀_ne hx₀]
  have hι_mem_Zw : ∀ x : EllAlg p₀ q₀, ∀ hx : x ≠ 0,
      ι_GL (ellToMatGL hirred_pq x hx) ∈ Z_w := fun x hx ↦ by
    have hx_w : (⟨ι x.re, ι x.im⟩ : EllAlg (ι p₀) (ι q₀)) ≠ 0 := fun h0 ↦
      hx (EllAlg.ext (ι.injective (by simpa using congrArg EllAlg.re h0))
        (ι.injective (by simpa using congrArg EllAlg.im h0)))
    refine ⟨⟨ι x.re, ι x.im⟩, hx_w, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [ι_GL, ellToMatGL, ellToMat, ι]
  have hZγ'_le_Zw : Z_γ' ≤ Z_w := by
    intro g hg
    rw [hZγ'_eq, Subgroup.mem_map] at hg
    obtain ⟨g₁, ⟨x, hx, rfl⟩, rfl⟩ := hg
    exact hι_mem_Zw x hx
  have hZw_comm : ∀ a ∈ Z_w, ∀ b ∈ Z_w, a * b = b * a := by
    rintro a ⟨xa, hxa, rfl⟩ b ⟨xb, hxb, rfl⟩
    rw [← ellToMatGL_mul hirred_w hxa hxb, ← ellToMatGL_mul hirred_w hxb hxa]
    congr 1; exact mul_comm xa xb
  have hZγ'_comm : ∀ a ∈ Z_γ', ∀ b ∈ Z_γ', a * b = b * a :=
    fun a ha b hb ↦ hZw_comm a (hZγ'_le_Zw ha) b (hZγ'_le_Zw hb)
  have hZγ'_closed : IsClosed (Z_γ' : Set (GL (Fin 2) (New.LocField w))) :=
    isClosed_twistedCent_GL2 hwσ γ'
  have hUγ'_cpt : IsCompact (U_γ' : Set (GL (Fin 2) (New.LocField w))) :=
    (New.isCompact_localIntGL (n := Fin 2) w).of_isClosed_subset
      (hZγ'_closed.inter (New.isCompact_localIntGL (n := Fin 2) w).isClosed) Set.inter_subset_right
  have hUγ'_max : ∀ V : Subgroup (GL (Fin 2) (New.LocField w)), V ≤ Z_γ' →
      IsCompact (V : Set (GL (Fin 2) (New.LocField w))) → V ≤ U_γ' :=
    fun V hVZ hVcpt ↦ fun x hx ↦ ⟨hVZ hx, (hmc_w.2.2.1 V (hVZ.trans hZγ'_le_Zw) hVcpt hx).2⟩
  let π_v : EllAlg p₀ q₀ := ⟨0, 1⟩
  have hπ_v : π_v ≠ 0 := fun h0 ↦ one_ne_zero (congrArg EllAlg.im h0)
  let lam₀ : GL (Fin 2) (New.LocField v) := ellToMatGL hirred_pq π_v hπ_v
  let lam₀_w : GL (Fin 2) (New.LocField w) := ι_GL lam₀
  let Λ_v : Subgroup (GL (Fin 2) (New.LocField w)) := Subgroup.zpowers lam₀_w
  have hlam₀_det : Valued.v lam₀_w.1.det = WithZero.exp (-1) := by
    have hdet1 : lam₀.1.det = q₀ := by
      change (ellToMat p₀ q₀ π_v).det = q₀
      rw [ellToMat_det]; simp [π_v, ellNm]
    have hdet2 : lam₀_w.1.det = ι lam₀.1.det := by
      simp [lam₀_w, ι_GL, Matrix.det_fin_two]
    rw [hdet2, hdet1, hιq₀]
  have hΛv_le_Zγ' : Λ_v ≤ Z_γ' := by
    refine Subgroup.zpowers_le.mpr ?_
    rw [hZγ'_eq]
    exact ⟨lam₀, ⟨π_v, hπ_v, rfl⟩, rfl⟩
  have hΛv_le_Zw : Λ_v ≤ Z_w := hΛv_le_Zγ'.trans hZγ'_le_Zw
  have hΛU_w : ∀ z ∈ Z_w, ∃ l ∈ Λ_v, ∃ u ∈ U_w, z = l * u := by
    rintro z ⟨xz, hxz, rfl⟩
    have hdet_ne : Valued.v (ellNm xz) ≠ 0 := Valued.v.ne_zero_iff.mpr (ellNm_ne_zero hirred_w hxz)
    obtain ⟨ez, hez⟩ := WithZero.ne_zero_iff_exists.mp hdet_ne
    let k : ℤ := Multiplicative.toAdd ez
    have hv_z : Valued.v (ellToMatGL hirred_w xz hxz).1.det = WithZero.exp k := by
      rw [show (ellToMatGL hirred_w xz hxz).1.det = ellNm xz from ellToMat_det xz, ← hez]; rfl
    let u := lam₀_w ^ k * ellToMatGL hirred_w xz hxz
    have hu_Zw : u ∈ Z_w := Z_w.mul_mem (hΛv_le_Zw (Subgroup.zpow_mem_zpowers _ k)) ⟨xz, hxz, rfl⟩
    obtain ⟨xu, hxu, hu_eq⟩ := hu_Zw
    have hdet_u : Valued.v (ellNm xu) = 1 := by
      rw [← ellToMat_det xu, show ellToMat (ι p₀) (ι q₀) xu = u.1 from congrArg Units.val hu_eq.symm]
      dsimp only [u]
      rw [Units.val_mul, Matrix.det_mul, map_mul, ← Matrix.GeneralLinearGroup.val_det_apply,
        map_zpow, Units.val_zpow_eq_zpow_val, map_zpow₀, Matrix.GeneralLinearGroup.val_det_apply,
        hlam₀_det, hv_z, ← WithZero.exp_zsmul, smul_eq_mul, ← WithZero.exp_add,
        show k * -1 + k = 0 by ring, WithZero.exp_zero]
    have hu_Kw : u ∈ K_w := by rw [hu_eq]; exact (hmc_w.2.2.2.2 xu hxu).mpr hdet_u
    exact ⟨lam₀_w ^ (-k), Subgroup.zpow_mem_zpowers _ (-k), u, ⟨⟨xu, hxu, hu_eq⟩, hu_Kw⟩, by
      dsimp only [u]; rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]⟩
  have hΛU_γ' : ∀ z ∈ Z_γ', ∃ l ∈ Λ_v, ∃ u ∈ U_γ', z = l * u := by
    intro z hz
    obtain ⟨l, hl, u, hu, hzu⟩ := hΛU_w z (hZγ'_le_Zw hz)
    have hu_Zγ' : u ∈ Z_γ' := by
      have hu_eq : u = l⁻¹ * z := by rw [hzu]; group
      rw [hu_eq]
      exact Z_γ'.mul_mem (Z_γ'.inv_mem (hΛv_le_Zγ' hl)) hz
    exact ⟨l, hl, u, ⟨hu_Zγ', hu.2⟩, hzu⟩
  have hΛU_disj_w : ∀ x, x ∈ Λ_v → x ∈ U_w → x = 1 := by
    rintro _ ⟨k, rfl⟩ hxU
    have hdet1 : Valued.v (lam₀_w ^ k).1.det = 1 := ((mem_intGL_iff_det_fin2 w _).mp hxU.2).2
    have hdetk : Valued.v (lam₀_w ^ k).1.det = WithZero.exp (-k) := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, map_zpow, Units.val_zpow_eq_zpow_val,
        map_zpow₀, Matrix.GeneralLinearGroup.val_det_apply,
        hlam₀_det, ← WithZero.exp_zsmul, smul_eq_mul]
      congr 1; ring
    rw [hdetk, ← WithZero.exp_zero, WithZero.exp_inj] at hdet1
    have hk0 : k = 0 := by omega
    dsimp only; rw [hk0, zpow_zero]
  have hΛU_disj_γ' : ∀ x, x ∈ Λ_v → x ∈ U_γ' → x = 1 :=
    fun x hxΛ hxU ↦ hΛU_disj_w x hxΛ ⟨hZγ'_le_Zw hxU.1, hxU.2⟩
  let ϖ_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom (New.uniformizer v)
  let h_d (r : ℕ) : GL (Fin 2) (New.LocField w) := diagGL2 1 (ϖ_w ^ r)
  have hσ_ϖw : σ ϖ_w.1 = ϖ_w.1 := locSigma_comp_locIncl F hwσ _
  have hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    change Valued.v (ι (New.uniformizer v).1) = _
    rw [v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer]
  have hbij : Function.Bijective (fun r : ℕ ↦ DoubleCoset.mk Z_w K_w (h_d r)) := by
    let u_unif : (New.LocField w)ˣ := ϖ_w * (New.uniformizer w)⁻¹
    have hu_unif_v : Valued.v u_unif.1 = 1 := by
      change Valued.v (ϖ_w.1 * ((New.uniformizer w).1)⁻¹) = 1
      rw [map_mul, map_inv₀, hϖw_v, New.v_uniformizer, mul_inv_cancel₀ WithZero.exp_ne_zero]
    have hmk_eq (r : ℕ) : DoubleCoset.mk Z_w K_w (h_d r) =
        DoubleCoset.mk Z_w K_w (diagGL2 1 (New.uniformizer w ^ r)) := by
      have hk_mem : diagGL2 (1 : (New.LocField w)ˣ) (u_unif ^ r) ∈ K_w := by
        rw [mem_intGL_iff_det_fin2]
        have hu_pow_v : Valued.v (u_unif ^ r).1 = 1 := by
          change Valued.v (u_unif.1 ^ r) = 1; rw [map_pow, hu_unif_v, one_pow]
        constructor
        · intro i j; fin_cases i <;> fin_cases j <;> simp [diagGL2_val]; rw [hu_unif_v, one_pow]
        · have hdet : (diagGL2 (1 : (New.LocField w)ˣ) (u_unif ^ r)).1.det = u_unif.1 ^ r := by
            simp [diagGL2_val]
          rw [hdet, map_pow, hu_unif_v, one_pow]
      have h_eq : h_d r = diagGL2 1 (New.uniformizer w ^ r) * diagGL2 1 (u_unif ^ r) := by
        dsimp only [h_d]
        rw [diagGL2_mul, one_mul, ← mul_pow]
        congr 2; dsimp only [u_unif]; rw [mul_left_comm, mul_inv_cancel, mul_one]
      rw [h_eq]
      exact DoubleCoset.eq.mpr ⟨1, Z_w.one_mem, (diagGL2 1 (u_unif ^ r))⁻¹, K_w.inv_mem hk_mem, by group⟩
    have hbij_orig := ell_doubleCoset_equiv w (Or.inr rfl) hιq₀ hιp₀ hirred_w hnorm_w
    simpa only [funext hmk_eq] using hbij_orig
  let f (g : GL (Fin 2) (New.LocField w)) : ℂ := I_fn w m (g⁻¹ * γ' * σ_loc g)
  have hf_inv_γ' : ∀ a b : GL (Fin 2) (New.LocField w),
      DoubleCoset.mk Z_γ' K_w a = DoubleCoset.mk Z_γ' K_w b → f a = f b := fun a b hab ↦ by
    obtain ⟨z, hz, k, hk, rfl⟩ := DoubleCoset.eq.mp hab
    have hσk : σ_loc k ∈ K_w := by
      rw [mem_intGL_iff_det_fin2] at hk ⊢
      refine ⟨fun i j ↦ ?_, ?_⟩
      · change Valued.v (σ (k.1 i j)) ≤ 1; rw [v_locSigma F hwσ]; exact hk.1 i j
      · have hd1 : (σ_loc k).1.det = σ k.1.det := by simp [σ_loc, σ, Matrix.det_fin_two]
        rw [hd1, v_locSigma F hwσ]; exact hk.2
    have hz' : z⁻¹ * γ' * σ_loc z = γ' := by
      have h1 : z * γ' * (σ_loc z)⁻¹ = γ' := hz
      calc z⁻¹ * γ' * σ_loc z = z⁻¹ * (z * γ' * (σ_loc z)⁻¹) * σ_loc z := by rw [h1]
        _ = γ' := by group
    have heq : (z * a * k)⁻¹ * γ' * σ_loc (z * a * k) =
        k⁻¹ * (a⁻¹ * γ' * σ_loc a) * σ_loc k := by
      rw [map_mul, map_mul]; calc _ = k⁻¹ * (a⁻¹ * (z⁻¹ * γ' * σ_loc z) * σ_loc a) * σ_loc k := by group
        _ = k⁻¹ * (a⁻¹ * γ' * σ_loc a) * σ_loc k := by rw [hz']
    dsimp only [f]
    rw [heq, I_fn_biInv w m (K_w.inv_mem hk) hσk]
  have hf_inv_Λ : ∀ a b : GL (Fin 2) (New.LocField w),
      DoubleCoset.mk Λ_v K_w a = DoubleCoset.mk Λ_v K_w b → f a = f b := fun a b hab ↦ by
    refine hf_inv_γ' a b ?_
    obtain ⟨l, hl, k, hk, heq⟩ := DoubleCoset.eq.mp hab
    exact DoubleCoset.eq.mpr ⟨l, hΛv_le_Zγ' hl, k, hk, heq⟩
  have h_hensel := ell_e2_hensel_card hd h2 hσ hwσ hinert m s₀ p₀ q₀ a₀ b₀ hq₀ hp₀
    ha₀_le hb₀_v hirred_w hnorm_w y_γ hy_γ hy_norm hy_nm
  have h_vanish : {r : ℕ | ∃ u : U_w ⧸ (Z_w ⊓ K_w.map (MulAut.conj (h_d r)).toMonoidHom).subgroupOf U_w,
      f (u.out.1 * h_d r) ≠ 0}.Finite := by
    refine (Finset.range (m / 2 + s₀ + 1)).finite_toSet.subset fun r hr ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hgt : m / 2 + s₀ < r := by omega
    obtain ⟨u, hu⟩ := hr
    exact hu (by dsimp only [f]; rw [hγ'_eq]; exact (h_hensel r).2 hgt u)
  obtain ⟨hf_fin, htsum_rep⟩ := doubleCoset_sigma_rep_fin_and_tsum Z_w K_w U_w Λ_v hZw_comm
    hmc_w.1 inf_le_left hmc_w.2.1 hmc_w.2.2.1 hΛv_le_Zw hΛU_w hΛU_disj_w
    (New.isOpen_localIntGL (n := Fin 2) w) (New.isCompact_localIntGL (n := Fin 2) w)
    h_d hbij f hf_inv_Λ h_vanish
  have hTO_eq : (∑' q : DoubleCoset.Quotient (Z_γ' : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ') (Z_γ' ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      f q.out) =
      ∑' x : DoubleCoset.Quotient (Λ_v : Set _) (K_w : Set _), f x.out :=
    tsum_doubleCoset_commensIndex_eq Z_γ' K_w U_γ' Λ_v hZγ'_comm hZγ'_closed
      inf_le_left hUγ'_cpt hUγ'_max hΛv_le_Zγ' hΛU_γ' hΛU_disj_γ'
      (New.isOpen_localIntGL (n := Fin 2) w) (New.isCompact_localIntGL (n := Fin 2) w)
      f hf_inv_γ' hf_fin
  have hsumm' : Summable (fun q : DoubleCoset.Quotient (Z_γ' : Set _) (K_w : Set _) ↦
      commensIndex (maxCompactSubgroup Z_γ') (Z_γ' ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ' * σ_loc q.out)) :=
    summable_of_doubleCoset_finite Z_γ' Λ_v K_w hΛv_le_Zγ' f hf_inv_γ' hf_fin
  refine ⟨conj_TO_summable F hd h2 hσ hwσ γ δ hreg hnorm g₀ (I_fn w m)
    (fun _ hu _ hk g ↦ I_fn_biInv w m hu hk g) hsumm', ?_⟩
  have hconj1 := conj_TO_eq F hd h2 hσ hwσ γ δ hreg hnorm g₀ (I_fn w m)
    (fun _ hu _ hk g ↦ I_fn_biInv w m hu hk g)
  have h_sum_eval : (∑' r : ℕ, ∑' u : U_w ⧸ (Z_w ⊓ K_w.map (MulAut.conj (h_d r)).toMonoidHom).subgroupOf U_w,
      f (u.out.1 * h_d r)) =
      if m % 2 = 1 then ∑ r ∈ Finset.range (m / 2 + 1), (v.q : ℂ) ^ (2 * r)
      else ∑ r ∈ Finset.range (m / 2 + 1), (v.q : ℂ) ^ (2 * r) +
        ∑ r ∈ Finset.Ico (m + 1) (m + s₀ + 1), (v.q : ℂ) ^ r := by
    have h_row_eval (r : ℕ) :
        (∑' u : U_w ⧸ (Z_w ⊓ K_w.map (MulAut.conj (h_d r)).toMonoidHom).subgroupOf U_w,
          f (u.out.1 * h_d r)) =
          if r ≤ m / 2 then (v.q : ℂ) ^ (2 * r)
          else if m % 2 = 0 ∧ r ≤ m / 2 + s₀ then (v.q : ℂ) ^ (m / 2 + r)
          else 0 := by
      dsimp only [f]; rw [hγ'_eq]; exact (h_hensel r).1
    simp_rw [h_row_eval]
    rw [tsum_eq_sum (s := Finset.range (m / 2 + s₀ + 1)) fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)]]
    by_cases hm : m % 2 = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h,
        ← Finset.sum_subset (Finset.range_mono (by omega : m / 2 + 1 ≤ m / 2 + s₀ + 1))]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        exact ite_eq_left_iff.mpr fun hc ↦ absurd (by omega : r ≤ m / 2) hc
      · intro r hr hnot
        rw [Finset.mem_range] at hr hnot
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega : r < m / 2 + 1) hnot,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      have hm_even : m % 2 = 0 := by omega
      have hsplit : ∑ r ∈ Finset.range (m / 2 + s₀ + 1),
          (if r ≤ m / 2 then (v.q : ℂ) ^ (2 * r)
           else if m % 2 = 0 ∧ r ≤ m / 2 + s₀ then (v.q : ℂ) ^ (m / 2 + r)
           else 0) =
          (∑ r ∈ Finset.range (m / 2 + 1),
            (if r ≤ m / 2 then (v.q : ℂ) ^ (2 * r)
             else if m % 2 = 0 ∧ r ≤ m / 2 + s₀ then (v.q : ℂ) ^ (m / 2 + r)
             else 0)) +
          ∑ r ∈ Finset.Ico (m / 2 + 1) (m / 2 + s₀ + 1),
            (if r ≤ m / 2 then (v.q : ℂ) ^ (2 * r)
             else if m % 2 = 0 ∧ r ≤ m / 2 + s₀ then (v.q : ℂ) ^ (m / 2 + r)
             else 0) :=
        (Finset.sum_range_add_sum_Ico _ (by omega : m / 2 + 1 ≤ m / 2 + s₀ + 1)).symm
      rw [hsplit]
      congr 1
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
      · have hIco1 : (∑ r ∈ Finset.Ico (m / 2 + 1) (m / 2 + s₀ + 1),
            (if r ≤ m / 2 then (v.q : ℂ) ^ (2 * r)
             else if m % 2 = 0 ∧ r ≤ m / 2 + s₀ then (v.q : ℂ) ^ (m / 2 + r)
             else 0)) =
            ∑ r ∈ Finset.Ico (m / 2 + 1) (m / 2 + s₀ + 1), (v.q : ℂ) ^ (m / 2 + r) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_Ico] at hr
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm_even, by omega⟩ h]
        rw [hIco1]
        refine Finset.sum_bij (fun r _ ↦ m / 2 + r) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
        · intro a _ b _ h; omega
        · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨b - m / 2, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro _ _; rfl
  exact hconj1.symm.trans (hTO_eq.trans (htsum_rep.trans h_sum_eval))

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
