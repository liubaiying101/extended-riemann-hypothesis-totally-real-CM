module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP27
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP29
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP30
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP33
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP39
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP44
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma ramified_base_case_split {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k : ℕ) (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (hint : Valued.v (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ≤ 1)
    (hdet : Valued.v (δ.det : New.LocField (w.below F)) = WithZero.exp (-(k : ℤ)))
    (hs_split : IsSquare ((δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 -
      4 * (δ.det : New.LocField (w.below F)))) :
    let v := w.below F
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let K_v := New.localIntGL (Fin 2) v
    let I_v := localIwahori v
    let Z_γ := twistedCentralizer w hwσ γ
    let Z_δ := Subgroup.centralizer {δ}
    (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      matBallFn w k (q.out⁻¹ * γ * σ_loc q.out)) =
    2 * (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      matBallFn v k (q.out⁻¹ * δ * q.out)) +
    (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
      iwahoriPsi F d w hwσ k (p.out⁻¹ * δ * p.out)) := by
  intro v σ_loc K_w K_v I_v Z_γ Z_δ
  obtain ⟨s, hs⟩ := hs_split
  rw [← sq] at hs
  obtain ⟨P, lam₁, lam₂, hne, hδ'⟩ := exists_diag_of_split δ hreg hs
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let P_w := ι_loc P
  let δ' := P⁻¹ * δ * P
  let γ' := P_w⁻¹ * γ * P_w
  have hnorm' : ι_loc δ' = γ' * σ_loc γ' := by
    have hσP : σ_loc P_w = P_w := gl_map_gal_comp_incl w hwσ P
    calc ι_loc δ' = P_w⁻¹ * ι_loc δ * P_w := by simp [δ', P_w, map_mul, map_inv]
      _ = P_w⁻¹ * (γ * σ_loc γ) * P_w := by rw [hnorm]
      _ = (P_w⁻¹ * γ * P_w) * (σ_loc P_w⁻¹ * σ_loc γ * σ_loc P_w) := by rw [map_inv, hσP]; group
      _ = γ' * σ_loc γ' := by dsimp only [γ']; rw [map_mul, map_mul]
  have htr' : δ'.1.trace = δ.1.trace := by
    dsimp only [δ']; rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle]; simp
  have hdet' : δ'.det = δ.det := by
    dsimp only [δ']
    rw [map_mul, map_mul, map_inv, mul_comm _ δ.det, mul_assoc, inv_mul_cancel, mul_one]
  have hlam_root (t : New.LocField v) (ht : t = lam₁ ∨ t = lam₂) :
      t ^ 2 - δ.1.trace * t + (δ.det : New.LocField v) = 0 := by
    have h1 : (t - lam₁) * (t - lam₂) = 0 := by rcases ht with rfl | rfl <;> simp
    have htr_lam : δ'.1.trace = lam₁ + lam₂ := by rw [hδ']; simp
    have hdet_lam : (δ'.det : New.LocField v) = lam₁ * lam₂ := by
      change δ'.1.det = _; rw [hδ', Matrix.det_diagonal, Fin.prod_univ_two]; rfl
    rw [← htr', htr_lam, ← hdet', hdet_lam]
    linear_combination h1
  have hlam₁_le : Valued.v lam₁ ≤ 1 :=
    val_root_le_one_of_trace_det hint (hdet ▸ WithZero.exp_le_one_iff.mpr (by omega))
      (hlam_root lam₁ (Or.inl rfl))
  have hlam₂_le : Valued.v lam₂ ≤ 1 :=
    val_root_le_one_of_trace_det hint (hdet ▸ WithZero.exp_le_one_iff.mpr (by omega))
      (hlam_root lam₂ (Or.inr rfl))
  have hdiff_ex : ∃ c_diff : ℕ, Valued.v (lam₂ - lam₁) = WithZero.exp (-(c_diff : ℤ)) := by
    have hne0 : Valued.v (lam₂ - lam₁) ≠ 0 := Valued.v.zero_iff.not.mpr (sub_ne_zero.mpr hne.symm)
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hne0
    have hle1 : Valued.v (lam₂ - lam₁) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans (max_le hlam₂_le (by rw [Valuation.map_neg]; exact hlam₁_le))
    have hlog_le : Multiplicative.toAdd a ≤ 0 := by
      rw [← ha, ← WithZero.coe_one, WithZero.coe_le_coe] at hle1
      exact Multiplicative.toAdd_le.mpr hle1
    refine ⟨(-Multiplicative.toAdd a).toNat, ?_⟩
    rw [← ha, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  obtain ⟨c_diff, hdiff⟩ := hdiff_ex
  have hγ'_comm : γ' * ι_loc δ' = ι_loc δ' * γ' := γ_mul_incl_eq hσ w hwσ γ' δ' hnorm'
  have hιd : (ι_loc δ').1 = Matrix.diagonal ![ι lam₁, ι lam₂] := by
    rw [show (ι_loc δ').1 = δ'.1.map ι from rfl, hδ']
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hγ'_comm_m : γ'.1 * Matrix.diagonal ![ι lam₁, ι lam₂] =
      Matrix.diagonal ![ι lam₁, ι lam₂] * γ'.1 := by
    have h1 : γ'.1 * (ι_loc δ').1 = (ι_loc δ').1 * γ'.1 := congrArg Units.val hγ'_comm
    rwa [hιd] at h1
  have hγ'_01 : γ'.1 0 1 = 0 := by
    have h01 := congrFun (congrFun hγ'_comm_m 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    have hm : (ι lam₂ - ι lam₁) * γ'.1 0 1 = 0 := by linear_combination h01
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr fun h ↦ hne.symm (ι.injective h))
  have hγ'_10 : γ'.1 1 0 = 0 := by
    have h10 := congrFun (congrFun hγ'_comm_m 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h10
    have hm : (ι lam₁ - ι lam₂) * γ'.1 1 0 = 0 := by linear_combination h10
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr fun h ↦ hne (ι.injective h))
  have hγ'_diag : γ'.1 = Matrix.diagonal ![γ'.1 0 0, γ'.1 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hγ'_01, hγ'_10]
  have hμ_norm : γ'.1 0 0 * σ (γ'.1 0 0) = ι lam₁ ∧ γ'.1 1 1 * σ (γ'.1 1 1) = ι lam₂ := by
    have h1 := congrArg Units.val hnorm'
    rw [Units.val_mul, hιd, hγ'_diag] at h1
    have h00 := congrFun (congrFun h1 0) 0
    have h11 := congrFun (congrFun h1 1) 1
    simp [σ_loc, Matrix.GeneralLinearGroup.map, Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
    exact ⟨h00.symm, h11.symm⟩
  have hγ00_ne : γ'.1 0 0 ≠ 0 := fun h0 ↦ γ'.det.ne_zero (by
    change γ'.1.det = 0; rw [hγ'_diag, Matrix.det_diagonal, Fin.prod_univ_two]; simp [h0])
  have hγ11_ne : γ'.1 1 1 ≠ 0 := fun h0 ↦ γ'.det.ne_zero (by
    change γ'.1.det = 0; rw [hγ'_diag, Matrix.det_diagonal, Fin.prod_univ_two]; simp [h0])
  have hlam₁_ne : lam₁ ≠ 0 := fun h0 ↦ δ.det.ne_zero (by
    rw [← hdet']; change δ'.1.det = 0; rw [hδ', Matrix.det_diagonal, Fin.prod_univ_two]; simp [h0])
  have hlam₂_ne : lam₂ ≠ 0 := fun h0 ↦ δ.det.ne_zero (by
    rw [← hdet']; change δ'.1.det = 0; rw [hδ', Matrix.det_diagonal, Fin.prod_univ_two]; simp [h0])
  have hχ₁ : localQuadCharVal F d w hwσ lam₁ = 1 := by
    simp only [localQuadCharVal, hlam₁_ne, ↓reduceDIte, localQuadChar]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨Units.mk0 (γ'.1 0 0) hγ00_ne,
      Units.ext (by change ι lam₁ = γ'.1 0 0 * σ (γ'.1 0 0); exact hμ_norm.1.symm)⟩ h
  have hχ₂ : localQuadCharVal F d w hwσ lam₂ = 1 := by
    simp only [localQuadCharVal, hlam₂_ne, ↓reduceDIte, localQuadChar]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨Units.mk0 (γ'.1 1 1) hγ11_ne,
      Units.ext (by change ι lam₂ = γ'.1 1 1 * σ (γ'.1 1 1); exact hμ_norm.2.symm)⟩ h
  have hTO_conj := twistedOrbital_conj_eq w hwσ γ P (matBallFn w k) (matBallFn_biinv w k)
  have hOK_conj := orbital_conj_eq v δ P (matBallFn v k)
    (fun g k₁ hk₁ ↦ matBallFn_biinv v k g k₁⁻¹ k₁ (K_v.inv_mem hk₁) hk₁)
  have _ : Finite (K_v ⧸ I_v.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [card_localIntGL_quot_localIwahori v]; omega)
  let _ : Fintype (K_v ⧸ I_v.subgroupOf K_v) := Fintype.ofFinite (K_v ⧸ I_v.subgroupOf K_v)
  have hOI_conj :
      (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        iwahoriPsi F d w hwσ k (p.out⁻¹ * δ * p.out)) =
      ∑' p' : DoubleCoset.Quotient (Subgroup.centralizer {δ'} : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup (Subgroup.centralizer {δ'}))
          (Subgroup.centralizer {δ'} ⊓ I_v.map (MulAut.conj p'.out).toMonoidHom) *
        iwahoriPsi F d w hwσ k (p'.out⁻¹ * δ' * p'.out) := by
    have hreg' : (δ' : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠
        4 * (δ'.det : New.LocField v) := by
      rwa [htr', hdet']
    have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
    rw [orbital_iwahori_eq_K_sum hd hd8 hσ w hwσ hram k δ (finite_centralizer_doubleCoset_of_reg v h2v δ hreg),
      orbital_iwahori_eq_K_sum hd hd8 hσ w hwσ hram k δ' (finite_centralizer_doubleCoset_of_reg v h2v δ' hreg')]
    let ψ_avg (g : GL (Fin 2) (New.LocField v)) : ℂ :=
      ∑' k₀ : K_v ⧸ I_v.subgroupOf K_v, iwahoriPsi F d w hwσ k (k₀.out.1⁻¹ * g * k₀.out.1)
    have hψ_conj : ∀ g k₁, k₁ ∈ K_v → ψ_avg (k₁⁻¹ * g * k₁) = ψ_avg g := fun g k₁ hk₁ ↦ by
      dsimp only [ψ_avg]
      simp_rw [tsum_fintype]
      let k₁K : K_v := ⟨k₁, hk₁⟩
      let eL : (K_v ⧸ I_v.subgroupOf K_v) ≃ (K_v ⧸ I_v.subgroupOf K_v) :=
        { toFun := fun k₀ ↦ k₁K • k₀
          invFun := fun k₀ ↦ k₁K⁻¹ • k₀
          left_inv := fun k₀ ↦ inv_smul_smul k₁K k₀
          right_inv := fun k₀ ↦ smul_inv_smul k₁K k₀ }
      rw [← Equiv.sum_comp eL.symm]
      refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
      have hq_k₀ : (QuotientGroup.mk (k₁K * (k₁K⁻¹ • k₀).out : ↥K_v) :
          ↥K_v ⧸ I_v.subgroupOf K_v) = k₀ := by
        calc (QuotientGroup.mk (k₁K * (k₁K⁻¹ • k₀).out : ↥K_v) : ↥K_v ⧸ I_v.subgroupOf K_v)
            = k₁K • (QuotientGroup.mk (k₁K⁻¹ • k₀).out : ↥K_v ⧸ I_v.subgroupOf K_v) := rfl
          _ = k₁K • (k₁K⁻¹ • k₀) := congrArg (k₁K • ·) (Quotient.out_eq' (k₁K⁻¹ • k₀))
          _ = k₀ := smul_inv_smul k₁K k₀
      have hmemI : (k₀.out⁻¹ * (k₁K * (k₁K⁻¹ • k₀).out)).1 ∈ I_v := by
        change k₀.out⁻¹ * (k₁K * (k₁K⁻¹ • k₀).out) ∈ I_v.subgroupOf K_v
        refine QuotientGroup.eq.mp ?_
        change (Quotient.mk'' k₀.out : ↥K_v ⧸ I_v.subgroupOf K_v) = _
        rw [Quotient.out_eq', hq_k₀]
      let u := (k₀.out⁻¹ * (k₁K * (k₁K⁻¹ • k₀).out)).1
      have heL_symm : eL.symm k₀ = k₁K⁻¹ • k₀ := rfl
      have heq : (k₁K⁻¹ • k₀).out.1⁻¹ * (k₁⁻¹ * g * k₁) * (k₁K⁻¹ • k₀).out.1 =
          u⁻¹ * (k₀.out.1⁻¹ * g * k₀.out.1) * u := by
        dsimp only [u, k₁K]; rw [Subgroup.coe_mul, Subgroup.coe_mul, InvMemClass.coe_inv]; group
      rw [heL_symm, heq, iwahoriPsi_conj_I hd hd8 hσ w hwσ hram k _ u hmemI]
    have h1 : ∀ q : DoubleCoset.Quotient (Z_δ : Set (GL (Fin 2) (New.LocField v)))
          (K_v : Set (GL (Fin 2) (New.LocField v))),
        (∑' k₀ : K_v ⧸ I_v.subgroupOf K_v,
          iwahoriPsi F d w hwσ k ((q.out * k₀.out.1)⁻¹ * δ * (q.out * k₀.out.1))) =
        ψ_avg (q.out⁻¹ * δ * q.out) := fun q ↦ by
      dsimp only [ψ_avg]; refine tsum_congr fun k₀ ↦ ?_; congr 1; group
    have h2 : ∀ q' : DoubleCoset.Quotient (Subgroup.centralizer {δ'} : Set (GL (Fin 2) (New.LocField v)))
          (K_v : Set (GL (Fin 2) (New.LocField v))),
        (∑' k₀ : K_v ⧸ I_v.subgroupOf K_v,
          iwahoriPsi F d w hwσ k ((q'.out * k₀.out.1)⁻¹ * δ' * (q'.out * k₀.out.1))) =
        ψ_avg (q'.out⁻¹ * δ' * q'.out) := fun q' ↦ by
      dsimp only [ψ_avg]; refine tsum_congr fun k₀ ↦ ?_; congr 1; group
    have lhs_eq : (∑' q : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup (Subgroup.centralizer {δ}))
          (Subgroup.centralizer {δ} ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          ∑' k₀ : K_v ⧸ I_v.subgroupOf K_v,
            iwahoriPsi F d w hwσ k ((q.out * k₀.out.1)⁻¹ * δ * (q.out * k₀.out.1))) =
        ∑' q : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set _) (K_v : Set _),
          commensIndex (maxCompactSubgroup (Subgroup.centralizer {δ}))
            (Subgroup.centralizer {δ} ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
            ψ_avg (q.out⁻¹ * δ * q.out) :=
      tsum_congr fun q ↦ congrArg (_ * ·) (h1 q)
    have rhs_eq : (∑' q' : DoubleCoset.Quotient (Subgroup.centralizer {δ'} : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup (Subgroup.centralizer {δ'}))
          (Subgroup.centralizer {δ'} ⊓ K_v.map (MulAut.conj q'.out).toMonoidHom) *
          ∑' k₀ : K_v ⧸ I_v.subgroupOf K_v,
            iwahoriPsi F d w hwσ k ((q'.out * k₀.out.1)⁻¹ * δ' * (q'.out * k₀.out.1))) =
        ∑' q' : DoubleCoset.Quotient (Subgroup.centralizer {δ'} : Set _) (K_v : Set _),
          commensIndex (maxCompactSubgroup (Subgroup.centralizer {δ'}))
            (Subgroup.centralizer {δ'} ⊓ K_v.map (MulAut.conj q'.out).toMonoidHom) *
            ψ_avg (q'.out⁻¹ * δ' * q'.out) :=
      tsum_congr fun q' ↦ congrArg (_ * ·) (h2 q')
    rw [lhs_eq, rhs_eq]
    exact orbital_conj_eq v δ P ψ_avg hψ_conj
  rw [hTO_conj, hOK_conj, hOI_conj]
  obtain ⟨hOK', hOI'⟩ := split_orbital_K_and_I_eq hd hd8 hσ w hwσ hram k δ' hne hδ'
    hlam₁_le hlam₂_le (hdet' ▸ hdet) hdiff hχ₁ hχ₂
  have hTO' := twistedOrbital_split_eq hd hd8 hσ w hwσ hram k γ' δ' hne hδ' hγ'_diag hnorm'
    hlam₁_le hlam₂_le (hdet' ▸ hdet) hdiff
  dsimp only [v, σ_loc, K_w, K_v, I_v, Z_γ, Z_δ, P_w, δ', γ'] at hTO' hOK' hOI' ⊢
  rw [hTO', hOK', hOI']
  ring

lemma scalar_gl_val {K : Type*} [CommRing K] (x : Kˣ) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) x).1 = !![x.1, 0; 0, x.1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma det_conj_eq {K : Type*} [Field K] (g x : GL (Fin 2) K) :
    ((g⁻¹ * x * g).det : K) = (x.det : K) :=
  congrArg Units.val (show (g⁻¹ * x * g).det = x.det by
    rw [map_mul, map_mul, map_inv, mul_comm _ x.det, mul_assoc, inv_mul_cancel, mul_one])

lemma conj_det_eq {K : Type*} [Field K] (g x : GL (Fin 2) K) :
    ((g * x * g⁻¹).det : K) = (x.det : K) :=
  congrArg Units.val (show (g * x * g⁻¹).det = x.det by
    rw [map_mul, map_mul, map_inv, mul_comm (g.det * x.det), ← mul_assoc, inv_mul_cancel, one_mul])

lemma glUpperBot_inv {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (a : (New.LocField u)ˣ) (x : New.LocField u) :
    (glUpperBot u a 1 x)⁻¹.1 = !![(a : New.LocField u)⁻¹, -x * (a : New.LocField u)⁻¹; 0, 1] := by
  let B : Matrix (Fin 2) (Fin 2) (New.LocField u) :=
    !![(a : New.LocField u)⁻¹, -x * (a : New.LocField u)⁻¹; 0, 1]
  have hgl : (glUpperBot u a 1 x).1 = !![(a : New.LocField u), x; 0, 1] := rfl
  have hmul : (glUpperBot u a 1 x).1 * B = 1 := by
    rw [hgl, ← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    exact ⟨⟨(by simp [B, Matrix.mul_apply, Fin.sum_univ_two]),
        (by
          simp only [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          field_simp [a.ne_zero]; simp)⟩,
      ⟨(by simp [B, Matrix.mul_apply, Fin.sum_univ_two]),
        (by simp [B, Matrix.mul_apply, Fin.sum_univ_two])⟩⟩
  calc ((glUpperBot u a 1 x)⁻¹).1 = ((glUpperBot u a 1 x)⁻¹).1 * 1 := (Matrix.mul_one _).symm
    _ = ((glUpperBot u a 1 x)⁻¹ * glUpperBot u a 1 x).1 * B := by
        rw [Units.val_mul, Matrix.mul_assoc, hmul]
    _ = B := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]

lemma finite_locIntBall_quot {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (m : ℕ) :
    Finite (locIntBallSubgroup u 0 ⧸ (locIntBallSubgroup u (m : ℤ)).addSubgroupOf (locIntBallSubgroup u 0)) :=
  Nat.finite_of_card_ne_zero (by rw [card_locIntBall_quot u m]; have := finPlace_q_pos u; positivity)

lemma elliptic_centralizer_mem_iff {K : Type*} [Field K] [CharZero K]
    {t Δ : K} {δ₀ : GL (Fin 2) K} (hδ₀ : δ₀.1 = !![t, Δ; 1, t]) (z : GL (Fin 2) K) :
    z ∈ Subgroup.centralizer {δ₀} ↔ z.1 1 1 = z.1 0 0 ∧ z.1 0 1 = Δ * z.1 1 0 := by
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro hz
    have h1 := congrArg Units.val hz
    rw [Units.val_mul, Units.val_mul, hδ₀] at h1
    have h00 := congrFun (congrFun h1 0) 0
    have h10 := congrFun (congrFun h1 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h00 h10
    refine ⟨by linear_combination -h10, by linear_combination -h00⟩
  · rintro ⟨h11, h01⟩
    apply Units.ext
    rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    rw [Units.val_mul, Units.val_mul, hδ₀]
    exact ⟨⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, h01]; ring,
        by simp [Matrix.mul_apply, Fin.sum_univ_two, h11, h01]; ring⟩,
      ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, h11]; ring,
        by simp [Matrix.mul_apply, Fin.sum_univ_two, h11, h01]; ring⟩⟩

lemma elliptic_det_val_eq_max {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (h2u : Valued.v (2 : New.LocField u) = 1) {Δ : New.LocField u}
    (hΔ_ne : Δ ≠ 0) (hΔ_ns : ¬ IsSquare Δ) (a b : New.LocField u) :
    Valued.v (a ^ 2 - Δ * b ^ 2) = max (Valued.v a ^ 2) (Valued.v Δ * Valued.v b ^ 2) := by
  by_cases hne : Valued.v (a ^ 2) ≠ Valued.v (Δ * b ^ 2)
  · rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rwa [Valuation.map_neg])]
    rw [Valuation.map_neg, map_pow, map_mul, map_pow]
  · push Not at hne
    by_cases hb0 : b = 0
    · simp [hb0]
    · have hge : Valued.v Δ ≤ Valued.v ((a / b) ^ 2 - Δ) :=
        val_sq_sub_nonsquare_ge u h2u hΔ_ne hΔ_ns (a / b)
      have hmul : Valued.v (Δ * b ^ 2) ≤ Valued.v (a ^ 2 - Δ * b ^ 2) := by
        have heq : a ^ 2 - Δ * b ^ 2 = ((a / b) ^ 2 - Δ) * b ^ 2 := by field_simp [hb0]
        rw [heq, map_mul, map_mul]
        exact mul_le_mul_of_nonneg_right hge zero_le
      have hle : Valued.v (a ^ 2 - Δ * b ^ 2) ≤ Valued.v (Δ * b ^ 2) := by
        rw [sub_eq_add_neg]
        refine (Valuation.map_add _ _ _).trans (max_le hne.le (by rw [Valuation.map_neg]))
      have hne' : Valued.v a ^ 2 = Valued.v Δ * Valued.v b ^ 2 := by
        simpa [map_pow, map_mul] using hne
      rw [le_antisymm hle hmul, map_mul, map_pow, hne', max_self]

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
