module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP18
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP24
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP27
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP28
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP29
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP30
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP45
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP51
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP57
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP58
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP63
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP64
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP65
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma elliptic_twisted_E23_eq {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ : ℕ) {t Δ : New.LocField (w.below F)}
    (hΔ_ns : ¬ IsSquare Δ) (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (hk_le : k ≤ d_Δ) (hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)))
    (δ₀ : GL (Fin 2) (New.LocField (w.below F))) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (γ₀ : GL (Fin 2) (New.LocField w))
    (hnorm₀ : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ₀)
    (hΔ_nsw : ¬ IsSquare (New.locMap (algebraMap F (quadExtField F d)) rfl Δ)) :
    let v := w.below F
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCentralizer w hwσ γ₀
    let c_Δ : ℕ := if Even d_Δ then 1 else 2
    (c_Δ : ℂ) * (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      matBallFn w k (q.out⁻¹ * γ₀ * σ_loc q.out)) =
    2 * (∑ m ∈ Finset.range (d_Δ + 1), (v.q : ℂ) ^ (m / 2)) +
      (if k = d_Δ then 0
       else 2 * localQuadCharVal F d w hwσ t *
         ∑ m ∈ Finset.Icc (k + 1) d_Δ, (v.q : ℂ) ^ (m / 2)) := by
  have hk_even : Even k :=
    elliptic_even_k_of_nonsquare_w hd hd8 hσ w hwσ hram hΔ_ns hΔ_v hk_le hdet_v
      δ₀ hδ₀ γ₀ hnorm₀ hΔ_nsw
  by_cases hk_eq : k = d_Δ
  · exact elliptic_twisted_E23_subA hd hd8 hσ w hwσ hram k d_Δ hΔ_ns hΔ_v hk_eq hdet_v hk_even
      δ₀ hδ₀ γ₀ hnorm₀
  · have hk_lt : k < d_Δ := lt_of_le_of_ne hk_le hk_eq
    have hΔ_lt : Valued.v Δ < Valued.v (t ^ 2 - Δ) := by
      rw [hΔ_v, hdet_v]; exact WithZero.exp_lt_exp.mpr (by omega)
    have ht2_v : Valued.v (t ^ 2) = WithZero.exp (-(k : ℤ)) := by
      rw [show t ^ 2 = (t ^ 2 - Δ) + Δ by ring, Valued.v.map_add_of_distinct_val hΔ_lt.ne',
        max_eq_left hΔ_lt.le, hdet_v]
    have ht_ne : t ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (a := -(k : ℤ)) (by simpa [h0] using ht2_v.symm)
    rcases localQuadChar_sq w hwσ (Units.mk0 t ht_ne) with h1 | hm1
    · have hχ1 : localQuadCharVal F d w hwσ t = 1 := by simpa [localQuadCharVal, ht_ne] using h1
      exact elliptic_twisted_E23_subB hd hd8 hσ w hwσ hram k d_Δ hΔ_ns hΔ_v hk_lt hdet_v hk_even
        hχ1 δ₀ hδ₀ γ₀ hnorm₀ hΔ_nsw
    · have hχm1 : localQuadCharVal F d w hwσ t = -1 := by simpa [localQuadCharVal, ht_ne] using hm1
      exact elliptic_twisted_E23_subC hd hd8 hσ w hwσ hram k d_Δ hΔ_ns hΔ_v hk_lt hdet_v hk_even
        hχm1 δ₀ hδ₀ γ₀ hnorm₀ hΔ_nsw

end BaseCaseMatching

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

lemma ramified_base_case_elliptic {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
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
    (hns : ¬ IsSquare ((δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 -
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
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  obtain ⟨P, hP⟩ := elliptic_normal_form δ hns
  let t : New.LocField v := δ.1.trace / 2
  let Δ : New.LocField v := (δ.1.trace ^ 2 - 4 * (δ.det : New.LocField v)) / 4
  let δ₀ := P⁻¹ * δ * P
  let γ₀ := (ι_loc P)⁻¹ * γ * ι_loc P
  have hδ₀ : δ₀.1 = !![t, Δ; 1, t] := hP
  have hnorm₀ : ι_loc δ₀ = γ₀ * σ_loc γ₀ := by
    have hσP : σ_loc (ι_loc P) = ι_loc P := gl_map_gal_comp_incl w hwσ P
    calc ι_loc δ₀ = (ι_loc P)⁻¹ * ι_loc δ * ι_loc P := by simp [δ₀, map_mul, map_inv]
      _ = (ι_loc P)⁻¹ * (γ * σ_loc γ) * ι_loc P := by rw [hnorm]
      _ = ((ι_loc P)⁻¹ * γ * ι_loc P) * (σ_loc (ι_loc P)⁻¹ * σ_loc γ * σ_loc (ι_loc P)) := by
          rw [map_inv, hσP]; group
      _ = γ₀ * σ_loc γ₀ := by dsimp only [γ₀]; rw [map_mul, map_mul]
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
  have ht_le : Valued.v t ≤ 1 := by
    dsimp only [t]; rw [map_div₀, h2v, div_one]; exact hint
  have hΔ_ns : ¬ IsSquare Δ := fun ⟨r, hr⟩ ↦ hns ⟨2 * r, by
    have : (δ.1.trace ^ 2 - 4 * (δ.det : New.LocField v)) = 4 * Δ := by dsimp only [Δ]; ring
    rw [this, hr]; ring⟩
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
  have hΔ_le : Valued.v Δ ≤ 1 := by
    dsimp only [Δ]
    rw [map_div₀, show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow, div_one, sub_eq_add_neg]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow]; exact pow_le_one₀ zero_le hint
    · rw [Valuation.map_neg, map_mul, map_pow, h2v, one_pow, one_mul, hdet, WithZero.exp_le_one_iff]
      omega
  have hd_Δ_ex : ∃ d_Δ : ℕ, Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)) := by
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hΔ_ne)
    have hlog_le : Multiplicative.toAdd a ≤ 0 := by
      rw [← ha, ← WithZero.coe_one, WithZero.coe_le_coe] at hΔ_le
      exact Multiplicative.toAdd_le.mpr hΔ_le
    refine ⟨(-Multiplicative.toAdd a).toNat, ?_⟩
    rw [← ha, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  obtain ⟨d_Δ, hΔ_v⟩ := hd_Δ_ex
  have hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)) := by
    rw [show t ^ 2 - Δ = (δ.det : New.LocField v) by dsimp only [t, Δ]; ring]
    exact hdet
  have hk_le : k ≤ d_Δ := by
    by_contra! hgt
    have hlt : Valued.v (t ^ 2 - Δ) < Valued.v Δ := by
      rw [hdet_v, hΔ_v]; exact WithZero.exp_lt_exp.mpr (by omega)
    have ht2_v : Valued.v (t ^ 2) = Valued.v Δ := by
      rw [show t ^ 2 = (t ^ 2 - Δ) + Δ by ring, Valued.v.map_add_of_distinct_val hlt.ne,
        max_eq_right hlt.le]
    have ht_ne : t ≠ 0 := fun h0 ↦ hΔ_ne (Valued.v.zero_iff.mp (by simpa [h0] using ht2_v.symm))
    have hsub_lt : Valued.v ((1 : New.LocField v) ^ 2 - Δ / t ^ 2) < Valued.v (4 : New.LocField v) := by
      rw [one_pow, show 1 - Δ / t ^ 2 = (t ^ 2 - Δ) / t ^ 2 by field_simp [ht_ne],
        map_div₀, ht2_v, show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow]
      have htd_ne : t ^ 2 - Δ ≠ 0 := fun h0 ↦
        (WithZero.exp_pos (a := -(k : ℤ))).ne' (hdet_v.symm.trans (by rw [h0, Valuation.map_zero]))
      obtain ⟨r1, hr1⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr htd_ne)
      obtain ⟨r2, hr2⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hΔ_ne)
      rw [← hr1, ← hr2, WithZero.coe_lt_coe] at hlt
      have hlog := Multiplicative.toAdd_lt.mpr hlt
      rw [← hr1, ← hr2, ← WithZero.coe_div, ← WithZero.coe_one, WithZero.coe_lt_coe]
      exact Multiplicative.toAdd_lt.mp (by simp only [toAdd_div, toAdd_one]; omega)
    obtain ⟨r, hr_sq, _⟩ := hensel_sq_locField v (x₀ := (1 : New.LocInt v)) (by simp) hsub_lt
    exact hΔ_ns ⟨t * r, calc
      Δ = t ^ 2 * (Δ / t ^ 2) := by field_simp [ht_ne]
      _ = t ^ 2 * r ^ 2 := by rw [hr_sq]
      _ = (t * r) * (t * r) := by ring⟩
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
      ∑' p' : DoubleCoset.Quotient (Subgroup.centralizer {δ₀} : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup (Subgroup.centralizer {δ₀}))
          (Subgroup.centralizer {δ₀} ⊓ I_v.map (MulAut.conj p'.out).toMonoidHom) *
        iwahoriPsi F d w hwσ k (p'.out⁻¹ * δ₀ * p'.out) := by
    have htr₀ : δ₀.1.trace = δ.1.trace := by
      dsimp only [δ₀]; rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle]; simp
    have hdet₀ : δ₀.det = δ.det := by
      dsimp only [δ₀]; rw [map_mul, map_mul, map_inv, mul_comm _ δ.det, mul_assoc, inv_mul_cancel, mul_one]
    have hreg₀ : (δ₀ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠ 4 * (δ₀.det : New.LocField v) := by
      rwa [htr₀, hdet₀]
    rw [orbital_iwahori_eq_K_sum hd hd8 hσ w hwσ hram k δ (finite_centralizer_doubleCoset_of_reg v h2v δ hreg),
      orbital_iwahori_eq_K_sum hd hd8 hσ w hwσ hram k δ₀ (finite_centralizer_doubleCoset_of_reg v h2v δ₀ hreg₀)]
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
    have h1 : ∀ q : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set (GL (Fin 2) (New.LocField v)))
          (K_v : Set (GL (Fin 2) (New.LocField v))),
        (∑' k₀ : K_v ⧸ I_v.subgroupOf K_v,
          iwahoriPsi F d w hwσ k ((q.out * k₀.out.1)⁻¹ * δ * (q.out * k₀.out.1))) =
        ψ_avg (q.out⁻¹ * δ * q.out) := fun q ↦ by
      dsimp only [ψ_avg]; refine tsum_congr fun k₀ ↦ ?_; congr 1; group
    have h2' : ∀ q' : DoubleCoset.Quotient (Subgroup.centralizer {δ₀} : Set (GL (Fin 2) (New.LocField v)))
          (K_v : Set (GL (Fin 2) (New.LocField v))),
        (∑' k₀ : K_v ⧸ I_v.subgroupOf K_v,
          iwahoriPsi F d w hwσ k ((q'.out * k₀.out.1)⁻¹ * δ₀ * (q'.out * k₀.out.1))) =
        ψ_avg (q'.out⁻¹ * δ₀ * q'.out) := fun q' ↦ by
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
    have rhs_eq : (∑' q' : DoubleCoset.Quotient (Subgroup.centralizer {δ₀} : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup (Subgroup.centralizer {δ₀}))
          (Subgroup.centralizer {δ₀} ⊓ K_v.map (MulAut.conj q'.out).toMonoidHom) *
          ∑' k₀ : K_v ⧸ I_v.subgroupOf K_v,
            iwahoriPsi F d w hwσ k ((q'.out * k₀.out.1)⁻¹ * δ₀ * (q'.out * k₀.out.1))) =
        ∑' q' : DoubleCoset.Quotient (Subgroup.centralizer {δ₀} : Set _) (K_v : Set _),
          commensIndex (maxCompactSubgroup (Subgroup.centralizer {δ₀}))
            (Subgroup.centralizer {δ₀} ⊓ K_v.map (MulAut.conj q'.out).toMonoidHom) *
            ψ_avg (q'.out⁻¹ * δ₀ * q'.out) :=
      tsum_congr fun q' ↦ congrArg (_ * ·) (h2' q')
    rw [lhs_eq, rhs_eq]
    exact orbital_conj_eq v δ P ψ_avg hψ_conj
  rw [hTO_conj, hOK_conj, hOI_conj]
  obtain ⟨hOK₀, hOI₀⟩ := elliptic_orbital_K_and_I_eq hd hd8 hσ w hwσ hram k d_Δ
    ht_le hΔ_ns hΔ_v hk_le hdet_v δ₀ hδ₀ γ₀ hnorm₀
  have hTO₀ :
      ((if Even d_Δ then 1 else 2 : ℕ) : ℂ) *
        (∑' q' : DoubleCoset.Quotient (twistedCentralizer w hwσ γ₀ : Set _) (K_w : Set _),
          commensIndex (maxCompactSubgroup (twistedCentralizer w hwσ γ₀))
            (twistedCentralizer w hwσ γ₀ ⊓ K_w.map (MulAut.conj q'.out).toMonoidHom) *
          matBallFn w k (q'.out⁻¹ * γ₀ * σ_loc q'.out)) =
      2 * (∑ m ∈ Finset.range (d_Δ + 1), (v.q : ℂ) ^ (m / 2)) +
        (if k = d_Δ then 0
         else 2 * localQuadCharVal F d w hwσ t *
           ∑ m ∈ Finset.Icc (k + 1) d_Δ, (v.q : ℂ) ^ (m / 2)) := by
    by_cases hΔ_sq : IsSquare (ι Δ)
    · exact elliptic_twisted_E1_eq hd hd8 h2 hσ w hwσ hram k d_Δ ht_le hΔ_ns hΔ_v
        hk_le hdet_v δ₀ hδ₀ γ₀ hnorm₀ hΔ_sq
    · exact elliptic_twisted_E23_eq hd hd8 hσ w hwσ hram k d_Δ hΔ_ns hΔ_v
        hk_le hdet_v δ₀ hδ₀ γ₀ hnorm₀ hΔ_sq
  let c_Δ : ℕ := if Even d_Δ then 1 else 2
  have hc_ne : (c_Δ : ℂ) ≠ 0 := by
    dsimp only [c_Δ]; split_ifs <;> norm_num
  apply mul_left_cancel₀ hc_ne
  dsimp only [v, σ_loc, K_w, K_v, I_v, Z_γ, Z_δ, γ₀, δ₀, c_Δ] at hTO₀ hOK₀ hOI₀ ⊢
  calc ((if Even d_Δ then 1 else 2 : ℕ) : ℂ) * _ = _ := hTO₀
    _ = 2 * (((if Even d_Δ then 1 else 2 : ℕ) : ℂ) * _) +
          (((if Even d_Δ then 1 else 2 : ℕ) : ℂ) * _) := by rw [← hOK₀, ← hOI₀]
    _ = ((if Even d_Δ then 1 else 2 : ℕ) : ℂ) * (2 * _ + _) := by ring

lemma ramified_base_case_matching {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k : ℕ) (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) :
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
  by_cases hcond : Valued.v (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ≤ 1 ∧
      Valued.v (δ.det : New.LocField (w.below F)) = WithZero.exp (-(k : ℤ))
  · by_cases hs : IsSquare ((δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 -
        4 * (δ.det : New.LocField (w.below F)))
    · exact ramified_base_case_split hd hd8 hσ w hwσ hram k γ δ hreg hnorm hcond.1 hcond.2 hs
    · exact ramified_base_case_elliptic F hd hd8 h2 hσ w hwσ hram k γ δ hreg hnorm hcond.1 hcond.2 hs
  · exact base_case_vanishing_of_not_int_det hd hd8 hσ w hwσ hram k γ δ hnorm hcond

/-- **Exact Haar-weighted Shintani Fundamental Lemma at tamely ramified places** (`e = 2`,
`d ≡ 1 mod 8`) for all `n`-fold convolution powers `(T_w)^{⋆ n} ↔ avg(localRamHeckeTPow n)`. -/
theorem local_twisted_orbital_ramified (d : ℕ) (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (n : ℕ) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let K_v := New.localIntGL (Fin 2) (w.below F)
    let Z_γ : Subgroup (GL (Fin 2) (New.LocField w)) :=
      { carrier := {g | g * γ * (σ_loc g)⁻¹ = γ}, one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) * γ * (σ_loc (a * b))⁻¹ = γ
          calc (a * b) * γ * (σ_loc (a * b))⁻¹ = a * (b * γ * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by rw [map_mul, mul_inv_rev]; group
            _ = a * γ * (σ_loc a)⁻¹ := by rw [hb]
            _ = γ := ha
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = γ
          calc a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = a⁻¹ * (a * γ * (σ_loc a)⁻¹) * σ_loc a := by rw [map_inv, inv_inv, ha]
            _ = γ := by group }
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField (w.below F))) := Subgroup.centralizer {δ}
    let TO (φ : GL (Fin 2) (New.LocField w) → ℂ) : ℂ :=
      ∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        φ (q.out⁻¹ * γ * σ_loc q.out)
    let O (φ : GL (Fin 2) (New.LocField (w.below F)) → ℂ) : ℂ :=
      ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        φ (q.out⁻¹ * δ * q.out)
    TO (localConvPow w K_w (localSphericalHeckeT w) n) =
      O (localKAvg (w.below F) (localRamBaseSubgroup (w.below F))
          (localRamHeckeTPow F d w hwσ n)) := by
  have h2v : Valued.v (2 : New.LocField (w.below F)) = 1 := v_two_eq_one_of_ram hd8 w hram
  exact ramified_reduction_to_ball hd hd8 h2 hσ w hwσ hram
    (fun γ' δ' hreg' hnorm' ↦
      ⟨finite_twistedCentralizer_doubleCoset hd.pos hd8 hσ w hwσ hram γ' δ' hreg' hnorm',
       finite_centralizer_doubleCoset_of_reg (w.below F) h2v δ' hreg'⟩)
    (fun k γ' δ' hreg' hnorm' ↦
      ramified_base_case_matching F hd.pos hd8 h2 hσ w hwσ hram k γ' δ' hreg' hnorm')
    γ δ hreg hnorm n

end Lib.HilbertGalois.QBCR
