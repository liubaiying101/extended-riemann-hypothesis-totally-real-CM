module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP27
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP29
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP30
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP31
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP33
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP35
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP37
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP38
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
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

lemma split_orbital_K_and_I_eq {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k : ℕ) (δ : GL (Fin 2) (New.LocField (w.below F)))
    {lam₁ lam₂ : New.LocField (w.below F)} (hne : lam₁ ≠ lam₂)
    (hδ : δ.1 = Matrix.diagonal ![lam₁, lam₂])
    (hlam₁_le : Valued.v lam₁ ≤ 1) (hlam₂_le : Valued.v lam₂ ≤ 1)
    (hdet : Valued.v (δ.det : New.LocField (w.below F)) = WithZero.exp (-(k : ℤ)))
    {c_diff : ℕ} (hdiff : Valued.v (lam₂ - lam₁) = WithZero.exp (-(c_diff : ℤ)))
    (hχ₁ : localQuadCharVal F d w hwσ lam₁ = 1)
    (hχ₂ : localQuadCharVal F d w hwσ lam₂ = 1) :
    let v := w.below F
    let K_v := New.localIntGL (Fin 2) v
    let I_v := localIwahori v
    let Z_δ := Subgroup.centralizer {δ}
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      matBallFn v k (q.out⁻¹ * δ * q.out)) = (v.q : ℂ) ^ c_diff ∧
    (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
      iwahoriPsi F d w hwσ k (p.out⁻¹ * δ * p.out)) = 2 * (v.q : ℂ) ^ c_diff := by
  intro v K_v I_v Z_δ
  have hlam₁_ne : lam₁ ≠ 0 := fun h0 ↦ δ.det.ne_zero (by
    change δ.1.det = 0; rw [hδ, Matrix.det_diagonal, Fin.prod_univ_two]; simp [h0])
  have hlam₂_ne : lam₂ ≠ 0 := fun h0 ↦ δ.det.ne_zero (by
    change δ.1.det = 0; rw [hδ, Matrix.det_diagonal, Fin.prod_univ_two]; simp [h0])
  have hm₁_ex : ∃ m₁ : ℕ, Valued.v lam₁ = WithZero.exp (-(m₁ : ℤ)) := by
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hlam₁_ne)
    have hle : Multiplicative.toAdd a ≤ 0 := by
      have := hlam₁_le; rw [← ha, ← WithZero.coe_one, WithZero.coe_le_coe] at this
      exact Multiplicative.toAdd_le.mpr this
    refine ⟨(-Multiplicative.toAdd a).toNat, ?_⟩
    rw [← ha, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  have hm₂_ex : ∃ m₂ : ℕ, Valued.v lam₂ = WithZero.exp (-(m₂ : ℤ)) := by
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hlam₂_ne)
    have hle : Multiplicative.toAdd a ≤ 0 := by
      have := hlam₂_le; rw [← ha, ← WithZero.coe_one, WithZero.coe_le_coe] at this
      exact Multiplicative.toAdd_le.mpr this
    refine ⟨(-Multiplicative.toAdd a).toNat, ?_⟩
    rw [← ha, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  obtain ⟨m₁, hm₁⟩ := hm₁_ex
  obtain ⟨m₂, hm₂⟩ := hm₂_ex
  have hk_sum : m₁ + m₂ = k := by
    have hprod : WithZero.exp (-((m₁ + m₂ : ℕ) : ℤ)) = WithZero.exp (-(k : ℤ)) := by
      have hdet_eq : (δ.det : New.LocField v) = lam₁ * lam₂ := by
        change δ.1.det = _; rw [hδ, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
      rw [← hdet, hdet_eq, map_mul, hm₁, hm₂, ← WithZero.exp_add]
      congr 1; omega
    have hlog := congrArg Multiplicative.toAdd (WithZero.coe_inj.mp hprod)
    simp only [toAdd_ofAdd] at hlog
    omega
  have hc_ge : min m₁ m₂ ≤ c_diff := by
    have hle : WithZero.exp (-(c_diff : ℤ)) ≤ WithZero.exp (-((min m₁ m₂ : ℕ) : ℤ)) := by
      rw [← hdiff, sub_eq_add_neg]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [hm₂, WithZero.exp_le_exp]; omega
      · rw [Valuation.map_neg, hm₁, WithZero.exp_le_exp]; omega
    rw [WithZero.exp_le_exp] at hle; omega
  let B_c := locIntBallSubgroup v (-(c_diff : ℤ))
  let B₀ := (locIntBallSubgroup v 0).addSubgroupOf B_c
  let V := B_c ⧸ B₀
  have hcardV : Nat.card V = v.q ^ c_diff := by
    simpa [B_c, B₀, V] using card_locIntBall_interval v (a := -(c_diff : ℤ)) (b := 0) (by omega)
  have hfinV : Finite V := Nat.finite_of_card_ne_zero (by
    rw [hcardV]; exact pow_ne_zero c_diff (finPlace_q_pos v).ne')
  let _ : Fintype V := Fintype.ofFinite V
  have hdiag_conj (x : New.LocField v) :
      ((glUpperOne v x)⁻¹ * δ * (glUpperOne v x)).1 = !![lam₁, (lam₁ - lam₂) * x; 0, lam₂] := by
    have hx_inv : (glUpperOne v x)⁻¹.1 = !![1, -x; 0, 1] := by
      have hmul : (glUpperOne v x).1 * !![1, -x; 0, 1] = 1 := by
        rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
        exact ⟨⟨by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two],
          by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two]⟩,
          ⟨by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two],
          by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
      calc ((glUpperOne v x)⁻¹).1 = ((glUpperOne v x)⁻¹).1 * 1 := (Matrix.mul_one _).symm
        _ = ((glUpperOne v x)⁻¹).1 * ((glUpperOne v x).1 * !![1, -x; 0, 1]) := by rw [hmul]
        _ = ((glUpperOne v x)⁻¹ * glUpperOne v x).1 * !![1, -x; 0, 1] := by
            rw [← Matrix.mul_assoc, Units.val_mul]
        _ = !![1, -x; 0, 1] := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hx_mat : (glUpperOne v x).1 = !![1, x; 0, 1] := rfl
    rw [Units.val_mul, Units.val_mul, hx_inv, hδ, hx_mat]
    have hD : Matrix.diagonal ![lam₁, lam₂] = !![lam₁, 0; 0, lam₂] := by
      rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rw [hD, ← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    exact ⟨⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring,
      by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring⟩,
      ⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring,
      by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring⟩⟩
  have hball_one (x : B_c) : matBallFn v k ((glUpperOne v x.1)⁻¹ * δ * (glUpperOne v x.1)) = 1 := by
    dsimp only [matBallFn]
    refine ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨fun i j ↦ ?_, ?_⟩ hnot
    · revert i j; rw [Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
      rw [hdiag_conj]
      refine ⟨⟨hlam₁_le, ?_⟩, ⟨by simp, hlam₂_le⟩⟩
      change Valued.v ((lam₁ - lam₂) * x.1) ≤ 1
      have hsub_v : Valued.v (lam₁ - lam₂) = WithZero.exp (-(c_diff : ℤ)) := by
        rw [show lam₁ - lam₂ = -(lam₂ - lam₁) by ring, Valuation.map_neg, hdiff]
      rw [map_mul, hsub_v]
      have hx_le : Valued.v x.1 ≤ WithZero.exp (c_diff : ℤ) := by
        simpa [B_c, locIntBallSubgroup] using x.2
      calc WithZero.exp (-(c_diff : ℤ)) * Valued.v x.1
          ≤ WithZero.exp (-(c_diff : ℤ)) * WithZero.exp (c_diff : ℤ) := mul_le_mul_of_nonneg_left hx_le zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    · have : ((glUpperOne v x.1)⁻¹ * δ * (glUpperOne v x.1)).det = δ.det := by
        rw [map_mul, map_mul, map_inv, mul_comm _ δ.det, mul_assoc, inv_mul_cancel, mul_one]
      rwa [this]
  refine ⟨?_, ?_⟩
  · rw [split_orbital_avg_eq_sum_V v k δ hne hδ hlam₁_le hlam₂_le hdiff
      (matBallFn v k) (fun g k₁ hk₁ ↦ matBallFn_biinv v k g _ _ (K_v.inv_mem hk₁) hk₁) (fun _ h ↦ h)]
    simp_rw [fun x : V ↦ hball_one x.out]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_eq_nat_card,
      hcardV, Nat.cast_pow]
  · have hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠
        4 * (δ.det : New.LocField v) := by
      have htr : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace = lam₁ + lam₂ := by
        rw [hδ]; simp
      have hdt : (δ.det : New.LocField v) = lam₁ * lam₂ := by
        change δ.1.det = _; rw [hδ, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
      rw [htr, hdt]
      intro h
      exact hne (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination h)))
    rw [orbital_iwahori_eq_K_sum hd hd8 hσ w hwσ hram k δ
      (finite_centralizer_doubleCoset_of_reg v (v_two_eq_one_of_ram hd8 w hram) δ hreg)]
    have hfin_KI : Finite (K_v ⧸ I_v.subgroupOf K_v) :=
      Nat.finite_of_card_ne_zero (by rw [card_localIntGL_quot_localIwahori v]; positivity)
    let _ : Fintype (K_v ⧸ I_v.subgroupOf K_v) := Fintype.ofFinite (K_v ⧸ I_v.subgroupOf K_v)
    let _ : Fintype (New.ResField v) := Fintype.ofFinite (New.ResField v)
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
    have hψ_supp : ∀ g, ψ_avg g ≠ 0 → matBallFn v k g ≠ 0 := fun g hg ↦ by
      dsimp only [ψ_avg] at hg
      rw [tsum_fintype] at hg
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
      obtain ⟨hint_k, hdet_k⟩ := iwahoriPsi_support_ball hd hd8 hσ w hwσ hram k _ hk₀
      have hball_k : matBallFn v k (k₀.out.1⁻¹ * g * k₀.out.1) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hint_k, hdet_k⟩ h
      rw [matBallFn_biinv v k _ _ _ (K_v.inv_mem k₀.out.2) k₀.out.2] at hball_k
      rw [hball_k]; exact one_ne_zero
    have hrhs_rew : (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        ∑' k₀ : K_v ⧸ I_v.subgroupOf K_v,
          iwahoriPsi F d w hwσ k ((q.out * k₀.out.1)⁻¹ * δ * (q.out * k₀.out.1))) =
        ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
          commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          ψ_avg (q.out⁻¹ * δ * q.out) := by
      refine tsum_congr fun q ↦ congrArg (_ * ·) (tsum_congr fun k₀ ↦ by
        congr 1; group)
    rw [hrhs_rew, split_orbital_avg_eq_sum_V v k δ hne hδ hlam₁_le hlam₂_le hdiff ψ_avg hψ_conj hψ_supp]
    have hI_conj_coset (g : GL (Fin 2) (New.LocField v)) (k₀ : K_v) :
        iwahoriPsi F d w hwσ k ((QuotientGroup.mk k₀ : K_v ⧸ I_v.subgroupOf K_v).out.1⁻¹ * g *
          (QuotientGroup.mk k₀ : K_v ⧸ I_v.subgroupOf K_v).out.1) =
        iwahoriPsi F d w hwσ k (k₀.1⁻¹ * g * k₀.1) := by
      have hmk : (k₀⁻¹ * (QuotientGroup.mk k₀ : K_v ⧸ I_v.subgroupOf K_v).out).1 ∈ I_v := by
        change k₀⁻¹ * (QuotientGroup.mk k₀ : K_v ⧸ I_v.subgroupOf K_v).out ∈ I_v.subgroupOf K_v
        exact QuotientGroup.eq.mp (Quotient.out_eq' (QuotientGroup.mk k₀ : K_v ⧸ I_v.subgroupOf K_v)).symm
      let u := (k₀⁻¹ * (QuotientGroup.mk k₀ : K_v ⧸ I_v.subgroupOf K_v).out).1
      have hrep : (QuotientGroup.mk k₀ : K_v ⧸ I_v.subgroupOf K_v).out.1 = k₀.1 * u := by
        dsimp only [u]; rw [Subgroup.coe_mul, InvMemClass.coe_inv]; group
      rw [hrep, show (k₀.1 * u)⁻¹ * g * (k₀.1 * u) = u⁻¹ * (k₀.1⁻¹ * g * k₀.1) * u by group]
      exact iwahoriPsi_conj_I hd hd8 hσ w hwσ hram k _ u hmk
    have hfI_split (x : V) : ψ_avg ((glUpperOne v x.out.1)⁻¹ * δ * (glUpperOne v x.out.1)) =
        iwahoriPsi F d w hwσ k ((glUpperOne v x.out.1)⁻¹ * δ * (glUpperOne v x.out.1)) +
        ∑ c : New.ResField v, iwahoriPsi F d w hwσ k
          ((glUpperOne v x.out.1 * (localIwahoriSwap v c).1)⁻¹ * δ *
            (glUpperOne v x.out.1 * (localIwahoriSwap v c).1)) := by
      dsimp only [ψ_avg]
      rw [tsum_fintype, ← Equiv.sum_comp (localIntGLQuotIwahoriEquiv v).symm, Fintype.sum_option]
      congr 1
      · change iwahoriPsi F d w hwσ k
          ((QuotientGroup.mk (1 : K_v) : K_v ⧸ I_v.subgroupOf K_v).out.1⁻¹ *
            ((glUpperOne v x.out.1)⁻¹ * δ * (glUpperOne v x.out.1)) *
            (QuotientGroup.mk (1 : K_v) : K_v ⧸ I_v.subgroupOf K_v).out.1) = _
        simpa using hI_conj_coset ((glUpperOne v x.out.1)⁻¹ * δ * (glUpperOne v x.out.1)) 1
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        have h1 := hI_conj_coset ((glUpperOne v x.out.1)⁻¹ * δ * (glUpperOne v x.out.1))
          (localIwahoriSwap v c)
        have heq1 : (localIwahoriSwap v c).1⁻¹ * ((glUpperOne v x.out.1)⁻¹ * δ * glUpperOne v x.out.1) *
            (localIwahoriSwap v c).1 =
            (glUpperOne v x.out.1 * (localIwahoriSwap v c).1)⁻¹ * δ *
              (glUpperOne v x.out.1 * (localIwahoriSwap v c).1) := by group
        rw [← heq1]
        exact h1
    simp_rw [hfI_split, Finset.sum_add_distrib]
    obtain ⟨hnone_val, hsome_val⟩ := split_psi_diag_vals hd hd8 hσ w hwσ hram k δ hne hδ hdet
      hdiff hm₁ hm₂ hk_sum hc_ge hχ₁ hχ₂
    let m₀ := min m₁ m₂
    let d₀ := c_diff - m₀
    have hm₀_d₀ : m₀ + d₀ = c_diff := Nat.add_sub_of_le hc_ge
    have hsum1_eq :
        (∑ x : V, iwahoriPsi F d w hwσ k ((glUpperOne v x.out.1)⁻¹ * δ * (glUpperOne v x.out.1))) =
          (v.q : ℂ) ^ c_diff := by
      rw [Finset.sum_congr rfl fun x _ ↦ hnone_val x.out.1]
      rw [split_ball_count_V v (show d₀ ≤ c_diff by omega) ((v.q : ℂ) ^ m₀),
        ← pow_add, add_comm d₀ m₀, hm₀_d₀]
    have hsum2_eq :
        (∑ x : V, ∑ c : New.ResField v, iwahoriPsi F d w hwσ k
          ((glUpperOne v x.out.1 * (localIwahoriSwap v c).1)⁻¹ * δ *
            (glUpperOne v x.out.1 * (localIwahoriSwap v c).1))) = (v.q : ℂ) ^ c_diff := by
      rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun c _ ↦ hsome_val x.out.1 c]
      by_cases hd0 : d₀ = 0
      · have hd0_eq : (d₀ : ℤ) = 0 := by rw [hd0]; rfl
        have hm0_eq : m₀ = c_diff := by omega
        have h0_mem : Valued.v ((0 : V).out.1) ≤ 1 := by
          have hq := AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.eq.mp (Quotient.out_eq' (0 : V)))
          rw [add_zero, AddSubgroup.coe_neg, mem_locIntBallSubgroup_zero, Valuation.map_neg] at hq
          exact hq
        let c₀ : New.ResField v :=
          IsLocalRing.residue (New.LocInt v) ⟨-((0 : V).out.1),
            (by change Valued.v (-((0 : V).out.1)) ≤ 1; rw [Valuation.map_neg]; exact h0_mem)⟩
        have hlt_iff (x : V) (c : New.ResField v) :
            Valued.v (x.out.1 + (repRes v c : New.LocInt v)) < WithZero.exp ((c_diff - min m₁ m₂ : ℕ) : ℤ) ↔
              x = 0 ∧ c = c₀ := by
          change Valued.v (x.out.1 + (repRes v c : New.LocInt v)) < WithZero.exp (d₀ : ℤ) ↔ _
          rw [hd0_eq, WithZero.exp_zero]
          constructor
          · intro hlt
            have hx_le : Valued.v x.out.1 ≤ 1 := by
              rw [show x.out.1 = (x.out.1 + (repRes v c : New.LocInt v)) - (repRes v c : New.LocInt v) by ring,
                sub_eq_add_neg]
              exact (Valuation.map_add _ _ _).trans (max_le hlt.le (by rw [Valuation.map_neg]; exact (repRes v c).2))
            have hx0 : x = 0 := by
              rw [← Quotient.out_eq' x]
              refine QuotientAddGroup.eq.mpr ?_
              rw [add_zero, AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup_zero]
              change Valued.v (-x.out.1) ≤ 1
              rw [Valuation.map_neg]
              exact hx_le
            subst hx0
            refine ⟨rfl, ?_⟩
            rw [← residue_repRes v c]
            dsimp only [c₀]
            rw [eq_comm, ← v_sub_lt_one_iff_residue_eq v]
            change Valued.v (-((0 : V).out.1) - (repRes v c : New.LocInt v)) < 1
            rw [show (-((0 : V).out.1) - (repRes v c : New.LocInt v)) =
                -((0 : V).out.1 + (repRes v c : New.LocInt v)) by ring, Valuation.map_neg]
            exact hlt
          · rintro ⟨rfl, rfl⟩
            change Valued.v ((0 : V).out.1 + (repRes v c₀ : New.LocInt v)) < 1
            rw [show (0 : V).out.1 + (repRes v c₀ : New.LocInt v) =
                (repRes v c₀ : New.LocInt v) - (-((0 : V).out.1)) by ring,
              show (repRes v c₀ : New.LocInt v) - (-((0 : V).out.1)) =
                ((repRes v c₀ : New.LocInt v) : New.LocField v) -
                  ((⟨-((0 : V).out.1),
                    (by change Valued.v (-((0 : V).out.1)) ≤ 1; rw [Valuation.map_neg]; exact h0_mem)⟩ :
                    New.LocInt v) : New.LocField v) by rfl,
              v_sub_lt_one_iff_residue_eq v, residue_repRes v c₀]
        have hsum_rew1 :
            (∑ x : V, ∑ c : New.ResField v,
              if Valued.v (x.out.1 + (repRes v c : New.LocInt v)) < WithZero.exp ((c_diff - min m₁ m₂ : ℕ) : ℤ)
              then (v.q : ℂ) ^ m₀ else 0) =
            ∑ x : V, ∑ c : New.ResField v, if x = 0 ∧ c = c₀ then (v.q : ℂ) ^ m₀ else 0 :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun c _ ↦ by simp only [hlt_iff x c]
        rw [hsum_rew1]
        rw [Finset.sum_eq_single 0 (fun x _ hx0 ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hx0])
            (fun h ↦ absurd (Finset.mem_univ 0) h),
          Finset.sum_eq_single c₀ (fun c _ hc ↦ by simp [hc]) (fun h ↦ absurd (Finset.mem_univ c₀) h)]
        simp only [and_self, ↓reduceIte, hm0_eq]
      · have hd1 : 1 ≤ d₀ := Nat.pos_of_ne_zero hd0
        let d₁ := d₀ - 1
        have hlt_iff (x : V) (c : New.ResField v) :
            Valued.v (x.out.1 + (repRes v c : New.LocInt v)) < WithZero.exp ((c_diff - min m₁ m₂ : ℕ) : ℤ) ↔
              Valued.v x.out.1 ≤ WithZero.exp (d₁ : ℤ) := by
          change Valued.v (x.out.1 + (repRes v c : New.LocInt v)) < WithZero.exp (d₀ : ℤ) ↔ _
          have hexp_lt : ∀ y : New.LocField v,
              Valued.v y < WithZero.exp (d₀ : ℤ) ↔ Valued.v y ≤ WithZero.exp (d₁ : ℤ) := fun y ↦ by
            by_cases hy0 : Valued.v y = 0
            · simp [hy0, WithZero.exp_pos, zero_le]
            · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hy0
              let k_y : ℤ := Multiplicative.toAdd m
              have hm' : Valued.v y = WithZero.exp k_y := by rw [← hm]; rfl
              rw [hm', WithZero.exp_lt_exp, WithZero.exp_le_exp]
              dsimp only [d₁]; omega
          rw [hexp_lt]
          have hrep_le : Valued.v ((repRes v c : New.LocInt v) : New.LocField v) ≤ WithZero.exp (d₁ : ℤ) :=
            (repRes v c).2.trans (WithZero.one_le_exp_iff.mpr (by omega))
          constructor <;> intro hle
          · rw [show x.out.1 = (x.out.1 + (repRes v c : New.LocInt v)) - (repRes v c : New.LocInt v) by ring,
              sub_eq_add_neg]
            exact (Valuation.map_add _ _ _).trans (max_le hle (by rw [Valuation.map_neg]; exact hrep_le))
          · exact (Valuation.map_add _ _ _).trans (max_le hle hrep_le)
        have hsum_rew2 :
            (∑ x : V, ∑ c : New.ResField v,
              if Valued.v (x.out.1 + (repRes v c : New.LocInt v)) < WithZero.exp ((c_diff - min m₁ m₂ : ℕ) : ℤ)
              then (v.q : ℂ) ^ m₀ else 0) =
            (∑ x : V, if Valued.v x.out.1 ≤ WithZero.exp (d₁ : ℤ) then (v.q : ℂ) ^ m₀ else 0) *
              (v.q : ℂ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp_rw [hlt_iff x]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
            New.card_ResField, mul_comm]
        rw [hsum_rew2]
        have hsum_V := split_ball_count_V v (show d₁ ≤ c_diff by dsimp only [d₁]; omega) ((v.q : ℂ) ^ m₀)
        rw [hsum_V, mul_right_comm ((v.q : ℂ) ^ d₁), ← pow_succ,
          show d₁ + 1 = d₀ from by dsimp only [d₁]; omega, ← pow_add, add_comm d₀ m₀, hm₀_d₀]
    rw [hsum1_eq, hsum2_eq, two_mul]

noncomputable def twSplitL {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (μ₁ μ₂ : New.LocField w) (s : ℤ) : New.LocField w →+ New.LocField w :=
  { toFun := fun x ↦ μ₁ * New.locMap (quadExtGalAut F d).toRingHom hwσ x -
      (s : New.LocField w) * μ₂ * x
    map_zero' := by simp
    map_add' := fun x y ↦ by rw [map_add]; ring }

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
