module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP18
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP27
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP29
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP30
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP31
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP45
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP47
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP48
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP49
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP50
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP51Aux2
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

lemma elliptic_orbital_K_and_I_eq {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ : ℕ) {t Δ : New.LocField (w.below F)}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (hk_le : k ≤ d_Δ) (hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)))
    (δ₀ : GL (Fin 2) (New.LocField (w.below F))) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (γ₀ : GL (Fin 2) (New.LocField w))
    (hnorm₀ : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ₀) :
    let v := w.below F
    let K_v := New.localIntGL (Fin 2) v
    let I_v := localIwahori v
    let Z_δ := Subgroup.centralizer {δ₀}
    let c_Δ : ℕ := if Even d_Δ then 1 else 2
    (c_Δ : ℂ) * (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      matBallFn v k (q.out⁻¹ * δ₀ * q.out)) =
      ∑ m ∈ Finset.range (d_Δ + 1), (v.q : ℂ) ^ (m / 2) ∧
    (c_Δ : ℂ) * (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
      iwahoriPsi F d w hwσ k (p.out⁻¹ * δ₀ * p.out)) =
      if k = d_Δ then 0
      else 2 * localQuadCharVal F d w hwσ t *
        ∑ m ∈ Finset.Icc (k + 1) d_Δ, (v.q : ℂ) ^ (m / 2) := by
  intro v K_v I_v Z_δ c_Δ
  let ϖ : (New.LocField v)ˣ := New.uniformizer v
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
  have hreg₀ : δ₀.1.trace ^ 2 ≠ 4 * δ₀.1.det := by
    rw [hδ₀, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    intro h0
    have h4Δ : 4 * Δ = 0 := by linear_combination h0
    exact hΔ_ne ((mul_eq_zero.mp h4Δ).resolve_left (by norm_num))
  let B₀ := locIntBallSubgroup v 0
  let Q (m : ℕ) := B₀ ⧸ (locIntBallSubgroup v (m : ℤ)).addSubgroupOf B₀
  let α_v := {p : Σ m : Fin (d_Δ + 1), Q m.val //
    Valued.v p.2.out.1 ≤ WithZero.exp (-(((p.1.val + 1) / 2 : ℕ) : ℤ))}
  have hfin_Q (m : ℕ) : Finite (Q m) := finite_locIntBall_quot v m
  have hfin_α : Finite α_v := inferInstance
  let _ : Fintype α_v := Fintype.ofFinite _
  let rep : α_v → GL (Fin 2) (New.LocField v) :=
    fun a ↦ glUpperBot v (ϖ ^ (a.1.1.val : ℤ)) 1 a.1.2.out.1
  have hδ_det : Valued.v (δ₀.det : New.LocField v) = WithZero.exp (-(k : ℤ)) := by
    change Valued.v δ₀.1.det = _; rw [hδ₀, Matrix.det_fin_two_of, mul_one, ← sq]; exact hdet_v
  have hdet_conj (g x : GL (Fin 2) (New.LocField v)) :
      ((g⁻¹ * x * g).det : New.LocField v) = x.det :=
    congrArg Units.val (show (g⁻¹ * x * g).det = x.det by
      simp [map_mul, map_inv, mul_comm])
  have hrep_ball (a : α_v) : matBallFn v k ((rep a)⁻¹ * δ₀ * rep a) = 1 := by
    refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨?_, ?_⟩)
    · rw [elliptic_F_conj_δ₀ v δ₀ hδ₀]
      have hx1 : Valued.v a.1.2.out.1 ≤ 1 := (mem_locIntBallSubgroup_zero v).mp a.1.2.out.2
      have hx2 : Valued.v (a.1.2.out.1 ^ 2) ≤ WithZero.exp (-(a.1.1.val : ℤ)) := by
        rw [map_pow]
        calc Valued.v a.1.2.out.1 ^ 2
            ≤ (WithZero.exp (-(((a.1.1.val + 1) / 2 : ℕ) : ℤ))) ^ 2 := pow_le_pow_left' a.2 2
          _ = WithZero.exp (2 • (-(((a.1.1.val + 1) / 2 : ℕ) : ℤ))) := by
              simp only [WithZero.exp]; rw [← WithZero.coe_pow]; rfl
          _ ≤ WithZero.exp (-(a.1.1.val : ℤ)) := WithZero.exp_le_exp.mpr (by simp; omega)
      have hdiff : Valued.v (Δ - a.1.2.out.1 ^ 2) ≤ WithZero.exp (-(a.1.1.val : ℤ)) := by
        have ha_lt := a.1.1.isLt
        rw [sub_eq_add_neg]
        exact (Valuation.map_add _ _ _).trans (max_le
          (hΔ_v.symm ▸ WithZero.exp_le_exp.mpr (by omega)) (by rw [Valuation.map_neg]; exact hx2))
      intro i j; fin_cases i <;> fin_cases j
      · change Valued.v (t - a.1.2.out.1) ≤ 1
        rw [sub_eq_add_neg]
        exact (Valuation.map_add _ _ _).trans (max_le ht_le (by rw [Valuation.map_neg]; exact hx1))
      · change Valued.v ((ϖ : New.LocField v) ^ (-(a.1.1.val : ℤ)) * (Δ - a.1.2.out.1 ^ 2)) ≤ 1
        rw [map_mul, map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
          show (-(a.1.1.val : ℤ)) • (-1 : ℤ) = (a.1.1.val : ℤ) by simp]
        calc WithZero.exp (a.1.1.val : ℤ) * Valued.v (Δ - a.1.2.out.1 ^ 2)
            ≤ WithZero.exp (a.1.1.val : ℤ) * WithZero.exp (-(a.1.1.val : ℤ)) :=
              mul_le_mul_of_nonneg_left hdiff WithZero.exp_pos.le
          _ = 1 := by rw [← WithZero.exp_add]; simp
      · change Valued.v ((ϖ : New.LocField v) ^ (a.1.1.val : ℤ)) ≤ 1
        rw [map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul]
        exact WithZero.exp_le_one_iff.mpr (by simp)
      · change Valued.v (t + a.1.2.out.1) ≤ 1
        exact (Valuation.map_add _ _ _).trans (max_le ht_le hx1)
    · rw [hdet_conj, hδ_det]
  have hfin_sub (m : ℕ) : Finite {x : Q m // Valued.v x.out.1 ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))} :=
    inferInstance
  let _ (m : ℕ) : Fintype {x : Q m // Valued.v x.out.1 ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))} :=
    Fintype.ofFinite _
  have hOK_card : (Fintype.card α_v : ℂ) = ∑ m ∈ Finset.range (d_Δ + 1), (v.q : ℂ) ^ (m / 2) := by
    let e_sig : α_v ≃ Σ m : Fin (d_Δ + 1),
        {x : Q m.val // Valued.v x.out.1 ≤ WithZero.exp (-(((m.val + 1) / 2 : ℕ) : ℤ))} :=
      { toFun := fun a ↦ ⟨a.1.1, ⟨a.1.2, a.2⟩⟩
        invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_eq_nat_card, Nat.card_congr e_sig, Nat.card_eq_fintype_card,
      Fintype.card_sigma, Nat.cast_sum]
    let f_card : ℕ → ℂ := fun m ↦
      (Nat.card {x : Q m // Valued.v x.out.1 ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))} : ℂ)
    simp_rw [Fintype.card_eq_nat_card]
    change ∑ m : Fin (d_Δ + 1), f_card m.val = _
    rw [Fin.sum_univ_eq_sum_range f_card]
    refine Finset.sum_congr rfl fun m _hm ↦ ?_
    dsimp only [f_card]
    rw [card_ball_quot_filter v (show (m + 1) / 2 ≤ m by omega),
      Nat.cast_pow, show m - (m + 1) / 2 = m / 2 by omega]
  have hOK_eq : (c_Δ : ℂ) * (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      matBallFn v k (q.out⁻¹ * δ₀ * q.out)) =
      ∑ m ∈ Finset.range (d_Δ + 1), (v.q : ℂ) ^ (m / 2) := by
    have hsum := elliptic_F_sum_eq hσ w hwσ hram hd8 hd k d_Δ ht_le hΔ_ns hΔ_v hk_le hdet_v
      δ₀ hδ₀ γ₀ hnorm₀ (matBallFn v k)
      (fun g k₁ hk₁ ↦ matBallFn_biinv v k g k₁⁻¹ k₁ (K_v.inv_mem hk₁) hk₁) (fun g hg ↦ hg)
    rw [hsum]
    refine (Finset.sum_congr rfl fun a _ ↦ hrep_ball a).trans ?_
    simp [hOK_card]
  refine ⟨hOK_eq, ?_⟩
  have hfin_KI : Finite (K_v ⧸ I_v.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [card_localIntGL_quot_localIwahori v]; positivity)
  let _ : Fintype (K_v ⧸ I_v.subgroupOf K_v) := Fintype.ofFinite _
  let _ : Fintype (New.ResField v) := Fintype.ofFinite _
  let ψ_avg : GL (Fin 2) (New.LocField v) → ℂ := fun g ↦
    ∑' k₀ : K_v ⧸ I_v.subgroupOf K_v, iwahoriPsi F d w hwσ k (k₀.out.1⁻¹ * g * k₀.out.1)
  have hψ_conj (g k₁ : GL (Fin 2) (New.LocField v)) (hk₁ : k₁ ∈ K_v) :
      ψ_avg (k₁⁻¹ * g * k₁) = ψ_avg g := by
    dsimp only [ψ_avg]
    simp_rw [tsum_fintype]
    let k₁_sub : K_v := ⟨k₁, hk₁⟩
    let e_R : (K_v ⧸ I_v.subgroupOf K_v) ≃ (K_v ⧸ I_v.subgroupOf K_v) :=
      { toFun := fun k₀ ↦ k₁_sub⁻¹ • k₀
        invFun := fun k₀ ↦ k₁_sub • k₀
        left_inv := fun k₀ ↦ smul_inv_smul k₁_sub k₀
        right_inv := fun k₀ ↦ inv_smul_smul k₁_sub k₀ }
    rw [← Equiv.sum_comp e_R]
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    have hq1 : ((k₁_sub⁻¹ * k₀.out : K_v) : K_v ⧸ I_v.subgroupOf K_v) = e_R k₀ := by
      change QuotientGroup.mk (k₁_sub⁻¹ * k₀.out) = k₁_sub⁻¹ • k₀
      rw [show QuotientGroup.mk (k₁_sub⁻¹ * k₀.out) =
          k₁_sub⁻¹ • QuotientGroup.mk k₀.out from rfl,
        show QuotientGroup.mk k₀.out = Quotient.mk'' k₀.out from rfl, Quotient.out_eq']
    have hq2 : (((e_R k₀).out : K_v) : K_v ⧸ I_v.subgroupOf K_v) = e_R k₀ :=
      Quotient.out_eq' (e_R k₀)
    have hrel : ((k₁_sub⁻¹ * k₀.out)⁻¹ * (e_R k₀).out : K_v).1 ∈ I_v := by
      change (k₁_sub⁻¹ * k₀.out)⁻¹ * (e_R k₀).out ∈ I_v.subgroupOf K_v
      rw [← QuotientGroup.eq]
      exact hq1.trans hq2.symm
    let u : GL (Fin 2) (New.LocField v) := (k₀.out.1⁻¹ * k₁) * (e_R k₀).out.1
    have hu : u ∈ I_v := by simpa [u, k₁_sub, mul_assoc] using hrel
    have heq : ((e_R k₀).out.1)⁻¹ * (k₁⁻¹ * g * k₁) * (e_R k₀).out.1 =
        u⁻¹ * (k₀.out.1⁻¹ * g * k₀.out.1) * u := by
      dsimp only [u]; group
    rw [heq]
    exact iwahoriPsi_conj_I hd hd8 hσ w hwσ hram k _ u hu
  have hψ_supp (g : GL (Fin 2) (New.LocField v)) (hg : ψ_avg g ≠ 0) : matBallFn v k g ≠ 0 := by
    dsimp only [ψ_avg] at hg
    rw [tsum_fintype] at hg
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    have hb := iwahoriPsi_support_ball hd hd8 hσ w hwσ hram k _ hk₀
    have hball : matBallFn v k (k₀.out.1⁻¹ * g * k₀.out.1) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hb h
    rw [matBallFn_biinv v k g k₀.out.1⁻¹ k₀.out.1 (K_v.inv_mem k₀.out.2) k₀.out.2] at hball
    rw [hball]; exact one_ne_zero
  have hOI_rew :
      (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        iwahoriPsi F d w hwσ k (p.out⁻¹ * δ₀ * p.out)) =
      ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        ψ_avg (q.out⁻¹ * δ₀ * q.out) := by
    rw [orbital_iwahori_eq_K_sum hd hd8 hσ w hwσ hram k δ₀
      (finite_centralizer_doubleCoset_of_reg v h2v δ₀ hreg₀)]
    refine tsum_congr fun q ↦ congrArg (_ * ·) (tsum_congr fun k₀ ↦ by congr 1; group)
  rw [hOI_rew, elliptic_F_sum_eq hσ w hwσ hram hd8 hd k d_Δ ht_le hΔ_ns hΔ_v hk_le hdet_v
    δ₀ hδ₀ γ₀ hnorm₀ ψ_avg hψ_conj hψ_supp]
  have hI_conj_coset (g : GL (Fin 2) (New.LocField v)) (k₀ : K_v) :
      iwahoriPsi F d w hwσ k (((QuotientGroup.mk k₀ : K_v ⧸ I_v.subgroupOf K_v).out.1)⁻¹ * g *
          (QuotientGroup.mk k₀ : K_v ⧸ I_v.subgroupOf K_v).out.1) =
        iwahoriPsi F d w hwσ k (k₀.1⁻¹ * g * k₀.1) := by
    have hrel := QuotientGroup.eq.mp (Quotient.out_eq' (QuotientGroup.mk k₀ : K_v ⧸ I_v.subgroupOf K_v))
    rw [Subgroup.mem_subgroupOf] at hrel
    let u : GL (Fin 2) (New.LocField v) := (QuotientGroup.mk k₀ : K_v ⧸ I_v.subgroupOf K_v).out.1⁻¹ * k₀.1
    have hu : u ∈ I_v := by simpa [u] using hrel
    have heq : (((QuotientGroup.mk k₀ : K_v ⧸ I_v.subgroupOf K_v).out.1)⁻¹ * g *
          (QuotientGroup.mk k₀ : K_v ⧸ I_v.subgroupOf K_v).out.1) =
        u * (k₀.1⁻¹ * g * k₀.1) * u⁻¹ := by dsimp only [u]; group
    rw [heq, show u * (k₀.1⁻¹ * g * k₀.1) * u⁻¹ = (u⁻¹)⁻¹ * (k₀.1⁻¹ * g * k₀.1) * u⁻¹ by group]
    exact iwahoriPsi_conj_I hd hd8 hσ w hwσ hram k _ u⁻¹ (I_v.inv_mem hu)
  have hψ_split (a : α_v) :
      ψ_avg ((rep a)⁻¹ * δ₀ * rep a) =
        iwahoriPsi F d w hwσ k ((rep a)⁻¹ * δ₀ * rep a) +
        ∑ y : New.ResField v, iwahoriPsi F d w hwσ k
          (((rep a * (localIwahoriSwap v y).1)⁻¹ * δ₀ * (rep a * (localIwahoriSwap v y).1))) := by
    dsimp only [ψ_avg]
    rw [tsum_fintype, ← Equiv.sum_comp (localIntGLQuotIwahoriEquiv v).symm, Fintype.sum_option]
    congr 1
    · change iwahoriPsi F d w hwσ k (((QuotientGroup.mk (1 : K_v) : K_v ⧸ I_v.subgroupOf K_v).out.1)⁻¹ *
          ((rep a)⁻¹ * δ₀ * rep a) * (QuotientGroup.mk (1 : K_v) : K_v ⧸ I_v.subgroupOf K_v).out.1) = _
      rw [hI_conj_coset]; simp
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      change iwahoriPsi F d w hwσ k
          (((QuotientGroup.mk (localIwahoriSwap v y) : K_v ⧸ I_v.subgroupOf K_v).out.1)⁻¹ *
            ((rep a)⁻¹ * δ₀ * rep a) *
            (QuotientGroup.mk (localIwahoriSwap v y) : K_v ⧸ I_v.subgroupOf K_v).out.1) = _
      rw [hI_conj_coset]; congr 1; group
  rw [Finset.sum_congr rfl fun a _ ↦ hψ_split a]
  have hrep_int (a : α_v) : ∀ i j : Fin 2, Valued.v (((rep a)⁻¹ * δ₀ * rep a).1 i j) ≤ 1 := by
    have h1 := hrep_ball a
    dsimp only [matBallFn] at h1
    split_ifs at h1 with h
    · exact h.1
    · exfalso; exact one_ne_zero h1.symm
  have hrep_det (a : α_v) : Valued.v (((rep a)⁻¹ * δ₀ * rep a).det : New.LocField v) =
      WithZero.exp (-(k : ℤ)) := by
    rw [hdet_conj, hδ_det]
  have hswap_mat (a : α_v) (y : New.ResField v) :
      let m := a.1.1.val
      let x' := a.1.2.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) * (repRes v y : New.LocInt v)
      ((rep a * (localIwahoriSwap v y).1)⁻¹ * δ₀ * (rep a * (localIwahoriSwap v y).1)).1 =
        !![t + x', (ϖ : New.LocField v) ^ (m : ℤ);
           (ϖ : New.LocField v) ^ (-(m : ℤ)) * (Δ - x' ^ 2), t - x'] := by
    intro m x'
    obtain ⟨s00, s01, s10, s11⟩ := localIwahoriSwap_entries v y
    obtain ⟨i00, i01, i10, i11⟩ := localIwahoriSwap_inv_entries v y
    have hs_mat : (localIwahoriSwap v y).1.1 = !![((repRes v y : New.LocInt v) : New.LocField v), 1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [s00, s01, s10, s11]
    have hi_mat : ((localIwahoriSwap v y).1⁻¹).1 = !![0, 1; 1, -((repRes v y : New.LocInt v) : New.LocField v)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [i00, i01, i10, i11]
    rw [show (rep a * (localIwahoriSwap v y).1)⁻¹ * δ₀ * (rep a * (localIwahoriSwap v y).1) =
        (localIwahoriSwap v y).1⁻¹ * ((rep a)⁻¹ * δ₀ * rep a) * (localIwahoriSwap v y).1 by group,
      Units.val_mul, Units.val_mul, elliptic_F_conj_δ₀ v δ₀ hδ₀ (m : ℤ) a.1.2.out.1,
      hi_mat, hs_mat]
    rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    dsimp only [ϖ, x']
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, zpow_neg, zpow_natCast]
    exact ⟨⟨by field_simp [(New.uniformizer v).ne_zero]; ring,
        by field_simp [(New.uniformizer v).ne_zero]; ring⟩,
      ⟨by field_simp [(New.uniformizer v).ne_zero]; ring,
        by field_simp [(New.uniformizer v).ne_zero]; ring⟩⟩
  split_ifs with hkd
  · subst hkd
    have hnone_0 (a : α_v) : iwahoriPsi F d w hwσ k ((rep a)⁻¹ * δ₀ * rep a) = 0 := by
      have hconj := elliptic_F_conj_δ₀ v δ₀ hδ₀ (a.1.1.val : ℤ) a.1.2.out.1
      have h0110 : ((rep a)⁻¹ * δ₀ * rep a).1 0 1 * ((rep a)⁻¹ * δ₀ * rep a).1 1 0 =
          Δ - a.1.2.out.1 ^ 2 := by
        rw [hconj]; dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        rw [mul_assoc, mul_comm (Δ - _), ← mul_assoc, ← zpow_add₀ ϖ.ne_zero]; simp
      have h := elliptic_iwahoriPsi_eq hd hd8 hσ w hwσ hram k k ht_le hΔ_ns hΔ_v hk_le hdet_v
        ((rep a)⁻¹ * δ₀ * rep a) (hrep_int a) (hrep_det a)
        (by rw [hconj]; rfl) (by rw [hconj]; rfl) h0110
      simpa using h
    have hsome_0 (a : α_v) (y : New.ResField v) :
        iwahoriPsi F d w hwσ k
          ((rep a * (localIwahoriSwap v y).1)⁻¹ * δ₀ * (rep a * (localIwahoriSwap v y).1)) = 0 := by
      let B := (rep a * (localIwahoriSwap v y).1)⁻¹ * δ₀ * (rep a * (localIwahoriSwap v y).1)
      have hB_eq : B = (localIwahoriSwap v y).1⁻¹ * ((rep a)⁻¹ * δ₀ * rep a) *
          (localIwahoriSwap v y).1 := by dsimp only [B]; group
      have hB_int : ∀ i j : Fin 2, Valued.v (B.1 i j) ≤ 1 := by
        have hb := matBallFn_biinv v k ((rep a)⁻¹ * δ₀ * rep a) (localIwahoriSwap v y).1⁻¹
          (localIwahoriSwap v y).1 (K_v.inv_mem (localIwahoriSwap v y).2) (localIwahoriSwap v y).2
        rw [← hB_eq] at hb
        have h1 : matBallFn v k B = 1 := hb.trans (hrep_ball a)
        dsimp only [matBallFn] at h1
        split_ifs at h1 with h
        · exact h.1
        · exfalso; exact one_ne_zero h1.symm
      have hB_det : Valued.v (B.det : New.LocField v) = WithZero.exp (-(k : ℤ)) := by
        rw [hB_eq, hdet_conj, hrep_det a]
      let x' := a.1.2.out.1 + (ϖ : New.LocField v) ^ (a.1.1.val : ℤ) * (repRes v y : New.LocInt v)
      have hm := hswap_mat a y
      have h0110 : B.1 0 1 * B.1 1 0 = Δ - (-x') ^ 2 := by
        rw [hm]; dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        rw [← mul_assoc, ← zpow_add₀ ϖ.ne_zero]; simp [x']; ring
      have h := elliptic_iwahoriPsi_eq hd hd8 hσ w hwσ hram k k ht_le hΔ_ns hΔ_v hk_le hdet_v B
        hB_int hB_det (by rw [hm]; dsimp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue]; ring)
        (by rw [hm]; dsimp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue]; ring) h0110
      simpa [B] using h
    simp_rw [hnone_0, zero_add]
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      rw [hsome_0 a y]
  · have hk_lt : k < d_Δ := lt_of_le_of_ne hk_le hkd
    have hΔ_lt : Valued.v Δ < Valued.v (t ^ 2 - Δ) := by
      rw [hΔ_v, hdet_v]; exact WithZero.exp_lt_exp.mpr (by omega)
    have ht2_v : Valued.v (t ^ 2) = WithZero.exp (-(k : ℤ)) := by
      rw [show t ^ 2 = (t ^ 2 - Δ) + Δ by ring, Valued.v.map_add_of_distinct_val hΔ_lt.ne',
        max_eq_left hΔ_lt.le, hdet_v]
    have hk_even : Even k := by
      have ht_ne : t ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (a := -(k : ℤ)) (by simpa [h0] using ht2_v.symm)
      obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ht_ne)
      rw [map_pow, ← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at ht2_v
      have hlog := congrArg Multiplicative.toAdd ht2_v
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
      exact ⟨(-Multiplicative.toAdd r).toNat, by omega⟩
    let m_t : ℕ := k / 2
    have hm_t_2 : 2 * m_t = k := by obtain ⟨s, rfl⟩ := hk_even; dsimp only [m_t]; omega
    let val := (v.q : ℂ) ^ m_t * localQuadCharVal F d w hwσ t
    have hnone_sum : (∑ a : α_v, iwahoriPsi F d w hwσ k ((rep a)⁻¹ * δ₀ * rep a)) =
        val * ∑ m ∈ Finset.Icc (m_t + 1) (d_Δ - m_t), (v.q : ℂ) ^ ((m - m_t) / 2) :=
      elliptic_K_and_I_none_sum hd hd8 hσ w hwσ hram k d_Δ ht_le hΔ_ns hΔ_v hk_le hkd hdet_v
        δ₀ hδ₀ hm_t_2 hk_lt hrep_int hrep_det
    have hsome_sum : (∑ a : α_v, ∑ y : New.ResField v, iwahoriPsi F d w hwσ k
          ((rep a * (localIwahoriSwap v y).1)⁻¹ * δ₀ * (rep a * (localIwahoriSwap v y).1))) =
        val * ∑ m ∈ Finset.Icc (m_t + 1) (d_Δ - m_t), (v.q : ℂ) ^ ((m - m_t) / 2) :=
      elliptic_K_and_I_some_sum hd hd8 hσ w hwσ hram k d_Δ ht_le hΔ_ns hΔ_v hk_le hkd hdet_v
        δ₀ hm_t_2 hk_lt hrep_ball hrep_det hswap_mat
    simp_rw [Finset.sum_add_distrib, hnone_sum, hsome_sum, ← two_mul]
    rw [show 2 * (val * ∑ m ∈ Finset.Icc (m_t + 1) (d_Δ - m_t), (v.q : ℂ) ^ ((m - m_t) / 2)) =
        2 * localQuadCharVal F d w hwσ t *
          ((v.q : ℂ) ^ m_t * ∑ m ∈ Finset.Icc (m_t + 1) (d_Δ - m_t), (v.q : ℂ) ^ ((m - m_t) / 2)) by
        dsimp only [val]; ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ m + m_t)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; exact ⟨by omega, by omega⟩)
      (fun a _ b _ h ↦ by omega)
      (fun n hn ↦ ⟨n - m_t, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hn; omega), by
        rw [Finset.mem_Icc] at hn; omega⟩)
      (fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        rw [← pow_add, show m_t + (m - m_t) / 2 = (m + m_t) / 2 by omega])

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
