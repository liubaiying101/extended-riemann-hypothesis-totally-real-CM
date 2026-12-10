module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalVolume
public import Lib.HilbertGalois.BaseChange.QuatTraceSetupDef
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticOrder
import Lib.HilbertGalois.BaseChange.LocalUnramTestFn
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalHeckeOpsAux3
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupport
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalVolumeAux1
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Global-to-local orbital factorization on `F`

Provides the abstract fiber-and-restricted-product orbital factorization theorem
`factF_abstract_orbital_factorization` (reused on both `F` and `L`) and proves the `F`-side
global orbital factorization `factF_globalOrbitalSum_eq_vol_mul_finprod_F`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section OrbitalFactorizationF

private lemma factF_relIndex_subgroupOf {G : Type*} [Group G] (C M N : Subgroup G) (hNC : N ≤ C) : (M.subgroupOf C).relIndex (N.subgroupOf C) = M.relIndex N := by
  let eN : N ≃* N.subgroupOf C := ⟨⟨fun z ↦ ⟨⟨z.1, hNC z.2⟩, z.2⟩, fun z ↦ ⟨z.1.1, z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  rw [Subgroup.relIndex, Subgroup.relIndex, Subgroup.index_eq_card, Subgroup.index_eq_card]; exact (Nat.card_congr (Quotient.congr eN.toEquiv fun _ _ ↦ by simp only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]; exact Iff.rfl)).symm

/-- **Abstract fiber-and-restricted-product orbital factorization**: given an abelian subgroup
`A ≤ G` containing `Z ≤ H ≤ A` and `T₀` with `Z ≤ H ⊓ T₀`, if `A \ G / ZK` identifies with a
restricted product of local quotients `Q u` along which both the stabilizer index ratio and `Φ`
factor with finite support outside `U₀`, then the global orbital sum over `H \ G / ZK` equals
`(|H \ A / T₀| / [H ∩ T₀ : Z]) * ∏ᶠ u, ∑ᶠ q : Q u, w u q * t u q`. -/
theorem factF_abstract_orbital_factorization {G : Type*} [Group G] {ι : Type*}
    (A H Z T₀ ZK : Subgroup G) (hH : H ≤ A) (hZ : Z ≤ H ⊓ T₀)
    (hZ_ZK : ∀ g : G, Z ≤ ConjAct.toConjAct g • ZK)
    (hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hfin : Finite (DoubleCoset.Quotient (H.subgroupOf A : Set A) (T₀.subgroupOf A : Set A)))
    (hZpos : 0 < (Z.subgroupOf A).relIndex (H.subgroupOf A ⊓ T₀.subgroupOf A))
    (Φ : G → ℂ) (Q : ι → Type*) (base : ∀ u, Q u) (w t : ∀ u, Q u → ℂ)
    (e : DoubleCoset.Quotient (A : Set G) (ZK : Set G) ≃
      {x : ∀ u, Q u // {u | x u ≠ base u}.Finite})
    (hidx : ∀ g : G,
      let S_g := (ConjAct.toConjAct g • ZK).subgroupOf A
      let T₀_A := T₀.subgroupOf A
      0 < T₀_A.relIndex S_g ∧ 0 < S_g.relIndex T₀_A ∧
        ((T₀_A.relIndex S_g : ℂ)⁻¹ * (S_g.relIndex T₀_A : ℂ)) =
          ∏ᶠ u, w u ((e (DoubleCoset.mk A ZK g)).1 u))
    (hΦ_eq : ∀ g : G, Φ g = ∏ᶠ u, t u ((e (DoubleCoset.mk A ZK g)).1 u))
    (U₀ : Finset ι) (hsupp_in : ∀ u ∈ U₀, {q : Q u | t u q ≠ 0}.Finite)
    (hsupp_out : ∀ u ∉ U₀, (∀ q : Q u, t u q ≠ 0 → q = base u) ∧
      w u (base u) = 1 ∧ t u (base u) = 1) :
    (∑ᶠ y : DoubleCoset.Quotient (H : Set G) (ZK : Set G),
      ((Z.relIndex (H ⊓ (ConjAct.toConjAct y.out • ZK)) : ℂ)⁻¹) * Φ y.out) =
    ((Nat.card (DoubleCoset.Quotient (H.subgroupOf A : Set A) (T₀.subgroupOf A : Set A)) : ℂ) /
        ((Z.subgroupOf A).relIndex (H.subgroupOf A ⊓ T₀.subgroupOf A) : ℂ)) *
      ∏ᶠ u : ι, ∑ᶠ q : Q u, w u q * t u q := by
  classical
  let H_A := H.subgroupOf A; let T₀_A := T₀.subgroupOf A; let Z_A := Z.subgroupOf A
  let S_of (g : G) : Subgroup A := (ConjAct.toConjAct g • ZK).subgroupOf A
  have hcommA : ∀ a b : A, a * b = b * a := fun a b ↦ Subtype.ext (hcomm a.1 a.2 b.1 b.2)
  have hZ_A (g : G) : Z_A ≤ H_A ⊓ T₀_A ⊓ S_of g := fun _ ha ↦ ⟨⟨(hZ ha).1, (hZ ha).2⟩, hZ_ZK g ha⟩
  let π (y : DoubleCoset.Quotient (H : Set G) (ZK : Set G)) : DoubleCoset.Quotient (A : Set G) (ZK : Set G) := DoubleCoset.mk A ZK y.out
  have hπ_mk (a : A) (g : G) : π (DoubleCoset.mk H ZK (a.1 * g)) = DoubleCoset.mk A ZK g := by
    obtain ⟨h, hh, k, hk, h_eq⟩ := DoubleCoset.mk_out_eq_mul H ZK (a.1 * g)
    exact (DoubleCoset.eq (H := A) (K := ZK)).mpr ⟨(h * a.1)⁻¹, A.inv_mem (A.mul_mem (hH hh) a.2), k⁻¹, ZK.inv_mem hk, by rw [h_eq]; group⟩
  let fibEquiv (x : DoubleCoset.Quotient (A : Set G) (ZK : Set G)) : DoubleCoset.Quotient (H_A : Set A) (S_of x.out : Set A) ≃ {y : DoubleCoset.Quotient (H : Set G) (ZK : Set G) // π y = x} :=
    Equiv.ofBijective (Quotient.lift (fun a : A ↦ ⟨DoubleCoset.mk H ZK (a.1 * x.out), (hπ_mk a x.out).trans (DoubleCoset.out_eq' x)⟩) fun a₁ a₂ hab ↦ by
      obtain ⟨h, hh, s, hs, h_eq⟩ := DoubleCoset.eq.mp (Quotient.sound hab)
      have hs' : x.out⁻¹ * s.1 * x.out ∈ ZK := by simpa [S_of, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct, inv_inv] using hs
      exact Subtype.ext ((DoubleCoset.eq (H := H) (K := ZK)).mpr ⟨h.1, hh, x.out⁻¹ * s.1 * x.out, hs', by simpa [mul_assoc] using congrArg (· * x.out) (congrArg Subtype.val h_eq)⟩))
      ⟨Quotient.ind₂ fun a₁ a₂ h ↦ by
        obtain ⟨h₀, hh₀, k₀, hk₀, h_eq⟩ := DoubleCoset.eq.mp (Subtype.ext_iff.mp h)
        have hs_mem : ⟨(h₀ * a₁.1)⁻¹ * a₂.1, A.mul_mem (A.inv_mem (A.mul_mem (hH hh₀) a₁.2)) a₂.2⟩ ∈ S_of x.out := by
          simp only [S_of, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
          rw [show x.out⁻¹ * ((h₀ * a₁.1)⁻¹ * a₂.1) * x.out = k₀ by calc _ = x.out⁻¹ * a₁.1⁻¹ * h₀⁻¹ * (a₂.1 * x.out) := by group
            _ = x.out⁻¹ * a₁.1⁻¹ * h₀⁻¹ * (h₀ * (a₁.1 * x.out) * k₀) := by rw [h_eq]
            _ = k₀ := by group]; exact hk₀
        exact (DoubleCoset.eq (H := H_A) (K := S_of x.out)).mpr ⟨⟨h₀, hH hh₀⟩, hh₀, _, hs_mem, Subtype.ext (by dsimp; group)⟩,
      fun ⟨y, hy⟩ ↦ by obtain ⟨a, ha, k, hk, h_eq⟩ := DoubleCoset.eq.mp (hy.trans (DoubleCoset.out_eq' x).symm); exact ⟨DoubleCoset.mk H_A (S_of x.out) ⟨a⁻¹, A.inv_mem ha⟩, Subtype.ext (((DoubleCoset.eq (H := H) (K := ZK)).mpr ⟨1, H.one_mem, k⁻¹, ZK.inv_mem hk, by rw [h_eq]; group⟩).trans (DoubleCoset.out_eq' y))⟩⟩
  have hΦ_fiber (y : DoubleCoset.Quotient (H : Set G) (ZK : Set G)) : Φ y.out = Φ (π y).out := by rw [hΦ_eq, hΦ_eq, DoubleCoset.out_eq']
  have hrel_fiber (y : DoubleCoset.Quotient (H : Set G) (ZK : Set G)) : Z.relIndex (H ⊓ (ConjAct.toConjAct y.out • ZK)) = Z_A.relIndex (H_A ⊓ S_of (π y).out) := by
    obtain ⟨a, ha, k, hk, h_eq⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' (π y)).symm
    have hinf_eq : H ⊓ (ConjAct.toConjAct y.out • ZK) = H ⊓ (ConjAct.toConjAct (π y).out • ZK) := by
      ext z; simp only [Subgroup.mem_inf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
      refine and_congr_right fun hzH ↦ ?_
      rw [show y.out = a⁻¹ * (π y).out * k⁻¹ by rw [h_eq]; group, show (a⁻¹ * (π y).out * k⁻¹)⁻¹ * z * (a⁻¹ * (π y).out * k⁻¹) = k * ((π y).out⁻¹ * (a * z * a⁻¹) * (π y).out) * k⁻¹ by group, show a * z * a⁻¹ = z by rw [hcomm a ha z (hH hzH)]; group]
      exact ⟨fun hz ↦ by simpa [mul_assoc] using ZK.mul_mem (ZK.mul_mem (ZK.inv_mem hk) hz) hk, fun hz ↦ ZK.mul_mem (ZK.mul_mem hk hz) (ZK.inv_mem hk)⟩
    rw [hinf_eq]; exact (factF_relIndex_subgroupOf A Z _ (inf_le_left.trans hH)).symm
  have hfiber_fin_and_val (x : DoubleCoset.Quotient (A : Set G) (ZK : Set G)) : Finite (DoubleCoset.Quotient (H_A : Set A) (S_of x.out : Set A)) ∧ ((Nat.card (DoubleCoset.Quotient (H_A : Set A) (S_of x.out : Set A)) : ℂ) / (Z_A.relIndex (H_A ⊓ S_of x.out) : ℂ)) = (∏ᶠ u, w u ((e x).1 u)) * ((Nat.card (DoubleCoset.Quotient (H_A : Set A) (T₀_A : Set A)) : ℂ) / (Z_A.relIndex (H_A ⊓ T₀_A) : ℂ)) := by
    obtain ⟨hTS, hST, hw_eq⟩ := hidx x.out; rw [DoubleCoset.out_eq'] at hw_eq
    have hratio := abelian_doubleCoset_volume_ratio hcommA H_A T₀_A (S_of x.out) Z_A (hZ_A x.out) hfin hZpos hTS hST; rw [hw_eq] at hratio
    have hcard_pos : 0 < Nat.card (DoubleCoset.Quotient (H_A : Set A) (T₀_A : Set A)) := @Nat.card_pos _ ⟨DoubleCoset.mk H_A T₀_A 1⟩ hfin
    have h_ne0 : (∏ᶠ u, w u ((e x).1 u)) * ((Nat.card (DoubleCoset.Quotient (H_A : Set A) (T₀_A : Set A)) : ℂ) / (Z_A.relIndex (H_A ⊓ T₀_A) : ℂ)) ≠ 0 := by
      rw [← hw_eq]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hTS.ne')) (Nat.cast_ne_zero.mpr hST.ne')) (div_ne_zero (Nat.cast_ne_zero.mpr hcard_pos.ne') (Nat.cast_ne_zero.mpr hZpos.ne'))
    exact ⟨Nat.finite_of_card_ne_zero fun h0 ↦ h_ne0 (by rw [h0, Nat.cast_zero, zero_div] at hratio; exact hratio.symm), hratio⟩
  let GoodQ : Set {q : ∀ u, Q u // {u | q u ≠ base u}.Finite} := {q | (∀ u ∈ U₀, t u (q.1 u) ≠ 0) ∧ (∀ u ∉ U₀, q.1 u = base u)}
  let GoodX : Set (DoubleCoset.Quotient (A : Set G) (ZK : Set G)) := e.symm '' GoodQ
  let e_X_f : GoodX ≃ ((u : U₀) → (hsupp_in u.1 u.2).toFinset) :=
    { toFun := fun x u ↦ ⟨(e x.1).1 u.1, (hsupp_in u.1 u.2).mem_toFinset.mpr (by obtain ⟨q, hq, hqx⟩ := x.2; rw [← hqx, e.apply_symm_apply]; exact hq.1 u.1 u.2)⟩
      invFun := fun f ↦ ⟨e.symm ⟨fun u ↦ if hu : u ∈ U₀ then (f ⟨u, hu⟩).1 else base u, U₀.finite_toSet.subset fun u hu ↦ by by_contra hnu; apply hu; dsimp only; split_ifs; contradiction; rfl⟩, ⟨_, ⟨fun u hu ↦ by simp only [hu, ↓reduceDIte]; exact (hsupp_in u hu).mem_toFinset.mp (f ⟨u, hu⟩).2, fun u hu ↦ by simp [hu]⟩, rfl⟩⟩
      left_inv := fun ⟨x, q, hq, hqx⟩ ↦ Subtype.ext (e.injective (Subtype.ext (funext fun u ↦ by dsimp only; rw [e.apply_symm_apply]; dsimp only; split_ifs with hu; rfl; rw [← hqx, e.apply_symm_apply]; exact (hq.2 u hu).symm)))
      right_inv := fun f ↦ funext fun ⟨u, hu⟩ ↦ Subtype.ext (by simp [e.apply_symm_apply, hu]) }
  let : Fintype GoodX := Fintype.ofEquiv _ e_X_f.symm
  have : ∀ x : DoubleCoset.Quotient (A : Set G) (ZK : Set G), Fintype (DoubleCoset.Quotient (H_A : Set A) (S_of x.out : Set A)) := fun x ↦ @Fintype.ofFinite _ (hfiber_fin_and_val x).1
  have hwt_split (q : {q : ∀ u, Q u // {u | q u ≠ base u}.Finite}) : (∏ᶠ u, w u (q.1 u)) * (∏ᶠ u, t u (q.1 u)) = ∏ᶠ u, (w u (q.1 u) * t u (q.1 u)) := by
    have hm (f : ∀ u, Q u → ℂ) (hf : ∀ u ∉ U₀, f u (base u) = 1) : (Function.mulSupport fun u ↦ f u (q.1 u)).Finite := (q.2.union U₀.finite_toSet).subset fun u hu ↦ by by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, not_or, not_not] at hnot; exact hu (by dsimp only; rw [hnot.1, hf u hnot.2])
    exact (finprod_mul_distrib (hm w fun u hu ↦ (hsupp_out u hu).2.1) (hm t fun u hu ↦ (hsupp_out u hu).2.2)).symm
  have ht_good {q : {q : ∀ u, Q u // {u | q u ≠ base u}.Finite}} (hq : ∏ᶠ u, t u (q.1 u) ≠ 0) : q ∈ GoodQ := by
    let Sq : Finset ι := q.2.toFinset ∪ U₀
    have hsub : Function.mulSupport (fun u ↦ t u (q.1 u)) ⊆ Sq := fun u hu ↦ by by_contra hnot; simp only [Sq, Finset.mem_coe, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hnot; exact hu (by dsimp only; rw [hnot.1, (hsupp_out u hnot.2).2.2])
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at hq
    have hne : ∀ u, t u (q.1 u) ≠ 0 := fun u ↦ if hu : u ∈ Sq then Finset.prod_ne_zero_iff.mp hq u hu else by simp only [Sq, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hu; rw [hu.1, (hsupp_out u hu.2).2.2]; exact one_ne_zero
    exact ⟨fun u _ ↦ hne u, fun u hu ↦ (hsupp_out u hu).1 _ (hne u)⟩
  let embI : ((x : GoodX) × DoubleCoset.Quotient (H_A : Set A) (S_of x.1.out : Set A)) → DoubleCoset.Quotient (H : Set G) (ZK : Set G) := fun p ↦ (fibEquiv p.1.1 p.2).1
  have hembI_inj : Function.Injective embI := by
    rintro ⟨⟨x₁, hx₁⟩, a₁⟩ ⟨⟨x₂, hx₂⟩, a₂⟩ h
    have hx : x₁ = x₂ := by rw [← (fibEquiv x₁ a₁).2, ← (fibEquiv x₂ a₂).2]; exact congrArg π h
    subst hx; exact Sigma.ext rfl (heq_of_eq ((fibEquiv x₁).injective (Subtype.ext h)))
  have hsupp_Y : Function.support (fun y : DoubleCoset.Quotient (H : Set G) (ZK : Set G) ↦ ((Z.relIndex (H ⊓ (ConjAct.toConjAct y.out • ZK)) : ℂ)⁻¹) * Φ y.out) ⊆ Set.range embI := fun y hy ↦ by
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hy; have hyΦ := hy.2; rw [hΦ_fiber, hΦ_eq, DoubleCoset.out_eq'] at hyΦ
    exact ⟨⟨⟨π y, ⟨e (π y), ht_good hyΦ, e.symm_apply_apply _⟩⟩, (fibEquiv (π y)).symm ⟨y, rfl⟩⟩, congrArg Subtype.val ((fibEquiv (π y)).apply_symm_apply ⟨y, rfl⟩)⟩
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image embI) (fun y hy ↦ by simpa using hsupp_Y hy), Finset.sum_image (fun _ _ _ _ h ↦ hembI_inj h), Fintype.sum_sigma]
  have hLHS_eq : ∑ x : GoodX, ∑ a : DoubleCoset.Quotient (H_A : Set A) (S_of x.1.out : Set A), ((Z.relIndex (H ⊓ (ConjAct.toConjAct (fibEquiv x.1 a).1.out • ZK)) : ℂ)⁻¹) * Φ (fibEquiv x.1 a).1.out = ((Nat.card (DoubleCoset.Quotient (H_A : Set A) (T₀_A : Set A)) : ℂ) / (Z_A.relIndex (H_A ⊓ T₀_A) : ℂ)) * ∑ x : GoodX, ∏ᶠ u, (w u ((e x.1).1 u) * t u ((e x.1).1 u)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hterm (a : DoubleCoset.Quotient (H_A : Set A) (S_of x.1.out : Set A)) : ((Z.relIndex (H ⊓ (ConjAct.toConjAct (fibEquiv x.1 a).1.out • ZK)) : ℂ)⁻¹) * Φ (fibEquiv x.1 a).1.out = (Z_A.relIndex (H_A ⊓ S_of x.1.out) : ℂ)⁻¹ * Φ x.1.out := by rw [hrel_fiber, hΦ_fiber]; congr 2 <;> rw [(fibEquiv x.1 a).2]
    have hsum_a : ∑ a : DoubleCoset.Quotient (H_A : Set A) (S_of x.1.out : Set A), ((Z.relIndex (H ⊓ (ConjAct.toConjAct (fibEquiv x.1 a).1.out • ZK)) : ℂ)⁻¹) * Φ (fibEquiv x.1 a).1.out = (Nat.card (DoubleCoset.Quotient (H_A : Set A) (S_of x.1.out : Set A)) : ℂ) * ((Z_A.relIndex (H_A ⊓ S_of x.1.out) : ℂ)⁻¹ * Φ x.1.out) := by simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
    rw [hsum_a, ← mul_assoc, ← div_eq_mul_inv, (hfiber_fin_and_val x.1).2, hΦ_eq, DoubleCoset.out_eq' x.1, mul_assoc, ← hwt_split]; ring
  rw [hLHS_eq]; congr 1
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := U₀) fun u hu ↦ by by_contra hu0; apply hu; dsimp only; rw [finsum_eq_single _ (base u) fun q hq ↦ by simp [by_contra fun h0 ↦ hq ((hsupp_out u hu0).1 q h0)], (hsupp_out u hu0).2.1, (hsupp_out u hu0).2.2, mul_one]]
  have hRHS_in (u : U₀) : (∑ᶠ q : Q u.1, w u.1 q * t u.1 q) = ∑ q : (hsupp_in u.1 u.2).toFinset, w u.1 q.1 * t u.1 q.1 := by rw [finsum_eq_sum_of_support_subset _ (s := (hsupp_in u.1 u.2).toFinset) (fun q hq ↦ (hsupp_in u.1 u.2).mem_toFinset.mpr (right_ne_zero_of_mul hq))]; exact (Finset.sum_coe_sort _ _).symm
  rw [← Finset.prod_coe_sort U₀]; simp_rw [hRHS_in, Fintype.prod_sum]; refine Fintype.sum_equiv e_X_f _ _ fun x ↦ ?_
  obtain ⟨q, hq, hqx⟩ := x.2; have hq_eq : e x.1 = q := by rw [← hqx, e.apply_symm_apply]
  have hsub_x : Function.mulSupport (fun u ↦ w u ((e x.1).1 u) * t u ((e x.1).1 u)) ⊆ U₀ := fun u hu ↦ by by_contra hu0; apply hu; simp only [hq_eq, hq.2 u hu0, (hsupp_out u hu0).2.1, (hsupp_out u hu0).2.2, mul_one]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub_x, ← Finset.prod_coe_sort U₀]; exact Finset.prod_congr rfl fun u _ ↦ rfl

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]
  {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
  {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
  {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ}

omit [NumberField.IsTotallyReal F] in
private lemma factF_comm_loc {u : New.FinPlace F} (γ_u : GL (Fin 2) (New.LocField u)) (hreg_u : γ_u.val.trace ^ 2 ≠ 4 * γ_u.val.det) (a b : GL (Fin 2) (New.LocField u)) (ha : a ∈ locCentralizer γ_u) (hb : b ∈ locCentralizer γ_u) : a * b = b * a := by
  have hc (z : GL (Fin 2) (New.LocField u)) (hz : z ∈ locCentralizer γ_u) : ∃ c r, z.val = c • 1 + r • γ_u.val := (regular_centralizer_eq_span γ_u hreg_u z.val).mp (congrArg Units.val (by calc z * γ_u = z * (z⁻¹ * γ_u * z) := by rw [(hz : z⁻¹ * γ_u * z = γ_u)]
    _ = γ_u * z := by group))
  obtain ⟨c₁, r₁, ha'⟩ := hc a ha; obtain ⟨c₂, r₂, hb'⟩ := hc b hb; refine Units.ext (Matrix.ext fun i j ↦ ?_); simp only [Units.val_mul, ha', hb', Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

omit [NumberField.IsTotallyReal F] in
private lemma factF_unit_disc_inf_sup {u : New.FinPlace F} (γ : GL (Fin 2) (New.LocField u)) (hγ : γ ∈ locMaxCompact u) (hdisc : Valued.v (γ.val.trace ^ 2 - 4 * γ.val.det) = 1) :
    locCentralizer γ ⊓ (locCenter u ⊔ locMaxCompact u) = locCompactModCenter γ := by
  have hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det := fun h ↦ by simp [h] at hdisc
  refine le_antisymm (fun t ⟨htC, htK⟩ ↦ ?_) (sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_left)) (by
    rw [Subgroup.closure_le]; intro t₁ ⟨htC, htr, hdt⟩; refine ⟨htC, Subgroup.mem_sup_right ?_⟩
    obtain ⟨c, r, hcr⟩ := (regular_centralizer_eq_span γ hreg t₁.val).mp (congrArg Units.val (by calc t₁ * γ = t₁ * (t₁⁻¹ * γ * t₁) := by rw [(htC : t₁⁻¹ * γ * t₁ = γ)]
      _ = γ * t₁ := by group))
    have htr_eq : t₁.val.trace = 2 * c + r * γ.val.trace := by simp [hcr, Matrix.trace_fin_two]; ring
    have hdt_eq : t₁.val.det = c ^ 2 + c * r * γ.val.trace + r ^ 2 * γ.val.det := by simp [hcr, Matrix.det_fin_two, Matrix.trace_fin_two]; ring
    have hr2 : Valued.v (r ^ 2 * (γ.val.trace ^ 2 - 4 * γ.val.det)) ≤ 1 := by rw [show r ^ 2 * (γ.val.trace ^ 2 - 4 * γ.val.det) = t₁.val.trace ^ 2 - 4 * t₁.val.det by rw [htr_eq, hdt_eq]; ring]; exact (Valuation.map_sub Valued.v _ _).trans (max_le (by rw [map_pow]; exact pow_le_one' htr 2) (by rw [Valuation.map_mul]; exact mul_le_one' (New.mem_LocInt.mp (natCast_mem (New.LocInt u) 4)) hdt.le))
    rw [Valuation.map_mul, hdisc, mul_one, map_pow] at hr2; have hr : Valued.v r ≤ 1 := (pow_le_one_iff two_ne_zero).mp hr2
    have hγm := (locMaxCompact_mem_iff γ).mp hγ; have hγtr : Valued.v γ.val.trace ≤ 1 := by rw [Matrix.trace_fin_two]; exact (Valuation.map_add Valued.v _ _).trans (max_le (hγm.1 0 0) (hγm.1 1 1))
    have hc : Valued.v c ≤ 1 := by
      by_contra hc_gt; push Not at hc_gt
      have hc2 : Valued.v c < Valued.v (c ^ 2) := by rw [map_pow, sq]; exact lt_mul_of_one_lt_left (zero_lt_one.trans hc_gt) hc_gt
      have hcr_lt : Valued.v (c * r * γ.val.trace) < Valued.v (c ^ 2) := by rw [Valuation.map_mul, Valuation.map_mul]; exact (mul_le_of_le_one_right' hγtr).trans_lt ((mul_le_of_le_one_right' hr).trans_lt hc2)
      have hr2_lt : Valued.v (r ^ 2 * γ.val.det) < Valued.v (c ^ 2) := by rw [Valuation.map_mul, map_pow]; exact (mul_le_one' (pow_le_one' hr 2) hγm.2.le).trans_lt (hc_gt.trans hc2)
      have h12 := Valuation.map_add_eq_of_lt_left Valued.v hcr_lt; rw [hdt_eq, (Valuation.map_add_eq_of_lt_left Valued.v (hr2_lt.trans_eq h12.symm)).trans h12] at hdt; exact not_lt_of_ge hdt.le (hc_gt.trans hc2)
    have h1 (i j : Fin 2) : Valued.v ((1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) ≤ 1 := by fin_cases i <;> fin_cases j <;> simp
    refine (locMaxCompact_mem_iff t₁).mpr ⟨fun i j ↦ ?_, hdt⟩; rw [hcr, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; exact (Valuation.map_add Valued.v _ _).trans (max_le (by rw [Valuation.map_mul]; exact mul_le_one' hc (h1 i j)) (by rw [Valuation.map_mul]; exact mul_le_one' hr (hγm.1 i j)))))
  obtain ⟨z, hz⟩ := (locCenter_sup_maxCompact_mem_iff t).mp htK
  have hzC : Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈ locCentralizer γ := by change (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * γ * _ = γ; rw [← map_inv, Matrix.GeneralLinearGroup.scalar_commute, map_inv, mul_assoc, inv_mul_cancel, mul_one]
  have hkt := (locMaxCompact_mem_iff _).mp hz; have htr' : Valued.v ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * t).val.trace ≤ 1 := by rw [Matrix.trace_fin_two]; exact (Valuation.map_add Valued.v _ _).trans (max_le (hkt.1 0 0) (hkt.1 1 1))
  rw [show t = Matrix.GeneralLinearGroup.scalar (Fin 2) z * ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * t) by group]; exact mul_mem (Subgroup.mem_sup_left ⟨⟨z, rfl⟩, hzC⟩) (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨mul_mem (inv_mem hzC) htC, htr', hkt.2⟩))

omit [NumberField.IsTotallyReal F] in
private lemma factF_unit_disc_support {u : New.FinPlace F} (γ : GL (Fin 2) (New.LocField u)) (hγ : γ ∈ locMaxCompact u) (hdisc : Valued.v (γ.val.trace ^ 2 - 4 * γ.val.det) = 1) (K : Subgroup (GL (Fin 2) (New.LocField u))) (hKu : K = locMaxCompact u) (ω_u : (New.LocField u)ˣ →* ℂˣ)
    (q : DoubleCoset.Quotient (locCentralizer γ : Set (GL (Fin 2) (New.LocField u))) ((locCenter u ⊔ K : Subgroup _) : Set _)) (hq : localDoubleCosetTestFn ω_u K 1 (q.out⁻¹ * γ * q.out) ≠ 0) : q = DoubleCoset.mk _ _ 1 := by
  subst hKu; classical
  have hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det := fun h ↦ by simp [h] at hdisc
  let Q₀ := DoubleCoset.Quotient (locCentralizer γ : Set (GL (Fin 2) (New.LocField u))) ((locCenter u ⊔ locMaxCompact u : Subgroup _) : Set _); let base : Q₀ := DoubleCoset.mk _ _ 1
  have h1 := localOrbitalSum_eq_one_of_unit_disc (1 : (New.LocField u)ˣ →* ℂˣ) (fun _ _ ↦ rfl) γ hγ hdisc
  let f1 : Q₀ → ℝ := fun q' ↦ let S_x := locCentralizer γ ⊓ (ConjAct.toConjAct q'.out • (locCenter u ⊔ locMaxCompact u))
    (((locCompactModCenter γ).relIndex S_x : ℝ)⁻¹ * (S_x.relIndex (locCompactModCenter γ) : ℝ)) * if ∃ z : (New.LocField u)ˣ, (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (q'.out⁻¹ * γ * q'.out) ∈ (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) * {1} * (locMaxCompact u : Set _) then 1 else 0
  have hf1_eq (q' : Q₀) : (f1 q' : ℂ) = ((locCompactModCenter γ).relIndex (locCentralizer γ ⊓ (ConjAct.toConjAct q'.out • (locCenter u ⊔ locMaxCompact u))) : ℂ)⁻¹ * ((locCentralizer γ ⊓ (ConjAct.toConjAct q'.out • (locCenter u ⊔ locMaxCompact u))).relIndex (locCompactModCenter γ) : ℂ) * localDoubleCosetTestFn 1 (locMaxCompact u) 1 (q'.out⁻¹ * γ * q'.out) := by dsimp only [f1, localDoubleCosetTestFn]; split_ifs <;> simp
  have hfin1 := (localOrbitalSum_support_finite_and_commensurable γ hreg (locMaxCompact u) (heckeOpsAux_isOpen_isCompact_locMaxCompact u).1 (heckeOpsAux_isOpen_isCompact_locMaxCompact u).2 1).1
  let S1 : Finset Q₀ := insert base hfin1.toFinset
  have hsum1 : ∑ q' ∈ S1, (f1 q' : ℂ) = 1 := by
    dsimp only [localOrbitalSum] at h1; have hf1_sum : (∑ᶠ q' : Q₀, (f1 q' : ℂ)) = 1 := by simpa only [hf1_eq] using h1
    rw [← hf1_sum]; symm; refine finsum_eq_sum_of_support_subset _ fun q' hq' ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfin1.mem_toFinset.mpr ?_))
    by_contra hneg; apply hq'; dsimp only [f1]; split_ifs with hc; exact absurd hc hneg; simp
  have hbase_w : ((locCompactModCenter γ).relIndex (locCentralizer γ ⊓ (ConjAct.toConjAct base.out • (locCenter u ⊔ locMaxCompact u))) : ℂ)⁻¹ * ((locCentralizer γ ⊓ (ConjAct.toConjAct base.out • (locCenter u ⊔ locMaxCompact u))).relIndex (locCompactModCenter γ) : ℂ) = 1 := by
    obtain ⟨h, hh, k, hk, h_eq⟩ := DoubleCoset.mk_out_eq_mul (locCentralizer γ) (locCenter u ⊔ locMaxCompact u) 1
    have h_eq' : locCentralizer γ ⊓ (ConjAct.toConjAct base.out • (locCenter u ⊔ locMaxCompact u)) = locCentralizer γ ⊓ (locCenter u ⊔ locMaxCompact u) := by
      ext z; simp only [Subgroup.mem_inf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
      refine and_congr_right fun hzC ↦ ?_; have hhz : h⁻¹ * z * h = z := by rw [mul_assoc, ← factF_comm_loc γ hreg h z hh hzC]; group
      rw [h_eq, mul_one, show (h * k)⁻¹ * z * (h * k) = k⁻¹ * (h⁻¹ * z * h) * k by group, hhz]
      exact ⟨fun hz ↦ by simpa [mul_assoc] using (locCenter u ⊔ locMaxCompact u).mul_mem ((locCenter u ⊔ locMaxCompact u).mul_mem hk hz) (inv_mem hk), fun hz ↦ (locCenter u ⊔ locMaxCompact u).mul_mem ((locCenter u ⊔ locMaxCompact u).mul_mem (inv_mem hk) hz) hk⟩
    rw [h_eq', factF_unit_disc_inf_sup γ hγ hdisc, Subgroup.relIndex_self]; simp
  have hbase_t : localDoubleCosetTestFn 1 (locMaxCompact u) 1 (base.out⁻¹ * γ * base.out) = 1 := by
    obtain ⟨h, hh, k, hk, h_eq⟩ := DoubleCoset.mk_out_eq_mul (locCentralizer γ) (locCenter u ⊔ locMaxCompact u) 1
    rw [h_eq, mul_one, show (h * k)⁻¹ * γ * (h * k) = k⁻¹ * (h⁻¹ * γ * h) * k by group, (hh : h⁻¹ * γ * h = γ), unram_testFn_unit_conj 1 (fun _ _ ↦ rfl) _ k hk, unram_testFn_unit_eq 1 (fun _ _ ↦ rfl) (z := 1) (by simpa using hγ)]; simp
  have hf1_base : f1 base = 1 := Complex.ofReal_injective (by rw [hf1_eq, Complex.ofReal_one, hbase_w, hbase_t, mul_one])
  have hsum_er : ∑ q' ∈ S1.erase base, f1 q' = 0 := Complex.ofReal_injective (by rw [Complex.ofReal_sum, ← add_left_inj (f1 base : ℂ), add_comm _ (f1 base : ℂ), Finset.add_sum_erase S1 (fun q' ↦ (f1 q' : ℂ)) (Finset.mem_insert_self _ _), hsum1, hf1_base]; simp)
  by_contra hne_base; have hq_mem := exists_of_localDoubleCosetTestFn_ne_zero hq
  have hpos := (localOrbitalSum_support_finite_and_commensurable γ hreg (locMaxCompact u) (heckeOpsAux_isOpen_isCompact_locMaxCompact u).1 (heckeOpsAux_isOpen_isCompact_locMaxCompact u).2 1).2 q.out
  have hf1_0 := (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦ by dsimp only [f1]; positivity).mp hsum_er q (Finset.mem_erase.mpr ⟨hne_base, Finset.mem_insert_of_mem (hfin1.mem_toFinset.mpr hq_mem)⟩)
  have hf1_pos : 0 < f1 q := by dsimp only [f1]; split_ifs; rw [mul_one]; exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hpos.1)) (Nat.cast_pos.mpr hpos.2)
  exact hf1_pos.ne' hf1_0

private lemma factF_relIndex_prod (S : TwistedTraceSetup Q p σ w_v hw_v x) (γ : Q.D.Carrierˣ) (hcommA : ∀ a b : quatTwistedCentAdelic Q.D (MonoidHom.id _) γ, a * b = b * a)
    (hreg_u : ∀ u, (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))).val.trace ^ 2 ≠ 4 * (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))).val.det)
    (hA_iff : ∀ a : Q.D.QuatAdelic, a ∈ quatTwistedCentAdelic Q.D (MonoidHom.id _) γ ↔ ∀ u, Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u a) ∈ locCentralizer (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))))
    (B : Finset (New.FinPlace F)) (H₁ H₂ : Subgroup (quatTwistedCentAdelic Q.D (MonoidHom.id _) γ)) (K₁ K₂ : ∀ u : New.FinPlace F, Subgroup (locCentralizer (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ)))))
    (hH₁ : ∀ a, a ∈ H₁ ↔ ∀ u, ⟨Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u a.1), (hA_iff a.1).mp a.2 u⟩ ∈ K₁ u) (hH₂ : ∀ a, a ∈ H₂ ↔ ∀ u, ⟨Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u a.1), (hA_iff a.1).mp a.2 u⟩ ∈ K₂ u) (h_eq : ∀ u ∉ B, K₁ u = K₂ u) :
    H₂.relIndex H₁ = ∏ u ∈ B, (K₂ u).relIndex (K₁ u) := by
  classical
  let : ∀ u : B, ((K₂ u.1).subgroupOf (K₁ u.1)).Normal := fun u ↦ ⟨fun n hn y ↦ by change y * n * y⁻¹ ∈ (K₂ u.1).subgroupOf (K₁ u.1); have hc : y * n = n * y := Subtype.ext (Subtype.ext (factF_comm_loc _ (hreg_u u.1) y.1.1 n.1.1 y.1.2 n.1.2)); rw [show y * n * y⁻¹ = n by rw [hc]; group]; exact hn⟩
  let φ_T : H₁ →* ∀ u : B, K₁ u.1 ⧸ ((K₂ u.1).subgroupOf (K₁ u.1)) := { toFun := fun a u ↦ QuotientGroup.mk ⟨⟨_, (hA_iff a.1.1).mp a.1.2 u.1⟩, (hH₁ a.1).mp a.2 u.1⟩, map_one' := funext fun _ ↦ by simp only [OneMemClass.coe_one, map_one]; rfl, map_mul' := fun _ _ ↦ funext fun _ ↦ by simp only [Subgroup.coe_mul, map_mul]; rfl }
  have hsurj : Function.Surjective φ_T := fun q ↦ by
    let g_loc : ∀ u, GL (Fin 2) (New.LocField u) := fun u ↦ if hu : u ∈ B then (q ⟨u, hu⟩).out.1.1 else 1
    obtain ⟨g, hg⟩ := (restricted_prod_K'_F S).2 g_loc (B.finite_toSet.subset fun u hu ↦ by by_contra huB; apply hu; dsimp only [g_loc]; split_ifs; contradiction; exact one_mem _)
    have hgA : g ∈ quatTwistedCentAdelic Q.D (MonoidHom.id _) γ := (hA_iff g).mpr fun u ↦ by rw [hg u]; dsimp only [g_loc]; split_ifs with hu; exact (q ⟨u, hu⟩).out.1.2; exact one_mem _
    have heq : ∀ u, (⟨Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u g), (hA_iff g).mp hgA u⟩ : locCentralizer _) = if hu : u ∈ B then (q ⟨u, hu⟩).out.1 else 1 := fun u ↦ Subtype.ext (by dsimp only; rw [hg u]; dsimp only [g_loc]; split_ifs <;> rfl)
    have hg1 : ⟨g, hgA⟩ ∈ H₁ := (hH₁ ⟨g, hgA⟩).mpr fun u ↦ by rw [heq u]; split_ifs with hu; exact (q ⟨u, hu⟩).out.2; exact one_mem _
    refine ⟨⟨⟨g, hgA⟩, hg1⟩, funext fun ⟨u, hu⟩ ↦ ?_⟩
    have hq_eq : (⟨⟨Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u g), (hA_iff g).mp hgA u⟩, (hH₁ ⟨g, hgA⟩).mp hg1 u⟩ : K₁ u) = (q ⟨u, hu⟩).out := Subtype.ext ((heq u).trans (by dsimp only; split_ifs; rfl))
    change QuotientGroup.mk (s := (K₂ u).subgroupOf (K₁ u)) _ = q ⟨u, hu⟩; rw [hq_eq, QuotientGroup.out_eq']
  have hker : φ_T.ker = H₂.subgroupOf H₁ := by ext a; simp only [MonoidHom.mem_ker, funext_iff, φ_T, MonoidHom.coe_mk, OneHom.coe_mk, Pi.one_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, hH₂]; exact ⟨fun h u ↦ by by_cases hu : u ∈ B; exact h ⟨u, hu⟩; rw [← h_eq u hu]; exact (hH₁ a.1).mp a.2 u, fun h u ↦ h u.1⟩
  let : (H₂.subgroupOf H₁).Normal := ⟨fun n hn y ↦ by change y * n * y⁻¹ ∈ H₂.subgroupOf H₁; have hc : y * n = n * y := Subtype.ext (hcommA y.1 n.1); rw [show y * n * y⁻¹ = n by rw [hc]; group]; exact hn⟩
  have heq_q := (QuotientGroup.quotientKerEquivOfSurjective φ_T hsurj).symm.toEquiv.trans (QuotientGroup.quotientMulEquivOfEq hker).toEquiv
  change (H₂.subgroupOf H₁).index = _; rw [Subgroup.index_eq_card, Nat.card_congr heq_q.symm, Nat.card_pi, ← Finset.prod_coe_sort B]; exact Finset.prod_congr rfl fun u _ ↦ (Subgroup.index_eq_card _).symm

/-- **Global-to-local orbital factorization on `F`**: for regular `γ ∈ Q.Dˣ`, character
`χ = Q.ω * S.η^i`, and a pure restricted-product double-coset test function `g_F` (`g_F u = 1`
outside a finite set `s`), the global orbital sum factors as `quatOrbitalVol * ∏ᶠ u, O_{γ, u}`. -/
theorem factF_globalOrbitalSum_eq_vol_mul_finprod_F (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (hχ_unram : ∀ u : New.FinPlace F, u ∉ Q.S → u ∉ S.Ram_aux →
      ∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 → χ (New.locIdele u z) = 1)
    (s : Finset (New.FinPlace F)) (g_F : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (hsupp : ∀ u, u ∉ s → g_F u = 1) (γ : Q.D.Carrierˣ)
    (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val) :
    let ZK : Subgroup Q.D.QuatAdelic := Q.D.scalarAdelic.range ⊔ S.K'_F
    let H_γ : Subgroup Q.D.QuatAdelic :=
      (globalTwistedCent Q.D (MonoidHom.id _) γ).map Q.D.diagEmb
    let Z_γ : Subgroup Q.D.QuatAdelic :=
      (globalTwistedCent Q.D (MonoidHom.id _) γ ⊓ quatCenterSubgroup Q.D).map Q.D.diagEmb
    (∑ᶠ y : DoubleCoset.Quotient (H_γ : Set Q.D.QuatAdelic) (ZK : Set Q.D.QuatAdelic),
      ((Z_γ.relIndex (H_γ ⊓ (ConjAct.toConjAct y.out • ZK)) : ℂ)⁻¹) *
        ∏ᶠ u : New.FinPlace F, localDoubleCosetTestFn (χ.comp (New.locIdele u)) (S.K'_F_loc u)
          (g_F u) (Units.map (Q.φ u).toMonoidHom
            (Q.D.evalAt u (y.out⁻¹ * Q.D.diagEmb γ * y.out)))) =
    quatOrbitalVol Q.D Q.φ γ *
      ∏ᶠ u : New.FinPlace F,
        let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
        localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
          (localDoubleCosetTestFn (χ.comp (New.locIdele u)) (S.K'_F_loc u) (g_F u)) γ_u := by
  classical
  intro ZK H_γ Z_γ
  let D := Q.D; let proj (u : New.FinPlace F) : D.QuatAdelic →* GL (Fin 2) (New.LocField u) := (Units.map (Q.φ u).toMonoidHom).comp (D.evalAt u)
  let A : Subgroup D.QuatAdelic := quatTwistedCentAdelic D (MonoidHom.id _) γ; let T₀ : Subgroup D.QuatAdelic := quatGlobalRefSubgroupF D Q.φ γ; let γ_u : ∀ u, GL (Fin 2) (New.LocField u) := fun u ↦ proj u (D.diagEmb γ)
  have hproj_inj : ∀ a b : D.QuatAdelic, (∀ u, proj u a = proj u b) → a = b := fun a b h ↦ by
    have hev (u : New.FinPlace F) : D.evalAt u a = D.evalAt u b := Units.ext ((Q.φ u).injective (congrArg Units.val (h u)))
    refine Units.ext (QuaternionAlgebra.ext (by ext1 u; exact congrArg (fun w : (D.atFinPlace u)ˣ ↦ w.val.re) (hev u)) (by ext1 u; exact congrArg (fun w : (D.atFinPlace u)ˣ ↦ w.val.imI) (hev u)) (by ext1 u; exact congrArg (fun w : (D.atFinPlace u)ˣ ↦ w.val.imJ) (hev u)) (by ext1 u; exact congrArg (fun w : (D.atFinPlace u)ˣ ↦ w.val.imK) (hev u)))
  have hA_iff : ∀ a : D.QuatAdelic, a ∈ A ↔ ∀ u, proj u a ∈ locCentralizer (γ_u u) := fun a ↦ ⟨fun ha u ↦ by change (proj u a)⁻¹ * γ_u u * proj u a = γ_u u; rw [← map_inv, ← map_mul, ← map_mul]; exact congrArg (proj u) ha, fun hu ↦ hproj_inj _ _ fun u ↦ by simp only [map_mul, map_inv]; exact hu u⟩
  have hcent (c : Fˣ) : (Units.map (algebraMap F D.Carrier).toMonoidHom c)⁻¹ * γ * Units.map (algebraMap F D.Carrier).toMonoidHom c = γ := by have hc : Units.map (algebraMap F D.Carrier).toMonoidHom c * γ = γ * Units.map (algebraMap F D.Carrier).toMonoidHom c := Units.ext (Algebra.commutes c.val γ.val); rw [mul_assoc, ← hc, ← mul_assoc, inv_mul_cancel, one_mul]
  have hZ_eq : Z_γ = (quatCenterSubgroup D).map D.diagEmb := by dsimp only [Z_γ, D]; rw [show globalTwistedCent Q.D (MonoidHom.id _) γ ⊓ quatCenterSubgroup Q.D = quatCenterSubgroup Q.D from inf_eq_right.mpr fun _ ⟨c, hc⟩ ↦ hc ▸ hcent c]
  have hH_A : H_γ ≤ A := by rintro _ ⟨h, hh, rfl⟩; have hh' : h⁻¹ * γ * h = γ := hh; change (D.diagEmb h)⁻¹ * D.diagEmb γ * D.diagEmb h = D.diagEmb γ; rw [← map_inv, ← map_mul, ← map_mul, hh']
  have hZ_H : Z_γ ≤ H_γ ⊓ T₀ := by
    rw [hZ_eq]; refine le_inf (Subgroup.map_mono fun _ ⟨c, hc⟩ ↦ hc ▸ hcent c) ?_; rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨by change (D.diagEmb _)⁻¹ * D.diagEmb γ * D.diagEmb _ = D.diagEmb γ; rw [← map_inv, ← map_mul, ← map_mul, hcent c], fun u ↦ ?_⟩
    have hsc : proj u (D.diagEmb (Units.map (algebraMap F D.Carrier).toMonoidHom c)) = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (algebraMap F (New.LocField u)).toMonoidHom c) := by
      apply Units.ext; change Q.φ u (algebraMap (New.LocField u) (D.atFinPlace u) (algebraMap F (New.LocField u) c.val)) = _; rw [(Q.φ u).commutes]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]
    exact Subgroup.mem_sup_left ⟨⟨_, hsc.symm⟩, by change (proj u (D.diagEmb _))⁻¹ * proj u (D.diagEmb γ) * proj u (D.diagEmb _) = proj u (D.diagEmb γ); rw [← (proj u).map_inv, ← (proj u).map_mul, ← (proj u).map_mul, ← D.diagEmb.map_inv, ← D.diagEmb.map_mul, ← D.diagEmb.map_mul, hcent c]⟩
  have hZ_ZK : ∀ g : D.QuatAdelic, Z_γ ≤ ConjAct.toConjAct g • ZK := by
    rw [hZ_eq]; rintro g _ ⟨_, ⟨c, rfl⟩, rfl⟩
    have hdz : D.diagEmb (Units.map (algebraMap F D.Carrier).toMonoidHom c) = D.scalarAdelic (New.principalIdele c) := Units.ext (QuaternionAlgebra.ext rfl (by ext1 u; rfl) (by ext1 u; rfl) (by ext1 u; rfl))
    rw [hdz, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct, inv_inv, show g⁻¹ * D.scalarAdelic (New.principalIdele c) * g = D.scalarAdelic (New.principalIdele c) by rw [mul_assoc, show D.scalarAdelic (New.principalIdele c) * g = g * D.scalarAdelic (New.principalIdele c) from Units.ext (QuaternionAlgebra.coe_commutes (New.principalIdele c).val g.val)]; group]; exact Subgroup.mem_sup_left ⟨New.principalIdele c, rfl⟩
  have hcommA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := fun a ha b hb ↦ volumeAux_commute_adelic_of_commute_diag D γ hreg (by have ha' : a⁻¹ * D.diagEmb γ * a = D.diagEmb γ := ha; calc a * D.diagEmb γ = a * (a⁻¹ * D.diagEmb γ * a) := by rw [ha']
    _ = D.diagEmb γ * a := by group) (by have hb' : b⁻¹ * D.diagEmb γ * b = D.diagEmb γ := hb; calc b * D.diagEmb γ = b * (b⁻¹ * D.diagEmb γ * b) := by rw [hb']
    _ = D.diagEmb γ * b := by group)
  obtain ⟨hfinA, hZposA⟩ := finite_centralizer_classSet D Q.D_def Q.𝒪 Q.K Q.K_open Q.K_le Q.φ γ hreg
  have hZK_iff : ∀ k : D.QuatAdelic, k ∈ ZK ↔ ∀ u, proj u k ∈ locCenter u ⊔ S.K'_F_loc u := fun k ↦ ⟨fun hk u ↦ by
    refine (sup_le (fun _ ⟨z, hz⟩ ↦ ?_) (fun _ hk' ↦ Subgroup.mem_sup_right ((mem_K'_F_iff_and_isLocalLevelAt S).1 _ |>.mp hk' _)) : ZK ≤ Subgroup.comap (proj u) (locCenter u ⊔ S.K'_F_loc u)) hk
    rw [← hz]; dsimp only [proj, MonoidHom.comp_apply]; exact Subgroup.mem_sup_left ⟨New.ideleAt u z, (testFnAux_proj_scalarAdelic D Q.φ u z).symm⟩, fun hk ↦ by
    let Bad := ((restricted_prod_K'_F S).1 k).toFinset; let z_loc : ∀ u, (New.LocField u)ˣ := fun u ↦ if u ∈ Bad then (mem_locCenter_sup_iff.mp (hk u)).choose else 1; let z := ∏ u ∈ Bad, New.locIdele u (z_loc u)
    have hk' : (D.scalarAdelic z)⁻¹ * k ∈ S.K'_F := ((mem_K'_F_iff_and_isLocalLevelAt S).1 _).mpr fun u ↦ by
      simp only [map_mul, map_inv]; rw [testFnAux_proj_scalarAdelic, New.ideleAt_prod_locIdele]
      split_ifs with hu
      · obtain ⟨k_u, hk_u, heq⟩ := (mem_locCenter_sup_iff.mp (hk u)).choose_spec; change (Matrix.GeneralLinearGroup.scalar (Fin 2) (z_loc u))⁻¹ * proj u k ∈ S.K'_F_loc u; dsimp only [z_loc]; split_ifs; rw [inv_mul_eq_iff_eq_mul.mpr heq]; exact hk_u
      · rw [map_one, inv_one, one_mul]; by_contra hc; exact hu ((Set.Finite.mem_toFinset _).mpr hc)
    rw [← mul_inv_cancel_left (D.scalarAdelic z) k]; exact mul_mem (Subgroup.mem_sup_left ⟨z, rfl⟩) (Subgroup.mem_sup_right hk')⟩
  let Q_loc (u : New.FinPlace F) := DoubleCoset.Quotient (locCentralizer (γ_u u) : Set (GL (Fin 2) (New.LocField u))) ((locCenter u ⊔ S.K'_F_loc u : Subgroup _) : Set _); let base (u : New.FinPlace F) : Q_loc u := DoubleCoset.mk _ _ 1
  let e : DoubleCoset.Quotient (A : Set D.QuatAdelic) (ZK : Set D.QuatAdelic) ≃ {q : ∀ u, Q_loc u // {u | q u ≠ base u}.Finite} :=
    Equiv.ofBijective (Quotient.lift (fun g ↦ ⟨fun u ↦ DoubleCoset.mk _ _ (proj u g), ((restricted_prod_K'_F S).1 g).subset fun u hu hmem ↦ hu ((DoubleCoset.eq (H := locCentralizer (γ_u u)) (K := locCenter u ⊔ S.K'_F_loc u)).mpr ⟨1, one_mem _, (proj u g)⁻¹, inv_mem (Subgroup.mem_sup_right hmem), by simp⟩)⟩)
      fun g₁ g₂ hab ↦ by obtain ⟨a, ha, k, hk, h_eq⟩ := DoubleCoset.eq.mp (Quotient.sound hab); exact Subtype.ext (funext fun u ↦ (DoubleCoset.eq (H := locCentralizer (γ_u u)) (K := locCenter u ⊔ S.K'_F_loc u)).mpr ⟨proj u a, (hA_iff a).mp ha u, proj u k, (hZK_iff k).mp hk u, by rw [← map_mul, ← map_mul, h_eq]⟩))
      ⟨Quotient.ind₂ fun g₁ g₂ h ↦ by
        have hloc (u : New.FinPlace F) : DoubleCoset.mk (locCentralizer (γ_u u)) (locCenter u ⊔ S.K'_F_loc u) (proj u g₁) = DoubleCoset.mk (locCentralizer (γ_u u)) (locCenter u ⊔ S.K'_F_loc u) (proj u g₂) := congrFun (congrArg Subtype.val h) u
        let Bad := ((restricted_prod_K'_F S).1 g₁).toFinset ∪ ((restricted_prod_K'_F S).1 g₂).toFinset; have hdecomp : ∀ u, ∃ h_u ∈ locCentralizer (γ_u u), ∃ k_u ∈ locCenter u ⊔ S.K'_F_loc u, proj u g₂ = h_u * proj u g₁ * k_u := fun u ↦ DoubleCoset.eq.mp (hloc u)
        obtain ⟨h₀, hh₀⟩ := (restricted_prod_K'_F S).2 (fun u ↦ if u ∈ Bad then (hdecomp u).choose else 1) (Bad.finite_toSet.subset fun u hu ↦ by by_contra hnu; apply hu; have hu' : u ∉ Bad := Finset.mem_coe.not.mp hnu; split_ifs; exact one_mem _)
        obtain ⟨k₀, hk₀⟩ := (restricted_prod_K'_F S).2 (fun u ↦ if u ∈ Bad then (hdecomp u).choose_spec.2.choose else (proj u g₁)⁻¹ * proj u g₂) (Bad.finite_toSet.subset fun u hu ↦ by by_contra hnu; apply hu; have hu' : u ∉ Bad := Finset.mem_coe.not.mp hnu; dsimp only [Bad] at hnu; rw [Finset.mem_coe, Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, not_or] at hnu; split_ifs; exact mul_mem (inv_mem (by_contra fun hc ↦ hnu.1 hc)) (by_contra fun hc ↦ hnu.2 hc))
        have hh₀A : h₀ ∈ A := (hA_iff h₀).mpr fun u ↦ by dsimp only [proj, MonoidHom.comp_apply]; rw [hh₀ u]; split_ifs; exact (hdecomp u).choose_spec.1; exact one_mem _
        have hk₀Z : k₀ ∈ ZK := (hZK_iff k₀).mpr fun u ↦ by dsimp only [proj, MonoidHom.comp_apply]; rw [hk₀ u]; split_ifs with hu; exact (hdecomp u).choose_spec.2.choose_spec.1; dsimp only [Bad] at hu; rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, not_or] at hu; exact Subgroup.mem_sup_right (mul_mem (inv_mem (by_contra fun hc ↦ hu.1 hc)) (by_contra fun hc ↦ hu.2 hc))
        exact (DoubleCoset.eq (H := A) (K := ZK)).mpr ⟨h₀, hh₀A, k₀, hk₀Z, hproj_inj _ _ fun u ↦ by have hh₀' : proj u h₀ = if u ∈ Bad then (hdecomp u).choose else 1 := hh₀ u; have hk₀' : proj u k₀ = if u ∈ Bad then (hdecomp u).choose_spec.2.choose else (proj u g₁)⁻¹ * proj u g₂ := hk₀ u; change proj u g₂ = proj u (h₀ * g₁ * k₀); simp only [map_mul, hh₀', hk₀']; split_ifs with hu; exact (hdecomp u).choose_spec.2.choose_spec.2; group⟩,
      fun ⟨q, hq⟩ ↦ by
        obtain ⟨g, hg⟩ := (restricted_prod_K'_F S).2 (fun u ↦ if q u = base u then 1 else (q u).out) (hq.subset fun u hu hne ↦ hu (by simp [hne, (S.K'_F_loc u).one_mem]))
        refine ⟨DoubleCoset.mk A ZK g, Subtype.ext (funext fun u ↦ ?_)⟩; change DoubleCoset.mk _ _ (proj u g) = q u; dsimp only [proj, MonoidHom.comp_apply]; rw [hg u]; split_ifs with hqu; exact hqu.symm; exact DoubleCoset.out_eq' (q u)⟩
  let Δ : F := (2 * γ.val.re) ^ 2 - 4 * quatNrd γ.val
  have hΔ_fin : {u : New.FinPlace F | Valued.v ((γ_u u).val.trace ^ 2 - 4 * (γ_u u).val.det) ≠ 1}.Finite := by
    refine (Filter.eventually_cofinite.mp ((algebraMap F (New.𝔸f F) Δ).2.and (algebraMap F (New.𝔸f F) Δ⁻¹).2)).subset fun u hu ↦ ?_
    by_contra hnot; simp only [Set.mem_ofPred_eq, not_not] at hnot hu; have htd := volumeAux_trace_det_quatMap (Q.φ u) γ.val
    have heq : (γ_u u).val.trace ^ 2 - 4 * (γ_u u).val.det = algebraMap F (New.LocField u) Δ := by change (Q.φ u (quatMap (algebraMap F (New.LocField u)) γ.val)).trace ^ 2 - 4 * (Q.φ u (quatMap (algebraMap F (New.LocField u)) γ.val)).det = _; rw [htd.1, htd.2]; simp only [Δ, QuatAlg.nrd, map_sub, map_pow, map_mul, map_ofNat]
    have hv1 : Valued.v (algebraMap F (New.LocField u) Δ) ≤ 1 := New.mem_LocInt.mp hnot.1; have hv2 : (Valued.v (algebraMap F (New.LocField u) Δ))⁻¹ ≤ 1 := by rw [← map_inv₀, ← map_inv₀]; exact New.mem_LocInt.mp hnot.2
    rw [inv_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.zero_iff Valued.v).not.mpr ((map_ne_zero_iff _ (algebraMap F (New.LocField u)).injective).mpr (sub_ne_zero.mpr hreg))))] at hv2; exact hu (heq ▸ le_antisymm hv1 hv2)
  let U₀ : Finset (New.FinPlace F) := s ∪ Q.S ∪ S.Ram_aux.toFinset ∪ ((restricted_prod_K'_F S).1 (D.diagEmb γ)).toFinset ∪ hΔ_fin.toFinset
  let w (u : New.FinPlace F) (q : Q_loc u) : ℂ := let S_x := locCentralizer (γ_u u) ⊓ (ConjAct.toConjAct q.out • (locCenter u ⊔ S.K'_F_loc u)); ((locCompactModCenter (γ_u u)).relIndex S_x : ℂ)⁻¹ * (S_x.relIndex (locCompactModCenter (γ_u u)) : ℂ)
  let t (u : New.FinPlace F) (q : Q_loc u) : ℂ := localDoubleCosetTestFn (χ.comp (New.locIdele u)) (S.K'_F_loc u) (g_F u) (q.out⁻¹ * γ_u u * q.out)
  have hreg_u (u : New.FinPlace F) : (γ_u u).val.trace ^ 2 ≠ 4 * (γ_u u).val.det := by
    have htd := volumeAux_trace_det_quatMap (Q.φ u) γ.val; change (Q.φ u (quatMap (algebraMap F (New.LocField u)) γ.val)).trace ^ 2 ≠ 4 * (Q.φ u (quatMap (algebraMap F (New.LocField u)) γ.val)).det; rw [htd.1, htd.2]; intro h
    have h' : algebraMap F (New.LocField u) ((2 * γ.val.re) ^ 2) = algebraMap F (New.LocField u) (4 * quatNrd γ.val) := by
      rw [map_pow]; conv_rhs => rw [map_mul, map_ofNat]
      exact h
    exact hreg ((algebraMap F (New.LocField u)).injective h')
  have hS_out_eq (u : New.FinPlace F) (y : GL (Fin 2) (New.LocField u)) : locCentralizer (γ_u u) ⊓ (ConjAct.toConjAct (DoubleCoset.mk (locCentralizer (γ_u u)) (locCenter u ⊔ S.K'_F_loc u) y).out • (locCenter u ⊔ S.K'_F_loc u)) = locCentralizer (γ_u u) ⊓ (ConjAct.toConjAct y • (locCenter u ⊔ S.K'_F_loc u)) := by
    obtain ⟨h, hh, k, hk, h_eq⟩ := DoubleCoset.mk_out_eq_mul (locCentralizer (γ_u u)) (locCenter u ⊔ S.K'_F_loc u) y
    ext z; simp only [Subgroup.mem_inf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
    refine and_congr_right fun hzC ↦ ?_; have hhz : h⁻¹ * z * h = z := by rw [mul_assoc, ← factF_comm_loc _ (hreg_u u) h z hh hzC]; group
    rw [h_eq, show (h * y * k)⁻¹ * z * (h * y * k) = k⁻¹ * (y⁻¹ * (h⁻¹ * z * h) * y) * k by group, hhz]
    exact ⟨fun hz ↦ by simpa [mul_assoc] using (locCenter u ⊔ S.K'_F_loc u).mul_mem ((locCenter u ⊔ S.K'_F_loc u).mul_mem hk hz) (inv_mem hk), fun hz ↦ (locCenter u ⊔ S.K'_F_loc u).mul_mem ((locCenter u ⊔ S.K'_F_loc u).mul_mem (inv_mem hk) hz) hk⟩
  have hU₀_props (u : New.FinPlace F) (hu : u ∉ U₀) : g_F u = 1 ∧ S.K'_F_loc u = locMaxCompact u ∧ γ_u u ∈ locMaxCompact u ∧ Valued.v ((γ_u u).val.trace ^ 2 - 4 * (γ_u u).val.det) = 1 ∧ (∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 → (χ.comp (New.locIdele u)) z = 1) := by
    simp only [U₀, Finset.mem_union, List.mem_toFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hu; exact ⟨hsupp u hu.1.1.1.1, (S.unram_off_SL u hu.1.1.1.2 hu.1.1.2).1, (S.unram_off_SL u hu.1.1.1.2 hu.1.1.2).1 ▸ hu.1.2, hu.2, hχ_unram u hu.1.1.1.2 hu.1.1.2⟩
  have hidx_glob (g : D.QuatAdelic) : let S_g := (ConjAct.toConjAct g • ZK).subgroupOf A; let T₀_A := T₀.subgroupOf A; 0 < T₀_A.relIndex S_g ∧ 0 < S_g.relIndex T₀_A ∧ ((T₀_A.relIndex S_g : ℂ)⁻¹ * (S_g.relIndex T₀_A : ℂ)) = ∏ᶠ u, w u ((e (DoubleCoset.mk A ZK g)).1 u) := by
    intro S_g T₀_A; let B : Finset (New.FinPlace F) := U₀ ∪ ((restricted_prod_K'_F S).1 g).toFinset
    let T₀_u (u : New.FinPlace F) : Subgroup (locCentralizer (γ_u u)) := (locCompactModCenter (γ_u u)).subgroupOf _; let S_u (u : New.FinPlace F) : Subgroup (locCentralizer (γ_u u)) := (locCentralizer (γ_u u) ⊓ (ConjAct.toConjAct (proj u g) • (locCenter u ⊔ S.K'_F_loc u))).subgroupOf _
    have hMC (u : New.FinPlace F) : locCompactModCenter (γ_u u) ≤ locCentralizer (γ_u u) := sup_le inf_le_right ((Subgroup.closure_le _).mpr fun _ h ↦ h.1)
    have hTu_eq (u : New.FinPlace F) : (T₀_u u).relIndex (S_u u) = (locCompactModCenter (γ_u u)).relIndex (locCentralizer (γ_u u) ⊓ (ConjAct.toConjAct (proj u g) • (locCenter u ⊔ S.K'_F_loc u))) := factF_relIndex_subgroupOf _ _ _ inf_le_left
    have hSu_eq (u : New.FinPlace F) : (S_u u).relIndex (T₀_u u) = (locCentralizer (γ_u u) ⊓ (ConjAct.toConjAct (proj u g) • (locCenter u ⊔ S.K'_F_loc u))).relIndex (locCompactModCenter (γ_u u)) := factF_relIndex_subgroupOf _ _ _ (hMC u)
    have h_eq_off : ∀ u ∉ B, T₀_u u = S_u u := fun u hu ↦ by dsimp only [B] at hu; rw [Finset.mem_union, Set.Finite.mem_toFinset, not_or] at hu; obtain ⟨_, hKu, hγu, hdu, _⟩ := hU₀_props u hu.1; have hu2 : proj u g ∈ S.K'_F_loc u := by_contra fun hc ↦ hu.2 hc; ext z; simp only [T₀_u, S_u, Subgroup.mem_subgroupOf]; rw [Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer (Subgroup.mem_sup_right hu2)), hKu, factF_unit_disc_inf_sup (γ_u u) hγu hdu]
    have hSg_iff : ∀ a : A, a ∈ S_g ↔ ∀ u, ⟨proj u a.1, (hA_iff a.1).mp a.2 u⟩ ∈ S_u u := fun a ↦ by simp only [S_g, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct, inv_inv, hZK_iff, S_u, Subgroup.mem_inf]; exact ⟨fun h u ↦ ⟨(hA_iff a.1).mp a.2 u, by simpa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, map_mul, map_inv] using h u⟩, fun h u ↦ by simpa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, map_mul, map_inv] using (h u).2⟩
    have hT₀_iff : ∀ a : A, a ∈ T₀_A ↔ ∀ u, ⟨proj u a.1, (hA_iff a.1).mp a.2 u⟩ ∈ T₀_u u := fun a ↦ ⟨fun ha u ↦ ha.2 u, fun hu ↦ ⟨a.2, hu⟩⟩
    have hI1 := factF_relIndex_prod S γ (fun a b ↦ Subtype.ext (hcommA a.1 a.2 b.1 b.2)) hreg_u hA_iff B S_g T₀_A S_u T₀_u hSg_iff hT₀_iff (fun u hu ↦ (h_eq_off u hu).symm)
    have hI2 := factF_relIndex_prod S γ (fun a b ↦ Subtype.ext (hcommA a.1 a.2 b.1 b.2)) hreg_u hA_iff B T₀_A S_g T₀_u S_u hT₀_iff hSg_iff h_eq_off
    have hpos_u (u : New.FinPlace F) : 0 < (T₀_u u).relIndex (S_u u) ∧ 0 < (S_u u).relIndex (T₀_u u) := by rw [hTu_eq, hSu_eq]; exact (localOrbitalSum_support_finite_and_commensurable (γ_u u) (hreg_u u) (S.K'_F_loc u) ((isOpen_isCompact_K_loc S).1 u).1 ((isOpen_isCompact_K_loc S).1 u).2 (g_F u)).2 (proj u g)
    refine ⟨hI1 ▸ Finset.prod_pos fun u _ ↦ (hpos_u u).1, hI2 ▸ Finset.prod_pos fun u _ ↦ (hpos_u u).2, ?_⟩
    have hw_eq (u : New.FinPlace F) : w u ((e (DoubleCoset.mk A ZK g)).1 u) = ((T₀_u u).relIndex (S_u u) : ℂ)⁻¹ * ((S_u u).relIndex (T₀_u u) : ℂ) := by change w u (DoubleCoset.mk _ _ (proj u g)) = _; dsimp only [w]; rw [hS_out_eq, hTu_eq, hSu_eq]
    rw [hI1, hI2, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, finprod_eq_prod_of_mulSupport_subset _ (s := B) fun u hu ↦ by by_contra hnu; apply hu; dsimp only; rw [hw_eq u, h_eq_off u hnu, Subgroup.relIndex_self]; simp]; exact Finset.prod_congr rfl fun u _ ↦ (hw_eq u).symm
  have hΦ_eq (g : D.QuatAdelic) : (∏ᶠ u : New.FinPlace F, localDoubleCosetTestFn (χ.comp (New.locIdele u)) (S.K'_F_loc u) (g_F u) (proj u (g⁻¹ * D.diagEmb γ * g))) = ∏ᶠ u, t u ((e (DoubleCoset.mk A ZK g)).1 u) := by
    refine finprod_congr fun u ↦ ?_; let q_u : Q_loc u := DoubleCoset.mk _ _ (proj u g); have hq_u : (e (DoubleCoset.mk A ZK g)).1 u = q_u := rfl; dsimp only [t]; rw [hq_u]
    obtain ⟨h, hh, k, hk, h_eq⟩ := DoubleCoset.mk_out_eq_mul (locCentralizer (γ_u u)) (locCenter u ⊔ S.K'_F_loc u) (proj u g)
    rw [h_eq, show (h * proj u g * k)⁻¹ * γ_u u * (h * proj u g * k) = k⁻¹ * ((proj u g)⁻¹ * (h⁻¹ * γ_u u * h) * proj u g) * k by group, (hh : h⁻¹ * γ_u u * h = γ_u u), localDoubleCosetTestFn_conj_mem_sup _ _ _ _ hk, map_mul, map_mul, map_inv]
  have hsupp_in : ∀ u ∈ U₀, {q : Q_loc u | t u q ≠ 0}.Finite := fun u _ ↦ ((localOrbitalSum_support_finite_and_commensurable (γ_u u) (hreg_u u) (S.K'_F_loc u) ((isOpen_isCompact_K_loc S).1 u).1 ((isOpen_isCompact_K_loc S).1 u).2 (g_F u)).1).subset fun _ hq ↦ exists_of_localDoubleCosetTestFn_ne_zero hq
  have hsupp_out : ∀ u ∉ U₀, (∀ q : Q_loc u, t u q ≠ 0 → q = base u) ∧ w u (base u) = 1 ∧ t u (base u) = 1 := fun u hu ↦ by
    obtain ⟨hg1, hKu, hγu, hdu, hχu⟩ := hU₀_props u hu
    have hw1 : w u (base u) = 1 := by dsimp only [w]; rw [hS_out_eq, ConjAct.toConjAct_one, one_smul, hKu, factF_unit_disc_inf_sup (γ_u u) hγu hdu, Subgroup.relIndex_self]; simp
    have ht1 : t u (base u) = 1 := by dsimp only [t]; rw [hg1]; obtain ⟨h, hh, k, hk, h_eq⟩ := DoubleCoset.mk_out_eq_mul (locCentralizer (γ_u u)) (locCenter u ⊔ S.K'_F_loc u) 1; rw [h_eq, hKu, mul_one, show (h * k)⁻¹ * γ_u u * (h * k) = k⁻¹ * (h⁻¹ * γ_u u * h) * k by group, (hh : h⁻¹ * γ_u u * h = γ_u u), unram_testFn_unit_conj _ hχu _ k (hKu ▸ hk), unram_testFn_unit_eq _ hχu (z := 1) (by simpa using hγu)]; simp
    exact ⟨fun q hq ↦ factF_unit_disc_support (γ_u u) hγu hdu (S.K'_F_loc u) hKu _ q (by dsimp only [t] at hq; rw [hg1] at hq; exact hq), hw1, ht1⟩
  have hfact := factF_abstract_orbital_factorization A H_γ Z_γ T₀ ZK hH_A hZ_H hZ_ZK hcommA hfinA (hZ_eq.symm ▸ hZposA) (fun g ↦ ∏ᶠ u, localDoubleCosetTestFn (χ.comp (New.locIdele u)) (S.K'_F_loc u) (g_F u) (proj u (g⁻¹ * D.diagEmb γ * g))) Q_loc base w t e hidx_glob hΦ_eq U₀ hsupp_in hsupp_out
  dsimp only [quatOrbitalVol, localOrbitalSum]; rw [← hZ_eq]; exact hfact

end OrbitalFactorizationF
end Lib.HilbertGalois.BaseChange
