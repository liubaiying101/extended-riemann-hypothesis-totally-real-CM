module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchLoc
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfold
import Lib.Speed

/-!
# Elliptic local fiber unfolding to vertex sums on `G₂ ⧸ (Z_loc ⊔ K₂)`

Provides `unfold_local_fiber_elliptic`.
-/

@[expose] public section
noncomputable section

open scoped Classical Pointwise

namespace Lib.HilbertGalois.SJL

/-- Elliptic local fiber unfolding: rewrites the Haar-weighted double-coset sum as a vertex sum
over `G₂ ⧸ (Z_loc ⊔ K₂)`. -/
theorem unfold_local_fiber_elliptic {G₂ : Type*} [Group G₂] (T_loc : Subgroup G₂)
    (hT_comm : ∀ a b : T_loc, a * b = b * a)
    (Z_loc K₂ : Subgroup G₂) (hZ_cent : Z_loc ≤ Subgroup.center G₂) (hZ_le : Z_loc ≤ T_loc)
    (L Z : Subgroup T_loc) (hZL : Z ≤ L)
    (hZ_K₂ : ∀ g : G₂, Z ≤ (K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype)
    (hfin_LU : ∀ g : G₂, Finite (T_loc ⧸ (L ⊔ (K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype)))
    (hfin_LZ : ∀ g : G₂, Finite ((L ⊓ (K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype : Subgroup T_loc) ⧸
      Z.subgroupOf _))
    (hfin_U1 : ∀ g : G₂, Finite (((K₂.map (MulAut.conj (1 : G₂)).toMonoidHom).comap T_loc.subtype) ⧸
      (((K₂.map (MulAut.conj (1 : G₂)).toMonoidHom).comap T_loc.subtype) ⊓
        ((K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype)).subgroupOf _))
    (hfin_U2 : ∀ g : G₂, Finite (((K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype) ⧸
      (((K₂.map (MulAut.conj (1 : G₂)).toMonoidHom).comap T_loc.subtype) ⊓
        ((K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype)).subgroupOf _))
    (hfin_H : ∀ g : G₂, Finite (T_loc ⧸ ((Z_loc ⊔ K₂).map (MulAut.conj g).toMonoidHom).comap T_loc.subtype))
    (f₂ : G₂ → ℂ)
    (hf_T : ∀ t ∈ T_loc, ∀ g, f₂ (t * g) = f₂ g)
    (hf_K : ∀ u ∈ Z_loc ⊔ K₂, ∀ g, f₂ (g * u) = f₂ g)
    (hsupp : Set.Finite {p : Quotient (sjlDoubleCoset T_loc.subtype K₂ L) | f₂ p.out ≠ 0}) :
    let K_tree : Subgroup G₂ := Z_loc ⊔ K₂
    let U₁ : Subgroup T_loc := (K₂.map (MulAut.conj (1 : G₂)).toMonoidHom).comap T_loc.subtype
    let H₁ : Subgroup T_loc := (K_tree.map (MulAut.conj (1 : G₂)).toMonoidHom).comap T_loc.subtype
    ∑' p : Quotient (sjlDoubleCoset T_loc.subtype K₂ L),
        ((Nat.card (sjlStab T_loc.subtype K₂ L p.out ⧸ Z.subgroupOf (sjlStab T_loc.subtype K₂ L p.out)) : ℂ)⁻¹) *
          f₂ p.out =
      ((Nat.card (T_loc ⧸ (L ⊔ U₁)) : ℂ) /
        ((Nat.card ((L ⊓ U₁ : Subgroup T_loc) ⧸ Z.subgroupOf (L ⊓ U₁)) : ℂ) *
          (Nat.card (T_loc ⧸ H₁) : ℂ))) *
        ∑' r : G₂ ⧸ K_tree, f₂ r.out := by
  intro K_tree U₁ H₁
  let _ : CommGroup T_loc := { (inferInstance : Group T_loc) with mul_comm := hT_comm }
  have hsp := unfold_local_fiber_split T_loc hT_comm Z_loc K₂ hZ_cent hZ_le L Z hZL hZ_K₂ hfin_LU hfin_LZ
    hfin_U1 hfin_U2 f₂ hf_T hf_K hsupp
  dsimp only at hsp; rw [hsp]
  let H₀ : Subgroup G₂ := T_loc ⊓ K_tree
  let H (g : G₂) : Subgroup T_loc := (K_tree.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype
  let q_of : G₂ ⧸ K_tree → DoubleCoset.Quotient (T_loc : Set G₂) (K_tree : Set G₂) :=
    fun r ↦ Quotient.liftOn' r (fun g ↦ DoubleCoset.mk T_loc K_tree g) fun g₁ g₂ h ↦
      DoubleCoset.eq.mpr ⟨1, T_loc.one_mem, g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp h, by group⟩
  have hf_q (r : G₂ ⧸ K_tree) : f₂ r.out = f₂ (q_of r).out := by
    have hmk : DoubleCoset.mk T_loc K_tree (q_of r).out = DoubleCoset.mk T_loc K_tree r.out :=
      (DoubleCoset.out_eq' (q_of r)).trans (congrArg q_of (QuotientGroup.out_eq' r)).symm
    obtain ⟨t, ht, u, hu, htu⟩ := DoubleCoset.eq.mp hmk
    rw [htu, hf_K u hu, hf_T t ht]
  have hfib_eq (q : DoubleCoset.Quotient (T_loc : Set G₂) (K_tree : Set G₂)) :
      Nonempty ((T_loc ⧸ H q.out) ≃ {r : G₂ ⧸ K_tree // q_of r = q}) := by
    let toR (c : T_loc ⧸ H q.out) : {r : G₂ ⧸ K_tree // q_of r = q} :=
      Quotient.liftOn' c
        (fun t ↦ ⟨QuotientGroup.mk (t.1 * q.out), by
          change DoubleCoset.mk T_loc K_tree (t.1 * q.out) = q
          exact (DoubleCoset.eq.mpr ⟨t.1, t.2, 1, K_tree.one_mem, by simp⟩).symm.trans (DoubleCoset.out_eq' q)⟩)
        fun t₁ t₂ ht ↦ Subtype.ext <| QuotientGroup.eq.mpr <| by
          obtain ⟨u, hu, hut⟩ := QuotientGroup.leftRel_apply.mp ht
          have heq : (t₁.1 * q.out)⁻¹ * (t₂.1 * q.out) = u := by
            have h1 : q.out * u * q.out⁻¹ = (t₁⁻¹ * t₂).1 := hut
            calc (t₁.1 * q.out)⁻¹ * (t₂.1 * q.out) = q.out⁻¹ * (t₁.1⁻¹ * t₂.1) * q.out := by group
              _ = q.out⁻¹ * (q.out * u * q.out⁻¹) * q.out := by rw [h1]; rfl
              _ = u := by group
          rwa [heq]
    refine ⟨Equiv.ofBijective toR ⟨fun c₁ c₂ h ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩⟩
    · induction c₁ using Quotient.inductionOn' with | h t₁ =>
      induction c₂ using Quotient.inductionOn' with | h t₂ =>
      have hk : (t₁.1 * q.out)⁻¹ * (t₂.1 * q.out) ∈ K_tree := QuotientGroup.eq.mp (congrArg Subtype.val h)
      exact QuotientGroup.eq.mpr ⟨_, hk, by simp [MulAut.conj_apply]; group⟩
    · have hmk : DoubleCoset.mk T_loc K_tree q.out = DoubleCoset.mk T_loc K_tree r.out :=
        (DoubleCoset.out_eq' q).trans (hr.symm.trans (congrArg q_of (QuotientGroup.out_eq' r)).symm)
      obtain ⟨t, ht, u, hu, htu⟩ := DoubleCoset.eq.mp hmk
      refine ⟨QuotientGroup.mk ⟨t, ht⟩, Subtype.ext ?_⟩
      change QuotientGroup.mk (t * q.out) = r
      rw [← QuotientGroup.out_eq' r, QuotientGroup.eq, htu]
      simpa [mul_assoc] using hu
  let π : Quotient (sjlDoubleCoset T_loc.subtype K₂ L) →
      DoubleCoset.Quotient (T_loc : Set G₂) (K_tree : Set G₂) :=
    fun p ↦ Quotient.liftOn' p (fun g ↦ DoubleCoset.mk T_loc K_tree g) fun g₁ g₂ ⟨l, k, h⟩ ↦
      DoubleCoset.eq.mpr ⟨l.1.1, l.1.2, k.1, Subgroup.mem_sup_right k.2, h⟩
  let S_q : Finset (DoubleCoset.Quotient (T_loc : Set G₂) (K_tree : Set G₂)) := hsupp.toFinset.image π
  have hzero_q (q : DoubleCoset.Quotient (T_loc : Set G₂) (K_tree : Set G₂)) (hq : q ∉ S_q) : f₂ q.out = 0 := by
    by_contra hne; apply hq
    let p := Quotient.mk (sjlDoubleCoset T_loc.subtype K₂ L) q.out
    have hπp : π p = q := DoubleCoset.out_eq' q
    have hfp : f₂ p.out = f₂ q.out := by
      have hmk : DoubleCoset.mk T_loc K_tree q.out = DoubleCoset.mk T_loc K_tree p.out :=
        (DoubleCoset.out_eq' q).trans (hπp.symm.trans (congrArg π (Quotient.out_eq p)).symm)
      obtain ⟨t, ht, u, hu, htu⟩ := DoubleCoset.eq.mp hmk
      rw [htu, hf_K u hu, hf_T t ht]
    exact Finset.mem_image.mpr ⟨p, hsupp.mem_toFinset.mpr (by change f₂ p.out ≠ 0; rwa [hfp]), hπp⟩
  have hsupp_r : Set.Finite {r : G₂ ⧸ K_tree | f₂ r.out ≠ 0} := by
    refine (S_q.finite_toSet.biUnion (t := fun q ↦ {r : G₂ ⧸ K_tree | q_of r = q}) fun q _ ↦ ?_).subset
      fun r hr ↦ Set.mem_iUnion₂.mpr ⟨q_of r, by by_contra hq; exact hr (by rw [hf_q, hzero_q _ hq]), rfl⟩
    obtain ⟨e⟩ := hfib_eq q
    have _ : Finite (T_loc ⧸ H q.out) := hfin_H q.out
    have _ : Finite {r : G₂ ⧸ K_tree // q_of r = q} := Finite.of_equiv _ e
    exact Set.finite_coe_iff.mp inferInstance
  have hsum_r : ∑' r : G₂ ⧸ K_tree, f₂ r.out =
      ∑ q ∈ S_q, (Nat.card (T_loc ⧸ H q.out) : ℂ) * f₂ q.out := by
    rw [tsum_eq_sum (s := hsupp_r.toFinset) fun r hr ↦ by by_contra h0; exact hr (hsupp_r.mem_toFinset.mpr h0),
      ← Finset.sum_fiberwise_of_maps_to (s := hsupp_r.toFinset) (t := S_q) (g := q_of)
        (fun r hr ↦ by by_contra hq; exact (hsupp_r.mem_toFinset.mp hr) (by rw [hf_q, hzero_q _ hq]))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hfq : f₂ q.out = 0
    · rw [hfq, mul_zero]
      exact Finset.sum_eq_zero fun r hr ↦ by rw [hf_q, (Finset.mem_filter.mp hr).2, hfq]
    · obtain ⟨e⟩ := hfib_eq q
      have _ : Finite (T_loc ⧸ H q.out) := hfin_H q.out
      let _ := Fintype.ofFinite (T_loc ⧸ H q.out)
      let eSub : ↥(hsupp_r.toFinset.filter fun r ↦ q_of r = q) ≃ {r : G₂ ⧸ K_tree // q_of r = q} :=
        ⟨fun r ↦ ⟨r.1, (Finset.mem_filter.mp r.2).2⟩,
         fun r ↦ ⟨r.1, Finset.mem_filter.mpr ⟨hsupp_r.mem_toFinset.mpr (by
           change f₂ r.1.out ≠ 0; rw [hf_q, r.2]; exact hfq), r.2⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hcard : (hsupp_r.toFinset.filter fun r ↦ q_of r = q).card = Nat.card (T_loc ⧸ H q.out) := by
        rw [← Fintype.card_coe, Fintype.card_congr (eSub.trans e.symm), Nat.card_eq_fintype_card]
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [hf_q, (Finset.mem_filter.mp hr).2]
  rw [hsum_r, tsum_eq_sum (s := S_q) fun q hq ↦ by rw [hzero_q q hq, mul_zero],
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let H_g : Subgroup G₂ := T_loc ⊓ K_tree.map (MulAut.conj q.out).toMonoidHom
  have hrel1 : Nat.card (H₁ ⧸ (H₁ ⊓ H q.out).subgroupOf H₁) * Nat.card (T_loc ⧸ H₁) =
      Nat.card (T_loc ⧸ (H₁ ⊓ H q.out)) := Subgroup.relIndex_mul_index inf_le_left
  have hrelg : Nat.card (H q.out ⧸ (H₁ ⊓ H q.out).subgroupOf (H q.out)) * Nat.card (T_loc ⧸ H q.out) =
      Nat.card (T_loc ⧸ (H₁ ⊓ H q.out)) := Subgroup.relIndex_mul_index inf_le_right
  have heq0 : ∀ x : T_loc, x ∈ H₁ ↔ x.1 ∈ H₀ := fun x ↦ by
    simp only [H₁, H₀, Subgroup.mem_comap, Subgroup.mem_map, Subgroup.coe_subtype, Subgroup.mem_inf,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, one_mul, inv_one, mul_one, exists_eq_right, x.2, true_and]
  have heqg : ∀ x : T_loc, x ∈ H q.out ↔ x.1 ∈ H_g := fun x ↦ by
    simp only [H, H_g, Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.mem_inf, x.2, true_and]
  let e0 : H₁ ≃* H₀ := ⟨⟨fun x ↦ ⟨x.1.1, (heq0 x.1).mp x.2⟩,
    fun y ↦ ⟨⟨y.1, y.2.1⟩, (heq0 ⟨y.1, y.2.1⟩).mpr y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let eg : H q.out ≃* H_g := ⟨⟨fun x ↦ ⟨x.1.1, (heqg x.1).mp x.2⟩,
    fun y ↦ ⟨⟨y.1, y.2.1⟩, (heqg ⟨y.1, y.2.1⟩).mpr y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hc0 : Nat.card (H₁ ⧸ (H₁ ⊓ H q.out).subgroupOf H₁) = Nat.card (H₀ ⧸ (H₀ ⊓ H_g).subgroupOf H₀) :=
    Nat.card_congr (Quotient.congr e0.toEquiv fun a b ↦ by
      simp only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
      change (a⁻¹ * b).1 ∈ H₁ ∧ (a⁻¹ * b).1 ∈ H q.out ↔ (e0 a⁻¹ * e0 b).1 ∈ H₀ ∧ (e0 a⁻¹ * e0 b).1 ∈ H_g
      rw [← map_mul, heq0, heqg]; exact ⟨fun h ↦ h, fun h ↦ h⟩)
  have hcg : Nat.card (H q.out ⧸ (H₁ ⊓ H q.out).subgroupOf (H q.out)) = Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) :=
    Nat.card_congr (Quotient.congr eg.toEquiv fun a b ↦ by
      simp only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
      change (a⁻¹ * b).1 ∈ H₁ ∧ (a⁻¹ * b).1 ∈ H q.out ↔ (eg a⁻¹ * eg b).1 ∈ H₀ ∧ (eg a⁻¹ * eg b).1 ∈ H_g
      rw [← map_mul, heq0, heqg]; exact ⟨fun h ↦ h, fun h ↦ h⟩)
  have h_eq : Nat.card (H₀ ⧸ (H₀ ⊓ H_g).subgroupOf H₀) * Nat.card (T_loc ⧸ H₁) =
      Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) * Nat.card (T_loc ⧸ H q.out) := by
    rw [← hc0, ← hcg, hrel1, hrelg]
  have h_eqC : (Nat.card (H₀ ⧸ (H₀ ⊓ H_g).subgroupOf H₀) : ℂ) * (Nat.card (T_loc ⧸ H₁) : ℂ) =
      (Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) : ℂ) * (Nat.card (T_loc ⧸ H q.out) : ℂ) := by
    exact_mod_cast h_eq
  have _ : Finite (T_loc ⧸ H₁) := hfin_H 1
  have _ : Finite (T_loc ⧸ H q.out) := hfin_H q.out
  have _ : Finite (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) := by
    have _ : Finite (T_loc ⧸ (H₁ ⊓ H q.out)) := by
      refine Finite.of_injective (fun c : T_loc ⧸ (H₁ ⊓ H q.out) ↦
        ((QuotientGroup.mk c.out : T_loc ⧸ H₁), (QuotientGroup.mk c.out : T_loc ⧸ H q.out))) fun a b h ↦ ?_
      have h1 := QuotientGroup.eq.mp (congrArg Prod.fst h)
      have h2 := QuotientGroup.eq.mp (congrArg Prod.snd h)
      rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
      exact ⟨h1, h2⟩
    have hpos : 0 < Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) := by
      by_contra h0; push Not at h0
      have hz : Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) = 0 := Nat.le_zero.mp h0
      rw [← hcg] at hz; rw [hz, zero_mul] at hrelg
      exact Nat.card_pos.ne' hrelg.symm
    exact Nat.finite_of_card_ne_zero hpos.ne'
  have _ : Finite ((L ⊓ U₁ : Subgroup T_loc) ⧸ Z.subgroupOf _) := hfin_LZ 1
  have hn1 : (Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hn2 : (Nat.card (T_loc ⧸ H₁) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hn3 : (Nat.card ((L ⊓ U₁ : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  change (Nat.card (T_loc ⧸ (L ⊔ U₁)) : ℂ) / (Nat.card ((L ⊓ U₁ : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ) *
      ((Nat.card (H₀ ⧸ (H₀ ⊓ H_g).subgroupOf H₀) : ℂ) / (Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) : ℂ) * f₂ q.out) =
    (Nat.card (T_loc ⧸ (L ⊔ U₁)) : ℂ) /
      ((Nat.card ((L ⊓ U₁ : Subgroup T_loc) ⧸ Z.subgroupOf _) : ℂ) * (Nat.card (T_loc ⧸ H₁) : ℂ)) *
      ((Nat.card (T_loc ⧸ H q.out) : ℂ) * f₂ q.out)
  field_simp [hn1, hn2, hn3]
  linear_combination (Nat.card (T_loc ⧸ (L ⊔ U₁)) : ℂ) * f₂ q.out * h_eqC

end Lib.HilbertGalois.SJL
