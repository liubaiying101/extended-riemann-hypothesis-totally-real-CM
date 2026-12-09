module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfold
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferIndex
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Product double-coset unfolding and elliptic index-constant invariance

Provides `productDoubleCosetEquiv`, `unfold_product_doubleCoset`, and `elliptic_index_const_eq`.
-/

@[expose] public section
noncomputable section

open scoped Classical Pointwise

namespace Lib.HilbertGalois.SJL

/-- Product double-coset bijection `T \ (G₁ × G₂) / (K₁ × K₂) ≃ Σ p₁, L(p₁) \ G₂ / K₂`. -/
def productDoubleCosetEquiv {H G₁ G₂ : Type*} [Group H] [Group G₁] [Group G₂]
    (ι₁ : H →* G₁) (ι₂ : H →* G₂) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) (T : Subgroup H) :
    (Σ p₁ : Quotient (sjlDoubleCoset ι₁ K₁ T),
        Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out))) ≃
      Quotient (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod K₂) T) := by
  let toF (z : Σ p₁ : Quotient (sjlDoubleCoset ι₁ K₁ T),
      Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out))) :
      Quotient (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod K₂) T) :=
    Quotient.mk _ (z.1.out, z.2.out)
  have hrel_to (z₁ z₂) (h : toF z₁ = toF z₂) : z₁ = z₂ := by
    obtain ⟨t, u, hu⟩ := Quotient.exact h
    have h1 : z₂.1.out = ι₁ t.1 * z₁.1.out * u.1.1 := congrArg Prod.fst hu
    have h2 : z₂.2.out = ι₂ t.1 * z₁.2.out * u.1.2 := congrArg Prod.snd hu
    have hp1 : z₁.1 = z₂.1 := (Quotient.out_eq z₁.1).symm.trans
      ((Quotient.sound (s := sjlDoubleCoset ι₁ K₁ T) ⟨t, ⟨u.1.1, u.2.1⟩, h1⟩).trans (Quotient.out_eq z₂.1))
    rcases z₁ with ⟨p₁, q₁⟩; rcases z₂ with ⟨p₂, q₂⟩; dsimp only at hp1 h1 h2; subst hp1
    refine Sigma.ext rfl (heq_of_eq ?_)
    have ht : t.1 ∈ sjlStab ι₁ K₁ T p₁.out := (mem_sjlStab_iff ι₁ K₁ T p₁.out t.1).mpr
      ⟨t.2, by
        have heq : p₁.out⁻¹ * ι₁ t.1 * p₁.out = u.1.1⁻¹ := by
          calc p₁.out⁻¹ * ι₁ t.1 * p₁.out = p₁.out⁻¹ * (ι₁ t.1 * p₁.out * u.1.1) * u.1.1⁻¹ := by group
            _ = p₁.out⁻¹ * p₁.out * u.1.1⁻¹ := by rw [← h1]
            _ = u.1.1⁻¹ := by group
        rw [heq]; exact K₁.inv_mem u.2.1⟩
    exact (Quotient.out_eq q₁).symm.trans
      ((Quotient.sound (s := sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out))
        ⟨⟨t.1, ht⟩, ⟨u.1.2, u.2.2⟩, h2⟩).trans (Quotient.out_eq q₂))
  have hsurj : Function.Surjective toF := fun p ↦ by
    let p₁ : Quotient (sjlDoubleCoset ι₁ K₁ T) := Quotient.mk _ p.out.1
    obtain ⟨t, u₁, h1⟩ := Quotient.exact (Quotient.out_eq p₁)
    let q₂ : Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out)) :=
      Quotient.mk _ (ι₂ t.1⁻¹ * p.out.2)
    refine ⟨⟨p₁, q₂⟩, ?_⟩
    obtain ⟨s, u₂, h2⟩ := Quotient.exact (Quotient.out_eq q₂).symm
    refine (Quotient.sound (s := sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod K₂) T)
      ⟨⟨t.1 * s.1⁻¹, T.mul_mem t.2 (T.inv_mem s.2.1)⟩,
       ⟨((p₁.out⁻¹ * ι₁ s.1 * p₁.out) * u₁.1, u₂.1⁻¹),
        ⟨K₁.mul_mem ((mem_sjlStab_iff ι₁ K₁ T p₁.out s.1).mp s.2).2 u₁.2, K₂.inv_mem u₂.2⟩⟩,
       Prod.ext ?_ ?_⟩).trans (Quotient.out_eq p)
    · change p.out.1 = ι₁ (t.1 * s.1⁻¹) * p₁.out * ((p₁.out⁻¹ * ι₁ s.1 * p₁.out) * u₁.1)
      rw [h1, map_mul, map_inv]; group
    · change p.out.2 = ι₂ (t.1 * s.1⁻¹) * q₂.out * u₂.1⁻¹
      rw [h2, map_mul, map_inv, map_inv]; group
  exact Equiv.ofBijective toF ⟨hrel_to, hsurj⟩

/-- Iterated unfolding of a finite-support product double-coset sum. -/
theorem unfold_product_doubleCoset {H G₁ G₂ : Type*} [Group H] [Group G₁] [Group G₂]
    (ι₁ : H →* G₁) (ι₂ : H →* G₂) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) (T Z : Subgroup H)
    (hZ_norm : ∀ t ∈ T, ∀ z ∈ Z, t * z * t⁻¹ ∈ Z)
    (φ₁ : G₁ → ℂ) (φ₂ : G₂ → ℂ)
    (hφ₁_T : ∀ t ∈ T, ∀ g, φ₁ (ι₁ t * g) = φ₁ g)
    (hφ₁_K : ∀ u ∈ K₁, ∀ g, φ₁ (g * u) = φ₁ g)
    (hφ₂_T : ∀ t ∈ T, ∀ g, φ₂ (ι₂ t * g) = φ₂ g)
    (hφ₂_K : ∀ u ∈ K₂, ∀ g, φ₂ (g * u) = φ₂ g)
    (hsupp : Set.Finite {p : Quotient (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod K₂) T) |
      φ₁ p.out.1 * φ₂ p.out.2 ≠ 0}) :
    (∀ p₁ : Quotient (sjlDoubleCoset ι₁ K₁ T), φ₁ p₁.out ≠ 0 →
      Set.Finite {p₂ : Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out)) | φ₂ p₂.out ≠ 0}) ∧
    ∑' p : Quotient (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod K₂) T),
        ((Nat.card (sjlStab (ι₁.prod ι₂) (K₁.prod K₂) T p.out ⧸
            Z.subgroupOf (sjlStab (ι₁.prod ι₂) (K₁.prod K₂) T p.out)) : ℂ)⁻¹) *
          (φ₁ p.out.1 * φ₂ p.out.2) =
      ∑' p₁ : Quotient (sjlDoubleCoset ι₁ K₁ T), φ₁ p₁.out *
        ∑' p₂ : Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out)),
          ((Nat.card (sjlStab ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out) p₂.out ⧸
              Z.subgroupOf (sjlStab ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out) p₂.out)) : ℂ)⁻¹) *
            φ₂ p₂.out := by
  let e := productDoubleCosetEquiv ι₁ ι₂ K₁ K₂ T
  have hstab_eq (g₁ : G₁) (g₂ : G₂) :
      sjlStab (ι₁.prod ι₂) (K₁.prod K₂) T (g₁, g₂) = sjlStab ι₂ K₂ (sjlStab ι₁ K₁ T g₁) g₂ := by
    ext t; simp only [mem_sjlStab_iff, MonoidHom.prod_apply, Subgroup.mem_prod, Prod.fst_mul,
      Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, and_assoc]
  have hstab_rel {g₁ g₂ : G₁ × G₂} (h : (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod K₂) T).r g₁ g₂) :
      Nat.card (sjlStab (ι₁.prod ι₂) (K₁.prod K₂) T g₁ ⧸ Z.subgroupOf _) =
        Nat.card (sjlStab (ι₁.prod ι₂) (K₁.prod K₂) T g₂ ⧸ Z.subgroupOf _) := by
    obtain ⟨t, u, rfl⟩ := h
    let S₁ := sjlStab (ι₁.prod ι₂) (K₁.prod K₂) T g₁
    let S₂ := sjlStab (ι₁.prod ι₂) (K₁.prod K₂) T ((ι₁.prod ι₂) t.1 * g₁ * u.1)
    have hconj {s : H} : s ∈ S₁ ↔ t.1 * s * t.1⁻¹ ∈ S₂ := by
      simp only [S₁, S₂, mem_sjlStab_iff]
      refine and_congr
        ⟨fun hs ↦ T.mul_mem (T.mul_mem t.2 hs) (T.inv_mem t.2),
         fun hs ↦ by simpa [mul_assoc] using T.mul_mem (T.mul_mem (T.inv_mem t.2) hs) t.2⟩
        ⟨fun hs ↦ by
          have : ((ι₁.prod ι₂) t.1 * g₁ * u.1)⁻¹ * (ι₁.prod ι₂) (t.1 * s * t.1⁻¹) *
              ((ι₁.prod ι₂) t.1 * g₁ * u.1) = u.1⁻¹ * (g₁⁻¹ * (ι₁.prod ι₂) s * g₁) * u.1 := by
            simp only [map_mul, map_inv]; group
          rw [this]; exact (K₁.prod K₂).mul_mem ((K₁.prod K₂).mul_mem ((K₁.prod K₂).inv_mem u.2) hs) u.2,
         fun hs ↦ by
          have : g₁⁻¹ * (ι₁.prod ι₂) s * g₁ = u.1 * (((ι₁.prod ι₂) t.1 * g₁ * u.1)⁻¹ *
              (ι₁.prod ι₂) (t.1 * s * t.1⁻¹) * ((ι₁.prod ι₂) t.1 * g₁ * u.1)) * u.1⁻¹ := by
            simp only [map_mul, map_inv]; group
          rw [this]; exact (K₁.prod K₂).mul_mem ((K₁.prod K₂).mul_mem u.2 hs) ((K₁.prod K₂).inv_mem u.2)⟩
    let eqS : S₁ ≃ S₂ := ⟨fun s ↦ ⟨t.1 * s.1 * t.1⁻¹, hconj.mp s.2⟩,
      fun s ↦ ⟨t.1⁻¹ * s.1 * t.1, hconj.mpr (by simp [mul_assoc])⟩,
      fun _ ↦ Subtype.ext (by group), fun _ ↦ Subtype.ext (by group)⟩
    refine Nat.card_congr (Quotient.congr eqS fun s₁ s₂ ↦ ?_)
    simp only [QuotientGroup.leftRel_apply]
    change s₁.1⁻¹ * s₂.1 ∈ Z ↔ (t.1 * s₁.1 * t.1⁻¹)⁻¹ * (t.1 * s₂.1 * t.1⁻¹) ∈ Z
    rw [show (t.1 * s₁.1 * t.1⁻¹)⁻¹ * (t.1 * s₂.1 * t.1⁻¹) = t.1 * (s₁.1⁻¹ * s₂.1) * t.1⁻¹ by group]
    exact ⟨fun h ↦ hZ_norm t.1 t.2 _ h, fun h ↦ by simpa [mul_assoc] using hZ_norm t.1⁻¹ (T.inv_mem t.2) _ h⟩
  have hval_e (z : Σ p₁ : Quotient (sjlDoubleCoset ι₁ K₁ T),
      Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out))) :
      φ₁ (e z).out.1 * φ₂ (e z).out.2 = φ₁ z.1.out * φ₂ z.2.out ∧
      Nat.card (sjlStab (ι₁.prod ι₂) (K₁.prod K₂) T (e z).out ⧸ Z.subgroupOf _) =
        Nat.card (sjlStab ι₂ K₂ (sjlStab ι₁ K₁ T z.1.out) z.2.out ⧸ Z.subgroupOf _) := by
    have hrel : (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod K₂) T).r (e z).out (z.1.out, z.2.out) :=
      Quotient.exact (Quotient.out_eq (e z))
    have hstab_z := (hstab_rel hrel).trans (by rw [hstab_eq])
    obtain ⟨t, u, hu⟩ := hrel
    refine ⟨?_, hstab_z⟩
    have h1 : z.1.out = ι₁ t.1 * (e z).out.1 * u.1.1 := congrArg Prod.fst hu
    have h2 : z.2.out = ι₂ t.1 * (e z).out.2 * u.1.2 := congrArg Prod.snd hu
    have hφ1 : φ₁ z.1.out = φ₁ (e z).out.1 := by rw [h1, hφ₁_K u.1.1 u.2.1, hφ₁_T t.1 t.2]
    have hφ2 : φ₂ z.2.out = φ₂ (e z).out.2 := by rw [h2, hφ₂_K u.1.2 u.2.2, hφ₂_T t.1 t.2]
    rw [hφ1, hφ2]
  let S_sig : Finset (Σ p₁ : Quotient (sjlDoubleCoset ι₁ K₁ T),
      Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out))) :=
    hsupp.toFinset.image e.symm
  have hsupp_fib (p₁ : Quotient (sjlDoubleCoset ι₁ K₁ T)) (hp₁ : φ₁ p₁.out ≠ 0) :
      Set.Finite {p₂ : Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out)) | φ₂ p₂.out ≠ 0} := by
    let ι_p : Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out)) →
        Σ p₁ : Quotient (sjlDoubleCoset ι₁ K₁ T), Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out)) :=
      fun p₂ ↦ ⟨p₁, p₂⟩
    have hι_inj : Function.Injective ι_p := fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2
    refine ((S_sig : Set _).toFinite.preimage hι_inj.injOn).subset fun p₂ hp₂ ↦ ?_
    change ι_p p₂ ∈ (S_sig : Set _)
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨e ⟨p₁, p₂⟩, hsupp.mem_toFinset.mpr ?_, e.symm_apply_apply _⟩
    change φ₁ (e ⟨p₁, p₂⟩).out.1 * φ₂ (e ⟨p₁, p₂⟩).out.2 ≠ 0
    rw [(hval_e ⟨p₁, p₂⟩).1]; exact mul_ne_zero hp₁ hp₂
  refine ⟨hsupp_fib, ?_⟩
  rw [← Equiv.tsum_eq e]
  simp_rw [fun z ↦ (hval_e z).1, fun z ↦ (hval_e z).2]
  let C₁ : Finset (Quotient (sjlDoubleCoset ι₁ K₁ T)) := S_sig.image Sigma.fst
  have hzero_sig (z) (hz : z ∉ S_sig) :
      ((Nat.card (sjlStab ι₂ K₂ (sjlStab ι₁ K₁ T z.1.out) z.2.out ⧸ Z.subgroupOf _) : ℂ)⁻¹) *
        (φ₁ z.1.out * φ₂ z.2.out) = 0 := by
    have h0 : φ₁ z.1.out * φ₂ z.2.out = 0 := by
      by_contra hne; apply hz
      refine Finset.mem_image.mpr ⟨e z, hsupp.mem_toFinset.mpr ?_, e.symm_apply_apply z⟩
      change φ₁ (e z).out.1 * φ₂ (e z).out.2 ≠ 0
      rwa [(hval_e z).1]
    rw [h0, mul_zero]
  rw [tsum_eq_sum (s := S_sig) hzero_sig,
    tsum_eq_sum (s := C₁) fun p₁ hp₁ ↦ by
      rw [← tsum_mul_left]
      have hz_all (p₂ : Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out))) :
          φ₁ p₁.out * (((Nat.card (sjlStab ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out) p₂.out ⧸ Z.subgroupOf _) : ℂ)⁻¹) *
            φ₂ p₂.out) = 0 := by
        have h := hzero_sig ⟨p₁, p₂⟩ fun hm ↦ hp₁ (Finset.mem_image.mpr ⟨⟨p₁, p₂⟩, hm, rfl⟩)
        linear_combination h
      simp only [hz_all, tsum_zero]]
  rw [← Finset.sum_fiberwise_of_maps_to (s := S_sig) (t := C₁) (g := Sigma.fst)
    (fun z hz ↦ Finset.mem_image.mpr ⟨z, hz, rfl⟩)]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  let ι_p : Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out)) →
      Σ p₁ : Quotient (sjlDoubleCoset ι₁ K₁ T), Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out)) :=
    fun p₂ ↦ ⟨p₁, p₂⟩
  have hι_inj : Function.Injective ι_p := fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2
  let S_p := S_sig.preimage ι_p hι_inj.injOn
  rw [← tsum_mul_left, tsum_eq_sum (s := S_p) fun p₂ hp₂ ↦ by
    have h := hzero_sig ⟨p₁, p₂⟩ fun hm ↦ hp₂ (Finset.mem_preimage.mpr hm)
    linear_combination h]
  have hfilter_eq : S_sig.filter (fun z ↦ z.1 = p₁) = S_p.image ι_p := by
    ext z; simp only [Finset.mem_filter, Finset.mem_image, S_p, Finset.mem_preimage, ι_p]
    constructor
    · rintro ⟨hzS, hzp⟩; rcases z with ⟨p', q'⟩; dsimp only at hzp; subst hzp; exact ⟨q', hzS, rfl⟩
    · rintro ⟨q', hq', rfl⟩; exact ⟨hq', rfl⟩
  rw [hfilter_eq, Finset.sum_image (fun _ _ _ _ h ↦ hι_inj h)]
  exact Finset.sum_congr rfl fun p₂ _ ↦ by dsimp [ι_p]; ring

/-- Universal elliptic volume-ratio invariance across two compact open subgroups `U₁, U₂ ≤ G`. -/
lemma elliptic_index_const_eq {G : Type*} [CommGroup G] (Z_loc L U₁ U₂ Z : Subgroup G)
    (hZ : Z ≤ L ⊓ U₁ ⊓ U₂) (hZ_loc : Z_loc ⊓ U₁ = Z_loc ⊓ U₂)
    [Finite (G ⧸ (L ⊔ U₁))] [Finite (G ⧸ (L ⊔ U₂))]
    [Finite ((L ⊓ U₁ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₁))]
    [Finite ((L ⊓ U₂ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₂))]
    [Finite (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁)] [Finite (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂)]
    [Finite (G ⧸ (Z_loc ⊔ U₁))] [Finite (G ⧸ (Z_loc ⊔ U₂))] :
    (Nat.card (G ⧸ (L ⊔ U₁)) : ℂ) /
        ((Nat.card ((L ⊓ U₁ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₁)) : ℂ) *
          (Nat.card (G ⧸ (Z_loc ⊔ U₁)) : ℂ)) =
      (Nat.card (G ⧸ (L ⊔ U₂)) : ℂ) /
        ((Nat.card ((L ⊓ U₂ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₂)) : ℂ) *
          (Nat.card (G ⧸ (Z_loc ⊔ U₂)) : ℂ)) := by
  let H₁ := Z_loc ⊔ U₁; let H₂ := Z_loc ⊔ U₂
  have h1 := abelian_quot_index_ratio L U₁ U₂ Z hZ
  have h2 := tree_centralizer_index_ratio Z_loc U₁ U₂ hZ_loc
  have hfin_H12 : Finite (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) := by
    let π : U₁ →* H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁ :=
      (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_right)
    have hsurj : Function.Surjective π := fun q ↦ by
      induction q using Quotient.inductionOn' with | h x =>
      obtain ⟨z, hz, u, hu, hzu⟩ := Subgroup.mem_sup.mp x.2
      refine ⟨⟨u, hu⟩, QuotientGroup.eq.mpr ?_⟩
      change u⁻¹ * x.1 ∈ H₁ ⊓ H₂
      have heq : u⁻¹ * x.1 = z := by rw [← hzu, mul_comm z u, inv_mul_cancel_left]
      rw [heq]; exact ⟨(le_sup_left : Z_loc ≤ H₁) hz, (le_sup_left : Z_loc ≤ H₂) hz⟩
    have hker : (U₁ ⊓ U₂).subgroupOf U₁ ≤ π.ker := fun u hu ↦ by
      change (QuotientGroup.mk (Subgroup.inclusion le_sup_right u) : H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) = 1
      rw [QuotientGroup.eq_one_iff]
      exact ⟨(le_sup_right : U₁ ≤ H₁) hu.1, (le_sup_right : U₂ ≤ H₂) hu.2⟩
    exact Finite.of_surjective (QuotientGroup.lift _ π hker) fun q ↦
      let ⟨u, hu⟩ := hsurj q; ⟨QuotientGroup.mk u, hu⟩
  have hfin_H21 : Finite (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) := by
    let π : U₂ →* H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂ :=
      (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_right)
    have hsurj : Function.Surjective π := fun q ↦ by
      induction q using Quotient.inductionOn' with | h x =>
      obtain ⟨z, hz, u, hu, hzu⟩ := Subgroup.mem_sup.mp x.2
      refine ⟨⟨u, hu⟩, QuotientGroup.eq.mpr ?_⟩
      change u⁻¹ * x.1 ∈ H₁ ⊓ H₂
      have heq : u⁻¹ * x.1 = z := by rw [← hzu, mul_comm z u, inv_mul_cancel_left]
      rw [heq]; exact ⟨(le_sup_left : Z_loc ≤ H₁) hz, (le_sup_left : Z_loc ≤ H₂) hz⟩
    have hker : (U₁ ⊓ U₂).subgroupOf U₂ ≤ π.ker := fun u hu ↦ by
      change (QuotientGroup.mk (Subgroup.inclusion le_sup_right u) : H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) = 1
      rw [QuotientGroup.eq_one_iff]
      exact ⟨(le_sup_right : U₁ ≤ H₁) hu.1, (le_sup_right : U₂ ≤ H₂) hu.2⟩
    exact Finite.of_surjective (QuotientGroup.lift _ π hker) fun q ↦
      let ⟨u, hu⟩ := hsurj q; ⟨QuotientGroup.mk u, hu⟩
  have h3a : Nat.card (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) * Nat.card (G ⧸ H₁) = Nat.card (G ⧸ (H₁ ⊓ H₂)) :=
    Subgroup.relIndex_mul_index (inf_le_left : H₁ ⊓ H₂ ≤ H₁)
  have h3b : Nat.card (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) * Nat.card (G ⧸ H₂) = Nat.card (G ⧸ (H₁ ⊓ H₂)) :=
    Subgroup.relIndex_mul_index (inf_le_right : H₁ ⊓ H₂ ≤ H₂)
  have h3 : Nat.card (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) * Nat.card (G ⧸ H₁) =
      Nat.card (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) * Nat.card (G ⧸ H₂) := h3a.trans h3b.symm
  have h1C : (Nat.card (G ⧸ (L ⊔ U₁)) : ℂ) * (Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) : ℂ) *
      (Nat.card ((L ⊓ U₂ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₂)) : ℂ) =
      (Nat.card (G ⧸ (L ⊔ U₂)) : ℂ) * (Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) : ℂ) *
      (Nat.card ((L ⊓ U₁ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₁)) : ℂ) := by exact_mod_cast h1
  have h2C : (Nat.card (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) : ℂ) * (Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) : ℂ) =
      (Nat.card (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) : ℂ) * (Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) : ℂ) := by
    exact_mod_cast h2
  have h3C : (Nat.card (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) : ℂ) * (Nat.card (G ⧸ H₁) : ℂ) =
      (Nat.card (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) : ℂ) * (Nat.card (G ⧸ H₂) : ℂ) := by
    exact_mod_cast h3
  have hne1 : (Nat.card ((L ⊓ U₁ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₁)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hne2 : (Nat.card ((L ⊓ U₂ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₂)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hne3 : (Nat.card (G ⧸ H₁) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hne4 : (Nat.card (G ⧸ H₂) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hne5 : (Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hne6 : (Nat.card (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [div_eq_div_iff (mul_ne_zero hne1 hne3) (mul_ne_zero hne2 hne4)]
  refine mul_right_cancel₀ (mul_ne_zero hne5 hne6) ?_
  calc (Nat.card (G ⧸ (L ⊔ U₁)) : ℂ) * ((Nat.card ((L ⊓ U₂ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₂)) : ℂ) *
          (Nat.card (G ⧸ H₂) : ℂ)) * ((Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) : ℂ) *
          (Nat.card (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) : ℂ))
      = ((Nat.card (G ⧸ (L ⊔ U₁)) : ℂ) * (Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) : ℂ) *
          (Nat.card ((L ⊓ U₂ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₂)) : ℂ)) *
          ((Nat.card (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) : ℂ) * (Nat.card (G ⧸ H₂) : ℂ)) := by ring
    _ = ((Nat.card (G ⧸ (L ⊔ U₂)) : ℂ) * (Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) : ℂ) *
          (Nat.card ((L ⊓ U₁ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₁)) : ℂ)) *
          ((Nat.card (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) : ℂ) * (Nat.card (G ⧸ H₁) : ℂ)) := by rw [h1C, h3C]
    _ = (Nat.card (G ⧸ (L ⊔ U₂)) : ℂ) * ((Nat.card ((L ⊓ U₁ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₁)) : ℂ) *
          (Nat.card (G ⧸ H₁) : ℂ)) * ((Nat.card (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) : ℂ) *
          (Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) : ℂ)) := by ring
    _ = _ := by rw [h2C]; ring

end Lib.HilbertGalois.SJL
