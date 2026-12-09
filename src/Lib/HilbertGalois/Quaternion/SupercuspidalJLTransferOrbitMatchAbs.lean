module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchLocEll
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchProd
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfold
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Abstract global-to-local and global-to-tree double-coset unfolding

Replaces `SupercuspidalJLTransferOrbitMatchIfaceAbs`: proves `unfold_global_to_local` and
`unfold_global_to_tree` from `unfold_level_index`, `unfold_product_doubleCoset`, and
`unfold_local_fiber_elliptic`.
-/

@[expose] public section
noncomputable section

open scoped Classical Pointwise

namespace Lib.HilbertGalois.SJL

private def locQuotEquiv {H G₂ : Type*} [Group H] [Group G₂]
    (K₂ : Subgroup G₂) (T_H : Subgroup H) (T_loc : Subgroup G₂) (ι_H : H →* G₂)
    (hι₂T : ∀ t ∈ T_H, ι_H t ∈ T_loc) (L : Subgroup H) (hLT : L ≤ T_H) :
    Quotient (sjlDoubleCoset ι_H K₂ L) ≃
      Quotient (sjlDoubleCoset T_loc.subtype K₂ (sjlLocImage ι_H T_loc L)) := by
  refine Equiv.ofBijective
    (Quotient.map' id fun g₁ g₂ ⟨t, u, h⟩ ↦
      ⟨⟨⟨ι_H t.1, hι₂T t.1 (hLT t.2)⟩, t.1, t.2, rfl⟩, u, h⟩)
    ⟨fun q₁ q₂ h ↦ ?_, fun q ↦ ?_⟩
  · induction q₁ using Quotient.inductionOn' with | h g₁ =>
    induction q₂ using Quotient.inductionOn' with | h g₂ =>
    obtain ⟨l, u, hu⟩ := Quotient.exact h
    obtain ⟨t, ht, htl⟩ := l.2
    exact Quotient.sound ⟨⟨t, ht⟩, u, by simpa [← htl] using hu⟩
  · induction q using Quotient.inductionOn' with | h g =>
    exact ⟨Quotient.mk _ g, rfl⟩

private lemma locStab_equiv {H G₂ : Type*} [Group H] [Group G₂] (ι₂ : H →* G₂)
    (K₂ : Subgroup G₂) (T Z : Subgroup H) (hZT : Z ≤ T)
    (T_loc : Subgroup G₂) (hι₂T : ∀ t ∈ T, ι₂ t ∈ T_loc) (hι₂_inj : ∀ t ∈ T, ι₂ t = 1 → t = 1)
    (L : Subgroup H) (hLT : L ≤ T) (hZL : Z ≤ L) (g : G₂) :
    Nonempty ((sjlStab ι₂ K₂ L g ⧸ Z.subgroupOf (sjlStab ι₂ K₂ L g)) ≃
      (sjlStab T_loc.subtype K₂ (sjlLocImage ι₂ T_loc L) g ⧸
        (sjlLocImage ι₂ T_loc Z).subgroupOf (sjlStab T_loc.subtype K₂ (sjlLocImage ι₂ T_loc L) g))) := by
  let _ := hZL
  let S₁ := sjlStab ι₂ K₂ L g
  let S₂ := sjlStab T_loc.subtype K₂ (sjlLocImage ι₂ T_loc L) g
  let f : S₁ →* S₂ :=
    { toFun t := ⟨⟨ι₂ t.1, hι₂T t.1 (hLT t.2.1)⟩, (mem_sjlStab_iff T_loc.subtype K₂ _ g _).mpr
        ⟨⟨t.1, t.2.1, rfl⟩, ((mem_sjlStab_iff ι₂ K₂ L g t.1).mp t.2).2⟩⟩
      map_one' := Subtype.ext (Subtype.ext (map_one _))
      map_mul' a b := Subtype.ext (Subtype.ext (map_mul _ _ _)) }
  have hbij : Function.Bijective f := by
    refine ⟨fun a b h ↦ Subtype.ext ?_, fun s ↦ ?_⟩
    · have heq : ι₂ (a.1⁻¹ * b.1) = 1 := by
        rw [map_mul, map_inv, show ι₂ a.1 = ι₂ b.1 from congrArg (fun x : S₂ ↦ x.1.1) h, inv_mul_cancel]
      exact eq_of_inv_mul_eq_one (hι₂_inj _ (T.mul_mem (T.inv_mem (hLT a.2.1)) (hLT b.2.1)) heq)
    · obtain ⟨t, htL, hts⟩ := s.2.1
      have hmem : t ∈ S₁ := (mem_sjlStab_iff ι₂ K₂ L g t).mpr
        ⟨htL, by simpa [hts] using ((mem_sjlStab_iff T_loc.subtype K₂ _ g s.1).mp s.2).2⟩
      exact ⟨⟨t, hmem⟩, Subtype.ext (Subtype.ext hts)⟩
  let eS : S₁ ≃* S₂ := MulEquiv.ofBijective f hbij
  refine ⟨Quotient.congr eS.toEquiv fun a b ↦ ?_⟩
  simp only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
  change a.1⁻¹ * b.1 ∈ Z ↔ (eS a).1⁻¹ * (eS b).1 ∈ sjlLocImage ι₂ T_loc Z
  rw [show (eS a).1⁻¹ * (eS b).1 = (eS (a⁻¹ * b)).1 by rw [map_mul, map_inv]; rfl]
  constructor
  · intro hz; exact ⟨a.1⁻¹ * b.1, hz, rfl⟩
  · rintro ⟨z, hz, hzeq⟩
    have hzeq' : ι₂ (a.1⁻¹ * b.1) = ι₂ z := hzeq.symm
    have heq : ι₂ ((a.1⁻¹ * b.1)⁻¹ * z) = 1 := by rw [map_mul, map_inv, hzeq', inv_mul_cancel]
    have hmem : (a.1⁻¹ * b.1)⁻¹ * z ∈ T :=
      T.mul_mem (T.inv_mem (T.mul_mem (T.inv_mem (hLT a.2.1)) (hLT b.2.1))) (hZT hz)
    have h1 := hι₂_inj _ hmem heq
    rw [eq_of_inv_mul_eq_one h1]; exact hz

/-- Abstract unfolding of `T \ (G₁ × G₂) / (K₁ × J₂)` to away classes with local fiber sums. -/
theorem unfold_global_to_local {H G₁ G₂ : Type*} [Group H] [Group G₁] [Group G₂]
    (ι₁ : H →* G₁) (ι₂ : H →* G₂) (K₁ : Subgroup G₁) (J₂ K₂ : Subgroup G₂) (hK₂ : J₂ ≤ K₂)
    [Finite (K₂ ⧸ J₂.subgroupOf K₂)]
    (T Z : Subgroup H) (hZT : Z ≤ T) (hT_comm : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (hZ_stab : ∀ g : G₁ × G₂, sjlStab (ι₁.prod ι₂) (K₁.prod J₂) T g = Z)
    (T_loc : Subgroup G₂) (hι₂T : ∀ t ∈ T, ι₂ t ∈ T_loc) (hι₂_inj : ∀ t ∈ T, ι₂ t = 1 → t = 1)
    (φ₁ : G₁ → ℂ) (hφ₁_T : ∀ t ∈ T, ∀ g, φ₁ (ι₁ t * g) = φ₁ g)
    (hφ₁_K : ∀ u ∈ K₁, ∀ g, φ₁ (g * u) = φ₁ g)
    (φ₂ : G₂ → ℂ) (hφ₂_T : ∀ t ∈ T_loc, ∀ g, φ₂ (t * g) = φ₂ g)
    (hφ₂_K : ∀ u ∈ K₂, ∀ g, φ₂ (g * u) = φ₂ g)
    (hsupp : Set.Finite {q : Quotient (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod J₂) T) |
      φ₁ q.out.1 * φ₂ q.out.2 ≠ 0}) :
    (∀ p₁ : Quotient (sjlDoubleCoset ι₁ K₁ T), φ₁ p₁.out ≠ 0 →
      Set.Finite {p : Quotient (sjlDoubleCoset T_loc.subtype K₂
        (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out))) | φ₂ p.out ≠ 0}) ∧
    (∀ (g₁ : G₁) (g : G₂), Finite ((sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T g₁) ⊓ sjlU T_loc K₂ g :
        Subgroup T_loc) ⧸ (sjlLocImage ι₂ T_loc Z).subgroupOf _)) ∧
    ∑' q : Quotient (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod J₂) T), φ₁ q.out.1 * φ₂ q.out.2 =
      (Nat.card (K₂ ⧸ J₂.subgroupOf K₂) : ℂ) *
        ∑' p₁ : Quotient (sjlDoubleCoset ι₁ K₁ T), φ₁ p₁.out *
          ∑' p : Quotient (sjlDoubleCoset T_loc.subtype K₂
              (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out))),
            ((Nat.card (sjlStab T_loc.subtype K₂ (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out)) p.out ⧸
              (sjlLocImage ι₂ T_loc Z).subgroupOf
                (sjlStab T_loc.subtype K₂ (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out)) p.out)) : ℂ)⁻¹) *
              φ₂ p.out := by
  have hZ_norm : ∀ t ∈ T, ∀ z ∈ Z, t * z * t⁻¹ ∈ Z := fun t ht z hz ↦ by
    rw [hT_comm t ht z (hZT hz), mul_inv_cancel_right]; exact hz
  have hZ_le_stab (g₁ : G₁) : Z ≤ sjlStab ι₁ K₁ T g₁ := fun z hz ↦ by
    have hz1 := (hZ_stab (g₁, 1)) ▸ hz
    exact (mem_sjlStab_iff ι₁ K₁ T g₁ z).mpr
      ⟨hz1.1, ((mem_sjlStab_iff (ι₁.prod ι₂) (K₁.prod J₂) T (g₁, 1) z).mp hz1).2.1⟩
  let eKJ : (K₁.prod K₂) ⧸ (K₁.prod J₂).subgroupOf (K₁.prod K₂) ≃ K₂ ⧸ J₂.subgroupOf K₂ :=
    Equiv.ofBijective
      (fun q ↦ Quotient.liftOn' q (fun k ↦ QuotientGroup.mk ⟨k.1.2, k.2.2⟩) fun a b h ↦
        QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp h).2)
      ⟨fun q₁ q₂ h ↦ by
        induction q₁ using Quotient.inductionOn' with | h k₁ =>
        induction q₂ using Quotient.inductionOn' with | h k₂ =>
        have h' : (QuotientGroup.mk ⟨k₁.1.2, k₁.2.2⟩ : K₂ ⧸ J₂.subgroupOf K₂) =
            QuotientGroup.mk ⟨k₂.1.2, k₂.2.2⟩ := h
        refine QuotientGroup.eq.mpr ⟨K₁.mul_mem (K₁.inv_mem k₁.2.1) k₂.2.1, ?_⟩
        simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.mp h',
       fun q ↦ by
        induction q using Quotient.inductionOn' with | h k =>
        exact ⟨QuotientGroup.mk ⟨(1, k.1), K₁.one_mem, k.2⟩, rfl⟩⟩
  have _ : Finite ((K₁.prod K₂) ⧸ (K₁.prod J₂).subgroupOf (K₁.prod K₂)) := Finite.of_equiv _ eKJ.symm
  obtain ⟨hsupp', hfin_S, htsum_lvl⟩ := unfold_level_index (ι₁.prod ι₂) (K₁.prod J₂) (K₁.prod K₂)
    (Subgroup.prod_mono le_rfl hK₂) T Z hZT hZ_norm hZ_stab (fun p ↦ φ₁ p.1 * φ₂ p.2)
    (fun t ht g ↦ by rw [MonoidHom.prod_apply, Prod.mk_mul_mk, hφ₁_T t ht, hφ₂_T _ (hι₂T t ht)])
    (fun u hu g ↦ by rw [Prod.mul_def, hφ₁_K u.1 hu.1, hφ₂_K u.2 hu.2]) hsupp
  obtain ⟨hsupp_fib, htsum_prod⟩ := unfold_product_doubleCoset ι₁ ι₂ K₁ K₂ T Z hZ_norm φ₁ φ₂
    hφ₁_T hφ₁_K (fun t ht g ↦ hφ₂_T _ (hι₂T t ht) g) hφ₂_K hsupp'
  have hfin_loc (g₁ : G₁) (g : G₂) :
      Finite ((sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T g₁) ⊓ sjlU T_loc K₂ g : Subgroup T_loc) ⧸
        (sjlLocImage ι₂ T_loc Z).subgroupOf _) := by
    have heq : sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T g₁) ⊓ sjlU T_loc K₂ g =
        sjlStab T_loc.subtype K₂ (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T g₁)) g := by
      ext t; simp [sjlStab, sjlU]
    rw [heq]
    obtain ⟨e⟩ := locStab_equiv ι₂ K₂ T Z hZT T_loc hι₂T hι₂_inj (sjlStab ι₁ K₁ T g₁)
      inf_le_left (hZ_le_stab g₁) g
    have hstab_eq : sjlStab ι₂ K₂ (sjlStab ι₁ K₁ T g₁) g = sjlStab (ι₁.prod ι₂) (K₁.prod K₂) T (g₁, g) := by
      ext t; simp only [mem_sjlStab_iff, MonoidHom.prod_apply, Subgroup.mem_prod, Prod.fst_mul,
        Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, and_assoc]
    have _ : Finite (sjlStab ι₂ K₂ (sjlStab ι₁ K₁ T g₁) g ⧸ Z.subgroupOf _) := by
      rw [hstab_eq]; exact hfin_S (g₁, g)
    exact Finite.of_equiv _ e
  have hfib_eq (p₁ : Quotient (sjlDoubleCoset ι₁ K₁ T)) :
      (φ₁ p₁.out ≠ 0 → Set.Finite {p : Quotient (sjlDoubleCoset T_loc.subtype K₂
        (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out))) | φ₂ p.out ≠ 0}) ∧
      ∑' p₂ : Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out)),
          ((Nat.card (sjlStab ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out) p₂.out ⧸ Z.subgroupOf _) : ℂ)⁻¹) * φ₂ p₂.out =
        ∑' p : Quotient (sjlDoubleCoset T_loc.subtype K₂
            (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out))),
          ((Nat.card (sjlStab T_loc.subtype K₂ (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out)) p.out ⧸
            (sjlLocImage ι₂ T_loc Z).subgroupOf _) : ℂ)⁻¹) * φ₂ p.out := by
    let eQ := locQuotEquiv K₂ T T_loc ι₂ hι₂T (sjlStab ι₁ K₁ T p₁.out) inf_le_left
    have hrel_φ (p₂ : Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out))) :
        φ₂ (eQ p₂).out = φ₂ p₂.out := by
      have heqp : eQ p₂ = Quotient.mk _ p₂.out := congrArg eQ (Quotient.out_eq p₂).symm
      obtain ⟨l, u, hu⟩ := Quotient.exact ((Quotient.out_eq (eQ p₂)).trans heqp)
      have h1 : p₂.out = l.1.1 * (eQ p₂).out * u.1 := hu
      rw [h1, hφ₂_K u.1 u.2, hφ₂_T l.1.1 l.1.2]
    have hrel_card (p₂ : Quotient (sjlDoubleCoset ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out))) :
        Nat.card (sjlStab ι₂ K₂ (sjlStab ι₁ K₁ T p₁.out) p₂.out ⧸ Z.subgroupOf _) =
          Nat.card (sjlStab T_loc.subtype K₂ (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out)) (eQ p₂).out ⧸
            (sjlLocImage ι₂ T_loc Z).subgroupOf _) := by
      obtain ⟨e⟩ := locStab_equiv ι₂ K₂ T Z hZT T_loc hι₂T hι₂_inj (sjlStab ι₁ K₁ T p₁.out)
        inf_le_left (hZ_le_stab p₁.out) p₂.out
      refine (Nat.card_congr e).trans ?_
      have heqp : eQ p₂ = Quotient.mk _ p₂.out := congrArg eQ (Quotient.out_eq p₂).symm
      obtain ⟨l, u, hu⟩ := Quotient.exact ((Quotient.out_eq (eQ p₂)).trans heqp)
      let S_a := sjlStab T_loc.subtype K₂ (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out)) p₂.out
      let S_b := sjlStab T_loc.subtype K₂ (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out)) (eQ p₂).out
      have hS_eq : ∀ s : T_loc, s ∈ S_a ↔ l.1⁻¹ * s * l.1 ∈ S_b := fun s ↦ by
        simp only [S_a, S_b, mem_sjlStab_iff]
        refine and_congr
          ⟨fun hs ↦ (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out)).mul_mem
            ((sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out)).mul_mem
              ((sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out)).inv_mem l.2) hs) l.2,
           fun hs ↦ by
            have h1 := (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out)).mul_mem
              ((sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out)).mul_mem l.2 hs)
              ((sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out)).inv_mem l.2)
            simpa [mul_assoc] using h1⟩
          ⟨fun hs ↦ by
            have heq : (eQ p₂).out⁻¹ * T_loc.subtype (l.1⁻¹ * s * l.1) * (eQ p₂).out =
                u.1 * (p₂.out⁻¹ * T_loc.subtype s * p₂.out) * u.1⁻¹ := by
              rw [show p₂.out = l.1.1 * (eQ p₂).out * u.1 from hu]; simp [Subgroup.coe_mul]; group
            rw [heq]; exact K₂.mul_mem (K₂.mul_mem u.2 hs) (K₂.inv_mem u.2),
           fun hs ↦ by
            have heq : p₂.out⁻¹ * T_loc.subtype s * p₂.out =
                u.1⁻¹ * ((eQ p₂).out⁻¹ * T_loc.subtype (l.1⁻¹ * s * l.1) * (eQ p₂).out) * u.1 := by
              rw [show p₂.out = l.1.1 * (eQ p₂).out * u.1 from hu]; simp [Subgroup.coe_mul]; group
            rw [heq]; exact K₂.mul_mem (K₂.mul_mem (K₂.inv_mem u.2) hs) u.2⟩
      let eab : S_a ≃ S_b := ⟨fun s ↦ ⟨l.1⁻¹ * s.1 * l.1, (hS_eq s.1).mp s.2⟩,
        fun s ↦ ⟨l.1 * s.1 * l.1⁻¹, (hS_eq _).mpr (by simp [mul_assoc])⟩,
        fun _ ↦ Subtype.ext (by group), fun _ ↦ Subtype.ext (by group)⟩
      refine Nat.card_congr (Quotient.congr eab fun s₁ s₂ ↦ ?_)
      simp only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
      change s₁.1⁻¹ * s₂.1 ∈ sjlLocImage ι₂ T_loc Z ↔
        (l.1⁻¹ * s₁.1 * l.1)⁻¹ * (l.1⁻¹ * s₂.1 * l.1) ∈ sjlLocImage ι₂ T_loc Z
      obtain ⟨t₁, ht₁, htl⟩ := l.2
      obtain ⟨t₂, ht₂, hts⟩ := (S_a.mul_mem (S_a.inv_mem s₁.2) s₂.2).1
      have hcomm : l.1⁻¹ * (s₁.1⁻¹ * s₂.1) * l.1 = s₁.1⁻¹ * s₂.1 := by
        apply Subtype.ext
        change (T_loc.subtype l.1)⁻¹ * T_loc.subtype (s₁.1⁻¹ * s₂.1) * T_loc.subtype l.1 =
          T_loc.subtype (s₁.1⁻¹ * s₂.1)
        rw [← htl, ← hts, ← map_inv, ← map_mul, ← map_mul,
          show t₁⁻¹ * t₂ * t₁ = t₂ by
            rw [mul_assoc, hT_comm t₂ ht₂.1 t₁ ht₁.1, ← mul_assoc, inv_mul_cancel, one_mul]]
      rw [show (l.1⁻¹ * s₁.1 * l.1)⁻¹ * (l.1⁻¹ * s₂.1 * l.1) = l.1⁻¹ * (s₁.1⁻¹ * s₂.1) * l.1 by group,
        hcomm]
    refine ⟨fun hp₁ ↦ ?_, ?_⟩
    · have hsub : {p : Quotient (sjlDoubleCoset T_loc.subtype K₂
          (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out))) | φ₂ p.out ≠ 0} =
          eQ '' {p₂ | φ₂ p₂.out ≠ 0} := by
        ext p; constructor
        · intro hp; refine ⟨eQ.symm p, ?_, eQ.apply_symm_apply p⟩
          change φ₂ (eQ.symm p).out ≠ 0; rwa [← hrel_φ (eQ.symm p), eQ.apply_symm_apply]
        · rintro ⟨p₂, hp₂, rfl⟩; change φ₂ (eQ p₂).out ≠ 0; rwa [hrel_φ]
      rw [hsub]; exact (hsupp_fib p₁ hp₁).image eQ
    · rw [← Equiv.tsum_eq eQ]
      exact tsum_congr fun p₂ ↦ by rw [hrel_φ p₂, hrel_card p₂]
  refine ⟨fun p₁ ↦ (hfib_eq p₁).1, hfin_loc, ?_⟩
  rw [htsum_lvl, Nat.card_congr eKJ, htsum_prod]
  congr 1
  exact tsum_congr fun p₁ ↦ by rw [(hfib_eq p₁).2]

/-- Abstract elliptic unfolding of `T \ (G₁ × G₂) / (K₁ × J₂)` to an away `κ`-weighted sum times
the vertex sum over `G₂ ⧸ (Z_loc ⊔ K₂)`. -/
theorem unfold_global_to_tree {H G₁ G₂ : Type*} [Group H] [Group G₁] [Group G₂]
    (ι₁ : H →* G₁) (ι₂ : H →* G₂) (K₁ : Subgroup G₁) (J₂ K₂ : Subgroup G₂) (hK₂ : J₂ ≤ K₂)
    [Finite (K₂ ⧸ J₂.subgroupOf K₂)]
    (T Z : Subgroup H) (hZT : Z ≤ T) (hT_comm : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (hZ_stab : ∀ g : G₁ × G₂, sjlStab (ι₁.prod ι₂) (K₁.prod J₂) T g = Z)
    (T_loc : Subgroup G₂) (hT_loc_comm : ∀ a b : T_loc, a * b = b * a)
    (hι₂T : ∀ t ∈ T, ι₂ t ∈ T_loc) (hι₂_inj : ∀ t ∈ T, ι₂ t = 1 → t = 1)
    (Z_loc : Subgroup G₂) (hZ_cent : Z_loc ≤ Subgroup.center G₂) (hZ_le : Z_loc ≤ T_loc)
    (φ₁ : G₁ → ℂ) (hφ₁_T : ∀ t ∈ T, ∀ g, φ₁ (ι₁ t * g) = φ₁ g)
    (hφ₁_K : ∀ u ∈ K₁, ∀ g, φ₁ (g * u) = φ₁ g)
    (φ₂ : G₂ → ℂ) (hφ₂_T : ∀ t ∈ T_loc, ∀ g, φ₂ (t * g) = φ₂ g)
    (hφ₂_K : ∀ u ∈ Z_loc ⊔ K₂, ∀ g, φ₂ (g * u) = φ₂ g)
    (hsupp : Set.Finite {q : Quotient (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod J₂) T) |
      φ₁ q.out.1 * φ₂ q.out.2 ≠ 0})
    (hfin_LU : ∀ (g₁ : G₁) (g : G₂), Finite (T_loc ⧸
      (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T g₁) ⊔ sjlU T_loc K₂ g)))
    (hfin_U1 : ∀ g : G₂, Finite (sjlU T_loc K₂ 1 ⧸
      (sjlU T_loc K₂ 1 ⊓ sjlU T_loc K₂ g).subgroupOf (sjlU T_loc K₂ 1)))
    (hfin_U2 : ∀ g : G₂, Finite (sjlU T_loc K₂ g ⧸
      (sjlU T_loc K₂ 1 ⊓ sjlU T_loc K₂ g).subgroupOf (sjlU T_loc K₂ g)))
    (hfin_H : ∀ g : G₂, Finite (T_loc ⧸ sjlU T_loc (Z_loc ⊔ K₂) g)) :
    ∑' q : Quotient (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod J₂) T), φ₁ q.out.1 * φ₂ q.out.2 =
      (Nat.card (K₂ ⧸ J₂.subgroupOf K₂) : ℂ) *
        (∑' p₁ : Quotient (sjlDoubleCoset ι₁ K₁ T), φ₁ p₁.out *
          sjlKappa T_loc Z_loc K₂ (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out))
            (sjlLocImage ι₂ T_loc Z)) *
        ∑' r : G₂ ⧸ (Z_loc ⊔ K₂), φ₂ r.out := by
  obtain ⟨hsupp_fib, hfin_LZ, hglob⟩ := unfold_global_to_local ι₁ ι₂ K₁ J₂ K₂ hK₂ T Z hZT hT_comm
    hZ_stab T_loc hι₂T hι₂_inj φ₁ hφ₁_T hφ₁_K φ₂ hφ₂_T
    (fun u hu g ↦ hφ₂_K u (Subgroup.mem_sup_right hu) g) hsupp
  rw [hglob, mul_assoc]
  congr 1
  rw [← tsum_mul_right]
  refine tsum_congr fun p₁ ↦ ?_
  by_cases hp₁ : φ₁ p₁.out = 0
  · simp [hp₁]
  · have hZ_L : sjlLocImage ι₂ T_loc Z ≤ sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out) := by
      rintro x ⟨z, hz, hzx⟩
      have hz1 := (hZ_stab (p₁.out, 1)) ▸ hz
      exact ⟨z, (mem_sjlStab_iff ι₁ K₁ T p₁.out z).mpr
        ⟨hz1.1, ((mem_sjlStab_iff (ι₁.prod ι₂) (K₁.prod J₂) T (p₁.out, 1) z).mp hz1).2.1⟩, hzx⟩
    have hZ_K₂ : ∀ g : G₂, sjlLocImage ι₂ T_loc Z ≤ sjlU T_loc K₂ g := fun g x ⟨z, hz, hzx⟩ ↦ by
      have hzg := (hZ_stab (1, g)) ▸ hz
      have hzJ : g⁻¹ * ι₂ z * g ∈ J₂ :=
        ((mem_sjlStab_iff (ι₁.prod ι₂) (K₁.prod J₂) T (1, g) z).mp hzg).2.2
      exact (mem_sjlStab_iff T_loc.subtype K₂ (⊤ : Subgroup T_loc) g x).mpr
        ⟨trivial, by rw [← hzx]; exact hK₂ hzJ⟩ |>.2
    have hfib := unfold_local_fiber_elliptic T_loc hT_loc_comm Z_loc K₂ hZ_cent hZ_le
      (sjlLocImage ι₂ T_loc (sjlStab ι₁ K₁ T p₁.out)) (sjlLocImage ι₂ T_loc Z) hZ_L hZ_K₂
      (hfin_LU p₁.out) (hfin_LZ p₁.out) hfin_U1 hfin_U2 hfin_H φ₂ hφ₂_T hφ₂_K (hsupp_fib p₁ hp₁)
    dsimp only at hfib
    rw [hfib, sjlKappa]
    have heqH : (K₂ ⊔ Z_loc : Subgroup G₂) = Z_loc ⊔ K₂ := sup_comm K₂ Z_loc
    have heqH1 : ((Z_loc ⊔ K₂).map (MulAut.conj (1 : G₂)).toMonoidHom).comap T_loc.subtype =
        sjlU T_loc (Z_loc ⊔ K₂) 1 := rfl
    rw [heqH1]
    ring

end Lib.HilbertGalois.SJL
