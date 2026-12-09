module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferIndex
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchLoc
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Commensurability invariance and isomorphism transport for `sjlKappa`

Proves that `sjlKappa` is invariant when changing `U₁` to a commensurable subgroup `U₂`
agreeing on `Z_loc ⊓ U₁ = Z_loc ⊓ U₂`, and under multiplicative group isomorphisms.
-/

@[expose] public section
noncomputable section

open scoped Classical

namespace Lib.HilbertGalois.SJL

/-- Helper equivalence for index transport along a `MulEquiv`. -/
private def quotMapEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (A : Subgroup G₁) : G₁ ⧸ A ≃ G₂ ⧸ A.map e.toMonoidHom where
  toFun := Quotient.lift (fun x ↦ QuotientGroup.mk (e x)) fun a b hab ↦
    QuotientGroup.eq.mpr (by
      have ha : a⁻¹ * b ∈ A := QuotientGroup.leftRel_apply.mp hab
      exact ⟨a⁻¹ * b, ha, by simp⟩)
  invFun := Quotient.lift (fun y ↦ QuotientGroup.mk (e.symm y)) fun a b hab ↦
    QuotientGroup.eq.mpr (by
      obtain ⟨z, hz, hze⟩ := QuotientGroup.leftRel_apply.mp hab
      have h1 : (e.symm a)⁻¹ * e.symm b = z := e.injective <| by
        change e ((e.symm a)⁻¹ * e.symm b) = e.toMonoidHom z
        rw [map_mul, map_inv, e.apply_symm_apply, e.apply_symm_apply, hze]
      rwa [h1])
  left_inv q := Quotient.inductionOn' q fun x ↦ by
    change Quotient.lift (fun y ↦ QuotientGroup.mk (e.symm y)) _ (Quotient.mk'' (e x)) = Quotient.mk'' x
    rw [Quotient.lift_mk, e.symm_apply_apply]
  right_inv q := Quotient.inductionOn' q fun y ↦ by
    change Quotient.lift (fun x ↦ QuotientGroup.mk (e x)) _ (Quotient.mk'' (e.symm y)) = Quotient.mk'' y
    rw [Quotient.lift_mk, e.apply_symm_apply]

/-- Helper equivalence for subgroup-quotient index transport along a `MulEquiv`. -/
private def subQuotMapEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (A B : Subgroup G₁) :
    A ⧸ B.subgroupOf A ≃ (A.map e.toMonoidHom) ⧸ (B.map e.toMonoidHom).subgroupOf (A.map e.toMonoidHom) :=
  let eA : A ≃* A.map e.toMonoidHom :=
    { toEquiv :=
        { toFun x := ⟨e x.1, Subgroup.mem_map_of_mem _ x.2⟩
          invFun y := ⟨e.symm y.1, by obtain ⟨x, hx, hxy⟩ := y.2; simpa [← hxy] using hx⟩
          left_inv x := Subtype.ext (e.symm_apply_apply x.1)
          right_inv y := Subtype.ext (e.apply_symm_apply y.1) }
      map_mul' _ _ := Subtype.ext (map_mul e _ _) }
  Quotient.congr eA.toEquiv fun a b ↦ by
    simp only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
    change a.1⁻¹ * b.1 ∈ B ↔ (eA a).1⁻¹ * (eA b).1 ∈ B.map e.toMonoidHom
    have heq : (eA a).1⁻¹ * (eA b).1 = e (a.1⁻¹ * b.1) := by
      change (e a.1)⁻¹ * e b.1 = e (a.1⁻¹ * b.1); simp only [map_mul, map_inv]
    rw [heq]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨z, hz, hze⟩ ↦ e.injective hze ▸ hz⟩

/-- Invariance of `sjlKappa`-ratio under replacing `U₁` by a commensurable `U₂` matching on `Z_loc`. -/
theorem sjlKappa_ratio_eq_of_commensurable {G : Type*} [CommGroup G]
    (Z_loc U₁ U₂ L Z : Subgroup G)
    (hZL : Z ≤ L) (hZU1 : Z ≤ U₁) (hZU2 : Z ≤ U₂) (hZloc : Z_loc ⊓ U₁ = Z_loc ⊓ U₂)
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
  let H₁ := Z_loc ⊔ U₁
  let H₂ := Z_loc ⊔ U₂
  have h1 := abelian_quot_index_ratio L U₁ U₂ Z (le_inf (le_inf hZL hZU1) hZU2)
  have h2 := tree_centralizer_index_ratio Z_loc U₁ U₂ hZloc
  have _ : Finite (G ⧸ (H₁ ⊓ H₂)) := by
    let ψ : G ⧸ (H₁ ⊓ H₂) → (G ⧸ H₁) × (G ⧸ H₂) := fun q ↦
      (QuotientGroup.mk q.out, QuotientGroup.mk q.out)
    refine Finite.of_injective ψ fun a b h ↦ ?_
    have ha := QuotientGroup.eq.mp (congrArg Prod.fst h)
    have hb := QuotientGroup.eq.mp (congrArg Prod.snd h)
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
    exact ⟨ha, hb⟩
  have hfin_H1 : Finite (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) := by
    refine Finite.of_injective
      (Quotient.lift (fun x : H₁ ↦ (QuotientGroup.mk x.1 : G ⧸ (H₁ ⊓ H₂))) fun a b hab ↦
        QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply (s := (H₁ ⊓ H₂).subgroupOf H₁)).mp hab))
      fun a b h ↦ by
        induction a using Quotient.inductionOn' with | h x =>
        induction b using Quotient.inductionOn' with | h y =>
        have heq : (QuotientGroup.mk x.1 : G ⧸ (H₁ ⊓ H₂)) = QuotientGroup.mk y.1 := h
        exact QuotientGroup.eq.mpr (show x.1⁻¹ * y.1 ∈ H₁ ⊓ H₂ from QuotientGroup.eq.mp heq)
  have hfin_H2 : Finite (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) := by
    refine Finite.of_injective
      (Quotient.lift (fun x : H₂ ↦ (QuotientGroup.mk x.1 : G ⧸ (H₁ ⊓ H₂))) fun a b hab ↦
        QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply (s := (H₁ ⊓ H₂).subgroupOf H₂)).mp hab))
      fun a b h ↦ by
        induction a using Quotient.inductionOn' with | h x =>
        induction b using Quotient.inductionOn' with | h y =>
        have heq : (QuotientGroup.mk x.1 : G ⧸ (H₁ ⊓ H₂)) = QuotientGroup.mk y.1 := h
        exact QuotientGroup.eq.mpr (show x.1⁻¹ * y.1 ∈ H₁ ⊓ H₂ from QuotientGroup.eq.mp heq)
  have hs1 : Nat.card (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) * Nat.card (G ⧸ H₁) =
      Nat.card (G ⧸ (H₁ ⊓ H₂)) := by
    have hr := Subgroup.relIndex_mul_index (inf_le_left : H₁ ⊓ H₂ ≤ H₁)
    simpa [Subgroup.relIndex, Subgroup.index] using hr
  have hs2 : Nat.card (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) * Nat.card (G ⧸ H₂) =
      Nat.card (G ⧸ (H₁ ⊓ H₂)) := by
    have hr := Subgroup.relIndex_mul_index (inf_le_right : H₁ ⊓ H₂ ≤ H₂)
    simpa [Subgroup.relIndex, Subgroup.index] using hr
  have h3 : Nat.card (G ⧸ H₁) * Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) =
      Nat.card (G ⧸ H₂) * Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) := by
    have hc1 : Nat.card (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) ≠ 0 := Nat.card_pos.ne'
    have hc2 : Nat.card (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) ≠ 0 := Nat.card_pos.ne'
    refine Nat.mul_right_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hc1) (Nat.pos_of_ne_zero hc2)) ?_
    calc Nat.card (G ⧸ H₁) * Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) *
          (Nat.card (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) * Nat.card (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂))
        = (Nat.card (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) * Nat.card (G ⧸ H₁)) *
            (Nat.card (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) * Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁)) := by
            ring
      _ = Nat.card (G ⧸ (H₁ ⊓ H₂)) *
            (Nat.card (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) * Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂)) := by
            rw [hs1, ← h2]
      _ = (Nat.card (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) * Nat.card (G ⧸ H₂)) *
            Nat.card (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) * Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) := by
            rw [← hs2]; ring
      _ = Nat.card (G ⧸ H₂) * Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) *
            (Nat.card (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) * Nat.card (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂)) := by
            ring
  have hn1 : (Nat.card ((L ⊓ U₁ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₁)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hn2 : (Nat.card ((L ⊓ U₂ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₂)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hn3 : (Nat.card (G ⧸ H₁) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hn4 : (Nat.card (G ⧸ H₂) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hn5 : (Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hn6 : (Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h1C : (Nat.card (G ⧸ (L ⊔ U₁)) : ℂ) * (Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) : ℂ) *
      (Nat.card ((L ⊓ U₂ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₂)) : ℂ) =
      (Nat.card (G ⧸ (L ⊔ U₂)) : ℂ) * (Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) : ℂ) *
      (Nat.card ((L ⊓ U₁ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₁)) : ℂ) := by exact_mod_cast h1
  have h3C : (Nat.card (G ⧸ H₁) : ℂ) * (Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) : ℂ) =
      (Nat.card (G ⧸ H₂) : ℂ) * (Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) : ℂ) := by exact_mod_cast h3
  have hmul : (Nat.card (G ⧸ (L ⊔ U₁)) : ℂ) *
        ((Nat.card ((L ⊓ U₂ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₂)) : ℂ) * (Nat.card (G ⧸ H₂) : ℂ)) =
      (Nat.card (G ⧸ (L ⊔ U₂)) : ℂ) *
        ((Nat.card ((L ⊓ U₁ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₁)) : ℂ) * (Nat.card (G ⧸ H₁) : ℂ)) :=
    mul_right_cancel₀ (mul_ne_zero hn5 hn6) <| by
      calc (Nat.card (G ⧸ (L ⊔ U₁)) : ℂ) *
              ((Nat.card ((L ⊓ U₂ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₂)) : ℂ) * (Nat.card (G ⧸ H₂) : ℂ)) *
              ((Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) : ℂ) * (Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) : ℂ))
          = ((Nat.card (G ⧸ (L ⊔ U₁)) : ℂ) * (Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) : ℂ) *
                (Nat.card ((L ⊓ U₂ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₂)) : ℂ)) *
              ((Nat.card (G ⧸ H₂) : ℂ) * (Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) : ℂ)) := by ring
        _ = ((Nat.card (G ⧸ (L ⊔ U₂)) : ℂ) * (Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) : ℂ) *
                (Nat.card ((L ⊓ U₁ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₁)) : ℂ)) *
              ((Nat.card (G ⧸ H₁) : ℂ) * (Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) : ℂ)) := by
              rw [h1C, h3C]
        _ = (Nat.card (G ⧸ (L ⊔ U₂)) : ℂ) *
              ((Nat.card ((L ⊓ U₁ : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U₁)) : ℂ) * (Nat.card (G ⧸ H₁) : ℂ)) *
              ((Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) : ℂ) * (Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) : ℂ)) := by
              ring
  dsimp only [H₁, H₂] at h3C hmul hn3 hn4
  field_simp [hn1, hn2, hn3, hn4]
  linear_combination hmul

private lemma sjlU_sup_center {G : Type*} [Group G] {T Z K : Subgroup G}
    (hZc : Z ≤ Subgroup.center G) (hZT : Z ≤ T) :
    sjlU T (Z ⊔ K) 1 = Z.subgroupOf T ⊔ sjlU T K 1 := by
  let M : Subgroup G :=
    { carrier := {x | ∃ z ∈ Z, ∃ k ∈ K, z * k = x}
      one_mem' := ⟨1, Z.one_mem, 1, K.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨z₁, hz₁, k₁, hk₁, rfl⟩ ⟨z₂, hz₂, k₂, hk₂, rfl⟩
        have hc : k₁ * z₂ = z₂ * k₁ := Subgroup.mem_center_iff.mp (hZc hz₂) k₁
        exact ⟨z₁ * z₂, Z.mul_mem hz₁ hz₂, k₁ * k₂, K.mul_mem hk₁ hk₂, by
          calc z₁ * z₂ * (k₁ * k₂) = z₁ * (z₂ * k₁) * k₂ := by group
            _ = z₁ * (k₁ * z₂) * k₂ := by rw [← hc]
            _ = z₁ * k₁ * (z₂ * k₂) := by group⟩
      inv_mem' := by
        rintro _ ⟨z, hz, k, hk, rfl⟩
        have hc : k⁻¹ * z⁻¹ = z⁻¹ * k⁻¹ := Subgroup.mem_center_iff.mp (hZc (Z.inv_mem hz)) k⁻¹
        exact ⟨z⁻¹, Z.inv_mem hz, k⁻¹, K.inv_mem hk, by
          calc z⁻¹ * k⁻¹ = k⁻¹ * z⁻¹ := hc.symm
            _ = (z * k)⁻¹ := by group⟩ }
  have hle : Z ⊔ K ≤ M := sup_le (fun z hz ↦ ⟨z, hz, 1, K.one_mem, mul_one z⟩)
    (fun k hk ↦ ⟨1, Z.one_mem, k, hk, one_mul k⟩)
  refine le_antisymm (fun t ht ↦ ?_) (sup_le (fun t hz ↦ ?_) (fun t hk ↦ ?_))
  · obtain ⟨x, hx, hxt⟩ := ht
    have ht' : t.1 ∈ Z ⊔ K := by
      have hx' : x = t.1 := by simpa [MulAut.conj_apply] using hxt
      exact hx' ▸ hx
    obtain ⟨z, hz, k, hk, hzk⟩ := hle ht'
    have hk_eq : z⁻¹ * t.1 = k := by rw [← hzk]; group
    have hu : ⟨z⁻¹ * t.1, T.mul_mem (T.inv_mem (hZT hz)) t.2⟩ ∈ sjlU T K 1 :=
      ⟨k, hk, by simpa [MulAut.conj_apply] using hk_eq.symm⟩
    have hprod : (⟨z, hZT hz⟩ : T) * ⟨z⁻¹ * t.1, T.mul_mem (T.inv_mem (hZT hz)) t.2⟩ = t :=
      Subtype.ext (by simp)
    rw [← hprod]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hz) (Subgroup.mem_sup_right hu)
  · refine ⟨t.1, Subgroup.mem_sup_left hz, by simp⟩
  · obtain ⟨y, hy, hyt⟩ := hk
    have hy' : y = t.1 := by simpa using hyt
    exact ⟨t.1, Subgroup.mem_sup_right (hy' ▸ hy), by simp⟩

/-- Transport of `sjlKappa` along a local centralizer isomorphism `e : T₁ ≃* T₂`. -/
theorem sjlKappa_eq_of_localIso {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (T₁ Z₁_loc K₁_loc : Subgroup G₁) (hT₁_comm : ∀ a b : T₁, a * b = b * a)
    (hZ₁_cent : Z₁_loc ≤ Subgroup.center G₁) (hZ₁_le : Z₁_loc ≤ T₁) (L₁ Z₁ : Subgroup T₁)
    (T₂ Z₂_loc K₂_loc : Subgroup G₂)
    (hZ₂_cent : Z₂_loc ≤ Subgroup.center G₂) (hZ₂_le : Z₂_loc ≤ T₂) (L₂ Z₂ : Subgroup T₂)
    (e : T₁ ≃* T₂)
    (hZ_eq : (Z₂_loc.subgroupOf T₂).comap e.toMonoidHom = Z₁_loc.subgroupOf T₁)
    (hL_eq : L₂ = L₁.map e.toMonoidHom)
    (hZ_sub_eq : Z₂ = Z₁.map e.toMonoidHom)
    (hZL : Z₁ ≤ L₁) (hZU1 : Z₁ ≤ sjlU T₁ K₁_loc 1)
    (hZU2 : Z₁ ≤ (sjlU T₂ K₂_loc 1).comap e.toMonoidHom)
    (hZloc : (Z₁_loc.subgroupOf T₁) ⊓ sjlU T₁ K₁_loc 1 =
      (Z₁_loc.subgroupOf T₁) ⊓ (sjlU T₂ K₂_loc 1).comap e.toMonoidHom)
    [Finite (T₁ ⧸ (L₁ ⊔ sjlU T₁ K₁_loc 1))] [Finite (T₂ ⧸ (L₂ ⊔ sjlU T₂ K₂_loc 1))]
    [Finite ((L₁ ⊓ sjlU T₁ K₁_loc 1 : Subgroup T₁) ⧸ Z₁.subgroupOf _)]
    [Finite ((L₂ ⊓ sjlU T₂ K₂_loc 1 : Subgroup T₂) ⧸ Z₂.subgroupOf _)]
    [Finite (sjlU T₁ K₁_loc 1 ⧸ (sjlU T₁ K₁_loc 1 ⊓ (sjlU T₂ K₂_loc 1).comap e.toMonoidHom).subgroupOf _)]
    [Finite ((sjlU T₂ K₂_loc 1).comap e.toMonoidHom ⧸
      (sjlU T₁ K₁_loc 1 ⊓ (sjlU T₂ K₂_loc 1).comap e.toMonoidHom).subgroupOf _)]
    [Finite (T₁ ⧸ sjlU T₁ (Z₁_loc ⊔ K₁_loc) 1)] [Finite (T₂ ⧸ sjlU T₂ (Z₂_loc ⊔ K₂_loc) 1)] :
    sjlKappa T₁ Z₁_loc K₁_loc L₁ Z₁ = sjlKappa T₂ Z₂_loc K₂_loc L₂ Z₂ := by
  let _ : CommGroup T₁ := { (inferInstance : Group T₁) with mul_comm := hT₁_comm }
  let U₁ := sjlU T₁ K₁_loc 1
  let U₂_raw := sjlU T₂ K₂_loc 1
  let U₂ := U₂_raw.comap e.toMonoidHom
  have hU₂_map : U₂.map e.toMonoidHom = U₂_raw := by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨e.symm y, by simpa [U₂] using hy, e.apply_symm_apply y⟩⟩
  have hH₁ : sjlU T₁ (Z₁_loc ⊔ K₁_loc) 1 = Z₁_loc.subgroupOf T₁ ⊔ U₁ :=
    sjlU_sup_center hZ₁_cent hZ₁_le
  have hH₂ : sjlU T₂ (Z₂_loc ⊔ K₂_loc) 1 = Z₂_loc.subgroupOf T₂ ⊔ U₂_raw :=
    sjlU_sup_center hZ₂_cent hZ₂_le
  have hZ₂_map : (Z₁_loc.subgroupOf T₁).map e.toMonoidHom = Z₂_loc.subgroupOf T₂ := by
    rw [← hZ_eq]; ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩⟩
  have hsup1 : (L₁ ⊔ U₂).map e.toMonoidHom = L₂ ⊔ U₂_raw := by
    rw [Subgroup.map_sup, hL_eq, hU₂_map]
  have hinf1 : (L₁ ⊓ U₂).map e.toMonoidHom = L₂ ⊓ U₂_raw := by
    rw [hL_eq, ← hU₂_map]; ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩,
      fun ⟨⟨a, ha, hay⟩, ⟨b, hb, hby⟩⟩ ↦ ⟨a, ⟨ha, by rwa [e.injective (hay.trans hby.symm)]⟩, hay⟩⟩
  have hsup2 : (Z₁_loc.subgroupOf T₁ ⊔ U₂).map e.toMonoidHom = Z₂_loc.subgroupOf T₂ ⊔ U₂_raw := by
    rw [Subgroup.map_sup, hZ₂_map, hU₂_map]
  have hc1 : Nat.card (T₁ ⧸ (L₁ ⊔ U₂)) = Nat.card (T₂ ⧸ (L₂ ⊔ U₂_raw)) :=
    (Nat.card_congr (quotMapEquiv e (L₁ ⊔ U₂))).trans (by rw [hsup1])
  have hc2 : Nat.card ((L₁ ⊓ U₂ : Subgroup T₁) ⧸ Z₁.subgroupOf (L₁ ⊓ U₂)) =
      Nat.card ((L₂ ⊓ U₂_raw : Subgroup T₂) ⧸ Z₂.subgroupOf (L₂ ⊓ U₂_raw)) :=
    (Nat.card_congr (subQuotMapEquiv e (L₁ ⊓ U₂) Z₁)).trans (by rw [hinf1, hZ_sub_eq])
  have hc3 : Nat.card (T₁ ⧸ (Z₁_loc.subgroupOf T₁ ⊔ U₂)) = Nat.card (T₂ ⧸ (Z₂_loc.subgroupOf T₂ ⊔ U₂_raw)) :=
    (Nat.card_congr (quotMapEquiv e (Z₁_loc.subgroupOf T₁ ⊔ U₂))).trans (by rw [hsup2])
  have _ : Finite (T₁ ⧸ (L₁ ⊔ U₂)) := by
    have h : Finite (T₂ ⧸ (L₂ ⊔ U₂_raw)) := inferInstance
    rw [← hsup1] at h
    exact Finite.of_equiv _ (quotMapEquiv e (L₁ ⊔ U₂)).symm
  have _ : Finite ((L₁ ⊓ U₂ : Subgroup T₁) ⧸ Z₁.subgroupOf (L₁ ⊓ U₂)) := by
    have h : Finite ((L₂ ⊓ U₂_raw : Subgroup T₂) ⧸ Z₂.subgroupOf (L₂ ⊓ U₂_raw)) := inferInstance
    rw [← hinf1, hZ_sub_eq] at h
    exact Finite.of_equiv _ (subQuotMapEquiv e (L₁ ⊓ U₂) Z₁).symm
  have _ : Finite (T₁ ⧸ (Z₁_loc.subgroupOf T₁ ⊔ U₁)) := by rw [← hH₁]; infer_instance
  have _ : Finite (T₁ ⧸ (Z₁_loc.subgroupOf T₁ ⊔ U₂)) := by
    have h : Finite (T₂ ⧸ sjlU T₂ (Z₂_loc ⊔ K₂_loc) 1) := inferInstance
    rw [hH₂, ← hsup2] at h
    exact Finite.of_equiv _ (quotMapEquiv e (Z₁_loc.subgroupOf T₁ ⊔ U₂)).symm
  calc sjlKappa T₁ Z₁_loc K₁_loc L₁ Z₁
      = (Nat.card (T₁ ⧸ (L₁ ⊔ U₁)) : ℂ) /
          ((Nat.card ((L₁ ⊓ U₁ : Subgroup T₁) ⧸ Z₁.subgroupOf (L₁ ⊓ U₁)) : ℂ) *
            (Nat.card (T₁ ⧸ (Z₁_loc.subgroupOf T₁ ⊔ U₁)) : ℂ)) := by
          simp only [sjlKappa, hH₁]; rfl
    _ = (Nat.card (T₁ ⧸ (L₁ ⊔ U₂)) : ℂ) /
          ((Nat.card ((L₁ ⊓ U₂ : Subgroup T₁) ⧸ Z₁.subgroupOf (L₁ ⊓ U₂)) : ℂ) *
            (Nat.card (T₁ ⧸ (Z₁_loc.subgroupOf T₁ ⊔ U₂)) : ℂ)) :=
          sjlKappa_ratio_eq_of_commensurable (Z₁_loc.subgroupOf T₁) U₁ U₂ L₁ Z₁ hZL hZU1 hZU2 hZloc
    _ = sjlKappa T₂ Z₂_loc K₂_loc L₂ Z₂ := by
          simp only [sjlKappa, hH₂, hc1, hc2, hc3]; rfl

end Lib.HilbertGalois.SJL
