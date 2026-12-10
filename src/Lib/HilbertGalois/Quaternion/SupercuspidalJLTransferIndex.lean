module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferArch
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Abelian and Bruhat–Tits tree group-index identities for orbital unfolding

Provides:
- `abelian_quot_index_ratio`,
- `tree_centralizer_index_ratio`.
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Classical

namespace Lib.HilbertGalois.SJL

private lemma nat_step_arith {a b b' c d e x g l : ℕ}
    (hb : b = b') (hx : c * b = x) (hg : b' * a = g) (hc : c = e) (hl : d * e = l) :
    a * x * d = g * l := by
  subst hb hc hx hg hl; ring

private lemma nat_abelian_cancel {cGU cUW cLV cLW cGW cGV cVW cLU : ℕ}
    (hU : cGU * cUW * cLW = cGW * cLU) (hV : cGV * cVW * cLW = cGW * cLV)
    (hne : cLW * cGW ≠ 0) :
    cGU * cUW * cLV = cGV * cVW * cLU := by
  refine Nat.mul_right_cancel (Nat.pos_of_ne_zero hne) ?_
  calc cGU * cUW * cLV * (cLW * cGW)
      = (cGU * cUW * cLW) * cLV * cGW := by ring
    _ = (cGW * cLV) * cLU * cGW := by rw [hU]; ring
    _ = (cGV * cVW * cLW) * cLU * cGW := by rw [hV]
    _ = cGV * cVW * cLU * (cLW * cGW) := by ring

private lemma nat_tree_cancel {a1 b2 d a2 b1 c1 c2 : ℕ}
    (hc1 : c1 = b1) (hc2 : c2 = b2) (hs1 : d * a1 = c1) (hs2 : d * a2 = c2) (hd : d ≠ 0) :
    a1 * b2 = a2 * b1 := by
  refine Nat.mul_right_cancel (Nat.pos_of_ne_zero hd) ?_
  calc a1 * b2 * d = (d * a1) * c2 := by rw [hc2]; ring
    _ = c1 * (d * a2) := by rw [hs1, hs2]
    _ = a2 * b1 * d := by rw [hc1]; ring

private lemma card_sub_quot_mul {G : Type*} [CommGroup G] {A B C : Subgroup G}
    (hAB : A ≤ B) (hBC : B ≤ C) [Finite (C ⧸ A.subgroupOf C)] :
    Nat.card (B ⧸ A.subgroupOf B) * Nat.card (C ⧸ B.subgroupOf C) =
      Nat.card (C ⧸ A.subgroupOf C) := by
  have hle : A.subgroupOf C ≤ B.subgroupOf C := fun x hx ↦ hAB hx
  have h1 := Subgroup.relIndex_mul_index hle
  let inc : B →* B.subgroupOf C :=
    { toFun := fun x ↦ ⟨⟨x.1, hBC x.2⟩, x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let proj : B.subgroupOf C →* B :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hBA : Nat.card (B ⧸ A.subgroupOf B) = (A.subgroupOf C).relIndex (B.subgroupOf C) := by
    let e : (B ⧸ A.subgroupOf B) ≃* (B.subgroupOf C ⧸ (A.subgroupOf C).subgroupOf (B.subgroupOf C)) :=
      { toFun := QuotientGroup.map (A.subgroupOf B) ((A.subgroupOf C).subgroupOf (B.subgroupOf C))
          inc fun _ hx ↦ hx
        invFun := QuotientGroup.map ((A.subgroupOf C).subgroupOf (B.subgroupOf C)) (A.subgroupOf B)
          proj fun _ hx ↦ hx
        left_inv := fun q ↦ by induction q using Quotient.inductionOn' with | h x => rfl
        right_inv := fun q ↦ by induction q using Quotient.inductionOn' with | h x => rfl
        map_mul' := fun x y ↦ map_mul _ x y }
    exact Nat.card_congr e.toEquiv
  rw [hBA]; exact h1

private def quot_sup_right_equiv {G : Type*} [CommGroup G] (A B : Subgroup G) :
    B ⧸ (A ⊓ B).subgroupOf B ≃* (A ⊔ B : Subgroup G) ⧸ A.subgroupOf (A ⊔ B) := by
  let π : B →* (A ⊔ B : Subgroup G) ⧸ A.subgroupOf (A ⊔ B) :=
    (QuotientGroup.mk' (A.subgroupOf (A ⊔ B))).comp (Subgroup.inclusion (le_sup_right : B ≤ A ⊔ B))
  have hsurj : Function.Surjective π := fun q ↦ by
    induction q using Quotient.inductionOn' with | h x =>
    obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup.mp x.2
    refine ⟨⟨b, hb⟩, QuotientGroup.eq.mpr ?_⟩
    show ((⟨b, (le_sup_right : B ≤ A ⊔ B) hb⟩ : ↥(A ⊔ B))⁻¹ * x).1 ∈ A
    change b⁻¹ * x.1 ∈ A
    rw [← hab, ← mul_assoc, mul_comm b⁻¹ a, mul_assoc, inv_mul_cancel, mul_one]
    exact ha
  have hker : π.ker = (A ⊓ B).subgroupOf B := by
    ext ⟨b, hb⟩
    simp [π, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
    change b ∈ A ↔ b ∈ A
    rfl
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective π hsurj)

/-- Universal finite-index identity in an abelian group `G`: for `Z ≤ L ⊓ U ⊓ V`,
`[G : L·U] * [U : U∩V] * [L∩V : Z] = [G : L·V] * [V : U∩V] * [L∩U : Z]`. -/
lemma abelian_quot_index_ratio {G : Type*} [CommGroup G] (L U V Z : Subgroup G)
    (hZ : Z ≤ L ⊓ U ⊓ V)
    [Finite (G ⧸ (L ⊔ U))] [Finite (G ⧸ (L ⊔ V))]
    [Finite ((L ⊓ U : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U))]
    [Finite ((L ⊓ V : Subgroup G) ⧸ Z.subgroupOf (L ⊓ V))]
    [Finite (U ⧸ (U ⊓ V).subgroupOf U)] [Finite (V ⧸ (U ⊓ V).subgroupOf V)] :
    Nat.card (G ⧸ (L ⊔ U)) * Nat.card (U ⧸ (U ⊓ V).subgroupOf U) *
        Nat.card ((L ⊓ V : Subgroup G) ⧸ Z.subgroupOf (L ⊓ V)) =
      Nat.card (G ⧸ (L ⊔ V)) * Nat.card (V ⧸ (U ⊓ V).subgroupOf V) *
        Nat.card ((L ⊓ U : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U)) := by
  let W := U ⊓ V
  have hZ_W : Z ≤ L ⊓ W := fun _ hz ↦ ⟨(hZ hz).1.1, (hZ hz).1.2, (hZ hz).2⟩
  have step (X : Subgroup G) (hWX : W ≤ X) (hZX : Z ≤ L ⊓ X)
      [Finite (G ⧸ (L ⊔ X))] [Finite ((L ⊓ X : Subgroup G) ⧸ Z.subgroupOf (L ⊓ X))]
      [Finite (X ⧸ W.subgroupOf X)] :
      Nat.card (G ⧸ (L ⊔ X)) * Nat.card (X ⧸ W.subgroupOf X) *
          Nat.card ((L ⊓ W : Subgroup G) ⧸ Z.subgroupOf (L ⊓ W)) =
        Nat.card (G ⧸ (L ⊔ W)) * Nat.card ((L ⊓ X : Subgroup G) ⧸ Z.subgroupOf (L ⊓ X)) := by
    have hmod : (L ⊓ X) ⊔ W = (L ⊔ W) ⊓ X := by
      refine le_antisymm (sup_le (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
          (le_inf le_sup_right hWX)) fun x ⟨hlw, hx⟩ ↦ ?_
      obtain ⟨l, hl, w, hw, rfl⟩ := Subgroup.mem_sup.mp hlw
      have hlX : l ∈ L ⊓ X := ⟨hl, by simpa using X.mul_mem hx (X.inv_mem (hWX hw))⟩
      exact Subgroup.mem_sup.mpr ⟨l, hlX, w, hw, rfl⟩
    have e_sup : ((L ⊔ W : Subgroup G) ⊔ X : Subgroup G) = L ⊔ X := by
      refine le_antisymm (sup_le (sup_le le_sup_left (hWX.trans le_sup_right)) le_sup_right)
        (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
    have hL_rel : Nat.card (X ⧸ ((L ⊔ W) ⊓ X).subgroupOf X) =
        Nat.card ((L ⊔ X : Subgroup G) ⧸ (L ⊔ W).subgroupOf (L ⊔ X)) := by
      have hcard := Nat.card_congr (quot_sup_right_equiv (L ⊔ W) X).toEquiv
      have hq : Nat.card (↥((L ⊔ W) ⊔ X) ⧸ (L ⊔ W).subgroupOf ((L ⊔ W) ⊔ X)) =
          Nat.card (↥(L ⊔ X) ⧸ (L ⊔ W).subgroupOf (L ⊔ X)) := by
        rw [e_sup]
      exact hcard.trans hq
    have h_mod_eq : Nat.card (((L ⊓ X) ⊔ W : Subgroup G) ⧸ W.subgroupOf ((L ⊓ X) ⊔ W)) =
        Nat.card ((L ⊓ X : Subgroup G) ⧸ (L ⊓ W).subgroupOf (L ⊓ X)) := by
      have hinf_eq : W ⊓ (L ⊓ X) = L ⊓ W := by
        ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨hw, hl, _⟩ ↦ ⟨hl, hw⟩, fun ⟨hl, hw⟩ ↦ ⟨hw, hl, hWX hw⟩⟩
      have hsup_comm : (L ⊓ X) ⊔ W = W ⊔ (L ⊓ X) := sup_comm _ _
      have hcard := (Nat.card_congr (quot_sup_right_equiv W (L ⊓ X)).toEquiv).symm
      rw [hinf_eq] at hcard
      calc Nat.card (((L ⊓ X) ⊔ W : Subgroup G) ⧸ W.subgroupOf ((L ⊓ X) ⊔ W))
          = Nat.card ((W ⊔ (L ⊓ X) : Subgroup G) ⧸ W.subgroupOf (W ⊔ (L ⊓ X))) := by rw [hsup_comm]
        _ = Nat.card ((L ⊓ X : Subgroup G) ⧸ (L ⊓ W).subgroupOf (L ⊓ X)) := hcard
    have h_split_X : Nat.card (((L ⊓ X) ⊔ W : Subgroup G) ⧸ W.subgroupOf _) *
        Nat.card (X ⧸ ((L ⊓ X) ⊔ W).subgroupOf X) = Nat.card (X ⧸ W.subgroupOf X) :=
      card_sub_quot_mul le_sup_right (sup_le inf_le_right hWX)
    have h_split_LX : Nat.card ((L ⊓ W : Subgroup G) ⧸ Z.subgroupOf (L ⊓ W)) *
        Nat.card ((L ⊓ X : Subgroup G) ⧸ (L ⊓ W).subgroupOf (L ⊓ X)) =
        Nat.card ((L ⊓ X : Subgroup G) ⧸ Z.subgroupOf (L ⊓ X)) :=
      card_sub_quot_mul hZ_W (inf_le_inf_left L hWX)
    have _ : Finite (X ⧸ ((L ⊔ W) ⊓ X).subgroupOf X) := by
      have hsurj : Function.Surjective (QuotientGroup.map (W.subgroupOf X)
          (((L ⊔ W) ⊓ X).subgroupOf X) (MonoidHom.id ↥X)
          fun _ hx ↦ hmod ▸ (le_sup_right : W ≤ (L ⊓ X) ⊔ W) hx) :=
        fun q ↦ by
          induction q using Quotient.inductionOn' with | h x =>
          exact ⟨QuotientGroup.mk x, rfl⟩
      exact Finite.of_surjective _ hsurj
    have _ : Finite ((L ⊔ X : Subgroup G) ⧸ (L ⊔ W).subgroupOf (L ⊔ X)) := by
      have hfin_sup : Finite (↥((L ⊔ W) ⊔ X) ⧸ (L ⊔ W).subgroupOf ((L ⊔ W) ⊔ X)) :=
        Finite.of_equiv _ (quot_sup_right_equiv (L ⊔ W) X).toEquiv
      rw [e_sup] at hfin_sup
      exact hfin_sup
    have _ : Finite (G ⧸ (L ⊔ W)) := by
      let mapWX : (G ⧸ (L ⊔ W)) →* (G ⧸ (L ⊔ X)) :=
        QuotientGroup.map (L ⊔ W) (L ⊔ X) (MonoidHom.id G) (sup_le_sup_left hWX L)
      let pair : (G ⧸ (L ⊔ W)) →
          (G ⧸ (L ⊔ X)) × (↥(L ⊔ X) ⧸ (L ⊔ W).subgroupOf (L ⊔ X)) := fun q ↦
        let qX := mapWX q
        let d : qX.out⁻¹ * q.out ∈ L ⊔ X := QuotientGroup.eq.mp
          ((QuotientGroup.out_eq' qX).trans (congrArg mapWX (QuotientGroup.out_eq' q)).symm)
        (qX, QuotientGroup.mk ⟨_, d⟩)
      refine Finite.of_injective pair fun a b h ↦ ?_
      have hqX : mapWX a = mapWX b := congrArg Prod.fst h
      have hp2 := QuotientGroup.eq.mp (congrArg Prod.snd h)
      change ((mapWX a).out⁻¹ * a.out)⁻¹ * ((mapWX b).out⁻¹ * b.out) ∈ L ⊔ W at hp2
      rw [hqX] at hp2
      rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
      simpa [mul_assoc] using hp2
    have h_split_G : Nat.card ((L ⊔ X : Subgroup G) ⧸ (L ⊔ W).subgroupOf (L ⊔ X)) *
        Nat.card (G ⧸ (L ⊔ X)) = Nat.card (G ⧸ (L ⊔ W)) :=
      Subgroup.relIndex_mul_index (sup_le_sup_left hWX L)
    rw [hmod] at h_split_X h_mod_eq
    exact nat_step_arith hL_rel h_split_X h_split_G h_mod_eq h_split_LX
  have hZ_U : Z ≤ L ⊓ U := fun _ hz ↦ (hZ hz).1
  have hZ_V : Z ≤ L ⊓ V := fun _ hz ↦ ⟨(hZ hz).1.1, (hZ hz).2⟩
  have _ : Finite ((L ⊓ W : Subgroup G) ⧸ Z.subgroupOf (L ⊓ W)) := by
    refine Finite.of_injective (QuotientGroup.map (Z.subgroupOf (L ⊓ W)) (Z.subgroupOf (L ⊓ U))
      (Subgroup.inclusion (inf_le_inf_left L inf_le_left)) fun _ hx ↦ hx) ?_
    intro a b h; induction a using Quotient.inductionOn' with | h x =>
    induction b using Quotient.inductionOn' with | h y =>
    change (QuotientGroup.mk (Subgroup.inclusion (inf_le_inf_left L inf_le_left) x) :
        ↥(L ⊓ U) ⧸ Z.subgroupOf (L ⊓ U)) =
      QuotientGroup.mk (Subgroup.inclusion (inf_le_inf_left L inf_le_left) y) at h
    have h' : (Subgroup.inclusion (inf_le_inf_left L inf_le_left) x)⁻¹ *
        Subgroup.inclusion (inf_le_inf_left L inf_le_left) y ∈ Z.subgroupOf (L ⊓ U) :=
      QuotientGroup.eq.mp h
    exact QuotientGroup.eq.mpr h'
  have hU := step U inf_le_left hZ_U
  have hV := step V inf_le_right hZ_V
  have hne_LW : Nat.card ((L ⊓ W : Subgroup G) ⧸ Z.subgroupOf (L ⊓ W)) ≠ 0 := Nat.card_pos.ne'
  have hne_GW : Nat.card (G ⧸ (L ⊔ W)) ≠ 0 := by
    have h0 : Nat.card (G ⧸ (L ⊔ U)) * Nat.card (U ⧸ W.subgroupOf U) *
        Nat.card ((L ⊓ W : Subgroup G) ⧸ Z.subgroupOf (L ⊓ W)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne') hne_LW
    rw [hU] at h0; exact (mul_ne_zero_iff.mp h0).1
  exact nat_abelian_cancel hU hV (mul_ne_zero hne_LW hne_GW)

private lemma treeQuotCard {G : Type*} [CommGroup G] (Z_loc U V : Subgroup G)
    (hZ : Z_loc ⊓ U ≤ Z_loc ⊓ V) [Finite (U ⧸ (U ⊓ V).subgroupOf U)] :
    Finite ((Z_loc ⊔ U : Subgroup G) ⧸ (Z_loc ⊔ (U ⊓ V)).subgroupOf (Z_loc ⊔ U)) ∧
      Nat.card ((Z_loc ⊔ U : Subgroup G) ⧸ (Z_loc ⊔ (U ⊓ V)).subgroupOf (Z_loc ⊔ U)) =
        Nat.card (U ⧸ (U ⊓ V).subgroupOf U) := by
  let J := Z_loc ⊔ (U ⊓ V)
  have hinf : J ⊓ U = U ⊓ V := by
    refine le_antisymm ?_ (le_inf le_sup_right inf_le_left)
    rintro x ⟨hx, hu⟩
    obtain ⟨z, hz, w, hw, rfl⟩ := Subgroup.mem_sup.mp hx
    have hz1 : z ∈ Z_loc ⊓ U := ⟨hz, by
      have hm := U.mul_mem hu (U.inv_mem hw.1)
      rwa [mul_inv_cancel_right] at hm⟩
    exact ⟨hu, V.mul_mem (hZ hz1).2 hw.2⟩
  have hsup : J ⊔ U = Z_loc ⊔ U :=
    le_antisymm (sup_le (sup_le le_sup_left (inf_le_left.trans le_sup_right)) le_sup_right)
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
  have hfin : Finite (↥(J ⊔ U) ⧸ J.subgroupOf (J ⊔ U)) := by
    have _ : Finite (U ⧸ (J ⊓ U).subgroupOf U) := by rwa [hinf]
    exact Finite.of_equiv _ (quot_sup_right_equiv J U).toEquiv
  have hcard : Nat.card (↥(J ⊔ U) ⧸ J.subgroupOf (J ⊔ U)) = Nat.card (U ⧸ (J ⊓ U).subgroupOf U) :=
    (Nat.card_congr (quot_sup_right_equiv J U).toEquiv).symm
  rw [hsup] at hfin hcard
  rw [hinf] at hcard
  exact ⟨hfin, hcard⟩

/-- Index ratio for `H_i = Z_loc ⊔ U_i` inside an abelian group `G` when `Z_loc ⊓ U₁ = Z_loc ⊓ U₂`. -/
lemma tree_centralizer_index_ratio {G : Type*} [CommGroup G] (Z_loc U₁ U₂ : Subgroup G)
    (hZ : Z_loc ⊓ U₁ = Z_loc ⊓ U₂)
    [Finite (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁)] [Finite (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂)] :
    let H₁ := Z_loc ⊔ U₁
    let H₂ := Z_loc ⊔ U₂
    Nat.card (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) * Nat.card (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) =
      Nat.card (H₂ ⧸ (H₁ ⊓ H₂).subgroupOf H₂) * Nat.card (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) := by
  intro H₁ H₂
  let J := Z_loc ⊔ (U₁ ⊓ U₂)
  have hJ₁ : J ≤ H₁ := sup_le le_sup_left (inf_le_left.trans le_sup_right)
  have hJ₂ : J ≤ H₂ := sup_le le_sup_left (inf_le_right.trans le_sup_right)
  have hJ_inf : J ≤ H₁ ⊓ H₂ := le_inf hJ₁ hJ₂
  obtain ⟨hfin1, hcard1⟩ := treeQuotCard Z_loc U₁ U₂ hZ.le
  have _ : Finite (U₂ ⧸ (U₂ ⊓ U₁).subgroupOf U₂) := by
    have h : Finite (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂) := inferInstance
    rwa [inf_comm U₁ U₂] at h
  obtain ⟨hfin2, hcard2⟩ := treeQuotCard Z_loc U₂ U₁ hZ.symm.le
  rw [inf_comm U₂ U₁] at hfin2 hcard2
  have _ : Finite (H₁ ⧸ J.subgroupOf H₁) := hfin1
  have _ : Finite (H₂ ⧸ J.subgroupOf H₂) := hfin2
  have hs1 := card_sub_quot_mul hJ_inf (inf_le_left : H₁ ⊓ H₂ ≤ H₁)
  have hs2 := card_sub_quot_mul hJ_inf (inf_le_right : H₁ ⊓ H₂ ≤ H₂)
  have hne : Nat.card ((H₁ ⊓ H₂ : Subgroup G) ⧸ J.subgroupOf (H₁ ⊓ H₂)) ≠ 0 := by
    have _ : Finite ((H₁ ⊓ H₂ : Subgroup G) ⧸ J.subgroupOf (H₁ ⊓ H₂)) := by
      refine Finite.of_injective (QuotientGroup.map (J.subgroupOf (H₁ ⊓ H₂)) (J.subgroupOf H₁)
        (Subgroup.inclusion inf_le_left) fun _ hx ↦ hx) fun a b h ↦ by
        induction a using Quotient.inductionOn' with | h x =>
        induction b using Quotient.inductionOn' with | h y =>
        have h' : (Subgroup.inclusion (inf_le_left : H₁ ⊓ H₂ ≤ H₁) x)⁻¹ *
            Subgroup.inclusion (inf_le_left : H₁ ⊓ H₂ ≤ H₁) y ∈ J.subgroupOf H₁ :=
          QuotientGroup.eq.mp h
        exact QuotientGroup.eq.mpr h'
    exact Nat.card_pos.ne'
  exact nat_tree_cancel hcard1 hcard2 hs1 hs2 hne

end Lib.HilbertGalois.SJL
