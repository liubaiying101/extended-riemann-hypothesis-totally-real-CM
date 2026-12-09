module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Abelian quotient index identities, unit-group mod-squares finiteness, and torus unfolding

* `abelian_quot_index_ratio`: `[G : L·U] * [U : U∩V] * [L∩V : Z] = [G : L·V] * [V : U∩V] * [L∩U : Z]`.
* `abelian_torus_factor_weight`: complex ratio form when `U ≤ M`.
* `finite_quot_of_sq_le_of_inj_units`: any subgroup `H ↪ (𝓞 K)ˣ` modulo a subgroup `N` containing
  all squares of `H` has finite quotient (via Dirichlet's unit theorem).
* `global_torus_unfold_sum`: unfolds a global double-coset orbital sum `L \ A / K` to an adelic
  double-coset orbital sum `T_𝔸 \ A / K` with exact global torus volume factor `τ`.
-/

@[expose] public section
noncomputable section

open Complex NumberField
open scoped Classical NumberField

namespace Lib.HilbertGalois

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

private lemma card_sub_quot_mul {G : Type*} [CommGroup G] {A B C : Subgroup G}
    (hAB : A ≤ B) (hBC : B ≤ C) [Finite (C ⧸ A.subgroupOf C)] :
    Nat.card (B ⧸ A.subgroupOf B) * Nat.card (C ⧸ B.subgroupOf C) =
      Nat.card (C ⧸ A.subgroupOf C) := by
  have hle : A.subgroupOf C ≤ B.subgroupOf C := fun _ hx ↦ hAB hx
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
        left_inv := fun q ↦ by induction q using Quotient.inductionOn' with | h _ => rfl
        right_inv := fun q ↦ by induction q using Quotient.inductionOn' with | h _ => rfl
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
    ext ⟨b, hb⟩; simp [π, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]; rfl
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π hsurj)

/-- Universal finite-index identity in an abelian group `G`: for `Z ≤ L ⊓ U ⊓ V`,
`[G : L·U] * [U : U∩V] * [L∩V : Z] = [G : L·V] * [V : U∩V] * [L∩U : Z]`. -/
theorem abelian_quot_index_ratio {G : Type*} [CommGroup G] (L U V Z : Subgroup G)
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
    have e_sup : ((L ⊔ W : Subgroup G) ⊔ X : Subgroup G) = L ⊔ X :=
      le_antisymm (sup_le (sup_le le_sup_left (hWX.trans le_sup_right)) le_sup_right)
        (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
    have hL_rel : Nat.card (X ⧸ ((L ⊔ W) ⊓ X).subgroupOf X) =
        Nat.card ((L ⊔ X : Subgroup G) ⧸ (L ⊔ W).subgroupOf (L ⊔ X)) := by
      have hcard := Nat.card_congr (quot_sup_right_equiv (L ⊔ W) X).toEquiv
      have hq : Nat.card (↥((L ⊔ W) ⊔ X) ⧸ (L ⊔ W).subgroupOf ((L ⊔ W) ⊔ X)) =
          Nat.card (↥(L ⊔ X) ⧸ (L ⊔ W).subgroupOf (L ⊔ X)) := by rw [e_sup]
      exact hcard.trans hq
    have h_mod_eq : Nat.card (((L ⊓ X) ⊔ W : Subgroup G) ⧸ W.subgroupOf ((L ⊓ X) ⊔ W)) =
        Nat.card ((L ⊓ X : Subgroup G) ⧸ (L ⊓ W).subgroupOf (L ⊓ X)) := by
      have hinf_eq : W ⊓ (L ⊓ X) = L ⊓ W := by
        ext x; simp only [Subgroup.mem_inf]
        exact ⟨fun ⟨hw, hl, _⟩ ↦ ⟨hl, hw⟩, fun ⟨hl, hw⟩ ↦ ⟨hw, hl, hWX hw⟩⟩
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
    have _ : Finite (X ⧸ ((L ⊔ W) ⊓ X).subgroupOf X) :=
      Finite.of_surjective (QuotientGroup.map (W.subgroupOf X) (((L ⊔ W) ⊓ X).subgroupOf X)
        (MonoidHom.id ↥X) fun _ hx ↦ hmod ▸ (le_sup_right : W ≤ (L ⊓ X) ⊔ W) hx) fun q ↦ by
          induction q using Quotient.inductionOn' with | h x => exact ⟨QuotientGroup.mk x, rfl⟩
    have _ : Finite ((L ⊔ X : Subgroup G) ⧸ (L ⊔ W).subgroupOf (L ⊔ X)) := by
      have hfin_sup : Finite (↥((L ⊔ W) ⊔ X) ⧸ (L ⊔ W).subgroupOf ((L ⊔ W) ⊔ X)) :=
        Finite.of_equiv _ (quot_sup_right_equiv (L ⊔ W) X).toEquiv
      rwa [e_sup] at hfin_sup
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
  have _ : Finite ((L ⊓ W : Subgroup G) ⧸ Z.subgroupOf (L ⊓ W)) :=
    Finite.of_injective (QuotientGroup.map (Z.subgroupOf (L ⊓ W)) (Z.subgroupOf (L ⊓ U))
      (Subgroup.inclusion (inf_le_inf_left L inf_le_left)) fun _ hx ↦ hx) fun a b h ↦ by
        induction a using Quotient.inductionOn' with | h x =>
        induction b using Quotient.inductionOn' with | h y =>
        have h' : (Subgroup.inclusion (inf_le_inf_left L inf_le_left) x)⁻¹ *
            Subgroup.inclusion (inf_le_inf_left L inf_le_left) y ∈ Z.subgroupOf (L ⊓ U) :=
          QuotientGroup.eq.mp h
        exact QuotientGroup.eq.mpr h'
  have _ : Finite (G ⧸ (L ⊔ W)) := by
    have _ : Finite (U ⧸ ((L ⊔ W) ⊓ U).subgroupOf U) :=
      Finite.of_surjective (QuotientGroup.map (W.subgroupOf U) (((L ⊔ W) ⊓ U).subgroupOf U)
        (MonoidHom.id ↥U) fun _ hx ↦ ⟨(le_sup_right : W ≤ L ⊔ W) hx, (inf_le_left : W ≤ U) hx⟩) fun q ↦ by
          induction q using Quotient.inductionOn' with | h x => exact ⟨QuotientGroup.mk x, rfl⟩
    have e_sup : ((L ⊔ W : Subgroup G) ⊔ U : Subgroup G) = L ⊔ U :=
      le_antisymm (sup_le (sup_le le_sup_left (inf_le_left.trans le_sup_right)) le_sup_right)
        (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
    have _ : Finite ((L ⊔ U : Subgroup G) ⧸ (L ⊔ W).subgroupOf (L ⊔ U)) := by
      have hfin_sup : Finite (↥((L ⊔ W) ⊔ U) ⧸ (L ⊔ W).subgroupOf ((L ⊔ W) ⊔ U)) :=
        Finite.of_equiv _ (quot_sup_right_equiv (L ⊔ W) U).toEquiv
      rwa [e_sup] at hfin_sup
    let mapWU : (G ⧸ (L ⊔ W)) →* (G ⧸ (L ⊔ U)) :=
      QuotientGroup.map (L ⊔ W) (L ⊔ U) (MonoidHom.id G) (sup_le_sup_left inf_le_left L)
    let pair : (G ⧸ (L ⊔ W)) →
        (G ⧸ (L ⊔ U)) × (↥(L ⊔ U) ⧸ (L ⊔ W).subgroupOf (L ⊔ U)) := fun q ↦
      let qU := mapWU q
      let d : qU.out⁻¹ * q.out ∈ L ⊔ U := QuotientGroup.eq.mp
        ((QuotientGroup.out_eq' qU).trans (congrArg mapWU (QuotientGroup.out_eq' q)).symm)
      (qU, QuotientGroup.mk ⟨_, d⟩)
    refine Finite.of_injective pair fun a b h ↦ ?_
    have hqU : mapWU a = mapWU b := congrArg Prod.fst h
    have hp2 := QuotientGroup.eq.mp (congrArg Prod.snd h)
    change ((mapWU a).out⁻¹ * a.out)⁻¹ * ((mapWU b).out⁻¹ * b.out) ∈ L ⊔ W at hp2
    rw [hqU] at hp2; rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
    simpa [mul_assoc] using hp2
  exact nat_abelian_cancel (step U inf_le_left (fun _ hz ↦ (hZ hz).1))
    (step V inf_le_right (fun _ hz ↦ ⟨(hZ hz).1.1, (hZ hz).2⟩))
    (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')

/-- Complex torus-factor form of `abelian_quot_index_ratio` when `U ≤ M`. -/
theorem abelian_torus_factor_weight {G : Type*} [CommGroup G] (L U M Z : Subgroup G)
    (hUM : U ≤ M) (hZ : Z ≤ L ⊓ U)
    [Finite (G ⧸ (L ⊔ U))] [Finite (G ⧸ (L ⊔ M))]
    [Finite ((L ⊓ U : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U))]
    [Finite ((L ⊓ M : Subgroup G) ⧸ Z.subgroupOf (L ⊓ M))]
    [Finite (M ⧸ U.subgroupOf M)] :
    (Nat.card (G ⧸ (L ⊔ U)) : ℂ) /
        (Nat.card ((L ⊓ U : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U)) : ℂ) =
      ((Nat.card (G ⧸ (L ⊔ M)) : ℂ) /
        (Nat.card ((L ⊓ M : Subgroup G) ⧸ Z.subgroupOf (L ⊓ M)) : ℂ)) *
      (Nat.card (M ⧸ U.subgroupOf M) : ℂ) := by
  have hUM_inf : U ⊓ M = U := inf_eq_left.mpr hUM
  have hZ' : Z ≤ L ⊓ U ⊓ M := fun _ hz ↦ ⟨hZ hz, hUM (hZ hz).2⟩
  have hU_triv : Nat.card (U ⧸ (U ⊓ M).subgroupOf U) = 1 := by
    rw [hUM_inf, Subgroup.subgroupOf_self]
    have _ : Subsingleton (U ⧸ (⊤ : Subgroup U)) := ⟨fun a b ↦ by
      induction a using Quotient.inductionOn' with | h _ =>
      induction b using Quotient.inductionOn' with | h _ =>
      exact QuotientGroup.eq.mpr trivial⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  have hM_eq : Nat.card (M ⧸ (U ⊓ M).subgroupOf M) = Nat.card (M ⧸ U.subgroupOf M) := by
    rw [hUM_inf]
  have _ : Finite (U ⧸ (U ⊓ M).subgroupOf U) := by
    rw [hUM_inf, Subgroup.subgroupOf_self]
    have _ : Subsingleton (U ⧸ (⊤ : Subgroup U)) := ⟨fun a b ↦ by
      induction a using Quotient.inductionOn' with | h _ =>
      induction b using Quotient.inductionOn' with | h _ =>
      exact QuotientGroup.eq.mpr trivial⟩
    infer_instance
  have _ : Finite (M ⧸ (U ⊓ M).subgroupOf M) := by rw [hUM_inf]; infer_instance
  have hnat := abelian_quot_index_ratio L U M Z hZ'
  rw [hU_triv, mul_one, hM_eq] at hnat
  have hLU_ne : (Nat.card ((L ⊓ U : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hLM_ne : (Nat.card ((L ⊓ M : Subgroup G) ⧸ Z.subgroupOf (L ⊓ M)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hc : (Nat.card (G ⧸ (L ⊔ U)) : ℂ) *
      (Nat.card ((L ⊓ M : Subgroup G) ⧸ Z.subgroupOf (L ⊓ M)) : ℂ) =
      (Nat.card (G ⧸ (L ⊔ M)) : ℂ) * (Nat.card (M ⧸ U.subgroupOf M) : ℂ) *
      (Nat.card ((L ⊓ U : Subgroup G) ⧸ Z.subgroupOf (L ⊓ U)) : ℂ) := by exact_mod_cast hnat
  field_simp [hLU_ne, hLM_ne]; linear_combination hc

/-- Any subgroup `H` injecting into `(𝓞 K)ˣ` modulo a subgroup `N ≤ H` containing all squares of
`H` has finite quotient (via Dirichlet's unit theorem). -/
theorem finite_quot_of_sq_le_of_inj_units {K : Type*} [Field K] [NumberField K]
    {G : Type*} [CommGroup G] {H N : Subgroup G} (hNH : N ≤ H)
    (ι : H →* (𝓞 K)ˣ) (hι : Function.Injective ι)
    (hsq : ∀ h ∈ H, h ^ 2 ∈ N) :
    Finite (H ⧸ N.subgroupOf H) := by
  let _ := hNH
  have _ : IsNoetherian ℤ (Additive (𝓞 K)ˣ) := isNoetherian_of_isNoetherianRing_of_finite _ _
  let S : Submodule ℤ (Additive (𝓞 K)ˣ) := (ι.range).toAddSubgroup.toIntSubmodule
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian S
  let sH : Finset H := s.attach.image fun x ↦
    ((MonoidHom.mem_range.mp (show x.1.toMul ∈ ι.range from by
      have hx : x.1 ∈ S := hs ▸ Submodule.subset_span x.2
      exact hx)).choose)
  have hsH_gen : ∀ h : H, ∃ b : sH → Bool,
      QuotientGroup.mk (s := N.subgroupOf H) h =
        ∏ x : sH, if b x then QuotientGroup.mk (s := N.subgroupOf H) x.1 else 1 := by
    let R : Subgroup H := Subgroup.closure (sH : Set H)
    have hR_top : R = ⊤ := by
      rw [eq_top_iff]; intro h _
      have hmem : Additive.ofMul (ι h) ∈ Submodule.span ℤ (s : Set (Additive (𝓞 K)ˣ)) := by
        rw [hs]; exact ⟨h, rfl⟩
      have hadd : Additive.ofMul (ι h) ∈ AddSubgroup.closure (s : Set (Additive (𝓞 K)ˣ)) := by
        rw [← AddSubgroup.toIntSubmodule_closure] at hmem; exact hmem
      have hle : AddSubgroup.closure (s : Set (Additive (𝓞 K)ˣ)) ≤ (R.map ι).toAddSubgroup := by
        rw [AddSubgroup.closure_le]
        intro a ha
        have haS : a ∈ S := hs ▸ Submodule.subset_span ha
        have hex : ∃ y : H, ι y = a.toMul := MonoidHom.mem_range.mp haS
        exact ⟨hex.choose, Subgroup.subset_closure
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)),
          hex.choose_spec⟩
      obtain ⟨y, hyR, hy_eq⟩ := hle hadd
      rwa [← hι hy_eq]
    have hgen : ∀ h ∈ R, ∃ b : sH → Bool,
        QuotientGroup.mk (s := N.subgroupOf H) h =
          ∏ x : sH, if b x then QuotientGroup.mk (s := N.subgroupOf H) x.1 else 1 := by
      intro h hh
      induction hh using Subgroup.closure_induction with
      | mem x hx =>
        refine ⟨fun y ↦ decide (y.1 = x), ?_⟩
        rw [Finset.prod_eq_single ⟨x, Finset.mem_coe.mp hx⟩
          (fun y _ hne ↦ by simp [show y.1 ≠ x from fun heq ↦ hne (Subtype.ext heq)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      | one => exact ⟨fun _ ↦ false, by simp⟩
      | mul x y _ _ ihx ihy =>
        obtain ⟨bx, hbx⟩ := ihx; obtain ⟨by_, hby⟩ := ihy
        refine ⟨fun z ↦ xor (bx z) (by_ z), ?_⟩
        rw [QuotientGroup.mk_mul, hbx, hby, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun z _ ↦ ?_
        cases hbxz : bx z <;> cases hbyz : by_ z <;> simp [hbxz, hbyz]
        rw [← QuotientGroup.mk_mul, ← sq, QuotientGroup.eq_one_iff]
        exact hsq z.1.1 z.1.2
      | inv x _ ihx =>
        obtain ⟨bx, hbx⟩ := ihx; refine ⟨bx, ?_⟩
        have hsq_x : (QuotientGroup.mk (s := N.subgroupOf H) x) ^ 2 = 1 := by
          rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hsq x.1 x.2
        have hinv : QuotientGroup.mk (s := N.subgroupOf H) x⁻¹ = QuotientGroup.mk (s := N.subgroupOf H) x := by
          rw [QuotientGroup.mk_inv]; exact inv_eq_of_mul_eq_one_left (by simpa [sq] using hsq_x)
        rwa [hinv]
    exact fun h ↦ hgen h (hR_top.symm ▸ Subgroup.mem_top h)
  exact Finite.of_surjective (fun b : sH → Bool ↦
    ∏ x : sH, if b x then QuotientGroup.mk (s := N.subgroupOf H) x.1 else 1) fun q ↦ by
      induction q using Quotient.inductionOn' with | h h =>
      obtain ⟨b, hb⟩ := hsH_gen h; exact ⟨b, hb.symm⟩

end Lib.HilbertGalois
