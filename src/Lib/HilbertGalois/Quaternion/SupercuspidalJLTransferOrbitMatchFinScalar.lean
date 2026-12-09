module

public import Lib.Adelic.Adeles.Basic
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFin
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Local-field unit quotients and scalar centralizer finiteness helpers

Extracted from `SupercuspidalJLTransferOrbitMatchFin2` to stay under the 400-LOC limit and reused
across `Fin2`, `FinDiv`, and `FinSplit`:
- `exists_v0_power_scalar`: `a ∈ Fˣ` with `|a|_w = 1` for `w ≠ v₀` and `|a|_{v₀} < 1`,
- `isCompact_locField_unitSphere`: compactness of `(LocInt v₀)ˣ` inside `(LocField v₀)ˣ`,
- `finite_locField_units_quot_of_open_mem`: `Finite ((LocField v₀)ˣ ⧸ H_sc)` for any open
  subgroup `H_sc` containing an element `c₀` with `|c₀| < 1`,
- `gl2_center_surj`: every central element of `GL₂(LocField v₀)` is scalar.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

/-- By finiteness of `ClassGroup (𝓞 F)`, there exists `a ∈ Fˣ` which is a local unit at all
`w ≠ v₀` and has valuation `< 1` at `v₀`. -/
lemma exists_v0_power_scalar (v₀ : New.FinPlace F) :
    ∃ a : Fˣ, (∀ w : New.FinPlace F, w ≠ v₀ → Valued.v (algebraMap F (New.LocField w) (a : F)) = 1) ∧
      Valued.v (algebraMap F (New.LocField v₀) (a : F)) < 1 := by
  let I : (Ideal (𝓞 F))⁰ := ⟨v₀.asIdeal, mem_nonZeroDivisors_of_ne_zero v₀.ne_bot⟩
  let c : ClassGroup (𝓞 F) := ClassGroup.mk0 I
  have hord_pos : 0 < orderOf c := orderOf_pos c
  have hpow : ClassGroup.mk0 (I ^ orderOf c) = 1 := by
    rw [map_pow]; exact pow_orderOf_eq_one c
  have hprinc : ((I ^ orderOf c : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff (I ^ orderOf c).2).mp hpow
  obtain ⟨π, hπ⟩ := hprinc.principal
  have hπ_eq : v₀.asIdeal ^ orderOf c = Ideal.span {π} := hπ
  have hπ_ne : π ≠ 0 := fun h0 ↦ by
    rw [h0, Ideal.span_singleton_zero] at hπ_eq
    exact pow_ne_zero (orderOf c) v₀.ne_bot hπ_eq
  have ha_ne : algebraMap (𝓞 F) F π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hπ_ne
  refine ⟨Units.mk0 (algebraMap (𝓞 F) F π) ha_ne, fun w hw ↦ ?_, ?_⟩
  · change Valued.v (algebraMap F (New.LocField w) (algebraMap (𝓞 F) F π)) = 1
    erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (algebraMap (𝓞 F) F π),
      w.valuation_of_algebraMap, w.intValuation_eq_one_iff]
    intro hmem
    have hle : v₀.asIdeal ^ orderOf c ≤ w.asIdeal := by
      rw [hπ_eq, Ideal.span_singleton_le_iff_mem]; exact hmem
    have hle' : v₀.asIdeal ≤ w.asIdeal := w.isPrime.le_of_pow_le hle
    exact hw (HeightOneSpectrum.ext (v₀.isMaximal.eq_of_le w.isPrime.ne_top hle')).symm
  · change Valued.v (algebraMap F (New.LocField v₀) (algebraMap (𝓞 F) F π)) < 1
    erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v₀ (algebraMap (𝓞 F) F π),
      v₀.valuation_of_algebraMap, v₀.intValuation_lt_one_iff_mem]
    have hmem : π ∈ v₀.asIdeal ^ orderOf c := by rw [hπ_eq]; exact Ideal.subset_span rfl
    exact Ideal.pow_le_self hord_pos.ne' hmem

private lemma isClosed_val_eq_one' (v₀ : New.FinPlace F) :
    IsClosed {y : New.LocField v₀ | Valued.v y = 1} := by
  have hLocInt_cpt : IsCompact (New.LocInt v₀ : Set (New.LocField v₀)) :=
    isCompact_iff_compactSpace.mpr (New.compactSpace_LocInt v₀)
  have hsub : {y : New.LocField v₀ | Valued.v y = 1} =
      (New.LocInt v₀ : Set (New.LocField v₀)) \ {y : New.LocField v₀ | Valued.v y < 1} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe, New.mem_LocInt, not_lt]
    exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩
  rw [hsub]
  refine hLocInt_cpt.isClosed.sdiff ?_
  have hopen : IsOpen {y : New.LocField v₀ | Valued.v.restrict y < 1} := Valued.isOpen_ball (New.LocField v₀) 1
  convert hopen using 1; ext y
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, map_one]

/-- The integral unit subgroup `(New.LocInt v₀)ˣ` inside `(New.LocField v₀)ˣ` is compact and
equals `{c | Valued.v c = 1}`. -/
lemma isCompact_locField_unitSphere (v₀ : New.FinPlace F) :
    let O_u : Subgroup (New.LocField v₀)ˣ :=
      (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom).range
    IsCompact (O_u : Set (New.LocField v₀)ˣ) ∧
      (O_u : Set (New.LocField v₀)ˣ) = {c : (New.LocField v₀)ˣ | Valued.v (c : New.LocField v₀) = 1} := by
  intro O_u
  have h1 : IsCompact {c : (New.LocField v₀)ˣ | Valued.v (c : New.LocField v₀) = 1} := by
    let S₁ : Set (New.LocField v₀) := {y | Valued.v y = 1}
    have hS₁_cpt : IsCompact S₁ :=
      (isCompact_iff_compactSpace.mpr (New.compactSpace_LocInt v₀)).of_isClosed_subset
        (isClosed_val_eq_one' v₀) (fun y hy ↦ New.mem_LocInt.mpr hy.le)
    have hcl : IsClosed (Set.range (Units.embedProduct (New.LocField v₀))) := by
      have : Set.range (Units.embedProduct (New.LocField v₀)) = {p | p.1 * p.2.unop = 1 ∧ p.2.unop * p.1 = 1} := by
        ext ⟨x, y⟩; simp only [Set.mem_range, Set.mem_ofPred_eq, Units.embedProduct_apply, Prod.mk.injEq]
        exact ⟨fun ⟨u, h1, h2⟩ ↦ by subst h1; rw [← h2]; exact ⟨u.val_inv, u.inv_val⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨x, y.unop, h1, h2⟩, rfl, MulOpposite.op_unop y⟩⟩
      rw [this]
      exact (isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd)) continuous_const).inter
        (isClosed_eq ((MulOpposite.continuous_unop.comp continuous_snd).mul continuous_fst) continuous_const)
    have heq : {c : (New.LocField v₀)ˣ | Valued.v (c : New.LocField v₀) = 1} =
        (Units.embedProduct _) ⁻¹' ((S₁ ×ˢ (MulOpposite.op '' S₁)) ∩ Set.range (Units.embedProduct _)) := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_image, Set.mem_range, exists_apply_eq_apply, and_true, Units.embedProduct_apply]
      exact ⟨fun h ↦ ⟨h, c.inv, show Valued.v c.inv = 1 by
          change Valued.v ((c⁻¹ : (New.LocField v₀)ˣ) : New.LocField v₀) = 1
          rw [Units.val_inv_eq_inv_val, map_inv₀, h, inv_one], rfl⟩,
        fun ⟨h, _⟩ ↦ h⟩
    rw [heq]
    exact (Units.isInducing_embedProduct.isCompact_preimage_iff Set.inter_subset_right).mpr
      ((hS₁_cpt.prod (hS₁_cpt.image MulOpposite.continuous_op)).inter_right hcl)
  have hOu_eq : (O_u : Set (New.LocField v₀)ˣ) = {c : (New.LocField v₀)ˣ | Valued.v (c : New.LocField v₀) = 1} := by
    ext c; simp only [O_u, SetLike.mem_coe, MonoidHom.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : Valued.v (u.val : New.LocField v₀) ≤ 1 := New.mem_LocInt.mp u.val.2
      have h2 : Valued.v (u.inv : New.LocField v₀) ≤ 1 := New.mem_LocInt.mp u.inv.2
      have hm : Valued.v (u.val : New.LocField v₀) * Valued.v (u.inv : New.LocField v₀) = 1 := by
        rw [← map_mul, show (u.val : New.LocField v₀) * (u.inv : New.LocField v₀) = 1 from
          congrArg Subtype.val u.val_inv, map_one]
      exact le_antisymm h1 (not_lt.mp fun hlt ↦ ((mul_le_of_le_one_right zero_le h2).trans_lt hlt).ne hm)
    · intro hv
      have hc1 : (c : New.LocField v₀) ∈ New.LocInt v₀ := New.mem_LocInt.mpr hv.le
      have hc2 : (c⁻¹ : (New.LocField v₀)ˣ).val ∈ New.LocInt v₀ := by
        rw [New.mem_LocInt, Units.val_inv_eq_inv_val]; change Valued.v (c : New.LocField v₀)⁻¹ ≤ 1
        rw [map_inv₀, hv, inv_one]
      exact ⟨⟨⟨c.val, hc1⟩, ⟨c.inv, hc2⟩, Subtype.ext c.val_inv, Subtype.ext c.inv_val⟩, Units.ext rfl⟩
  exact ⟨hOu_eq ▸ h1, hOu_eq⟩

/-- Any open subgroup `H_sc ≤ (New.LocField v₀)ˣ` containing an element `c₀` with `|c₀| < 1` has
finite index. -/
lemma finite_locField_units_quot_of_open_mem (v₀ : New.FinPlace F)
    (H_sc : Subgroup (New.LocField v₀)ˣ) (hH_open : IsOpen (H_sc : Set (New.LocField v₀)ˣ))
    {c₀ : (New.LocField v₀)ˣ} (hc₀_mem : c₀ ∈ H_sc) (hc₀_v : Valued.v (c₀ : New.LocField v₀) < 1) :
    Finite ((New.LocField v₀)ˣ ⧸ H_sc) := by
  let O_u : Subgroup (New.LocField v₀)ˣ :=
    (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom).range
  obtain ⟨hOu_cpt, _⟩ := isCompact_locField_unitSphere v₀
  have _ : Finite (O_u ⧸ (O_u ⊓ H_sc).subgroupOf O_u) :=
    finite_quot_inf_of_compact_open O_u H_sc hOu_cpt hH_open
  let k₀ : ℕ := (-WithZero.log (Valued.v (c₀ : New.LocField v₀))).toNat
  have hk₀_pos : 0 < k₀ := by
    have hlt0 : WithZero.log (Valued.v (c₀ : New.LocField v₀)) < 0 := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_zero, WithZero.exp_log (Valued.v.ne_zero_iff.mpr c₀.ne_zero)]
      exact hc₀_v
    dsimp [k₀]; omega
  have _ : NeZero k₀ := ⟨hk₀_pos.ne'⟩
  have hfin_OuH : Finite ((New.LocField v₀)ˣ ⧸ (O_u ⊔ H_sc)) := by
    let ψ : (New.LocField v₀)ˣ →* Multiplicative (ZMod k₀) :=
      { toFun c := Multiplicative.ofAdd ((WithZero.log (Valued.v (c : New.LocField v₀)) : ℤ) : ZMod k₀)
        map_one' := by simp
        map_mul' x y := by
          rw [Units.val_mul, map_mul, WithZero.log_mul (Valued.v.ne_zero_iff.mpr x.ne_zero)
            (Valued.v.ne_zero_iff.mpr y.ne_zero), Int.cast_add, ofAdd_add] }
    let f_quot : (New.LocField v₀)ˣ ⧸ (O_u ⊔ Subgroup.zpowers c₀) → Multiplicative (ZMod k₀) :=
      QuotientGroup.lift (O_u ⊔ Subgroup.zpowers c₀) ψ (sup_le
        (fun c ⟨u, hu⟩ ↦ by
          have hv : Valued.v (c : New.LocField v₀) = 1 := by
            rw [← hu]
            have h1 : Valued.v (u.val : New.LocField v₀) ≤ 1 := New.mem_LocInt.mp u.val.2
            have h2 : Valued.v (u.inv : New.LocField v₀) ≤ 1 := New.mem_LocInt.mp u.inv.2
            have hm : Valued.v (u.val : New.LocField v₀) * Valued.v (u.inv : New.LocField v₀) = 1 := by
              rw [← map_mul, show (u.val : New.LocField v₀) * (u.inv : New.LocField v₀) = 1 from
                congrArg Subtype.val u.val_inv, map_one]
            exact le_antisymm h1 (not_lt.mp fun hlt ↦ ((mul_le_of_le_one_right zero_le h2).trans_lt hlt).ne hm)
          change Multiplicative.ofAdd ((WithZero.log (Valued.v (c : New.LocField v₀)) : ℤ) : ZMod k₀) = 1
          rw [hv, WithZero.log_one]; simp)
        (Subgroup.zpowers_le.mpr (by
          change Multiplicative.ofAdd ((WithZero.log (Valued.v (c₀ : New.LocField v₀)) : ℤ) : ZMod k₀) = 1
          have hlt0 : WithZero.log (Valued.v (c₀ : New.LocField v₀)) < 0 := by
            rw [← WithZero.exp_lt_exp, WithZero.exp_zero, WithZero.exp_log (Valued.v.ne_zero_iff.mpr c₀.ne_zero)]
            exact hc₀_v
          have heq : WithZero.log (Valued.v (c₀ : New.LocField v₀)) = -(k₀ : ℤ) := by dsimp [k₀]; omega
          rw [heq, Int.cast_neg, Int.cast_natCast, ZMod.natCast_self, neg_zero]; rfl)))
    have _ : Finite ((New.LocField v₀)ˣ ⧸ (O_u ⊔ Subgroup.zpowers c₀)) :=
      Finite.of_injective f_quot fun a b hab ↦ by
        induction a using Quotient.inductionOn' with | h x =>
        induction b using Quotient.inductionOn' with | h y =>
        have hψ : ψ (x⁻¹ * y) = 1 := by rw [map_mul, map_inv, inv_mul_eq_one]; exact hab
        have hdvd : (k₀ : ℤ) ∣ WithZero.log (Valued.v ((x⁻¹ * y : (New.LocField v₀)ˣ) : New.LocField v₀)) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ k₀).mp (Multiplicative.ofAdd.injective hψ)
        obtain ⟨q, hq⟩ := hdvd
        have hlt0 : WithZero.log (Valued.v (c₀ : New.LocField v₀)) < 0 := by
          rw [← WithZero.exp_lt_exp, WithZero.exp_zero, WithZero.exp_log (Valued.v.ne_zero_iff.mpr c₀.ne_zero)]
          exact hc₀_v
        have heq_c : WithZero.log (Valued.v (c₀ : New.LocField v₀)) = -(k₀ : ℤ) := by dsimp [k₀]; omega
        have hu_v : Valued.v (((c₀ ^ q * (x⁻¹ * y) : (New.LocField v₀)ˣ) : New.LocField v₀)) = 1 := by
          rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀,
            ← WithZero.exp_log (Valued.v.ne_zero_iff.mpr c₀.ne_zero),
            ← WithZero.exp_log (Valued.v.ne_zero_iff.mpr (x⁻¹ * y).ne_zero),
            ← WithZero.exp_zsmul, ← WithZero.exp_add, ← WithZero.exp_zero]
          congr 1
          rw [zsmul_eq_mul, heq_c, hq, Int.cast_id]
          ring
        have hu_O : c₀ ^ q * (x⁻¹ * y) ∈ O_u := by
          have h1 : ((c₀ ^ q * (x⁻¹ * y) : (New.LocField v₀)ˣ) : New.LocField v₀) ∈ New.LocInt v₀ :=
            New.mem_LocInt.mpr hu_v.le
          have h2 : (((c₀ ^ q * (x⁻¹ * y))⁻¹ : (New.LocField v₀)ˣ) : New.LocField v₀) ∈ New.LocInt v₀ := by
            rw [New.mem_LocInt, Units.val_inv_eq_inv_val]; change Valued.v _⁻¹ ≤ 1; rw [map_inv₀, hu_v, inv_one]
          exact ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext (c₀ ^ q * (x⁻¹ * y)).val_inv,
            Subtype.ext (c₀ ^ q * (x⁻¹ * y)).inv_val⟩, Units.ext rfl⟩
        exact QuotientGroup.eq.mpr (by
          have hmul : x⁻¹ * y = (c₀ ^ q * (x⁻¹ * y)) * c₀ ^ (-q) := by
            rw [mul_assoc, mul_comm (x⁻¹ * y), ← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul]
          rw [hmul]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hu_O) (Subgroup.mem_sup_right ⟨-q, rfl⟩))
    exact Finite.of_surjective (QuotientGroup.map (O_u ⊔ Subgroup.zpowers c₀) (O_u ⊔ H_sc)
      (MonoidHom.id _) (sup_le le_sup_left (Subgroup.zpowers_le.mpr (Subgroup.mem_sup_right hc₀_mem))))
      fun q ↦ by induction q using Quotient.inductionOn' with | h x => exact ⟨QuotientGroup.mk x, rfl⟩
  let mapZ : ((New.LocField v₀)ˣ ⧸ H_sc) → ((New.LocField v₀)ˣ ⧸ (O_u ⊔ H_sc)) ×
      ((O_u ⊔ H_sc : Subgroup (New.LocField v₀)ˣ) ⧸ H_sc.subgroupOf (O_u ⊔ H_sc)) := fun q ↦
    let q1 : (New.LocField v₀)ˣ ⧸ (O_u ⊔ H_sc) := QuotientGroup.map H_sc (O_u ⊔ H_sc) (MonoidHom.id _) le_sup_right q
    let hd : q1.out⁻¹ * q.out ∈ O_u ⊔ H_sc := QuotientGroup.eq.mp
      ((QuotientGroup.out_eq' q1).trans (congrArg (QuotientGroup.map H_sc (O_u ⊔ H_sc) (MonoidHom.id _) le_sup_right)
        (QuotientGroup.out_eq' q)).symm)
    (q1, QuotientGroup.mk ⟨_, hd⟩)
  have _ : Finite ((O_u ⊔ H_sc : Subgroup (New.LocField v₀)ˣ) ⧸ H_sc.subgroupOf (O_u ⊔ H_sc)) := by
    let πO : O_u →* (O_u ⊔ H_sc : Subgroup (New.LocField v₀)ˣ) ⧸ H_sc.subgroupOf (O_u ⊔ H_sc) :=
      (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_left)
    have hsurjO : Function.Surjective πO := fun q ↦ by
      induction q using Quotient.inductionOn' with | h x =>
      obtain ⟨u, hu, h, hh, huh⟩ := Subgroup.mem_sup.mp x.2
      refine ⟨⟨u, hu⟩, QuotientGroup.eq.mpr ?_⟩
      change u⁻¹ * x.1 ∈ H_sc; rw [← huh, inv_mul_cancel_left]; exact hh
    have hkerO : (O_u ⊓ H_sc).subgroupOf O_u ≤ πO.ker := fun u hu ↦ by
      change (QuotientGroup.mk (Subgroup.inclusion le_sup_left u) :
        (O_u ⊔ H_sc : Subgroup (New.LocField v₀)ˣ) ⧸ H_sc.subgroupOf (O_u ⊔ H_sc)) = 1
      rw [QuotientGroup.eq_one_iff]; exact hu.2
    exact Finite.of_surjective (QuotientGroup.lift _ πO hkerO) fun q ↦
      let ⟨u, hu⟩ := hsurjO q; ⟨QuotientGroup.mk u, hu⟩
  refine Finite.of_injective mapZ fun a b h ↦ ?_
  have h1 := congrArg Prod.fst h; have h2 := QuotientGroup.eq.mp (congrArg Prod.snd h)
  dsimp only [mapZ] at h1 h2
  change ((_ : (New.LocField v₀)ˣ ⧸ (O_u ⊔ H_sc)).out⁻¹ * a.out)⁻¹ *
    ((_ : (New.LocField v₀)ˣ ⧸ (O_u ⊔ H_sc)).out⁻¹ * b.out) ∈ H_sc at h2
  rw [h1] at h2; rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
  simpa [mul_assoc] using h2

/-- Every element in the center of `GL₂(K)` is scalar. -/
lemma gl2_center_eq_scalar {K : Type*} [Field K] {z : GL (Fin 2) K}
    (hz : z ∈ Subgroup.center (GL (Fin 2) K)) :
    ∃ c : Kˣ, z = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
  have hcm := Subgroup.mem_center_iff.mp hz
  let u₁ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![1, 1; 0, 1]
    (by rw [Matrix.det_fin_two]; norm_num)
  let u₂ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![1, 0; 1, 1]
    (by rw [Matrix.det_fin_two]; norm_num)
  have h1 := congrArg (fun g : GL (Fin 2) K ↦ g.val) (hcm u₁)
  have h2 := congrArg (fun g : GL (Fin 2) K ↦ g.val) (hcm u₂)
  have h10'_eq : 1 * z.val 0 0 + 1 * z.val 1 0 = z.val 0 0 * 1 + z.val 0 1 * 0 := by
    simpa only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      show u₁.val 0 0 = 1 from rfl, show u₁.val 0 1 = 1 from rfl,
      show u₁.val 1 0 = 0 from rfl, show u₁.val 1 1 = 1 from rfl] using congrFun (congrFun h1 0) 0
  have h01_eq' : 1 * z.val 0 1 + 1 * z.val 1 1 = z.val 0 0 * 1 + z.val 0 1 * 1 := by
    simpa only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      show u₁.val 0 0 = 1 from rfl, show u₁.val 0 1 = 1 from rfl,
      show u₁.val 1 0 = 0 from rfl, show u₁.val 1 1 = 1 from rfl] using congrFun (congrFun h1 0) 1
  have h10_eq' : 1 * z.val 0 0 + 0 * z.val 1 0 = z.val 0 0 * 1 + z.val 0 1 * 1 := by
    simpa only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      show u₂.val 0 0 = 1 from rfl, show u₂.val 0 1 = 0 from rfl,
      show u₂.val 1 0 = 1 from rfl, show u₂.val 1 1 = 1 from rfl] using congrFun (congrFun h2 0) 0
  have h10_eq : z.val 1 0 = 0 := by linear_combination h10'_eq
  have h01_eq : z.val 0 0 = z.val 1 1 := by linear_combination -h01_eq'
  have h01_z : z.val 0 1 = 0 := by linear_combination -h10_eq'
  have h00_ne : z.val 0 0 ≠ 0 := fun h0 ↦ z.det.ne_zero (by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0, zero_mul, h10_eq, mul_zero, sub_self])
  refine ⟨Units.mk0 (z.val 0 0) h00_ne, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> (first | rfl | exact h01_z | exact h10_eq | exact h01_eq.symm)

end Lib.HilbertGalois.SJL