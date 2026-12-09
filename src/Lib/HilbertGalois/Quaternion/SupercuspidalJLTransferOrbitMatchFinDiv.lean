module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP15
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitBase
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchConjLoc
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinScalar
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfold
import Lib.HilbertGalois.Quaternion.MaximalOrders
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeat
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFin
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Division-algebra-side local centralizer finiteness

Provides `isTopologicalRing_localQuat`, `sjlU_divOrderUnits_open_compact`, `finDiv_K`,
`finDiv_U1`, `finDiv_U2`, `div_center_eq_scalar`, `finDiv_H_aux`, and `finDiv_H`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

theorem isTopologicalRing_localQuat (D : QuatAlg F) (v : New.FinPlace F) :
    let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
    IsTopologicalRing (D.atFinPlace v) := by
  let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
  have htp : Continuous (QuaternionAlgebra.equivTuple (algebraMap F (New.LocField v) D.a) 0
      (algebraMap F (New.LocField v) D.b) : D.atFinPlace v → Fin 4 → New.LocField v) := continuous_induced_dom
  have h0 : Continuous fun x : D.atFinPlace v ↦ x.re := (continuous_apply 0).comp htp
  have h1 : Continuous fun x : D.atFinPlace v ↦ x.imI := (continuous_apply 1).comp htp
  have h2 : Continuous fun x : D.atFinPlace v ↦ x.imJ := (continuous_apply 2).comp htp
  have h3 : Continuous fun x : D.atFinPlace v ↦ x.imK := (continuous_apply 3).comp htp
  exact
    { continuous_add := continuous_induced_rng.mpr (continuous_pi fun i ↦ by
        fin_cases i <;> [change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 + p.2).re;
          change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 + p.2).imI;
          change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 + p.2).imJ;
          change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 + p.2).imK] <;> simp <;> fun_prop)
      continuous_neg := continuous_induced_rng.mpr (continuous_pi fun i ↦ by
        fin_cases i <;> [change Continuous fun p : D.atFinPlace v ↦ (-p).re;
          change Continuous fun p : D.atFinPlace v ↦ (-p).imI;
          change Continuous fun p : D.atFinPlace v ↦ (-p).imJ;
          change Continuous fun p : D.atFinPlace v ↦ (-p).imK] <;> simp <;> fun_prop)
      continuous_mul := continuous_induced_rng.mpr (continuous_pi fun i ↦ by
        fin_cases i <;> [change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 * p.2).re;
          change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 * p.2).imI;
          change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 * p.2).imJ;
          change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 * p.2).imK] <;>
          simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, zero_mul, add_zero] <;> fun_prop) }

theorem finDiv_K (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F) (m : ℕ) :
    Finite (divOrderUnits D 𝒪 v₀ ⧸
      (divCongruence D 𝒪 v₀ m).subgroupOf (divOrderUnits D 𝒪 v₀)) :=
  (isOpen_and_isCompact_divCongruence D 𝒪 v₀ m).2.2

theorem sjlU_divOrderUnits_open_compact (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (v₀ : New.FinPlace F) (x g : (D.atFinPlace v₀)ˣ) :
    let _ : TopologicalSpace (D.atFinPlace v₀) := instTopologicalSpaceQuat
    IsOpen (sjlU (Subgroup.centralizer {x}) (divOrderUnits D 𝒪 v₀) g :
        Set (Subgroup.centralizer ({x} : Set (D.atFinPlace v₀)ˣ))) ∧
      IsCompact (sjlU (Subgroup.centralizer {x}) (divOrderUnits D 𝒪 v₀) g :
        Set (Subgroup.centralizer ({x} : Set (D.atFinPlace v₀)ˣ))) := by
  let _ : TopologicalSpace (D.atFinPlace v₀) := instTopologicalSpaceQuat
  let _ : IsTopologicalRing (D.atFinPlace v₀) := isTopologicalRing_localQuat D v₀
  let T_loc := Subgroup.centralizer ({x} : Set (D.atFinPlace v₀)ˣ)
  obtain ⟨hdo_open, hdo_cpt⟩ := isOpen_and_isCompact_divOrderUnits D 𝒪 v₀
  let K_g := (divOrderUnits D 𝒪 v₀).map (MulAut.conj g).toMonoidHom
  have heq : (K_g : Set (D.atFinPlace v₀)ˣ) =
      (fun y ↦ g⁻¹ * y * g) ⁻¹' (divOrderUnits D 𝒪 v₀ : Set _) := by
    ext y; simp only [K_g, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      Set.mem_preimage]
    exact ⟨fun ⟨k, hk, hkx⟩ ↦ by rw [← hkx]; simpa [mul_assoc] using hk,
      fun hy ↦ ⟨g⁻¹ * y * g, hy, by group⟩⟩
  have hKg_open : IsOpen (K_g : Set (D.atFinPlace v₀)ˣ) :=
    heq ▸ hdo_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have heq_img : (K_g : Set (D.atFinPlace v₀)ˣ) =
      (fun y ↦ g * y * g⁻¹) '' (divOrderUnits D 𝒪 v₀ : Set _) := by
    ext y; simp [K_g, MulAut.conj_apply]
  have hKg_cpt : IsCompact (K_g : Set (D.atFinPlace v₀)ˣ) :=
    heq_img ▸ hdo_cpt.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hT_closed : IsClosed (T_loc : Set (D.atFinPlace v₀)ˣ) := by
    have hT2 : T2Space (D.atFinPlace v₀) :=
      Topology.IsEmbedding.t2Space
        ⟨Topology.IsInducing.induced _, (QuaternionAlgebra.equivTuple _ 0 _).injective⟩
    have _ : T2Space (D.atFinPlace v₀)ˣ :=
      (Topology.IsEmbedding.mk Units.isInducing_embedProduct
        (Units.embedProduct_injective _)).t2Space
    have : (T_loc : Set (D.atFinPlace v₀)ˣ) = {y | y * x = x * y} := by
      ext y; simp [T_loc, Subgroup.mem_centralizer_iff, eq_comm]
    rw [this]; exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  exact ⟨hKg_open.preimage continuous_subtypeVal,
    hT_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hKg_cpt⟩

theorem finDiv_U1 (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F)
    (x g : (D.atFinPlace v₀)ˣ) :
    Finite (sjlU (Subgroup.centralizer {x}) (divOrderUnits D 𝒪 v₀) 1 ⧸
      (sjlU (Subgroup.centralizer {x}) (divOrderUnits D 𝒪 v₀) 1 ⊓
        sjlU (Subgroup.centralizer {x}) (divOrderUnits D 𝒪 v₀) g).subgroupOf
          (sjlU (Subgroup.centralizer {x}) (divOrderUnits D 𝒪 v₀) 1)) := by
  let _ : TopologicalSpace (D.atFinPlace v₀) := instTopologicalSpaceQuat
  let _ : IsTopologicalRing (D.atFinPlace v₀) := isTopologicalRing_localQuat D v₀
  exact finite_quot_inf_of_compact_open _ _ (sjlU_divOrderUnits_open_compact D 𝒪 v₀ x 1).2
    (sjlU_divOrderUnits_open_compact D 𝒪 v₀ x g).1

theorem finDiv_U2 (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F)
    (x g : (D.atFinPlace v₀)ˣ) :
    Finite (sjlU (Subgroup.centralizer {x}) (divOrderUnits D 𝒪 v₀) g ⧸
      (sjlU (Subgroup.centralizer {x}) (divOrderUnits D 𝒪 v₀) 1 ⊓
        sjlU (Subgroup.centralizer {x}) (divOrderUnits D 𝒪 v₀) g).subgroupOf
          (sjlU (Subgroup.centralizer {x}) (divOrderUnits D 𝒪 v₀) g)) := by
  let _ : TopologicalSpace (D.atFinPlace v₀) := instTopologicalSpaceQuat
  let _ : IsTopologicalRing (D.atFinPlace v₀) := isTopologicalRing_localQuat D v₀
  rw [inf_comm]
  exact finite_quot_inf_of_compact_open _ _ (sjlU_divOrderUnits_open_compact D 𝒪 v₀ x g).2
    (sjlU_divOrderUnits_open_compact D 𝒪 v₀ x 1).1

theorem div_center_eq_scalar (D : QuatAlg F) (v₀ : New.FinPlace F)
    {z : (D.atFinPlace v₀)ˣ} (hz : z ∈ Subgroup.center (D.atFinPlace v₀)ˣ) :
    ∃ c : (New.LocField v₀)ˣ, z = Units.map (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).toMonoidHom c := by
  let a : New.LocField v₀ := algebraMap F (New.LocField v₀) D.a
  let b : New.LocField v₀ := algebraMap F (New.LocField v₀) D.b
  have ha : a ≠ 0 := (map_ne_zero _).mpr D.ha
  have hb : b ≠ 0 := (map_ne_zero _).mpr D.hb
  let ui : (D.atFinPlace v₀)ˣ :=
    ⟨⟨0, 1, 0, 0⟩, ⟨0, a⁻¹, 0, 0⟩,
      by ext <;> simp [a, ha], by ext <;> simp [a, ha]⟩
  let uj : (D.atFinPlace v₀)ˣ :=
    ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, b⁻¹, 0⟩,
      by ext <;> simp [b, hb], by ext <;> simp [b, hb]⟩
  have hcm := Subgroup.mem_center_iff.mp hz
  have hi := congrArg Units.val (hcm ui)
  have hj := congrArg Units.val (hcm uj)
  have himK : z.val.imK = 0 := by
    have h := congrArg QuaternionAlgebra.imJ hi
    simp only [Units.val_mul, ui, QuaternionAlgebra.imJ_mul, mul_zero, zero_mul, zero_add, add_zero,
      mul_one] at h
    have h1 : 2 * a * z.val.imK = 0 := by linear_combination h
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero ha)
  have himJ : z.val.imJ = 0 := by
    have h := congrArg QuaternionAlgebra.imK hi
    simp only [Units.val_mul, ui, QuaternionAlgebra.imK_mul, mul_zero, zero_mul, zero_add, add_zero,
      one_mul, mul_one] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * z.val.imJ = 0)).resolve_left two_ne_zero
  have himI : z.val.imI = 0 := by
    have h := congrArg QuaternionAlgebra.imK hj
    simp only [Units.val_mul, uj, QuaternionAlgebra.imK_mul, mul_zero, zero_mul, zero_add, add_zero,
      one_mul, mul_one] at h
    exact (mul_eq_zero.mp (by linear_combination -h : 2 * z.val.imI = 0)).resolve_left two_ne_zero
  have hre : z.val.re ≠ 0 := fun hr ↦ z.ne_zero (QuaternionAlgebra.ext hr himI himJ himK)
  refine ⟨Units.mk0 z.val.re hre, Units.ext (by
    rw [show (Units.map (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).toMonoidHom
        (Units.mk0 z.val.re hre)).val = z.val.re • (1 : D.atFinPlace v₀) from
      Algebra.algebraMap_eq_smul_one z.val.re]
    exact QuaternionAlgebra.ext (by simp) (by simp [himI]) (by simp [himJ]) (by simp [himK]))⟩

theorem finDiv_H_aux (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) (x : (D.atFinPlace v₀)ˣ)
    (U : Subgroup (Subgroup.centralizer ({x} : Set (D.atFinPlace v₀)ˣ)))
    (hU_open : let _ : TopologicalSpace (D.atFinPlace v₀) := instTopologicalSpaceQuat
      IsOpen (U : Set (Subgroup.centralizer ({x} : Set (D.atFinPlace v₀)ˣ)))) :
    let T_loc := Subgroup.centralizer ({x} : Set (D.atFinPlace v₀)ˣ)
    let Z_loc : Subgroup T_loc := (Subgroup.center (D.atFinPlace v₀)ˣ).subgroupOf T_loc
    Finite (T_loc ⧸ (Z_loc ⊔ U)) := by
  let _ : TopologicalSpace (D.atFinPlace v₀) := instTopologicalSpaceQuat
  let _ : IsTopologicalRing (D.atFinPlace v₀) := isTopologicalRing_localQuat D v₀
  intro T_loc Z_loc
  let _ := 𝒪
  obtain ⟨𝒪_max, h𝒪_max⟩ := D.exists_maximalOrder
  let T₁ : Subgroup T_loc := (divOrderUnits D 𝒪_max v₀).subgroupOf T_loc
  have hT₁_cpt : IsCompact (T₁ : Set T_loc) := by
    have heq : (T₁ : Set T_loc) = (sjlU T_loc (divOrderUnits D 𝒪_max v₀) 1 : Set T_loc) := by
      ext t
      change t.1 ∈ divOrderUnits D 𝒪_max v₀ ↔
        t.1 ∈ (divOrderUnits D 𝒪_max v₀).map (MulAut.conj (1 : (D.atFinPlace v₀)ˣ)).toMonoidHom
      rw [show (MulAut.conj (1 : (D.atFinPlace v₀)ˣ)).toMonoidHom = MonoidHom.id _ by
        apply MonoidHom.ext; intro z; simp, Subgroup.map_id]
    rw [heq]; exact (sjlU_divOrderUnits_open_compact D 𝒪_max v₀ x 1).2
  have _ : Finite (T₁ ⧸ (T₁ ⊓ U).subgroupOf T₁) := finite_quot_inf_of_compact_open T₁ U hT₁_cpt hU_open
  have hnrd_ne (t : T_loc) : quatNrd t.1.1 ≠ 0 := fun h0 ↦ one_ne_zero (by
    have hm : quatNrd t.1.1 * quatNrd t.1.inv = 1 := by
      rw [← quatNrd_mul_sjl, t.1.val_inv]; simp [quatNrd]
    rw [h0, zero_mul] at hm; exact hm.symm)
  let v_nrd : T_loc →* Multiplicative ℤ :=
    { toFun t := WithZero.unzero (Valued.v.ne_zero_iff.mpr (hnrd_ne t))
      map_one' := WithZero.coe_injective (by
        rw [WithZero.coe_unzero, WithZero.coe_one]; simp [quatNrd])
      map_mul' a b := WithZero.coe_injective (by
        simp only [WithZero.coe_mul, WithZero.coe_unzero, Subgroup.coe_mul, Units.val_mul, map_mul]) }
  have hker : v_nrd.ker = T₁ := by
    ext t
    change v_nrd t = 1 ↔ t.1 ∈ divOrderUnits D 𝒪_max v₀
    rw [LDM.divOrderUnits_mem_iff_maxLocalOrder D 𝒪_max h𝒪_max v₀ hram]
    exact ⟨fun h ↦ by simpa [v_nrd] using congrArg WithZero.coe h,
      fun h ↦ WithZero.coe_injective (by simpa [v_nrd] using h)⟩
  let φ : T_loc →* Multiplicative (ZMod 2) :=
    { toFun t := Multiplicative.ofAdd ((Multiplicative.toAdd (v_nrd t) : ℤ) : ZMod 2)
      map_one' := by simp [map_one]
      map_mul' a b := by rw [map_mul, toAdd_mul, Int.cast_add, ofAdd_add] }
  have hmem_ZT : ∀ y ∈ (Z_loc ⊔ T₁ : Subgroup T_loc), ∃ z ∈ Z_loc, ∃ t ∈ T₁, z * t = y := by
    let H_ZT : Subgroup T_loc :=
      { carrier := {y | ∃ z ∈ Z_loc, ∃ t ∈ T₁, z * t = y}
        one_mem' := ⟨1, Z_loc.one_mem, 1, T₁.one_mem, mul_one 1⟩
        mul_mem' := by
          rintro _ _ ⟨z₁, hz₁, t₁, ht₁, rfl⟩ ⟨z₂, hz₂, t₂, ht₂, rfl⟩
          have hcm : t₁ * z₂ = z₂ * t₁ :=
            Subtype.ext (by change t₁.1 * z₂.1 = z₂.1 * t₁.1; exact Subgroup.mem_center_iff.mp hz₂ t₁.1)
          exact ⟨z₁ * z₂, Z_loc.mul_mem hz₁ hz₂, t₁ * t₂, T₁.mul_mem ht₁ ht₂, by
            rw [mul_assoc, ← mul_assoc z₂ t₁, ← hcm]; group⟩
        inv_mem' := by
          rintro _ ⟨z, hz, t, ht, rfl⟩
          have hcm : t⁻¹ * z⁻¹ = z⁻¹ * t⁻¹ :=
            Subtype.ext (by
              change t⁻¹.1 * z⁻¹.1 = z⁻¹.1 * t⁻¹.1
              exact Subgroup.mem_center_iff.mp (Z_loc.inv_mem hz) t⁻¹.1)
          exact ⟨z⁻¹, Z_loc.inv_mem hz, t⁻¹, T₁.inv_mem ht, by rw [_root_.mul_inv_rev, ← hcm]⟩ }
    exact fun y hy ↦ (sup_le (fun z hz ↦ ⟨z, hz, 1, T₁.one_mem, mul_one z⟩)
      (fun t ht ↦ ⟨1, Z_loc.one_mem, t, ht, one_mul t⟩) : Z_loc ⊔ T₁ ≤ H_ZT) hy
  have hφ_triv : ∀ y ∈ (Z_loc ⊔ T₁ : Subgroup T_loc), φ y = 1 := fun y hy ↦ by
    obtain ⟨z, hz, t, ht, rfl⟩ := hmem_ZT y hy
    rw [map_mul]
    have hφz : φ z = 1 := by
      obtain ⟨c, hc⟩ := div_center_eq_scalar D v₀ hz
      have hzv : z.1 = Units.map (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).toMonoidHom c := hc
      have hdet : quatNrd z.1.1 = (c : New.LocField v₀) ^ 2 := by
        rw [hzv]; simp [quatNrd, sq]
      have hlog : Multiplicative.toAdd (v_nrd z) = 2 * WithZero.log (Valued.v (c : New.LocField v₀)) := by
        have h1 : WithZero.exp (Multiplicative.toAdd (v_nrd z)) =
            WithZero.exp (2 * WithZero.log (Valued.v (c : New.LocField v₀))) := by
          have hvz : WithZero.exp (Multiplicative.toAdd (v_nrd z)) = Valued.v (quatNrd z.1.1) :=
            WithZero.coe_unzero _
          rw [hvz, hdet, map_pow, ← WithZero.exp_log (Valued.v.ne_zero_iff.mpr c.ne_zero),
            ← WithZero.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, WithZero.log_exp]
        exact WithZero.exp_injective h1
      change Multiplicative.ofAdd ((Multiplicative.toAdd (v_nrd z) : ℤ) : ZMod 2) = 1
      rw [hlog, Int.cast_mul, Int.cast_ofNat]
      change Multiplicative.ofAdd ((0 : ZMod 2) * _) = 1; rw [zero_mul]; rfl
    have hφt : φ t = 1 := by
      rw [← hker, MonoidHom.mem_ker] at ht
      change Multiplicative.ofAdd ((Multiplicative.toAdd (v_nrd t) : ℤ) : ZMod 2) = 1
      rw [ht]; simp
    rw [hφz, hφt, one_mul]
  have _ : Finite (T_loc ⧸ (Z_loc ⊔ T₁)) := by
    let p2 : T_loc ⧸ (Z_loc ⊔ T₁) → Multiplicative (ZMod 2) :=
      Quotient.lift φ fun a b hab ↦ by
        have h1 : (φ a)⁻¹ * φ b = 1 := by
          rw [← map_inv, ← map_mul]; exact hφ_triv _ (QuotientGroup.leftRel_apply.mp hab)
        exact inv_mul_eq_one.mp h1
    refine Finite.of_injective p2 fun a b hab ↦ ?_
    induction a using Quotient.inductionOn' with | h y₁ =>
    induction b using Quotient.inductionOn' with | h y₂ =>
    have hxy : φ y₁ = φ y₂ := hab
    have hφ : φ (y₁⁻¹ * y₂) = 1 := by rw [map_mul, map_inv, hxy, inv_mul_cancel]
    have hφ' : ((Multiplicative.toAdd (v_nrd (y₁⁻¹ * y₂)) : ℤ) : ZMod 2) = 0 :=
      Multiplicative.ofAdd.injective hφ
    have h2dvd : (2 : ℤ) ∣ Multiplicative.toAdd (v_nrd (y₁⁻¹ * y₂)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hφ'
    obtain ⟨m, hm⟩ := h2dvd
    let c : (New.LocField v₀)ˣ := (New.uniformizer v₀) ^ (-m)
    let cu := Units.map (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).toMonoidHom c
    let z : T_loc := ⟨cu, Subgroup.mem_centralizer_iff.mpr fun g _ ↦ Units.ext (by
      change g.1 * algebraMap (New.LocField v₀) (D.atFinPlace v₀) c.1 =
        algebraMap (New.LocField v₀) (D.atFinPlace v₀) c.1 * g.1
      exact (Algebra.commutes _ g.1).symm)⟩
    have hz : z ∈ Z_loc := Subgroup.mem_center_iff.mpr fun g ↦ Units.ext (by
      change g.1 * algebraMap (New.LocField v₀) (D.atFinPlace v₀) c.1 =
        algebraMap (New.LocField v₀) (D.atFinPlace v₀) c.1 * g.1
      exact (Algebra.commutes _ g.1).symm)
    have ht1 : z⁻¹ * (y₁⁻¹ * y₂) ∈ T₁ := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv]
      apply WithZero.coe_injective
      rw [WithZero.coe_mul, WithZero.coe_inv, WithZero.coe_one]
      simp only [v_nrd, MonoidHom.coe_mk, OneHom.coe_mk, WithZero.coe_unzero]
      have hzv : Valued.v (quatNrd z.1.1) = WithZero.exp (2 * m) := by
        have hzd : quatNrd z.1.1 = (c : New.LocField v₀) ^ 2 := by simp [z, cu, quatNrd, sq]
        rw [hzd, map_pow, Units.val_zpow_eq_zpow_val, map_zpow₀, New.v_uniformizer,
          ← WithZero.exp_zsmul, ← WithZero.exp_nsmul, zsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Int.cast_id]
        congr 1; ring
      have hxyv : Valued.v (quatNrd (y₁⁻¹ * y₂).1.1) = WithZero.exp (2 * m) := by
        rw [← hm]; exact (WithZero.coe_unzero _).symm
      rw [hzv, hxyv, inv_mul_cancel₀ WithZero.exp_ne_zero]
    exact QuotientGroup.eq.mpr (by
      rw [show y₁⁻¹ * y₂ = z * (z⁻¹ * (y₁⁻¹ * y₂)) by group]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hz) (Subgroup.mem_sup_right ht1))
  have hle_ZU : Z_loc ⊔ U ≤ Z_loc ⊔ T₁ ⊔ U := sup_le (le_sup_left.trans le_sup_left) le_sup_right
  let toQ1 : (T_loc ⧸ (Z_loc ⊔ U)) → (T_loc ⧸ (Z_loc ⊔ T₁ ⊔ U)) :=
    Quotient.lift (fun y : T_loc ↦ (QuotientGroup.mk y : T_loc ⧸ (Z_loc ⊔ T₁ ⊔ U)))
      fun a b hab ↦ QuotientGroup.eq.mpr (hle_ZU (QuotientGroup.leftRel_apply.mp hab))
  let map1 : (T_loc ⧸ (Z_loc ⊔ U)) → (T_loc ⧸ (Z_loc ⊔ T₁ ⊔ U)) ×
      ((Z_loc ⊔ T₁ ⊔ U : Subgroup T_loc) ⧸ (Z_loc ⊔ U).subgroupOf (Z_loc ⊔ T₁ ⊔ U)) := fun q ↦
    let q1 : T_loc ⧸ (Z_loc ⊔ T₁ ⊔ U) := toQ1 q
    have hq1_eq : QuotientGroup.mk q.out = q := QuotientGroup.out_eq' q
    have hto : toQ1 (QuotientGroup.mk q.out) = QuotientGroup.mk q.out := rfl
    let hd : q1.out⁻¹ * q.out ∈ Z_loc ⊔ T₁ ⊔ U := QuotientGroup.eq.mp
      ((QuotientGroup.out_eq' q1).trans (by rw [← hto, hq1_eq]))
    (q1, QuotientGroup.mk ⟨_, hd⟩)
  have hle_ZT : Z_loc ⊔ T₁ ≤ Z_loc ⊔ T₁ ⊔ U := le_sup_left
  have _ : Finite (T_loc ⧸ (Z_loc ⊔ T₁ ⊔ U)) :=
    Finite.of_surjective
      (Quotient.lift (fun y : T_loc ↦ (QuotientGroup.mk y : T_loc ⧸ (Z_loc ⊔ T₁ ⊔ U)))
        fun a b hab ↦ QuotientGroup.eq.mpr (hle_ZT (QuotientGroup.leftRel_apply.mp hab)))
      fun q ↦ by induction q using Quotient.inductionOn' with | h y => exact ⟨QuotientGroup.mk y, rfl⟩
  have _ : Finite ((Z_loc ⊔ T₁ ⊔ U : Subgroup T_loc) ⧸ (Z_loc ⊔ U).subgroupOf (Z_loc ⊔ T₁ ⊔ U)) := by
    let f2 : (T₁ ⧸ (T₁ ⊓ U).subgroupOf T₁) →
        ((Z_loc ⊔ T₁ ⊔ U : Subgroup T_loc) ⧸ (Z_loc ⊔ U).subgroupOf (Z_loc ⊔ T₁ ⊔ U)) :=
      Quotient.lift (fun t : T₁ ↦ QuotientGroup.mk (Subgroup.inclusion (le_sup_right.trans le_sup_left) t))
        fun a b hab ↦ QuotientGroup.eq.mpr (Subgroup.mem_sup_right (QuotientGroup.leftRel_apply.mp hab).2)
    refine Finite.of_surjective f2 fun q ↦ ?_
    have hconj_ZT : ∀ (g w : T_loc), w ∈ Z_loc ⊔ T₁ → g * w * g⁻¹ ∈ Z_loc ⊔ T₁ := by
      intro g w hw
      obtain ⟨z, hz, t, ht, rfl⟩ := hmem_ZT w hw
      have hz_c : g * z = z * g :=
        Subtype.ext (by simpa only [Subgroup.coe_subtype, Subgroup.coe_mul] using
          Subgroup.mem_center_iff.mp hz g.1)
      have ht_conj : g * t * g⁻¹ ∈ T₁ := by
        rw [← hker, MonoidHom.mem_ker] at ht ⊢
        rw [map_mul, map_mul, map_inv, ht, mul_one, mul_inv_cancel]
      rw [show g * (z * t) * g⁻¹ = z * (g * t * g⁻¹) by rw [← mul_assoc, hz_c]; group]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hz) (Subgroup.mem_sup_right ht_conj)
    let H_ZTU : Subgroup T_loc :=
      { carrier := {y | ∃ w ∈ Z_loc ⊔ T₁, ∃ u ∈ U, w * u = y}
        one_mem' := ⟨1, (Z_loc ⊔ T₁).one_mem, 1, U.one_mem, mul_one 1⟩
        mul_mem' := by
          rintro _ _ ⟨w₁, hw₁, u₁, hu₁, rfl⟩ ⟨w₂, hw₂, u₂, hu₂, rfl⟩
          exact ⟨w₁ * (u₁ * w₂ * u₁⁻¹), (Z_loc ⊔ T₁).mul_mem hw₁ (hconj_ZT u₁ w₂ hw₂),
            u₁ * u₂, U.mul_mem hu₁ hu₂, by group⟩
        inv_mem' := by
          rintro _ ⟨w, hw, u, hu, rfl⟩
          exact ⟨u⁻¹ * w⁻¹ * u, by
            simpa using hconj_ZT u⁻¹ w⁻¹ ((Z_loc ⊔ T₁).inv_mem hw),
            u⁻¹, U.inv_mem hu, by group⟩ }
    have hmem_ZTU : Z_loc ⊔ T₁ ⊔ U ≤ H_ZTU :=
      sup_le (fun w hw ↦ ⟨w, hw, 1, U.one_mem, mul_one w⟩)
        (fun u hu ↦ ⟨1, (Z_loc ⊔ T₁).one_mem, u, hu, one_mul u⟩)
    induction q using Quotient.inductionOn' with | h y =>
    obtain ⟨w, hw, u, hu, hwu⟩ := hmem_ZTU y.2
    obtain ⟨z, hz, t, ht, rfl⟩ := hmem_ZT w hw
    refine ⟨QuotientGroup.mk ⟨t, ht⟩, QuotientGroup.eq.mpr ?_⟩
    change t⁻¹ * y.1 ∈ Z_loc ⊔ U
    have hcomm : z * t = t * z := Subtype.ext (Subgroup.mem_center_iff.mp hz t.1).symm
    rw [show t⁻¹ * y.1 = z * u by rw [← hwu, hcomm]; group]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hz) (Subgroup.mem_sup_right hu)
  refine Finite.of_injective map1 fun a b h ↦ ?_
  have h1 := congrArg Prod.fst h; have h2 := QuotientGroup.eq.mp (congrArg Prod.snd h)
  dsimp only [map1] at h1 h2
  change ((_ : T_loc ⧸ (Z_loc ⊔ T₁ ⊔ U)).out⁻¹ * a.out)⁻¹ * ((_ : T_loc ⧸ (Z_loc ⊔ T₁ ⊔ U)).out⁻¹ * b.out) ∈
    Z_loc ⊔ U at h2
  rw [h1] at h2; rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
  simpa [mul_assoc] using h2

theorem finDiv_H (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) (x g : (D.atFinPlace v₀)ˣ) :
    Finite (Subgroup.centralizer ({x} : Set (D.atFinPlace v₀)ˣ) ⧸
      sjlU (Subgroup.centralizer {x})
        (Subgroup.center (D.atFinPlace v₀)ˣ ⊔ divOrderUnits D 𝒪 v₀) g) := by
  let _ : TopologicalSpace (D.atFinPlace v₀) := instTopologicalSpaceQuat
  let _ : IsTopologicalRing (D.atFinPlace v₀) := isTopologicalRing_localQuat D v₀
  let T_loc := Subgroup.centralizer ({x} : Set (D.atFinPlace v₀)ˣ)
  let Z_loc : Subgroup T_loc := (Subgroup.center (D.atFinPlace v₀)ˣ).subgroupOf T_loc
  let U := sjlU T_loc (divOrderUnits D 𝒪 v₀) g
  have _ : Finite (T_loc ⧸ (Z_loc ⊔ U)) :=
    finDiv_H_aux D 𝒪 v₀ hram x U (sjlU_divOrderUnits_open_compact D 𝒪 v₀ x g).1
  have hle : Z_loc ⊔ U ≤
      sjlU T_loc (Subgroup.center (D.atFinPlace v₀)ˣ ⊔ divOrderUnits D 𝒪 v₀) g :=
    sup_le (fun z hz ↦ ⟨z.1, Subgroup.mem_sup_left hz, by
        have hzg : g * z.1 = z.1 * g := Subgroup.mem_center_iff.mp hz g
        change g * z.1 * g⁻¹ = z.1; rw [hzg, mul_inv_cancel_right]⟩)
      (fun u ⟨k, hk, hku⟩ ↦ ⟨k, Subgroup.mem_sup_right hk, hku⟩)
  exact Finite.of_surjective
    (Quotient.lift (fun y : T_loc ↦ (QuotientGroup.mk y : T_loc ⧸ _))
      fun a b hab ↦ QuotientGroup.eq.mpr (hle (QuotientGroup.leftRel_apply.mp hab)))
    fun q ↦ by induction q using Quotient.inductionOn' with | h y => exact ⟨QuotientGroup.mk y, rfl⟩

end Lib.HilbertGalois.SJL
