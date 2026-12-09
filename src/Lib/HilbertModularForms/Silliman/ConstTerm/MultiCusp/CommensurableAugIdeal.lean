module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CharAutAugIdeal
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CommensurableBase
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.FiniteIndexUnitIntegral
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionInner
import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.RootsOfUnityExt
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Augmentation Ideal Prime Containment Under Commensurable Lattices

Main theorem:
* `augIdeal_le_prime_of_commensurable`: if `L₀ ≤ L₁` with `d_lat • L₁ ≤ L₀` (`0 < d_lat`),
  `M_hi₀ ≤ M_hi₁`, `U₁ ≤ U₀` finite index, and `O` is a characteristic-`0` DVR, then any prime
  `Q` of `T₁` whose contraction to `T₀` contains `augIdeal T₀` satisfies `augIdeal T₁ ≤ Q`.
-/

@[expose] public section

noncomputable section

open IsLocalRing NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

section CommensurableAugIdeal

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma exists_prime_over_of_ringHom_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf_int : f.IsIntegral) (hf_inj : Function.Injective f)
    (P : Ideal R) [P.IsPrime] :
    ∃ Q : Ideal S, Q.IsPrime ∧ Q.comap f = P := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.IsIntegral R S := ⟨hf_int⟩
  obtain ⟨Q, _, hQp, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal S) (by
    change Ideal.comap f ⊥ ≤ P
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot f).mp hf_inj]
    exact bot_le)
  exact ⟨Q, hQp, hQu⟩

/-- **Commensurable lattice + finite-index unit prime containment:** if `L₀ ≤ L₁` with
`d_lat • L₁ ≤ L₀` (`d_lat > 0`), `M_hi₀ ≤ M_hi₁`, `U₁ ≤ U₀` finite index, and `O` is a
characteristic-`0` DVR, then any prime `Q` of `T₁` whose contraction to `T₀` contains
`augIdeal T₀` satisfies `augIdeal T₁ ≤ Q`. -/
theorem augIdeal_le_prime_of_commensurable
    {L₀ L₁ : Submodule ℤ F} {M_hi₀ M_hi₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₀ : L₀ ≤ ((M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₁ : L₁ ≤ ((M_hi₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : L₀ ≤ L₁) (hM_le : (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi₁)
    {d_lat : ℕ} (hd : 0 < d_lat) (hd_mem : ∀ ν ∈ L₁, (d_lat : ℤ) • ν ∈ L₀)
    {U₀ U₁ : Subgroup (𝓞 F)ˣ} (hU_le : U₁ ≤ U₀)
    {hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    [(U₁.subgroupOf U₀).FiniteIndex]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    {Q : Ideal (FormalRingQ0Lat L₁ M_hi₁ hL₁ U₁ (hU_le.trans hU₀) hUL₁ O)} [Q.IsPrime]
    (hQ₀ : FormalRingQ0Lat.augIdeal (L := L₀) (M_hi := M_hi₀) (hL_hi := hL₀)
      (U := U₀) (hU := hU₀) (hUL := hUL₀) O ≤
        Q.comap (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hUL₁ := hUL₁) O)) :
    FormalRingQ0Lat.augIdeal (L := L₁) (M_hi := M_hi₁) (hL_hi := hL₁)
      (U := U₁) (hU := hU_le.trans hU₀) (hUL := hUL₁) O ≤ Q := by
  classical
  let A_sub := L₀.comap L₁.subtype
  let A := L₁ ⧸ A_sub
  have _ : Finite A := finite_quotient_of_commensurable hL₁ hd hd_mem
  let _ : Fintype A := Fintype.ofFinite A
  -- Stabilizer `U₂ ≤ U₁` acting trivially on `A`.
  let actU : U₁ →* Equiv.Perm A :=
    { toFun u :=
        { toFun := QuotientAddGroup.lift A_sub.toAddSubgroup
            ({ toFun x := Submodule.Quotient.mk (⟨((u.1 : (𝓞 F)ˣ) : F) * x.1, hUL₁ u.1 u.2 x.1 x.2⟩ : L₁)
               map_zero' := by simp [mul_zero]; rfl
               map_add' x y := by
                 rw [← Submodule.Quotient.mk_add]
                 apply congrArg Submodule.Quotient.mk; apply Subtype.ext
                 change ((u.1 : (𝓞 F)ˣ) : F) * (x.1 + y.1) =
                   ((u.1 : (𝓞 F)ˣ) : F) * x.1 + ((u.1 : (𝓞 F)ˣ) : F) * y.1
                 exact mul_add _ _ _ } : L₁ →+ A)
            (fun x hx ↦ by
              change Submodule.Quotient.mk (⟨((u.1 : (𝓞 F)ˣ) : F) * x.1, _⟩ : L₁) = 0
              rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
              exact hUL₀ u.1 (hU_le u.2) x.1 hx)
          invFun := QuotientAddGroup.lift A_sub.toAddSubgroup
            ({ toFun x := Submodule.Quotient.mk (⟨((u.1⁻¹ : (𝓞 F)ˣ) : F) * x.1,
                 hUL₁ u.1⁻¹ (inv_mem u.2) x.1 x.2⟩ : L₁)
               map_zero' := by simp [mul_zero]; rfl
               map_add' x y := by
                 rw [← Submodule.Quotient.mk_add]
                 apply congrArg Submodule.Quotient.mk; apply Subtype.ext
                 change ((u.1⁻¹ : (𝓞 F)ˣ) : F) * (x.1 + y.1) =
                   ((u.1⁻¹ : (𝓞 F)ˣ) : F) * x.1 + ((u.1⁻¹ : (𝓞 F)ˣ) : F) * y.1
                 exact mul_add _ _ _ } : L₁ →+ A)
            (fun x hx ↦ by
              change Submodule.Quotient.mk (⟨((u.1⁻¹ : (𝓞 F)ˣ) : F) * x.1, _⟩ : L₁) = 0
              rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
              exact hUL₀ u.1⁻¹ (inv_mem (hU_le u.2)) x.1 hx)
          left_inv a := by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
            apply congrArg Submodule.Quotient.mk; apply Subtype.ext
            change ((u.1⁻¹ : (𝓞 F)ˣ) : F) * (((u.1 : (𝓞 F)ˣ) : F) * x.1) = x.1
            rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
          right_inv a := by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
            apply congrArg Submodule.Quotient.mk; apply Subtype.ext
            change ((u.1 : (𝓞 F)ˣ) : F) * (((u.1⁻¹ : (𝓞 F)ˣ) : F) * x.1) = x.1
            rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul] }
      map_one' := by
        ext a; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        apply congrArg Submodule.Quotient.mk; apply Subtype.ext
        change (((1 : (𝓞 F)ˣ) : 𝓞 F) : F) * x.1 = x.1; simp
      map_mul' u v := by
        ext a; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        apply congrArg Submodule.Quotient.mk; apply Subtype.ext
        change ((algebraMap (𝓞 F) F) ↑(↑(u * v) : (𝓞 F)ˣ) * x.1) =
          ((u.1 : (𝓞 F)ˣ) : F) * (((v.1 : (𝓞 F)ˣ) : F) * x.1)
        rw [Subgroup.coe_mul, Units.val_mul, map_mul, mul_assoc] }
  let U₂ : Subgroup (𝓞 F)ˣ := actU.ker.map U₁.subtype
  have hU₂_le_U₁ : U₂ ≤ U₁ := fun u hu ↦ by rcases hu with ⟨v, _, rfl⟩; exact v.2
  have hU₂_le_U₀ : U₂ ≤ U₀ := hU₂_le_U₁.trans hU_le
  have _ : (U₂.subgroupOf U₁).FiniteIndex := by
    have hEq : U₂.subgroupOf U₁ = actU.ker := by
      ext v; simp [U₂, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    rw [hEq]
    have _ : Finite (U₁ ⧸ actU.ker) :=
      Finite.of_injective _ (QuotientGroup.kerLift_injective actU)
    exact Subgroup.finiteIndex_of_finite_quotient
  have _ : (U₂.subgroupOf U₀).FiniteIndex := by
    let _ : Finite (U₀ ⧸ U₁.subgroupOf U₀) := Subgroup.finite_quotient_of_finiteIndex
    let _ : Finite (U₁ ⧸ U₂.subgroupOf U₁) := Subgroup.finite_quotient_of_finiteIndex
    let φ : (U₀ ⧸ U₁.subgroupOf U₀) × (U₁ ⧸ U₂.subgroupOf U₁) → U₀ ⧸ U₂.subgroupOf U₀ :=
      fun ⟨q₀, q₁⟩ ↦ QuotientGroup.mk (Quotient.out q₀ * ⟨(Quotient.out q₁).1, hU_le (Quotient.out q₁).2⟩)
    have hφ : Function.Surjective φ := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      let q₀ : U₀ ⧸ U₁.subgroupOf U₀ := QuotientGroup.mk x
      have hx₁ : ((Quotient.out q₀)⁻¹ * x).1 ∈ U₁ := by
        have hmem : (Quotient.out q₀)⁻¹ * x ∈ U₁.subgroupOf U₀ :=
          QuotientGroup.eq.mp (Quotient.out_eq q₀)
        exact hmem
      let u₁ : U₁ := ⟨((Quotient.out q₀)⁻¹ * x).1, hx₁⟩
      let q₁ : U₁ ⧸ U₂.subgroupOf U₁ := QuotientGroup.mk u₁
      refine ⟨(q₀, q₁), QuotientGroup.eq.mpr ?_⟩
      have hu₁ : (Quotient.out q₁)⁻¹ * u₁ ∈ U₂.subgroupOf U₁ :=
        QuotientGroup.eq.mp (Quotient.out_eq q₁)
      change ((Quotient.out q₀ * ⟨(Quotient.out q₁).1, hU_le (Quotient.out q₁).2⟩)⁻¹ * x).1 ∈ U₂
      have heq : ((Quotient.out q₀ * ⟨(Quotient.out q₁).1, hU_le (Quotient.out q₁).2⟩)⁻¹ * x).1 =
          ((Quotient.out q₁)⁻¹ * u₁).1 := by
        simp [u₁, mul_assoc]
      rw [heq]; exact hu₁
    have _ : Finite (U₀ ⧸ U₂.subgroupOf U₀) := Finite.of_surjective φ hφ
    exact Subgroup.finiteIndex_of_finite_quotient
  have hU₂_fix : ∀ u ∈ U₂, ∀ ν : L₁, (((u : (𝓞 F)ˣ) : F) * ν.1) - ν.1 ∈ L₀ := by
    intro u hu ν
    rcases hu with ⟨v, hv, rfl⟩
    have hv_fix := congrArg (fun σ : Equiv.Perm A ↦ σ (Submodule.Quotient.mk ν))
      (MonoidHom.mem_ker.mp hv)
    change Submodule.Quotient.mk ⟨((v.1 : (𝓞 F)ˣ) : F) * ν.1, hUL₁ v.1 v.2 ν.1 ν.2⟩ =
      Submodule.Quotient.mk ν at hv_fix
    rw [Submodule.Quotient.eq, Submodule.mem_comap] at hv_fix
    simpa only [Submodule.coe_subtype, AddSubgroupClass.coe_sub, Subgroup.coe_subtype] using hv_fix
  obtain ⟨O', _, _, _, _, _, _, hinj_alg⟩ := exists_finite_free_roots_extension O d_lat hd
  let hUL₁' : ∀ u ∈ U₂, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁ := fun u hu ↦ hUL₁ u (hU₂_le_U₁ hu)
  let hUL₀' : ∀ u ∈ U₂, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀ := fun u hu ↦ hUL₀ u (hU₂_le_U₀ hu)
  -- Lift prime `Q` of `T₁(U₁, O)` to `Q₂` of `T₁(U₂, O)`, then to `Q'` of `T₁(U₂, O')`.
  let ιU : FormalRingQ0Lat L₁ M_hi₁ hL₁ U₁ (hU_le.trans hU₀) hUL₁ O →+*
      FormalRingQ0Lat L₁ M_hi₁ hL₁ U₂ (hU₂_le_U₁.trans (hU_le.trans hU₀)) hUL₁' O :=
    formalRingQ0LatOfUnitLe (L := L₁) (M_hi := M_hi₁) (hL_hi := hL₁) hU₂_le_U₁
      (hU_big := hU_le.trans hU₀) (hUL_big := hUL₁) O
  have hιU_int : ιU.IsIntegral :=
    isIntegral_formalRingQ0Lat_of_finiteIndex_le (L := L₁) (M_hi := M_hi₁) (hL_hi := hL₁)
      hU₂_le_U₁ (hU_big := hU_le.trans hU₀) (hUL_big := hUL₁) O
  have hιU_inj : Function.Injective ιU := fun f g hfg ↦
    Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) hfg))
  obtain ⟨Q₂, hQ₂_prime, hQ₂_over⟩ := exists_prime_over_of_ringHom_isIntegral hιU_int hιU_inj Q
  let ιO : FormalRingQ0Lat L₁ M_hi₁ hL₁ U₂ (hU₂_le_U₁.trans (hU_le.trans hU₀)) hUL₁' O →+*
      FormalRingQ0Lat L₁ M_hi₁ hL₁ U₂ (hU₂_le_U₁.trans (hU_le.trans hU₀)) hUL₁' O' :=
    Geometry.Engine.formalRingQ0LatMap L₁ M_hi₁ hL₁ U₂ (hU₂_le_U₁.trans (hU_le.trans hU₀))
      hUL₁' (algebraMap O O')
  have hιO_int : ιO.IsIntegral := isIntegral_formalRingQ0LatMap_of_finite_free
  have hιO_inj : Function.Injective ιO := fun f g hfg ↦ by
    apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
    exact hinj_alg (congrArg (fun x ↦ x.1.1.coeff ν) hfg)
  obtain ⟨Q', _, hQ'_over⟩ := exists_prime_over_of_ringHom_isIntegral hιO_int hιO_inj Q₂
  -- Basis decomposition gives `augIdeal T₀(U₀, O') ≤ Q'.comap incl`.
  let ι₀ : FormalRingQ0Lat L₀ M_hi₀ hL₀ U₀ hU₀ hUL₀ O' →+*
      FormalRingQ0Lat L₁ M_hi₁ hL₁ U₂ (hU₂_le_U₁.trans (hU_le.trans hU₀)) hUL₁' O' :=
    formalRingQ0LatOfLeUnitLe hL_le hM_le hU₂_le_U₀ (hL₀ := hL₀) (hL₁ := hL₁)
      (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := hUL₁') O'
  have haug_O' : FormalRingQ0Lat.augIdeal (L := L₀) (M_hi := M_hi₀) (hL_hi := hL₀)
      (U := U₀) (hU := hU₀) (hUL := hUL₀) O' ≤ Q'.comap ι₀ := by
    let ιb := Module.Free.ChooseBasisIndex O O'
    let b : Module.Basis ιb O O' := Module.Free.chooseBasis O O'
    have _ : Finite ιb := Module.Finite.finite_basis b
    let _ : Fintype ιb := Fintype.ofFinite ιb
    intro g hg
    let comp (i : ιb) : FormalRingQ0Lat L₀ M_hi₀ hL₀ U₀ hU₀ hUL₀ O :=
      ⟨⟨⟨fun ν ↦ b.repr (g.1.1.coeff ν) i⟩, fun u ↦ by
        ext ν
        change b.repr (g.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU₀ u.2)) ν)) i = _
        have h := congrArg (fun q : FormalQSeries F M_hi₀ O' ↦ q.coeff ν) (g.1.2 u)
        change g.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU₀ u.2)) ν) = g.1.1.coeff ν at h
        rw [h]⟩,
      fun ν hν ↦ by
        change b.repr (g.1.1.coeff ν) i = 0
        rw [g.2 ν hν, map_zero]; rfl⟩
    have hg_eq : g = ∑ i : ιb,
        Geometry.Engine.formalRingQ0LatMap L₀ M_hi₀ hL₀ U₀ hU₀ hUL₀ (algebraMap O O') (comp i) *
          FormalRingQ0Lat.constHom O' (b i) := by
      apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
      rw [coeff_finset_sum]
      have hterm (i : ιb) :
          (Geometry.Engine.formalRingQ0LatMap L₀ M_hi₀ hL₀ U₀ hU₀ hUL₀ (algebraMap O O') (comp i) *
            FormalRingQ0Lat.constHom O' (b i)).1.1.coeff ν =
          (b.repr (g.1.1.coeff ν) i) • b i := by
        rw [mul_comm, coeff_constHom_mul]
        change b i * algebraMap O O' (b.repr (g.1.1.coeff ν) i) = _
        rw [mul_comm, Algebra.smul_def]
      simp_rw [hterm]
      exact (b.sum_repr (g.1.1.coeff ν)).symm
    change ι₀ g ∈ Q'
    rw [hg_eq, map_sum]
    refine Q'.sum_mem fun i _ ↦ ?_
    rw [map_mul]
    refine Q'.mul_mem_right _ ?_
    have hcomp_aug : comp i ∈ FormalRingQ0Lat.augIdeal (L := L₀) (M_hi := M_hi₀) (hL_hi := hL₀)
        (U := U₀) (hU := hU₀) (hUL := hUL₀) O := by
      change b.repr (g.1.1.coeff (PosSupport.zero M_hi₀)) i = 0
      rw [show g.1.1.coeff (PosSupport.zero M_hi₀) = 0 from hg, map_zero]; rfl
    have hmem_Q := hQ₀ hcomp_aug
    have hmem_Q' : ιO (ιU (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hUL₁ := hUL₁) O (comp i))) ∈ Q' := by
      change formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hUL₁ := hUL₁) O (comp i) ∈
        (Q'.comap ιO).comap ιU
      rwa [hQ'_over, hQ₂_over]
    convert hmem_Q' using 1
    apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
    change (if h : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then
        algebraMap O O' (b.repr (g.1.1.coeff ⟨ν.1, h, ν.2.2⟩) i) else 0) =
      algebraMap O O' (if h : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then
        b.repr (g.1.1.coeff ⟨ν.1, h, ν.2.2⟩) i else 0)
    by_cases h : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F)
    · rw [dite_eq_left h, dite_eq_left h]
    · rw [dite_eq_right h, dite_eq_right h, map_zero]
  -- Descend along `U₂ ≤ U₀`, then use character product to reach `L₁`.
  let ι₀₂ : FormalRingQ0Lat L₀ M_hi₀ hL₀ U₂ (hU₂_le_U₀.trans hU₀) hUL₀' O' →+*
      FormalRingQ0Lat L₁ M_hi₁ hL₁ U₂ (hU₂_le_U₁.trans (hU_le.trans hU₀)) hUL₁' O' :=
    formalRingQ0LatOfLeUnitLe hL_le hM_le le_rfl (hL₀ := hL₀) (hL₁ := hL₁)
      (hU₀ := hU₂_le_U₀.trans hU₀) (hUL₀ := hUL₀') (hUL₁ := hUL₁') O'
  have haug_U₂ : FormalRingQ0Lat.augIdeal (L := L₀) (M_hi := M_hi₀) (hL_hi := hL₀)
      (U := U₂) (hU := hU₂_le_U₀.trans hU₀) (hUL := hUL₀') O' ≤ Q'.comap ι₀₂ := by
    refine augIdeal_le_prime_of_unitLe hU₂_le_U₀ (hU_big := hU₀) (hUL_big := hUL₀) ?_
    intro x hx
    change ι₀₂ (formalRingQ0LatOfLeUnitLe le_rfl le_rfl hU₂_le_U₀ (hL₀ := hL₀) (hL₁ := hL₀)
      (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := hUL₀') O' x) ∈ Q'
    have hx' : ι₀ x ∈ Q' := haug_O' hx
    rw [show ι₀₂ (formalRingQ0LatOfLeUnitLe le_rfl le_rfl hU₂_le_U₀ (hL₀ := hL₀) (hL₁ := hL₀)
        (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := hUL₀') O' x) = ι₀ x from ?_]
    · exact hx'
    · apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
      change (if h : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then
          (if h' : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then
            x.1.1.coeff ⟨ν.1, h', ν.2.2⟩ else 0) else 0) =
        (if h : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then
          x.1.1.coeff ⟨ν.1, h, ν.2.2⟩ else 0)
      by_cases h : ν.1 ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F)
      · rw [dite_eq_left h, dite_eq_left h]
      · rw [dite_eq_right h, dite_eq_right h]
  have haug_L₁ := augIdeal_le_prime_of_charAut hL_le hM_le hd hd_mem hU₂_fix haug_U₂
  intro f hf
  have hmem_Q' : ιO (ιU f) ∈ Q' := by
    refine haug_L₁ ?_
    change algebraMap O O' (f.1.1.coeff (PosSupport.zero M_hi₁)) = 0
    rw [show f.1.1.coeff (PosSupport.zero M_hi₁) = 0 from hf, map_zero]
  have hmem_Q₂ : ιU f ∈ Q₂ := by
    rw [← hQ'_over]; exact hmem_Q'
  rw [← hQ₂_over]; exact hmem_Q₂

end CommensurableAugIdeal

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
