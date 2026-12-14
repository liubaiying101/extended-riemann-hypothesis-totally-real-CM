module

public import Lib.BrumerStark.ClassNumber.CaseSigmaNonempty
public import Lib.BrumerStark.Core.Basic
public import Lib.BrumerStark.Selmer.Basic
public import Lib.BrumerStark.Selmer.Finite
public import Lib.BrumerStark.Statement.OddTarget
import Lib.BrumerStark.ClassNumber.ChiComponent
import Lib.BrumerStark.ClassNumber.FixedField
import Lib.BrumerStark.ClassNumber.PadicDVR
import Lib.BrumerStark.ClassNumber.StickelbergerIntegral
import Lib.BrumerStark.Core.IndexProduct
import Lib.BrumerStark.Ribet.RingBridge
import Lib.BrumerStark.Selmer.DepletionShift
import Lib.BrumerStark.Selmer.Presentation
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Basic

/-!
# Dasgupta–Kakde §4 Reduction to Faithful `χ` (Lemmas 4.2 & 4.3)

Drops the faithfulness hypothesis on `χ : G' →* Oˣ` in Dasgupta–Kakde Theorem 5.1
(`CaseSigmaNonempty.chiComponent_fittingIdeal_eq`) by descending to `H_χ = H^{ker χ}` via
Dasgupta–Kakde (2023), Lemma 4.2 (`selmerSubfieldRestrict_baseChange_bijective_of_isUnit_card`)
and restoring the ramified-prime Euler factors via Lemma 4.3
(`quadraticallyPresented_selmer_depletionShift`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

private theorem isUnit_natCast_padicInt_of_coprime {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ}
    (hcop : Nat.Coprime n ℓ) : IsUnit (n : ℤ_[ℓ]) := by
  by_contra hnu
  have hdvd : (ℓ : ℤ_[ℓ]) ∣ (n : ℤ_[ℓ]) :=
    (PadicInt.norm_lt_one_iff_dvd (n : ℤ_[ℓ])).mp (PadicInt.not_isUnit_iff.mp hnu)
  obtain ⟨a, ha⟩ := hdvd
  have hval := congrArg PadicInt.toZMod ha
  have hℓ0 : (PadicInt.toZMod (ℓ : ℤ_[ℓ]) : ZMod ℓ) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  rw [map_natCast, map_mul, hℓ0, zero_mul] at hval
  exact (Fact.out : ℓ.Prime).not_dvd_one
    (hcop.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff n ℓ).mp hval) dvd_rfl)

private def chiComponentQuotientEquiv {O G G_K : Type} [CommRing O]
    [CommGroup G] [CommGroup G_K] (π : G →* G_K) (hπ : Function.Surjective π)
    (G' : Subgroup G) (χ : G' →* Oˣ) (χ_K : G'.map π →* Oˣ)
    (hχ_comp : ∀ g : G', χ_K ⟨π g.1, Subgroup.mem_map_of_mem π g.2⟩ = χ g)
    (hker : π.ker = Subgroup.map G'.subtype χ.ker) :
    chiComponent O G G' χ ≃ₐ[O] chiComponent O G_K (G'.map π) χ_K := by
  let R := chiComponent O G G' χ
  let R_K := chiComponent O G_K (G'.map π) χ_K
  let fwd₀ : MonoidAlgebra O G →ₐ[O] R_K :=
    (Ideal.Quotient.mkₐ O _).comp (MonoidAlgebra.mapDomainAlgHom O O π)
  have hfwd_ker : chiComponentIdeal O G G' χ ≤ RingHom.ker fwd₀.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    change Ideal.Quotient.mk _ ((MonoidAlgebra.mapDomainAlgHom O O π)
        (MonoidAlgebra.single (g : G) (1 : O) - MonoidAlgebra.single (1 : G) (χ g : O))) = 0
    rw [map_sub, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, map_one,
      Ideal.Quotient.eq_zero_iff_mem, ← hχ_comp g]
    exact Ideal.subset_span ⟨⟨π g.1, Subgroup.mem_map_of_mem π g.2⟩, rfl⟩
  let fwd : R →ₐ[O] R_K := Ideal.Quotient.liftₐ _ fwd₀ hfwd_ker
  let f : G →* Rˣ :=
    { toFun := fun g ↦
        { val := Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : O))
          inv := Ideal.Quotient.mk _ (MonoidAlgebra.single g⁻¹ (1 : O))
          val_inv := by rw [← map_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one]; rfl
          inv_val := by rw [← map_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one]; rfl }
      map_one' := Units.ext rfl
      map_mul' := fun a b ↦ Units.ext <| by
        change Ideal.Quotient.mk _ (MonoidAlgebra.single (a * b) (1 : O)) =
          Ideal.Quotient.mk _ (MonoidAlgebra.single a (1 : O)) *
            Ideal.Quotient.mk _ (MonoidAlgebra.single b (1 : O))
        rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one] }
  have hker_le : π.ker ≤ f.ker := by
    intro g hg
    rw [hker] at hg
    obtain ⟨x, hx, rfl⟩ := hg
    refine Units.ext ?_
    change Ideal.Quotient.mk (chiComponentIdeal O G G' χ) (MonoidAlgebra.single x.1 (1 : O)) = 1
    rw [← sub_eq_zero]
    have h1 : (1 : R) = Ideal.Quotient.mk _ (MonoidAlgebra.single (1 : G) (χ x : O)) := by
      rw [MonoidHom.mem_ker.mp hx, Units.val_one]; rfl
    rw [h1, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨x, rfl⟩
  let f_K : G_K →* Rˣ :=
    (QuotientGroup.lift π.ker f hker_le).comp
      (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.toMonoidHom
  have hf_K : ∀ g : G, (f_K (π g) : R) = Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : O)) := by
    intro g
    have hq : (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm (π g) =
        QuotientGroup.mk g :=
      (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm_apply_apply (QuotientGroup.mk g)
    change ((QuotientGroup.lift π.ker f hker_le)
      ((QuotientGroup.quotientKerEquivOfSurjective π hπ).symm (π g)) : R) = _
    rw [hq, QuotientGroup.lift_mk]; rfl
  let bwd₀ : MonoidAlgebra O G_K →ₐ[O] R :=
    MonoidAlgebra.lift O R G_K ((Units.coeHom R).comp f_K)
  have hbwd_ker : chiComponentIdeal O G_K (G'.map π) χ_K ≤ RingHom.ker bwd₀.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hy
    change bwd₀ (MonoidAlgebra.single (π x) (1 : O) -
        MonoidAlgebra.single (1 : G_K) (χ_K ⟨π x, Subgroup.mem_map_of_mem π hx⟩ : O)) = 0
    rw [map_sub, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, map_one, one_smul,
      MonoidHom.comp_apply, Units.coeHom_apply, hf_K x, hχ_comp ⟨x, hx⟩, Algebra.smul_def,
      mul_one, IsScalarTower.algebraMap_apply O (MonoidAlgebra O G) R,
      Ideal.Quotient.algebraMap_eq]
    rw [show algebraMap O (MonoidAlgebra O G) (χ ⟨x, hx⟩ : O) =
        MonoidAlgebra.single (1 : G) (χ ⟨x, hx⟩ : O) from rfl,
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨⟨x, hx⟩, rfl⟩
  let bwd : R_K →ₐ[O] R := Ideal.Quotient.liftₐ _ bwd₀ hbwd_ker
  refine AlgEquiv.ofAlgHom fwd bwd (AlgHom.ext fun y ↦ ?_) (AlgHom.ext fun x ↦ ?_)
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [AlgHom.coe_comp, Function.comp_apply, map_add] at ha hb ⊢; rw [ha, hb]
    | single g_K a =>
      obtain ⟨g, rfl⟩ := hπ g_K
      change fwd (bwd₀ (MonoidAlgebra.single (π g) a)) = Ideal.Quotient.mk _ (MonoidAlgebra.single (π g) a)
      rw [MonoidAlgebra.lift_single, MonoidHom.comp_apply, Units.coeHom_apply, hf_K g, map_smul]
      change a • (Ideal.Quotient.mkₐ O _) (MonoidAlgebra.mapDomain π (MonoidAlgebra.single g (1 : O))) = _
      rw [MonoidAlgebra.mapDomain_single, ← map_smul (Ideal.Quotient.mkₐ O _),
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rfl
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [AlgHom.coe_comp, Function.comp_apply, map_add] at ha hb ⊢; rw [ha, hb]
    | single g a =>
      change bwd (Ideal.Quotient.mk _ (MonoidAlgebra.mapDomain π (MonoidAlgebra.single g a))) = _
      rw [MonoidAlgebra.mapDomain_single]
      change bwd₀ (MonoidAlgebra.single (π g) a) = Ideal.Quotient.mk _ (MonoidAlgebra.single g a)
      rw [MonoidAlgebra.lift_single, MonoidHom.comp_apply, Units.coeHom_apply, hf_K g]
      change a • (Ideal.Quotient.mkₐ O _) (MonoidAlgebra.single g (1 : O)) = _
      rw [← map_smul (Ideal.Quotient.mkₐ O _), MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rfl

private lemma chiComponentQuotientEquiv_mk_single {O G G_K : Type} [CommRing O]
    [CommGroup G] [CommGroup G_K] (π : G →* G_K) (hπ : Function.Surjective π)
    (G' : Subgroup G) (χ : G' →* Oˣ) (χ_K : G'.map π →* Oˣ)
    (hχ_comp : ∀ g : G', χ_K ⟨π g.1, Subgroup.mem_map_of_mem π g.2⟩ = χ g)
    (hker : π.ker = Subgroup.map G'.subtype χ.ker) (g : G) (a : O) :
    chiComponentQuotientEquiv π hπ G' χ χ_K hχ_comp hker
        (Ideal.Quotient.mk _ (MonoidAlgebra.single g a)) =
      Ideal.Quotient.mk _ (MonoidAlgebra.single (π g) a) := by
  change Ideal.Quotient.mk _ (MonoidAlgebra.mapDomain π (MonoidAlgebra.single g a)) = _
  rw [MonoidAlgebra.mapDomain_single]

section FaithfulReduction

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- **DK §4 reduction to faithful `χ`** (Lemmas 4.2 & 4.3):
assuming `FittingInclusionProp`, the Fitting-ideal equality `Fitt_R(R ⊗ Sel_{Sram}^T(H)) =
(Θ_{Sram,T}^#)` holds for **every** odd character `χ : G' →* Oˣ` (without requiring `χ` to be
faithful). -/
theorem chiComponent_fittingIdeal_eq_of_odd
    {C : BaseFieldClass} (hfit : FittingInclusionFor C) (hC : C.pred F)
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (hSram : IsRamifiedPrimeSet F H Sram)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (H ≃ₐ[F] H))]
    (G' : Subgroup (H ≃ₐ[F] H)) (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : IsStickelbergerSharpT F H Sram D.T Θ_sharp) :
    let R := chiComponent O (H ≃ₐ[F] H) G' χ
    TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H Sram D.T) 0 =
      Ideal.span {algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R Θ_sharp} := by
  classical
  let G := H ≃ₐ[F] H
  let N : Subgroup G := Subgroup.map G'.subtype χ.ker
  have h2O : IsUnit (2 : O) := Ribet.isUnit_two_of_padicIntAlgebra D.hℓ_odd O
  have hcN : cmConjAut F H ∉ N := by
    rintro ⟨g, hg, hgc⟩
    have h1 : (χ g : O) = 1 := by rw [MonoidHom.mem_ker.mp hg, Units.val_one]
    have hneg : (χ g : O) = -1 := by rw [hχ_odd g hgc, Units.val_neg, Units.val_one]
    have h2z : (2 : O) = 0 := by linear_combination h1.symm.trans hneg
    exact h2O.ne_zero h2z
  let K := IntermediateField.fixedField N
  have : NumberField K := NumberField.of_intermediateField _
  have : IsAbelianGalois F K := IsAbelianGalois.tower_bot F _ H
  have : NumberField.IsCMField K := isCMField_fixedField N hcN
  let π : G →* (K ≃ₐ[F] K) := AlgEquiv.restrictNormalHom (F := F) (K₁ := H) K
  have hπ_surj : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective H
  have hπ_ker : π.ker = N := by
    rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  let G'_K : Subgroup (K ≃ₐ[F] K) := G'.map π
  have hπ_ker_le : π.ker ≤ G' := by
    rw [hπ_ker]; rintro _ ⟨g, _, rfl⟩; exact g.2
  have hG'_K_cop : Nat.Coprime (Nat.card G'_K) ℓ := by
    have hdvd : Nat.card G'_K ∣ Nat.card G' :=
      Subgroup.card_dvd_of_surjective (f := π.subgroupMap G')
        fun ⟨y, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    exact hG'_coprime.coprime_dvd_left hdvd
  have hG'_K_idx : ∃ k : ℕ, G'_K.index = ℓ ^ k := by
    have hcomap : G'_K.comap π = G' := Subgroup.comap_map_eq_self hπ_ker_le
    rwa [← Subgroup.index_comap_of_surjective G'_K hπ_surj, hcomap]
  have hcG'_K : cmConjAut F K ∈ G'_K := by
    rw [← restrictNormal_cmConjAut_fixedField N hcN]
    exact Subgroup.mem_map_of_mem π (Ribet.cmConjAut_mem_G' D.hℓ_odd hG'_index)
  let qK : (G' ⧸ (π.subgroupMap G').ker) ≃* G'_K :=
    QuotientGroup.quotientKerEquivOfSurjective (π.subgroupMap G') fun ⟨y, x, hx, hxy⟩ ↦
      ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hker_sub : (π.subgroupMap G').ker ≤ χ.ker := by
    intro g hg
    have hgN : (g : G) ∈ N := by
      rw [← hπ_ker]; exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hg))
    obtain ⟨x, hx, hxg⟩ := hgN
    rwa [show g = x from Subtype.ext hxg.symm]
  let χ_K : G'_K →* Oˣ := (QuotientGroup.lift _ χ hker_sub).comp qK.symm.toMonoidHom
  have hχ_K_comp : ∀ g : G', χ_K ⟨π g.1, Subgroup.mem_map_of_mem π g.2⟩ = χ g := fun g ↦ by
    have hq : qK.symm ((π.subgroupMap G') g) = QuotientGroup.mk g :=
      qK.symm_apply_apply (QuotientGroup.mk g)
    change QuotientGroup.lift _ χ hker_sub (qK.symm ((π.subgroupMap G') g)) = χ g
    rw [hq, QuotientGroup.lift_mk]
  have hχ_K_inj : Function.Injective χ_K := by
    intro ⟨y₁, x₁, hx₁, hy₁⟩ ⟨y₂, x₂, hx₂, hy₂⟩ hEq
    subst hy₁ hy₂
    rw [hχ_K_comp ⟨x₁, hx₁⟩, hχ_K_comp ⟨x₂, hx₂⟩] at hEq
    have hx_ker : ⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩⁻¹ ∈ χ.ker := MonoidHom.mem_ker.mpr (by simp [hEq])
    have hN : x₁ * x₂⁻¹ ∈ N := ⟨_, hx_ker, rfl⟩
    rw [← hπ_ker, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hN
    exact Subtype.ext hN
  have hχ_K_odd : ∀ g : G'_K, (g : K ≃ₐ[F] K) = cmConjAut F K → χ_K g = -1 := by
    rintro ⟨y, hy⟩ hcm
    obtain ⟨x, hx, rfl⟩ := hy
    have hc_eq : π x = π (cmConjAut F H) :=
      hcm.trans (restrictNormal_cmConjAut_fixedField N hcN).symm
    have hmemN : x⁻¹ * cmConjAut F H ∈ N := by
      rw [← hπ_ker, MonoidHom.mem_ker, map_mul, map_inv, ← hc_eq, inv_mul_cancel]
    obtain ⟨d, hd, hdeq⟩ := hmemN
    have hc_in : cmConjAut F H ∈ G' := by
      have : x * (x⁻¹ * cmConjAut F H) ∈ G' := G'.mul_mem hx (hdeq ▸ d.2)
      simpa using this
    let c' : G' := ⟨cmConjAut F H, hc_in⟩
    have hxc : ⟨x, hx⟩⁻¹ * c' ∈ χ.ker := by
      have : (⟨x, hx⟩⁻¹ * c' : G') = d := Subtype.ext hdeq.symm
      rwa [this]
    have hχeq : χ ⟨x, hx⟩ = χ c' := by
      have hm := MonoidHom.mem_ker.mp hxc
      rw [map_mul, map_inv, inv_mul_eq_one] at hm
      exact hm
    rw [hχ_K_comp ⟨x, hx⟩, hχeq]
    exact hχ_odd c' rfl
  have hExp_dvd : Monoid.exponent (K ≃ₐ[F] K) ∣ Monoid.exponent G := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun y ↦ ?_
    obtain ⟨g, rfl⟩ := hπ_surj y
    rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]
  have : HasEnoughRootsOfUnity O (Monoid.exponent (K ≃ₐ[F] K)) :=
    HasEnoughRootsOfUnity.of_dvd O hExp_dvd
  let R := chiComponent O G G' χ
  let R_K := chiComponent O (K ≃ₐ[F] K) G'_K χ_K
  let eR : R ≃ₐ[O] R_K := chiComponentQuotientEquiv π hπ_surj G' χ χ_K hχ_K_comp hπ_ker
  let D_K := dksData_fixedField D N hcN
  let Sram_K := ramifiedPrimeSet_fixedField Sram N
  have hSramK_sub : Sram_K ⊆ Sram := fun v hv ↦ (Finset.mem_filter.mp hv).1
  have hSram_K : IsRamifiedPrimeSet F K Sram_K := isRamifiedPrimeSet_fixedField hSram N
  have hDisj : Disjoint Sram D.T := by
    rw [Finset.disjoint_left]
    intro v hvS hvT
    exact ((hSram v).mp hvS) (D.hram v (D.hT_ℓ v hvT))
  have hDisj_K : Disjoint Sram_K D.T := Finset.disjoint_of_subset_left hSramK_sub hDisj
  obtain ⟨Θ_K, hΘ_K⟩ := exists_stickelbergerSharpT F K Sram_K D.T
    (fun v hv ↦ not_not.mp ((hSram_K v).not.mp hv)) hDisj_K D_K.hT_cond1
  let Θ_sharp_K := MonoidAlgebra.mapDomainRingHom ℤ π Θ_sharp
  have hΘ_sharp_K : IsStickelbergerSharpT F K Sram D.T Θ_sharp_K :=
    isStickelbergerSharpT_mapDomain_restrictNormal F K H Sram D.T hΘ
  have hΘ_rel : Θ_sharp_K = Θ_K * eulerDepletionFactor F K (Sram \ Sram_K) :=
    stickelbergerSharpT_eq_mul_eulerDepletionFactor hSramK_sub
      (fun v hv ↦ not_not.mp ((hSram_K v).not.mp (Finset.mem_sdiff.mp hv).2)) hΘ_K hΘ_sharp_K
  have hqp_K : QuadraticallyPresented R_K
      (R_K ⊗[MonoidAlgebra ℤ (K ≃ₐ[F] K)] SelmerModule F K Sram_K D.T) :=
    (hfit ℓ F K hC D_K Sram_K hSram_K O G'_K hG'_K_cop hG'_K_idx χ_K hχ_K_inj hχ_K_odd Θ_K hΘ_K).1
  have hfitt_K_SramK :
      TauCeti.fittingIdeal R_K
        (R_K ⊗[MonoidAlgebra ℤ (K ≃ₐ[F] K)] SelmerModule F K Sram_K D.T) 0 =
      Ideal.span {algebraMap (MonoidAlgebra ℤ (K ≃ₐ[F] K)) R_K Θ_K} :=
    chiComponent_fittingIdeal_eq F K hfit hC D_K Sram_K hSram_K O G'_K
      hG'_K_cop hG'_K_idx χ_K hχ_K_inj hχ_K_odd Θ_K hΘ_K
  have hG'_K_unit : IsUnit (Nat.card G'_K : O) := by
    simpa only [map_natCast] using
      (isUnit_natCast_padicInt_of_coprime hG'_K_cop).map (algebraMap ℤ_[ℓ] O)
  have hfitt_K_Sram :
      TauCeti.fittingIdeal R_K
        (R_K ⊗[MonoidAlgebra ℤ (K ≃ₐ[F] K)] SelmerModule F K Sram D.T) 0 =
      Ideal.span {algebraMap (MonoidAlgebra ℤ (K ≃ₐ[F] K)) R_K Θ_sharp_K} := by
    let _ : Algebra (minusGroupRing O (K ≃ₐ[F] K) (cmConjAut F K)) R_K :=
      (minusGroupRingToChi hcG'_K χ_K hχ_K_odd).toRingHom.toAlgebra
    have hst_K : IsScalarTower (MonoidAlgebra ℤ (K ≃ₐ[F] K))
        (minusGroupRing O (K ≃ₐ[F] K) (cmConjAut F K)) R_K :=
      IsScalarTower.of_algebraMap_eq fun z ↦ by
        induction z using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single g n =>
          simp only [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (K ≃ₐ[F] K))
              (MonoidAlgebra O (K ≃ₐ[F] K)) (minusGroupRing O (K ≃ₐ[F] K) (cmConjAut F K)),
            IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (K ≃ₐ[F] K))
              (MonoidAlgebra O (K ≃ₐ[F] K)) R_K,
            MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single,
            Ideal.Quotient.algebraMap_eq]
          rfl
    have : Module.Flat ℤ O := moduleFlat_int_of_isDVR_padicInt ℓ O
    have : Module.Flat (minusGroupRing O (K ≃ₐ[F] K) (cmConjAut F K)) R_K :=
      moduleFlat_chiComponent_over_minusGroupRing (cmConjAut_mul_self F K)
        (cmConjAut_ne_one F K) h2O hcG'_K hG'_K_unit χ_K hχ_K_odd
    have hshift := (quadraticallyPresented_selmer_depletionShift F K
      (S₀ := Sram_K) (S := Sram) (T := D.T) hSramK_sub hDisj D_K.hT_cond1
      (fun v hv ↦ not_not.mp ((hSram_K v).not.mp (Finset.mem_sdiff.mp hv).2))
      O R_K h2O hqp_K).2
    rw [hshift, hfitt_K_SramK, Ideal.span_singleton_mul_span_singleton, ← map_prod, ← map_mul]
    change _ = Ideal.span {algebraMap (MonoidAlgebra ℤ (K ≃ₐ[F] K)) R_K Θ_sharp_K}
    rw [hΘ_rel]; rfl
  let _ : Algebra (MonoidAlgebra ℤ G) R_K := restrictGroupRingAlgebra F K H R_K
  have hcard_ker : IsUnit (Nat.card π.ker : R_K) := by
    have hcop_ker : Nat.Coprime (Nat.card π.ker) ℓ := by
      have hdvd : Nat.card π.ker ∣ Nat.card G' := by
        rw [hπ_ker]
        have heq : Nat.card N = Nat.card χ.ker :=
          Nat.card_congr (Subgroup.equivMapOfInjective χ.ker G'.subtype Subtype.val_injective).symm.toEquiv
        rw [heq]
        exact Subgroup.card_subgroup_dvd_card χ.ker
      exact hG'_coprime.coprime_dvd_left hdvd
    simpa only [map_natCast] using
      (isUnit_natCast_padicInt_of_coprime hcop_ker).map (algebraMap ℤ_[ℓ] R_K)
  have hbij_res : Function.Bijective (selmerSubfieldRestrictBaseChange F K H Sram D.T R_K) :=
    selmerSubfieldRestrict_baseChange_bijective_of_isUnit_card F K H Sram D.T hDisj D.hT_cond1
      (fun v hv _ ↦ not_not.mp ((hSram v).not.mp hv)) R_K hcard_ker
  have hfitt_K_H :
      TauCeti.fittingIdeal R_K (R_K ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0 =
        Ideal.span {algebraMap (MonoidAlgebra ℤ G) R_K Θ_sharp} := by
    rw [fittingIdeal_eq_of_bijective hbij_res, hfitt_K_Sram]; rfl
  let _ : Algebra R R_K := eR.toRingHom.toAlgebra
  have hst_R : IsScalarTower (MonoidAlgebra ℤ G) R R_K :=
    IsScalarTower.of_algebraMap_eq fun z ↦ by
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single g n =>
        rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) (MonoidAlgebra O G) R,
          MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single,
          Ideal.Quotient.algebraMap_eq]
        change (algebraMap (MonoidAlgebra ℤ (K ≃ₐ[F] K)) R_K)
            (MonoidAlgebra.mapDomainRingHom ℤ π (MonoidAlgebra.single g n)) =
          eR (Ideal.Quotient.mk _ (MonoidAlgebra.single g (n : O)))
        rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
          chiComponentQuotientEquiv_mk_single,
          IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (K ≃ₐ[F] K))
            (MonoidAlgebra O (K ≃ₐ[F] K)) R_K,
          MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single,
          Ideal.Quotient.algebraMap_eq]
        rfl
  have hmap : Ideal.map eR.toRingHom
      (TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0) =
      Ideal.map eR.toRingHom (Ideal.span {algebraMap (MonoidAlgebra ℤ G) R Θ_sharp}) := by
    have h1 := TauCeti.fittingIdeal_baseChange (R := R) (S := R_K)
      (M := R ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0
    have hcongr := TauCeti.fittingIdeal_congr
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R R_K R_K
        (SelmerModule F H Sram D.T)) 0
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.map (algebraMap R R_K)
        (TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0) =
      Ideal.span {algebraMap R R_K (algebraMap (MonoidAlgebra ℤ G) R Θ_sharp)}
    rw [← hst_R.algebraMap_apply]
    exact h1.symm.trans (hcongr.trans hfitt_K_H)
  ext a
  have hiff : ∀ (I : Ideal R), a ∈ I ↔ eR a ∈ Ideal.map eR.toRingHom I := fun I ↦ by
    rw [Ideal.mem_map_iff_of_surjective eR.toRingHom eR.surjective]
    exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ ↦ eR.injective hba ▸ hb⟩
  rw [hiff, hmap, ← hiff]

end FaithfulReduction

end Lib.BrumerStark.ClassNumber
