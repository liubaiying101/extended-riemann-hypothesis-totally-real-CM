module

public import Lib.HilbertModularForms.Geometry.Engine.ProjectiveInvariantMap
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
import Lib.HilbertModularForms.Geometry.Engine.InvariantOpenQuotient
import Lib.HilbertModularForms.Geometry.Engine.ProjectiveInvariantEquivariance
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Finite Quotients Over a Veronese Projective Space

Given a finite `G`-equivariant morphism `ν : M ⟶ Proj (homogeneousSubmodule κ O)` with `M`
reduced, and Veronese invariant generators `vg : GradedVeroneseData O κ G`, constructs the glued
quotient `quotient σM` together with the finite morphism `quotProjDesc : quotient σM ⟶ Proj 𝒯`,
and proves `quotient σM` is reduced, proper over `Spec (.of O)`, separated, and compact.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization MvPolynomial
  TauCeti TauCeti.InvariantQuotient TauCeti.MvPolynomial

namespace Lib.HilbertModularForms.Geometry.Engine

attribute [local instance] MvPolynomial.gradedAlgebra

section AwayNoetherian

private lemma away_mk_eq_eval₂ {O T : Type} [CommRing O] [DecidableEq T]
    (t : T) (n : ℕ) (a : MvPolynomial T O) (ha : a ∈ homogeneousSubmodule T O (n • 1)) :
    let φ : MvPolynomial T O →+* Away (homogeneousSubmodule T O) (X t) :=
      eval₂Hom (algebraMap O _) (fun s ↦ Away.mk _ (mem_X O t) 1 (X s)
        (by simpa [one_smul] using mem_X O s))
    Away.mk (homogeneousSubmodule T O) (mem_X O t) n a ha = φ a := by
  intro φ
  apply HomogeneousLocalization.val_injective
  set L := Localization (Submonoid.powers (X t : MvPolynomial T O))
  have hu : IsUnit (algebraMap (MvPolynomial T O) L (X t)) :=
    IsLocalization.map_units L ⟨X t, Submonoid.mem_powers _⟩
  apply (hu.pow n).mul_left_cancel
  rw [Away.val_mk]
  have hL : (algebraMap (MvPolynomial T O) L (X t)) ^ n *
      Localization.mk a (⟨X t ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (X t : MvPolynomial T O)) =
      algebraMap (MvPolynomial T O) L a := by
    rw [← map_pow, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  rw [hL]
  let valH : Away (homogeneousSubmodule T O) (X t) →+* L :=
    algebraMap (Away (homogeneousSubmodule T O) (X t)) L
  have hterm (d : T →₀ ℕ) (hd : d ∈ a.support) :
      (algebraMap (MvPolynomial T O) L (X t)) ^ n *
        valH (φ (monomial d (a.coeff d))) =
      algebraMap (MvPolynomial T O) L (monomial d (a.coeff d)) := by
    have hdeg : ∑ i ∈ d.support, d i = n := by
      have ha' : a ∈ homogeneousSubmodule T O n := by simpa [smul_eq_mul, mul_one] using ha
      have h := ((mem_homogeneousSubmodule _ _).mp ha') (Finsupp.mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] using h
    rw [monomial_eq, map_mul, map_mul, Finsupp.prod, map_mul, map_prod, map_prod, map_prod]
    simp only [φ, eval₂Hom_C, eval₂Hom_X', map_pow]
    have hval_c : valH (algebraMap O _ (a.coeff d)) =
        algebraMap (MvPolynomial T O) L (C (a.coeff d)) := by
      change (algebraMap O (Away (homogeneousSubmodule T O) (X t)) (a.coeff d)).val = _
      rw [HomogeneousLocalization.val_algebraMap, IsScalarTower.algebraMap_apply O (MvPolynomial T O) L]
      rfl
    have hprod : (algebraMap (MvPolynomial T O) L (X t)) ^ n *
        ∏ i ∈ d.support, (valH (Away.mk (homogeneousSubmodule T O) (mem_X O t) 1 (X i)
          (by simpa [one_smul] using mem_X O i))) ^ d i =
        ∏ i ∈ d.support, (algebraMap (MvPolynomial T O) L (X i)) ^ d i := by
      rw [← hdeg, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← mul_pow]
      congr 1
      change _ * (Away.mk _ (mem_X O t) 1 (X i) _).val = _
      rw [Away.val_mk, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [mul_comm]⟩
    calc (algebraMap (MvPolynomial T O) L (X t)) ^ n *
          (valH (algebraMap O _ (a.coeff d)) *
            ∏ i ∈ d.support, (valH (Away.mk (homogeneousSubmodule T O) (mem_X O t) 1 (X i)
              (by simpa [one_smul] using mem_X O i))) ^ d i) =
        algebraMap (MvPolynomial T O) L (C (a.coeff d)) *
          ((algebraMap (MvPolynomial T O) L (X t)) ^ n *
            ∏ i ∈ d.support, (valH (Away.mk (homogeneousSubmodule T O) (mem_X O t) 1 (X i)
              (by simpa [one_smul] using mem_X O i))) ^ d i) := by rw [hval_c]; ring
      _ = _ := by rw [hprod]
  calc algebraMap (MvPolynomial T O) L a =
      ∑ d ∈ a.support, algebraMap (MvPolynomial T O) L (monomial d (a.coeff d)) := by
        conv_lhs => rw [a.as_sum, map_sum]
    _ = ∑ d ∈ a.support, (algebraMap (MvPolynomial T O) L (X t)) ^ n *
          valH (φ (monomial d (a.coeff d))) :=
        Finset.sum_congr rfl fun d hd ↦ (hterm d hd).symm
    _ = (algebraMap (MvPolynomial T O) L (X t)) ^ n * (φ a).val := by
        rw [← Finset.mul_sum]
        congr 1
        change _ = valH (φ a)
        conv_rhs => rw [a.as_sum, map_sum, map_sum]

private lemma isNoetherianRing_awayX {O T : Type} [CommRing O] [IsNoetherianRing O]
    [Finite T] [DecidableEq T] (t : T) :
    IsNoetherianRing (Away (homogeneousSubmodule T O) (X t)) := by
  let φ : MvPolynomial T O →+* Away (homogeneousSubmodule T O) (X t) :=
    eval₂Hom (algebraMap O _) (fun s ↦ Away.mk _ (mem_X O t) 1 (X s)
      (by simpa [one_smul] using mem_X O s))
  have hsurj : Function.Surjective φ := fun z ↦ by
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (homogeneousSubmodule T O) (mem_X O t) z
    exact ⟨a, (away_mk_eq_eval₂ t n a ha).symm⟩
  exact isNoetherianRing_of_surjective (MvPolynomial T O) _ φ hsurj

end AwayNoetherian

section OverVeronese

variable (O κ G : Type) [CommRing O] [Group G] [MulAction G κ] [Fintype G]
  {M : Scheme.{0}} (σM : G →* Aut M)

/-- `ν ≫ projToVeronese` is `G`-invariant. -/
@[reassoc]
lemma comp_projToVeronese_invariant (vg : GradedVeroneseData O κ G)
    (ν : M ⟶ Proj (homogeneousSubmodule κ O))
    (hν : ∀ g : G, (σM g).asIso.hom ≫ ν = ν ≫ (projPermAction O κ G g).asIso.hom) (g : G) :
    (σM g).asIso.hom ≫ (ν ≫ projToVeronese O κ G vg) = ν ≫ projToVeronese O κ G vg := by
  rw [← Category.assoc, hν g, Category.assoc, projPermAction_hom_comp_projToVeronese]

/-- Invariant affine cover on `M` induced by the finite invariant morphism
`ν ≫ projToVeronese O κ G vg`. -/
lemma hasInvariantAffineCover_of_veronese [IsDomain O] [IsNoetherianRing O] [Fintype κ]
    (vg : GradedVeroneseData O κ G) (ν : M ⟶ Proj (homogeneousSubmodule κ O)) [IsFinite ν]
    (hν : ∀ g : G, (σM g).asIso.hom ≫ ν = ν ≫ (projPermAction O κ G g).asIso.hom) :
    HasInvariantAffineCover σM :=
  hasInvariantAffineCover_of_isAffineHom (ν ≫ projToVeronese O κ G vg)
    (comp_projToVeronese_invariant O κ G σM vg ν hν)

/-- The quotient `M / G` is reduced whenever `M` is reduced and has an invariant affine
cover. -/
theorem isReduced_quotient [IsReduced M] (hσM : HasInvariantAffineCover σM) :
    IsReduced (quotient σM) := by
  have hstalk (z : quotient σM) : _root_.IsReduced ((quotient σM).presheaf.stalk z) := by
    obtain ⟨x, rfl⟩ := (projection σM hσM).surjective z
    let U : InvariantAffineOpens σM := (invariantAffineCover σM hσM).idx x
    obtain ⟨p, hp⟩ := (invariantAffineCover σM hσM).covers x
    let := Scheme.sectionsMulSemiringAction σM U.property.2
    have hxU : x ∈ U.val := U.property.1.range_fromSpec.le ⟨p, hp⟩
    obtain ⟨q, hq⟩ := U.property.1.range_fromSpec.ge hxU
    have hz : projection σM hσM x =
        chartι σM U (AffineInvariantQuotient.projection Γ(M, U.val) G q) := by
      rw [← hq, ← Scheme.Hom.comp_apply, fromSpec_projection hσM U, Scheme.Hom.comp_apply]
    rw [hz]
    have : _root_.IsReduced Γ(M, U.val) := inferInstance
    have : _root_.IsReduced ↥(FixedPoints.subring Γ(M, U.val) G) :=
      isReduced_of_injective (FixedPoints.subring Γ(M, U.val) G).subtype Subtype.val_injective
    have : IsReduced ((chartDiagram σM).obj U) :=
      inferInstanceAs (IsReduced (Spec (.of ↥(FixedPoints.subring Γ(M, U.val) G))))
    exact isReduced_of_injective _
      (asIso ((chartι σM U).stalkMap
        (AffineInvariantQuotient.projection Γ(M, U.val) G q))).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk (quotient σM)

/-- Descended morphism `M / G ⟶ Proj (homogeneousSubmodule vg.T O)`. -/
noncomputable def quotProjDesc [IsDomain O] [IsNoetherianRing O] [Fintype κ]
    (vg : GradedVeroneseData O κ G) (ν : M ⟶ Proj (homogeneousSubmodule κ O)) [IsFinite ν]
    (hν : ∀ g : G, (σM g).asIso.hom ≫ ν = ν ≫ (projPermAction O κ G g).asIso.hom) :
    quotient σM ⟶ Proj (homogeneousSubmodule vg.T O) :=
  desc σM (ν ≫ projToVeronese O κ G vg) (comp_projToVeronese_invariant O κ G σM vg ν hν)

@[reassoc (attr := simp)]
lemma projection_quotProjDesc [IsDomain O] [IsNoetherianRing O] [Fintype κ]
    (vg : GradedVeroneseData O κ G) (ν : M ⟶ Proj (homogeneousSubmodule κ O)) [IsFinite ν]
    (hν : ∀ g : G, (σM g).asIso.hom ≫ ν = ν ≫ (projPermAction O κ G g).asIso.hom) :
    projection σM (hasInvariantAffineCover_of_veronese O κ G σM vg ν hν) ≫
        quotProjDesc O κ G σM vg ν hν =
      ν ≫ projToVeronese O κ G vg :=
  projection_desc _ _ _

/-- `quotProjDesc` is a finite morphism. -/
instance isFinite_quotProjDesc [IsDomain O] [IsNoetherianRing O] [Fintype κ]
    (vg : GradedVeroneseData O κ G) (ν : M ⟶ Proj (homogeneousSubmodule κ O)) [IsFinite ν]
    (hν : ∀ g : G, (σM g).asIso.hom ≫ ν = ν ≫ (projPermAction O κ G g).asIso.hom) :
    IsFinite (quotProjDesc O κ G σM vg ν hν) := by
  have hσM := hasInvariantAffineCover_of_veronese O κ G σM vg ν hν
  let q := quotProjDesc O κ G σM vg ν hν
  let νP := ν ≫ projToVeronese O κ G vg
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite)
    (fun t : vg.T ↦ Proj.basicOpen (homogeneousSubmodule vg.T O) (X t))
    (Proj.iSup_basicOpen_eq_top _ _ (irrelevant_eq_span_X vg.T O).le) fun t ↦ ?_
  let W := Proj.basicOpen (homogeneousSubmodule vg.T O) (X t)
  let ιT := Proj.awayι (homogeneousSubmodule vg.T O) (X t) (mem_X O t) one_pos
  have hW_range : ιT.opensRange = W := Proj.opensRange_awayι _ _ _ _
  have hW_aff : IsAffineOpen W := by rw [← hW_range]; exact isAffineOpen_opensRange ιT
  let Ut : InvariantAffineOpens σM :=
    ⟨νP ⁻¹ᵁ W, hW_aff.preimage νP, Scheme.Opens.isInvariant_iff.mpr fun g ↦ by
      rw [← Scheme.Hom.comp_preimage, comp_projToVeronese_invariant O κ G σM vg ν hν g]⟩
  let := Scheme.sectionsMulSemiringAction σM Ut.property.2
  have hpre : q ⁻¹ᵁ W = (chartι σM Ut).opensRange := by
    ext y
    obtain ⟨x, rfl⟩ := (projection σM hσM).surjective y
    change (projection σM hσM ≫ q) x ∈ W ↔ _
    rw [projection_quotProjDesc]
    constructor
    · intro hx
      have hxU : x ∈ Ut.val := hx
      obtain ⟨p, hp⟩ := Ut.property.1.range_fromSpec.ge hxU
      refine ⟨AffineInvariantQuotient.projection Γ(M, Ut.val) G p, ?_⟩
      change (AffineInvariantQuotient.projection Γ(M, Ut.val) G ≫ chartι σM Ut) p = _
      rw [← fromSpec_projection hσM Ut, Scheme.Hom.comp_apply, hp]
    · rintro ⟨z, hz⟩
      obtain ⟨p, rfl⟩ := (AffineInvariantQuotient.projection Γ(M, Ut.val) G).surjective z
      have hproj : projection σM hσM (Ut.property.1.fromSpec p) = projection σM hσM x := by
        rw [← Scheme.Hom.comp_apply, fromSpec_projection hσM Ut, Scheme.Hom.comp_apply, hz]
      obtain ⟨g, hg⟩ := exists_orbit_eq_of_projection_eq σM hσM hproj
      have hmem : Ut.property.1.fromSpec p ∈ Ut.val := Ut.property.1.range_fromSpec.le ⟨p, rfl⟩
      change x ∈ Ut.val
      rw [hg]
      exact (Ut.property.2.apply_mem_iff g).mpr hmem
  have hrange_q : Set.range (chartι σM Ut ≫ q) ⊆ Set.range ιT := by
    rintro _ ⟨z, rfl⟩
    rw [← ιT.coe_opensRange, hW_range, SetLike.mem_coe, Scheme.Hom.comp_apply]
    change chartι σM Ut z ∈ q ⁻¹ᵁ W
    rw [hpre]
    exact ⟨z, rfl⟩
  have hrange_ν : Set.range (Ut.property.1.fromSpec ≫ νP) ⊆ Set.range ιT := by
    rintro _ ⟨p, rfl⟩
    rw [← ιT.coe_opensRange, hW_range, SetLike.mem_coe, Scheme.Hom.comp_apply]
    exact Ut.property.1.range_fromSpec.le ⟨p, rfl⟩
  let qChart := IsOpenImmersion.lift ιT (chartι σM Ut ≫ q) hrange_q
  let νChart := IsOpenImmersion.lift ιT (Ut.property.1.fromSpec ≫ νP) hrange_ν
  have hqChart_ι : qChart ≫ ιT = chartι σM Ut ≫ q := IsOpenImmersion.lift_fac _ _ _
  have hνChart_ι : νChart ≫ ιT = Ut.property.1.fromSpec ≫ νP := IsOpenImmersion.lift_fac _ _ _
  have hcomm : AffineInvariantQuotient.projection Γ(M, Ut.val) G ≫ qChart = νChart := by
    rw [← cancel_mono ιT, Category.assoc, hqChart_ι, hνChart_ι, ← Category.assoc,
      ← fromSpec_projection hσM Ut, Category.assoc, projection_quotProjDesc]
  have e_q := Scheme.Hom.morphismRestrictArrowIso q qChart hqChart_ι.symm
    (by rw [hW_range, hpre])
  have e_ν := Scheme.Hom.morphismRestrictArrowIso νP νChart hνChart_ι.symm
    (by rw [hW_range]; exact Ut.property.1.opensRange_fromSpec.symm)
  have hfin_ν : IsFinite νChart := (MorphismProperty.arrow_mk_iso_iff @IsFinite e_ν).mp inferInstance
  let rQ : CommRingCat.of (Away (homogeneousSubmodule vg.T O) (X t)) ⟶
      CommRingCat.of ↥(FixedPoints.subring Γ(M, Ut.val) G) :=
    (Scheme.Spec.preimage qChart).unop
  let rN : CommRingCat.of (Away (homogeneousSubmodule vg.T O) (X t)) ⟶
      CommRingCat.of Γ(M, Ut.val) :=
    (Scheme.Spec.preimage νChart).unop
  have hrQ_spec : Spec.map rQ = qChart := Scheme.Spec.map_preimage qChart
  have hrN_spec : Spec.map rN = νChart := Scheme.Spec.map_preimage νChart
  have hrN_fin : rN.hom.Finite := by
    have := hfin_ν
    rwa [← hrN_spec, IsFinite.SpecMap_iff] at this
  have hr_comp : rQ ≫ CommRingCat.ofHom (FixedPoints.subring Γ(M, Ut.val) G).subtype = rN := by
    apply Spec.map_injective
    rw [Spec.map_comp, hrQ_spec, hrN_spec]
    change Spec.algebraMap ↥(FixedPoints.subring Γ(M, Ut.val) G) Γ(M, Ut.val) ≫ qChart = νChart
    rw [← AffineInvariantQuotient.projection_def]
    exact hcomm
  have hr_eq : ((FixedPoints.subring Γ(M, Ut.val) G).subtype).comp rQ.hom = rN.hom :=
    congrArg CommRingCat.Hom.hom hr_comp
  have hrQ_fin : rQ.hom.Finite := by
    let _ := vg.fintypeT
    let _ := Classical.decEq vg.T
    let _ : Algebra (Away (homogeneousSubmodule vg.T O) (X t))
        ↥(FixedPoints.subring Γ(M, Ut.val) G) := rQ.hom.toAlgebra
    let _ : Algebra (Away (homogeneousSubmodule vg.T O) (X t)) Γ(M, Ut.val) := rN.hom.toAlgebra
    have : IsNoetherianRing (Away (homogeneousSubmodule vg.T O) (X t)) := isNoetherianRing_awayX t
    have : Module.Finite (Away (homogeneousSubmodule vg.T O) (X t)) Γ(M, Ut.val) := hrN_fin
    let inc : ↥(FixedPoints.subring Γ(M, Ut.val) G) →ₗ[Away (homogeneousSubmodule vg.T O) (X t)]
        Γ(M, Ut.val) :=
      { toFun := Subtype.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun a x ↦ by
          change (rQ.hom a * x).val = rN.hom a * x.val
          rw [← hr_eq]
          rfl }
    have hfg : (LinearMap.range inc).FG := IsNoetherian.noetherian _
    have : Module.Finite (Away (homogeneousSubmodule vg.T O) (X t)) (LinearMap.range inc) :=
      Module.Finite.iff_fg.mpr hfg
    exact Module.Finite.equiv (LinearEquiv.ofInjective inc Subtype.val_injective).symm
  have hfin_qChart : IsFinite qChart := by
    rw [← hrQ_spec, IsFinite.SpecMap_iff]
    exact hrQ_fin
  have hres : IsFinite (q ∣_ ιT.opensRange) :=
    (MorphismProperty.arrow_mk_iso_iff @IsFinite e_q).mpr hfin_qChart
  rwa [hW_range] at hres

/-- `quotProjDesc ≫ Proj.toSpecCoeff` is proper over `Spec (.of O)`. -/
instance isProper_quotProjDesc_toSpecCoeff [IsDomain O] [IsNoetherianRing O] [Fintype κ]
    (vg : GradedVeroneseData O κ G) (ν : M ⟶ Proj (homogeneousSubmodule κ O)) [IsFinite ν]
    (hν : ∀ g : G, (σM g).asIso.hom ≫ ν = ν ≫ (projPermAction O κ G g).asIso.hom) :
    IsProper (quotProjDesc O κ G σM vg ν hν ≫
      Proj.toSpecCoeff (homogeneousSubmodule vg.T O)) := by
  have hsurj : Function.Surjective (algebraMap O (homogeneousSubmodule vg.T O 0)) := fun f ↦ by
    refine ⟨f.1.coeff 0, Subtype.ext ?_⟩
    rw [SetLike.GradeZero.coe_algebraMap]
    change MvPolynomial.C (f.1.coeff 0) = f.1
    rw [f.1.as_sum, Finset.sum_eq_single 0]
    · simp [MvPolynomial.monomial_zero']
    · intro d hd hd0
      exfalso
      have hdeg := ((mem_homogeneousSubmodule _ _).mp f.2) (Finsupp.mem_support_iff.mp hd)
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hdeg
      apply hd0
      ext i
      by_contra hi
      have hpos : 0 < ∑ j ∈ d.support, d j :=
        Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
      omega
    · intro h0
      simp [Finsupp.notMem_support_iff.mp h0]
  have : Algebra.IsIntegral O (homogeneousSubmodule vg.T O 0) :=
    ⟨fun x ↦ RingHom.isIntegral_of_surjective _ hsurj x⟩
  let _ := vg.fintypeT
  infer_instance

/-- `quotient σM` is compact whenever `M` admits a finite equivariant map to `Proj κ`. -/
theorem compactSpace_quotient [IsDomain O] [IsNoetherianRing O] [Fintype κ]
    (vg : GradedVeroneseData O κ G) (ν : M ⟶ Proj (homogeneousSubmodule κ O)) [IsFinite ν]
    (hν : ∀ g : G, (σM g).asIso.hom ≫ ν = ν ≫ (projPermAction O κ G g).asIso.hom) :
    CompactSpace (quotient σM) := by
  let f := quotProjDesc O κ G σM vg ν hν ≫ Proj.toSpecCoeff (homogeneousSubmodule vg.T O)
  have hf : QuasiCompact f := inferInstance
  have hc : IsCompact (f ⁻¹' Set.univ) :=
    hf.isCompact_preimage Set.univ isOpen_univ isCompact_univ
  exact ⟨by simpa using hc⟩

end OverVeronese

end Lib.HilbertModularForms.Geometry.Engine
