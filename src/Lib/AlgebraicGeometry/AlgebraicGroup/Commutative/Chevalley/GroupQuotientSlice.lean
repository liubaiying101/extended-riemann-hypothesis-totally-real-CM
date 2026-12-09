module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientSliceAux
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Smooth Transverse Slice for a Closed Subgroup (`GroupQuotientSlice`)

For a closed smooth connected subgroup `i : H ↪ G` of a smooth connected separated finite-type
commutative algebraic group over an algebraically closed field `K`, constructs a smooth integral
affine transverse slice `j' : S' ⟶ G` such that `(i ⊗ₘ j') ≫ μ[G] : H × S' ⟶ G` is étale.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

/-- **Smooth Transverse Slice Theorem.**
Given a closed smooth connected subgroup `i : H ↪ G` of a smooth connected separated finite-type
commutative algebraic group over an algebraically closed field `K`, there exists a smooth integral
affine `K`-scheme `S'` with a morphism `j' : S' ⟶ G` such that `H × S'` is integral and the
action morphism `(i ⊗ₘ j') ≫ μ[G] : H × S' ⟶ G` is étale. -/
theorem exists_etale_transverse_slice {K : Type} [Field K] [IsAlgClosed K]
    (G H : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [GrpObj H] [IsCommMonObj H] [Smooth H.hom] [GeometricallyConnected H.hom]
    [LocallyOfFiniteType H.hom] [QuasiCompact H.hom] [IsSeparated H.hom]
    (i : H ⟶ G) [IsMonHom i] [IsClosedImmersion i.left] :
    ∃ (S' : Over (Spec (.of K))) (j' : S' ⟶ G) (_ : IsAffine S'.left) (_ : Smooth S'.hom)
      (_ : IsIntegral S'.left) (_ : IsIntegral (H ⊗ S').left),
      Etale ((i ⊗ₘ j') ≫ μ[G]).left := by
  let ptK : Spec (.of K) := IsLocalRing.closedPoint K
  let eH := η[H].left ptK; let eG := η[G].left ptK
  have hi_e : i.left eH = eG := by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, IsMonHom.one_hom]
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : ∀ x : G.left, IsRegularLocalRing (G.left.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth G.hom
  have : IsRegularLocalRing (H.left.presheaf.stalk eH) := isRegularLocalRing_stalk_of_smooth H.hom eH
  let A := G.left.presheaf.stalk eG
  let I_A : Ideal A := i.left.ker.stalkIdeal eG
  let eH_quot : A ⧸ I_A ≃+* H.left.presheaf.stalk eH := by
    have h : G.left.presheaf.stalk (i.left eH) ⧸ i.left.ker.stalkIdeal (i.left eH) ≃+*
        H.left.presheaf.stalk eH :=
      (Ideal.quotEquivOfEq (i.left.ker_stalkMap_of_isClosedImmersion eH).symm).trans
        (RingHom.quotientKerEquivOfSurjective (i.left.stalkMap_surjective eH))
    revert h; generalize i.left eH = w at hi_e ⊢; subst hi_e; exact id
  have : IsRegularLocalRing (A ⧸ I_A) := .of_ringEquiv eH_quot.symm
  obtain ⟨n, c, g, hc, hspan, hcard, hIA⟩ := Ideal.exists_regularSystem_of_quotient I_A
  obtain ⟨U₁, hU₁, heG, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top eG)
  let R := Γ(G.left, U₁); let p₀ := hU₁.primeIdealOf ⟨eG, heG⟩
  let _ := G.left.presheaf.algebra_section_stalk ⟨eG, heG⟩
  have hlocA : IsLocalization p₀.asIdeal.primeCompl A := hU₁.isLocalization_stalk ⟨eG, heG⟩
  let y : Fin (n - c) → A := fun k ↦ g ⟨c + k, by omega⟩
  choose z hz using fun k ↦ IsLocalization.mk'_surjective p₀.asIdeal.primeCompl (y k)
  let a : Fin (n - c) → R := fun k ↦ (z k).1
  let s : Fin (n - c) → p₀.asIdeal.primeCompl := fun k ↦ (z k).2
  have has (k : Fin (n - c)) : algebraMap R A (a k) = y k * algebraMap R A (s k) :=
    IsLocalization.mk'_eq_iff_eq_mul.mp (hz k)
  let J_S : Ideal R := Ideal.span (Set.range a)
  have hJA : J_S.map (algebraMap R A) = Ideal.span (Set.range y) := by
    rw [Ideal.map_span]; refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      rw [has k]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, rfl⟩)
    · rintro _ ⟨k, rfl⟩
      obtain ⟨u, hu⟩ := IsLocalization.map_units A (s k)
      have h1 := has k; rw [← hu] at h1
      have hk : y k = (u⁻¹ : Aˣ) * algebraMap R A (a k) := by
        rw [h1, mul_comm (y k), ← mul_assoc, Units.inv_mul, one_mul]
      rw [hk]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a k, ⟨k, rfl⟩, rfl⟩)
  have hJ_le : J_S ≤ p₀.asIdeal := Ideal.span_le.mpr <| by
    rintro _ ⟨k, rfl⟩
    rw [← IsLocalization.AtPrime.under_maximalIdeal A p₀.asIdeal]
    change algebraMap R A (a k) ∈ maximalIdeal A
    rw [has k]; exact Ideal.mul_mem_right _ _ (hspan ▸ Ideal.subset_span ⟨⟨c + k, by omega⟩, rfl⟩)
  let φ_q : Spec (.of (R ⧸ J_S)) ⟶ Spec R := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J_S))
  have : IsClosedImmersion φ_q := .spec_of_surjective _ Ideal.Quotient.mk_surjective
  let j₀_left : Spec (.of (R ⧸ J_S)) ⟶ G.left := φ_q ≫ hU₁.fromSpec
  let S₀ : Over (Spec (.of K)) := Over.mk (j₀_left ≫ G.hom)
  let j₀ : S₀ ⟶ G := Over.homMk j₀_left rfl
  have : LocallyOfFiniteType S₀.hom := by
    change LocallyOfFiniteType ((φ_q ≫ hU₁.fromSpec) ≫ G.hom); infer_instance
  have : IsSeparated S₀.hom := by
    change IsSeparated ((φ_q ≫ hU₁.fromSpec) ≫ G.hom); infer_instance
  have hsG_range : Set.range η[G].left ⊆ Set.range hU₁.fromSpec := by
    rintro _ ⟨t, rfl⟩; rw [Subsingleton.elim (α := Spec (.of K)) t ptK, hU₁.range_fromSpec]; exact heG
  let φs : R ⟶ CommRingCat.of K := Spec.preimage (IsOpenImmersion.lift hU₁.fromSpec η[G].left hsG_range)
  have hφs_fac : Spec.map φs ≫ hU₁.fromSpec = η[G].left := by
    rw [Spec.map_preimage]; exact IsOpenImmersion.lift_fac _ _ _
  have hker_φs : RingHom.ker φs.hom = p₀.asIdeal := by
    have hp : Spec.map φs ptK = p₀ := hU₁.fromSpec.isOpenEmbedding.injective <| by
      rw [← Scheme.Hom.comp_apply, hφs_fac, hU₁.fromSpec_primeIdealOf]
    rw [← congrArg PrimeSpectrum.asIdeal hp]
    change RingHom.ker φs.hom = Ideal.comap φs.hom ptK.asIdeal
    have hbot : ptK.asIdeal = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      by_contra hx0
      exact ptK.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (isUnit_iff_ne_zero.mpr hx0))
    rw [hbot]; rfl
  let ψ_lift : CommRingCat.of (R ⧸ J_S) ⟶ CommRingCat.of K :=
    CommRingCat.ofHom (Ideal.Quotient.lift J_S φs.hom fun x hx ↦ hker_φs.ge (hJ_le hx))
  let ηS_left : Spec (.of K) ⟶ Spec (.of (R ⧸ J_S)) := Spec.map ψ_lift
  have hηS_j₀ : ηS_left ≫ j₀_left = η[G].left := by
    rw [← Category.assoc, ← Spec.map_comp,
      show CommRingCat.ofHom (Ideal.Quotient.mk J_S) ≫ ψ_lift = φs by ext; rfl, hφs_fac]
  let ηS : 𝟙_ (Over (Spec (.of K))) ⟶ S₀ := Over.homMk ηS_left (by
    change ηS_left ≫ j₀_left ≫ G.hom = _; rw [← Category.assoc, hηS_j₀]; exact Over.w η[G])
  let eS := ηS.left ptK
  have hj₀_eS : j₀_left eS = eG := by rw [← Scheme.Hom.comp_apply]; exact congr($hηS_j₀ ptK)
  have hj₀_surj : Function.Surjective (j₀_left.stalkMap eS).hom := by
    have hst : (j₀_left.stalkMap eS).hom =
        (φ_q.stalkMap eS).hom.comp (hU₁.fromSpec.stalkMap (φ_q eS)).hom :=
      congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp φ_q hU₁.fromSpec eS)
    rw [hst]
    exact (φ_q.stalkMap_surjective eS).comp
      (ConcreteCategory.bijective_of_isIso (hU₁.fromSpec.stalkMap (φ_q eS))).2
  have hj₀_ker_at : RingHom.ker (j₀_left.stalkMap eS).hom =
      J_S.map (G.left.presheaf.germ U₁ (j₀_left eS) (hj₀_eS.symm ▸ heG)).hom := by
    have hnat : G.left.presheaf.germ U₁ (j₀_left eS) (hj₀_eS.symm ▸ heG) ≫
        hU₁.fromSpec.stalkMap (φ_q eS) =
        (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ (φ_q eS) trivial := by
      have hg := hU₁.fromSpec.germ_stalkMap U₁ (φ_q eS) (hj₀_eS.symm ▸ heG)
      rw [hU₁.fromSpec_app_of_le U₁ le_rfl, show (homOfLE (le_rfl : U₁ ≤ U₁)).op = 𝟙 _ from rfl,
        G.left.presheaf.map_id, Category.id_comp, Category.assoc] at hg
      have hres := (Spec R).presheaf.germ_res (homOfLE (le_top : hU₁.fromSpec ⁻¹ᵁ U₁ ≤ ⊤))
        (φ_q eS) (show hU₁.fromSpec (φ_q eS) ∈ U₁ from hj₀_eS.symm ▸ heG)
      rw [hres] at hg; exact hg
    have hker_app : RingHom.ker (φ_q.app ⊤).hom = J_S.map (Scheme.ΓSpecIso R).inv.hom := by
      have h1 : φ_q.app ⊤ = (Scheme.ΓSpecIso R).hom ≫
          CommRingCat.ofHom (Ideal.Quotient.mk J_S) ≫ (Scheme.ΓSpecIso (.of (R ⧸ J_S))).inv := by
        rw [← Scheme.Hom.appTop, ← Category.assoc]
        exact (Iso.eq_comp_inv _).mpr (Scheme.ΓSpecIso_naturality _)
      ext r; simp only [RingHom.mem_ker, h1]
      change (Scheme.ΓSpecIso (.of (R ⧸ J_S))).inv.hom
          (Ideal.Quotient.mk J_S ((Scheme.ΓSpecIso R).hom.hom r)) = 0 ↔ _
      rw [map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1, Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨fun hr ↦ by
        rw [show r = (Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom.hom r) by simp]
        exact Ideal.mem_map_of_mem _ hr,
        fun hr ↦ by
          obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
            (ConcreteCategory.bijective_of_isIso _).2).mp hr
          simpa using hx⟩
    have hker_φ : RingHom.ker (φ_q.stalkMap eS).hom =
        (J_S.map (G.left.presheaf.germ U₁ (j₀_left eS) (hj₀_eS.symm ▸ heG)).hom).map
          (hU₁.fromSpec.stalkMap (φ_q eS)).hom := by
      rw [φ_q.ker_stalkMap_of_isClosedImmersion eS,
        φ_q.ker.stalkIdeal_eq_map ⟨⊤, isAffineOpen_top _⟩ (φ_q eS) trivial,
        Scheme.Hom.ker_apply, hker_app, Ideal.map_map, ← CommRingCat.hom_comp, ← hnat]
      exact (Ideal.map_map _ _).symm
    have hst : (j₀_left.stalkMap eS).hom =
        (φ_q.stalkMap eS).hom.comp (hU₁.fromSpec.stalkMap (φ_q eS)).hom :=
      congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp φ_q hU₁.fromSpec eS)
    have hker_comp : RingHom.ker (j₀_left.stalkMap eS).hom =
        (RingHom.ker (φ_q.stalkMap eS).hom).comap (hU₁.fromSpec.stalkMap (φ_q eS)).hom := by
      ext x; change (j₀_left.stalkMap eS).hom x = 0 ↔ _ = 0; rw [hst]; rfl
    rw [hker_comp, hker_φ]
    exact Ideal.comap_map_of_bijective _
      (ConcreteCategory.bijective_of_isIso (hU₁.fromSpec.stalkMap (φ_q eS)))
  let eS_quot : A ⧸ Ideal.span (Set.range y) ≃+* S₀.left.presheaf.stalk eS := by
    have h1 : G.left.presheaf.stalk (j₀_left eS) ⧸
        J_S.map (G.left.presheaf.germ U₁ (j₀_left eS) (hj₀_eS.symm ▸ heG)).hom ≃+*
        S₀.left.presheaf.stalk eS :=
      (Ideal.quotEquivOfEq hj₀_ker_at.symm).trans (RingHom.quotientKerEquivOfSurjective hj₀_surj)
    have h2 : A ⧸ J_S.map (algebraMap R A) ≃+* S₀.left.presheaf.stalk eS := by
      clear hj₀_ker_at; revert h1; generalize j₀_left eS = w at hj₀_eS ⊢; subst hj₀_eS; exact id
    exact (Ideal.quotEquivOfEq hJA.symm).trans h2
  have hrev_span : Ideal.span (Set.range (g ∘ Fin.rev)) = maximalIdeal A := by
    rw [Set.range_comp, Fin.rev_surjective.range_eq, Set.image_univ, hspan]
  have hrev_seg : (g ∘ Fin.rev) '' {j : Fin n | (j : ℕ) < n - c} = Set.range y := by
    ext z; constructor
    · rintro ⟨j, hj, rfl⟩; dsimp at hj; have := j.isLt
      refine ⟨⟨n - 1 - j - c, by omega⟩, ?_⟩
      dsimp [y, Fin.rev]; congr 1; ext; dsimp; omega
    · rintro ⟨k, rfl⟩; have := k.isLt
      refine ⟨⟨n - 1 - (c + k), by omega⟩, by dsimp; omega, ?_⟩
      dsimp [y, Fin.rev]; congr 1; ext; dsimp; omega
  obtain ⟨hregS, hdimS⟩ := isRegularLocalRing_quotient_initial (Nat.sub_le n c) (g ∘ Fin.rev)
    hrev_span hcard
  rw [hrev_seg] at hregS hdimS
  have : IsRegularLocalRing (S₀.left.presheaf.stalk eS) := .of_ringEquiv eS_quot
  have hdim_S₀ : ringKrullDim (S₀.left.presheaf.stalk eS) = (c : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_ringEquiv eS_quot, hdimS, Nat.sub_sub_self hc]
  obtain ⟨_, hdimH'⟩ := isRegularLocalRing_quotient_initial hc g hspan hcard
  have hdim_H : ringKrullDim (H.left.presheaf.stalk eH) = ((n - c : ℕ) : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_ringEquiv eH_quot, hIA, hdimH']
  let μS : H ⊗ S₀ ⟶ G := (i ⊗ₘ j₀) ≫ μ[G]
  have : LocallyOfFiniteType μS.left := by
    have : LocallyOfFiniteType (μS.left ≫ G.hom) := by
      rw [Over.w μS, Over.tensorObj_hom]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    exact locallyOfFiniteType_of_comp μS.left G.hom
  let sHS : 𝟙_ (Over (Spec (.of K))) ⟶ H ⊗ S₀ := lift η[H] ηS
  have hsHS_μS : sHS ≫ μS = η[G] := by
    dsimp [sHS, μS]; rw [lift_map_assoc, ← Hom.mul_def, IsMonHom.one_hom,
      show ηS ≫ j₀ = η[G] from Over.OverMorphism.ext hηS_j₀]; exact mul_one _
  have hfield_fib : IsField ((pullback μS.left (sHS ≫ μS).left).presheaf.stalk
      (pullback.lift sHS.left (𝟙 _) (by simp) ptK)) := by
    let eIso := (asIso (pullback.map μS.left (sHS ≫ μS).left μS.left η[G].left (𝟙 _) (𝟙 _) (𝟙 _)
      (by simp) (by simp [hsHS_μS]))) ≪≫ isoFiberMulSubgroup i j₀
    let z : (pullback μS.left (sHS ≫ μS).left : Scheme.{0}) :=
      pullback.lift sHS.left (𝟙 (Spec (.of K))) (by simp) ptK
    let eF' := eIso.hom z
    have heF'_snd : pullback.snd i.left j₀.left eF' = eS := by
      have heq : eIso.hom ≫ pullback.snd i.left j₀.left =
          pullback.fst μS.left (sHS ≫ μS).left ≫ (snd H S₀).left := by
        dsimp [eIso]; rw [Category.assoc, isoFiberMulSubgroup_hom_snd, pullback.lift_fst_assoc,
          Category.comp_id]; rfl
      have hz_fst : pullback.fst μS.left (sHS ≫ μS).left z = sHS.left ptK := by
        rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
      rw [← Scheme.Hom.comp_apply, heq, Scheme.Hom.comp_apply, hz_fst,
        ← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
    let snd' := pullback.snd i.left j₀.left
    have : IsClosedImmersion snd' := inferInstance
    have hker_snd' : RingHom.ker (snd'.stalkMap eF').hom =
        (i.left.ker.stalkIdeal (j₀.left (snd' eF'))).map (j₀.left.stalkMap (snd' eF')).hom := by
      have hs : snd'.ker = i.left.ker.comap j₀.left := by
        rw [← Scheme.Hom.ker_comp_of_isIso (pullbackSymmetry i.left j₀.left).inv]
        simpa [snd'] using Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i.left j₀.left
      rw [snd'.ker_stalkMap_of_isClosedImmersion eF', hs, Scheme.IdealSheafData.stalkIdeal_comap]
    have hst_comp : ((snd' ≫ j₀.left).stalkMap eF').hom =
        (snd'.stalkMap eF').hom.comp (j₀.left.stalkMap (snd' eF')).hom :=
      congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp snd' j₀.left eF')
    have hj₀_surj' : Function.Surjective (j₀.left.stalkMap (snd' eF')).hom := by
      rw [heF'_snd]; exact hj₀_surj
    have hcomp_surj : Function.Surjective ((snd' ≫ j₀.left).stalkMap eF').hom := by
      rw [hst_comp]; exact (snd'.stalkMap_surjective eF').comp hj₀_surj'
    have hcomp_ker : (RingHom.ker ((snd' ≫ j₀.left).stalkMap eF').hom).IsMaximal := by
      have hk : RingHom.ker ((snd' ≫ j₀.left).stalkMap eF').hom =
          (RingHom.ker (snd'.stalkMap eF').hom).comap (j₀.left.stalkMap (snd' eF')).hom := by
        ext x; change ((snd' ≫ j₀.left).stalkMap eF').hom x = 0 ↔ _ = 0; rw [hst_comp]; rfl
      rw [hk, hker_snd', Ideal.comap_map_of_surjective _ hj₀_surj']
      change (i.left.ker.stalkIdeal (j₀.left (snd' eF')) ⊔
          RingHom.ker (j₀.left.stalkMap (snd' eF')).hom).IsMaximal
      have heq : (i.left.ker.stalkIdeal (j₀.left (snd' eF'))) ⊔
          RingHom.ker (j₀.left.stalkMap (snd' eF')).hom = maximalIdeal _ := by
        revert heF'_snd; generalize snd' eF' = s'; rintro rfl
        change i.left.ker.stalkIdeal (j₀_left eS) ⊔ RingHom.ker (j₀_left.stalkMap eS).hom = _
        rw [hj₀_ker_at]
        have hsup : ∀ (w : G.left) (hw : w ∈ U₁), w = eG →
            i.left.ker.stalkIdeal w ⊔ J_S.map (G.left.presheaf.germ U₁ w hw).hom =
              maximalIdeal (G.left.presheaf.stalk w) := by
          rintro _ _ rfl
          rw [show J_S.map (G.left.presheaf.germ U₁ eG heG).hom = J_S.map (algebraMap R A) from rfl,
            hJA, show i.left.ker.stalkIdeal eG = I_A from rfl, hIA, ← Ideal.span_union, ← hspan]
          congr 1; ext z; simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, y]
          refine ⟨by rintro (⟨j, _, rfl⟩ | ⟨k, rfl⟩) <;> exact ⟨_, rfl⟩, fun ⟨j, hj⟩ ↦ ?_⟩
          by_cases hjc : (j : ℕ) < c
          · exact Or.inl ⟨j, hjc, hj⟩
          · have := j.isLt
            exact Or.inr ⟨⟨j - c, by omega⟩, by convert hj using 2; ext; dsimp; omega⟩
        exact hsup _ _ hj₀_eS
      rw [heq]; exact maximalIdeal.isMaximal _
    have hF'_field : IsField ((pullback i.left j₀.left).presheaf.stalk eF') :=
      (RingHom.quotientKerEquivOfSurjective hcomp_surj).symm.toMulEquiv.isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hcomp_ker)
    exact (asIso (eIso.hom.stalkMap z)).commRingCatIsoToRingEquiv.symm.toMulEquiv.isField hF'_field
  have hfu : (μS.left.stalkMap (sHS.left ptK)).hom.FormallyUnramified :=
    formallyUnramified_stalkMap_of_isField_fiber_stalk μS sHS ptK hfield_fib
  have hdim_le : ringKrullDim (G.left.presheaf.stalk (μS.left (sHS.left ptK))) ≤
      ringKrullDim ((H ⊗ S₀).left.presheaf.stalk (sHS.left ptK)) := by
    have hμe : μS.left (sHS.left ptK) = eG := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hsHS_μS]
    rw [ringKrullDim_stalk_tensor_eq_add H S₀ η[H] ηS ptK, hdim_S₀, hdim_H,
      show (c : WithBot ℕ∞) + ((n - c : ℕ) : WithBot ℕ∞) = (n : WithBot ℕ∞) by
        norm_cast; exact Nat.add_sub_of_le hc, hμe, ← IsRegularLocalRing.spanFinrank_maximalIdeal,
      hcard]
  obtain ⟨U_et, heHS_et, hU_et⟩ :=
    μS.left.exists_etale_of_formallyUnramified_stalkMap_of_ringKrullDim_le hfu hdim_le
  have heS_sm : eS ∈ S₀.hom.smoothLocus := S₀.hom.mem_smoothLocus_of_isRegularLocalRing_stalk
  let U_sm := S₀.hom.smoothLocus
  have : Smooth (U_sm.ι ≫ S₀.hom) := (S₀.hom.smooth_ι_comp_iff_le_smoothLocus U_sm).mpr le_rfl
  have : IsLocallyNoetherian U_sm.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U_sm.ι ≫ S₀.hom)
  have hC_open : IsOpen (irreducibleComponent (⟨eS, heS_sm⟩ : U_sm.toScheme)) :=
    isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk (fun x ↦ by
      have := isRegularLocalRing_stalk_of_smooth (U_sm.ι ≫ S₀.hom) x
      have : IsDomain (U_sm.toScheme.presheaf.stalk x) := inferInstance
      rw [IsDomain.minimalPrimes_eq_singleton_bot]; exact Unique.mk' _)
      (irreducibleComponent_mem_irreducibleComponents _)
  let sec₀ : S₀.left ⟶ (H ⊗ S₀).left := (lift (toUnit S₀ ≫ η[H]) (𝟙 S₀)).left
  have hsec₀_eS : sec₀ eS = sHS.left ptK := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left]; congr 2; ext1; simp [sHS]
  let W_S : S₀.left.Opens := (U_sm.ι ''ᵁ ⟨_, hC_open⟩) ⊓ (sec₀ ⁻¹ᵁ U_et)
  have heS_WS : eS ∈ W_S :=
    ⟨⟨⟨eS, heS_sm⟩, mem_irreducibleComponent, rfl⟩, show sec₀ eS ∈ U_et from hsec₀_eS.symm ▸ heHS_et⟩
  obtain ⟨V', hV'_aff, heS_V', hV'_le⟩ := exists_isAffineOpen_mem_and_subset heS_WS
  let S' : Over (Spec (.of K)) := Over.mk (V'.ι ≫ S₀.hom)
  let jV : S' ⟶ S₀ := Over.homMk V'.ι rfl
  let j' : S' ⟶ G := jV ≫ j₀
  have : IsAffine S'.left := hV'_aff
  have : Smooth S'.hom := (S₀.hom.smooth_ι_comp_iff_le_smoothLocus V').mpr
    (hV'_le.trans (inf_le_left.trans fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.property))
  have hV'_irr : IrreducibleSpace S'.left := by
    have hsub : (V' : Set S₀.left) ⊆ U_sm.ι '' irreducibleComponent (⟨eS, heS_sm⟩ : U_sm.toScheme) :=
      hV'_le.trans inf_le_left
    have hirr : IsIrreducible (U_sm.ι '' irreducibleComponent (⟨eS, heS_sm⟩ : U_sm.toScheme)) :=
      isIrreducible_irreducibleComponent.image U_sm.ι U_sm.ι.continuous.continuousOn
    exact isIrreducible_iff_irreducibleSpace.mp
      ⟨⟨eS, heS_V'⟩, hirr.isPreirreducible.open_subset V'.isOpen hsub⟩
  have : IsIntegral S'.left := by
    have : IsLocallyNoetherian S'.left := LocallyOfFiniteType.isLocallyNoetherian S'.hom
    have := isRegularLocalRing_stalk_of_smooth S'.hom
    exact isIntegral_of_connected_of_isRegularLocalRing_stalk S'.left
  have : Smooth (H ⊗ S').hom := by
    rw [Over.tensorObj_hom]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : IsIntegral (H ⊗ S').left := by
    have : ConnectedSpace (H ⊗ S').left :=
      inferInstanceAs (ConnectedSpace (pullback H.hom S'.hom : Scheme.{0}))
    have : IsLocallyNoetherian (H ⊗ S').left := LocallyOfFiniteType.isLocallyNoetherian (H ⊗ S').hom
    have := isRegularLocalRing_stalk_of_smooth (H ⊗ S').hom
    exact isIntegral_of_connected_of_isRegularLocalRing_stalk (H ⊗ S').left
  let μ' : H ⊗ S' ⟶ G := (i ⊗ₘ j') ≫ μ[G]
  have : LocallyOfFiniteType μ'.left := by
    have : LocallyOfFiniteType (μ'.left ≫ G.hom) := by rw [Over.w μ']; infer_instance
    exact locallyOfFiniteType_of_comp μ'.left G.hom
  have : LocallyOfFinitePresentation μ'.left := inferInstance
  refine ⟨S', j', inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← Scheme.Hom.nonEtaleLocus_eq_empty_iff]
  have htop : (⟨μ'.left.nonEtaleLocusᶜ, μ'.left.isClosed_nonEtaleLocus.isOpen_compl⟩ :
      (H ⊗ S').left.Opens) = ⊤ := by
    have : JacobsonSpace (H ⊗ S').left := LocallyOfFiniteType.jacobsonSpace (H ⊗ S').hom
    refine opens_eq_of_closedPoints_iff fun z hz ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    show z ∉ μ'.left.nonEtaleLocus
    rw [Scheme.Hom.mem_nonEtaleLocus_iff, not_not]
    let p : 𝟙_ (Over (Spec (.of K))) ⟶ H ⊗ S' :=
      Over.homMk (pointOfClosedPoint (H ⊗ S').hom z hz) (pointOfClosedPoint_comp _ _ _)
    let h := p ≫ fst H S'; let s := p ≫ snd H S'
    let eIso : H ⊗ S' ≅ H ⊗ S' := mulLeftIso h⁻¹ ⊗ᵢ Iso.refl S'
    let e := eIso.hom.left
    let b := (mulLeftIso (h⁻¹ ≫ i)).hom.left
    have : IsIso e := ((Over.forget _).mapIso eIso).isIso_hom
    have : IsIso b := ((Over.forget _).mapIso (mulLeftIso (h⁻¹ ≫ i))).isIso_hom
    have hw : e ≫ μ'.left = μ'.left ≫ b := congrArg Over.Hom.left (mulLeftIso_action_eq i j' h⁻¹)
    rw [← μ'.left.exists_etale_iff_of_etale_square μ'.left e b hw z]
    have hpbV : IsPullback (𝟙 H ⊗ₘ jV).left (snd H S').left (snd H S₀).left V'.ι := by
      refine IsPullback.of_isLimit' ⟨by rw [← Over.comp_left, tensorHom_snd]; rfl⟩ <|
        PullbackCone.IsLimit.mk _
        (fun c ↦ pullback.lift (c.fst ≫ (fst H S₀).left) c.snd (by
          rw [Category.assoc, Over.w (fst H S₀), ← Over.w (snd H S₀), ← Category.assoc,
            c.condition]; rfl))
        (fun c ↦ pullback.hom_ext
          (by rw [Category.assoc, ← Over.fst_left, ← Over.comp_left, tensorHom_fst]; simp)
          (by rw [Category.assoc, ← Over.snd_left, ← Over.comp_left, tensorHom_snd]; simpa [jV] using c.condition.symm))
        (fun c ↦ by simp)
        (fun c m hm₁ hm₂ ↦ pullback.hom_ext
          (by rw [pullback.lift_fst, ← hm₁, Category.assoc, ← Over.fst_left, ← Over.comp_left,
            tensorHom_fst, Over.comp_left, Over.id_left, Category.comp_id])
          (by simpa using hm₂))
    have : IsOpenImmersion (𝟙 H ⊗ₘ jV).left := MorphismProperty.of_isPullback hpbV.flip inferInstance
    have hV_et : Etale (((𝟙 H ⊗ₘ jV).left ⁻¹ᵁ U_et).ι ≫ μ'.left) := by
      have hcomp : ((𝟙 H ⊗ₘ jV).left ⁻¹ᵁ U_et).ι ≫ μ'.left =
          ((𝟙 H ⊗ₘ jV).left ∣_ U_et) ≫ U_et.ι ≫ μS.left := by
        rw [morphismRestrict_ι_assoc]; congr 1
        rw [← Over.comp_left]
        exact congrArg Over.Hom.left (by
          dsimp only [μ', μS, j']; rw [← Category.assoc (𝟙 H ⊗ₘ jV), tensorHom_comp_tensorHom,
            Category.id_comp])
      rw [hcomp]; infer_instance
    refine ⟨(𝟙 H ⊗ₘ jV).left ⁻¹ᵁ U_et, ?_, hV_et⟩
    have hez : (𝟙 H ⊗ₘ jV).left (e z) = sec₀ (V'.ι (s.left ptK)) := by
      have hp : p.left ptK = z := pointOfClosedPoint_apply _ _ _ ptK
      have heq : (p ≫ eIso.hom ≫ (𝟙 H ⊗ₘ jV)) =
          (s ≫ jV) ≫ lift (toUnit S₀ ≫ η[H]) (𝟙 S₀) := by
        ext1
        · simp [eIso, mulLeftIso, h, MonObj.comp_mul, Category.comp_id, inv_mul_cancel, Hom.one_def]
        · simp [eIso, s]
      have hpt := congr($(congrArg Over.Hom.left heq) ptK)
      simpa only [Over.comp_left, Scheme.Hom.comp_apply, hp, sec₀, e, jV, Over.homMk_left] using hpt
    change (𝟙 H ⊗ₘ jV).left (e z) ∈ U_et
    rw [hez]; exact (hV'_le (s.left ptK).property).2
  ext x; simp only [Set.mem_empty_iff_false, iff_false]
  exact (show x ∈ (⟨μ'.left.nonEtaleLocusᶜ, _⟩ : (H ⊗ S').left.Opens) by rw [htop]; trivial)

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
