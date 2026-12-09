module

public import Lib.HilbertModularForms.Silliman.IsotypicSheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Silliman.ConstTerm.CodimTwoReflexiveCoherence
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Restriction.FiniteType

/-!
# Normal-Scheme Codimension-`≥ 2` Reflexive Coherence and Functorial Pullback Actions

Upgrades `CodimTwoReflexiveCoherence` from integral schemes to arbitrary (possibly disconnected)
locally Noetherian normal schemes `Y'` (such as the finite disjoint union `L.Y'`):
1. `exists_away_isDomain_of_atPrime_isDomain` & `exists_isAffineOpen_isIntegral_of_isNormalScheme`:
   every point of a locally Noetherian normal scheme has an integral affine open neighborhood.
2. `isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible_normal`:
   on any locally Noetherian normal scheme `Y'` with a dense open `U'` whose complement has
   codimension `≥ 2`, `U'.ι_* ℱ` is quasi-coherent and finite-type for any invertible sheaf `ℱ`.
3. `pullbackAction` & `sheafEquivariant_pullback_map`: functorial group action on
   `(Scheme.Modules.pullback f).obj ℳ` preserving `IsQuasicoherent` and `IsFiniteType`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry Lib.HilbertModularForms.Silliman

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section NormalIntegralOpens

/-- In a Noetherian reduced ring `R`, if `Localization.AtPrime p` is an integral domain then there
exists `f ∉ p` such that `Localization.Away f` is an integral domain. -/
theorem exists_away_isDomain_of_atPrime_isDomain {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsReduced R] (p : Ideal R) [p.IsPrime] [IsDomain (Localization.AtPrime p)] :
    ∃ f : R, f ∉ p ∧ IsDomain (Localization.Away f) := by
  classical
  let 𝔮 : Ideal R := RingHom.ker (algebraMap R (Localization.AtPrime p))
  have h𝔮_prime : 𝔮.IsPrime := Ideal.comap_isPrime (algebraMap R (Localization.AtPrime p)) ⊥
  have h𝔮_le : ∀ q : Ideal R, q.IsPrime → q ≤ p → 𝔮 ≤ q := by
    intro q hq hqp a ha
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.primeCompl] at ha
    obtain ⟨s, hs⟩ := ha
    exact (hq.mem_or_mem (hs ▸ q.zero_mem)).resolve_left fun hsq ↦ s.2 (hqp hsq)
  have h𝔮_le_p : 𝔮 ≤ p := h𝔮_le p inferInstance le_rfl
  have h𝔮_min : 𝔮 ∈ minimalPrimes R := by
    refine ⟨⟨h𝔮_prime, bot_le⟩, fun q ⟨hq, _⟩ hq𝔮 ↦ h𝔮_le q hq (hq𝔮.trans h𝔮_le_p)⟩
  let S : Finset (Ideal R) := (minimalPrimes.finite_of_isNoetherianRing R).toFinset.erase 𝔮
  have hnot_le : ∀ q ∈ S, ¬ q ≤ p := by
    intro q hq hqp
    have hq_min : q ∈ minimalPrimes R :=
      (minimalPrimes.finite_of_isNoetherianRing R).mem_toFinset.mp (Finset.mem_of_mem_erase hq)
    have hle : 𝔮 ≤ q := h𝔮_le q hq_min.1.1 hqp
    have heq : 𝔮 = q := le_antisymm hle (hq_min.2 ⟨h𝔮_prime, bot_le⟩ hle)
    exact (Finset.mem_erase.mp hq).1 heq.symm
  have hex : ∀ q : S, ∃ g : R, g ∈ q.1 ∧ g ∉ p := fun q ↦ Set.not_subset.mp (hnot_le q.1 q.2)
  choose g hg_mem hg_not using hex
  let f : R := ∏ q : S, g q
  have hf_not_p : f ∉ p := by
    intro hfp
    obtain ⟨q, -, hgp⟩ := (Ideal.IsPrime.prod_mem_iff (p := p)).mp hfp
    exact hg_not q hgp
  have hf_mem_S : ∀ q ∈ S, f ∈ q := fun q hq ↦ by
    have hprod : f = g ⟨q, hq⟩ * ∏ q' ∈ Finset.univ.erase ⟨q, hq⟩, g q' :=
      (Finset.mul_prod_erase Finset.univ g (Finset.mem_univ ⟨q, hq⟩)).symm
    rw [hprod]
    exact q.mul_mem_right _ (hg_mem ⟨q, hq⟩)
  have hf_kill : ∀ a ∈ 𝔮, f * a = 0 := by
    intro a ha
    have hnil : f * a ∈ nilradical R := by
      rw [nilradical, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
      intro q hq
      by_cases hq𝔮 : q = 𝔮
      · subst hq𝔮; exact 𝔮.mul_mem_left f ha
      · have hqS : q ∈ S := Finset.mem_erase.mpr
          ⟨hq𝔮, (minimalPrimes.finite_of_isNoetherianRing R).mem_toFinset.mpr hq⟩
        exact q.mul_mem_right a (hf_mem_S q hqS)
    exact IsReduced.eq_zero _ hnil
  have h𝔮_iff : ∀ a : R, algebraMap R (Localization.Away f) a = 0 ↔ a ∈ 𝔮 := by
    intro a
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers f)]
    refine ⟨?_, fun ha ↦ ⟨⟨f, 1, pow_one f⟩, hf_kill a ha⟩⟩
    rintro ⟨⟨_, n, rfl⟩, hfa⟩
    have hmem : f ^ n * a ∈ 𝔮 := hfa ▸ 𝔮.zero_mem
    refine (h𝔮_prime.mem_or_mem hmem).resolve_left fun hfn ↦ ?_
    exact hf_not_p (h𝔮_le_p (h𝔮_prime.mem_of_pow_mem n hfn))
  have : Nontrivial (Localization.Away f) := by
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    have h1 : algebraMap R (Localization.Away f) 1 = 0 := by rw [map_one, ← h01]
    exact h𝔮_prime.ne_top ((Ideal.eq_top_iff_one _).mpr ((h𝔮_iff 1).mp h1))
  have : NoZeroDivisors (Localization.Away f) := by
    refine ⟨fun {x y} hxy ↦ ?_⟩
    obtain ⟨⟨a, sa⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) x
    obtain ⟨⟨b, sb⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) y
    have hab : algebraMap R (Localization.Away f) (a * b) = 0 := by
      rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hxy
      obtain ⟨t, ht⟩ := hxy
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers f)]
      exact ⟨t, ht⟩
    rcases h𝔮_prime.mem_or_mem ((h𝔮_iff (a * b)).mp hab) with ha | hb
    · left
      rw [IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨f, 1, pow_one f⟩, hf_kill a ha⟩
    · right
      rw [IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨f, 1, pow_one f⟩, hf_kill b hb⟩
  exact ⟨f, hf_not_p, IsDomain.mk⟩

/-- Every point of a locally Noetherian normal scheme admits an integral affine open neighborhood. -/
theorem exists_isAffineOpen_isIntegral_of_isNormalScheme (Y : Scheme.{0})
    [IsLocallyNoetherian Y] [IsNormalScheme Y] (x : Y) :
    ∃ V : Y.Opens, x ∈ V ∧ IsAffineOpen V ∧ AlgebraicGeometry.IsIntegral V.toScheme := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : IsNoetherianRing Γ(Y, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have hnorm_W : IsNormalScheme (Spec Γ(Y, W)) :=
    (isNormalScheme_iff_forall_affineOpens.mp inferInstance) ⟨W, hW⟩
  have : IsReduced Y := inferInstance
  have : _root_.IsReduced Γ(Y, W) := inferInstance
  let p : PrimeSpectrum Γ(Y, W) := hW.primeIdealOf ⟨x, hxW⟩
  have hp_dom : IsDomain (Localization.AtPrime p.asIdeal) :=
    ((isNormalScheme_Spec_iff_forall_localization Γ(Y, W)).mp hnorm_W p.asIdeal).1
  obtain ⟨f, hfp, hdom_away⟩ := exists_away_isDomain_of_atPrime_isDomain p.asIdeal
  let V : Y.Opens := Y.basicOpen f
  have hV_aff : IsAffineOpen V := hW.basicOpen f
  have hxV : x ∈ V := by
    have hp_mem : p ∈ PrimeSpectrum.basicOpen f := hfp
    have h1 := hW.fromSpec_preimage_basicOpen f
    have hfx : hW.fromSpec p = x := hW.fromSpec_primeIdealOf ⟨x, hxW⟩
    rw [← hfx]
    exact (SetLike.ext_iff.mp h1 p).mpr hp_mem
  have : IsLocalization.Away f Γ(Y, V) := hW.isLocalization_basicOpen f
  let eAw : Localization.Away f ≃+* Γ(Y, V) :=
    (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) Γ(Y, V)).toRingEquiv
  have : IsDomain Γ(Y, V) := eAw.symm.toMulEquiv.isDomain _
  have : IsAffine V.toScheme := hV_aff
  have : IrreducibleSpace (Spec Γ(Y, V)) := PrimeSpectrum.irreducibleSpace
  have : IrreducibleSpace V.toScheme :=
    (Scheme.Hom.homeomorph hV_aff.isoSpec.hom).symm.surjective.irreducibleSpace
      (Scheme.Hom.homeomorph hV_aff.isoSpec.hom).symm.continuous
  have : IsReduced V.toScheme := isReduced_of_isOpenImmersion V.ι
  exact ⟨V, hxV, hV_aff, isIntegral_of_irreducibleSpace_of_isReduced V.toScheme⟩

/-- On any locally Noetherian normal scheme `Y` (not necessarily integral/connected) with a dense
open `U` whose complement has codimension `≥ 2`, `U.ι_* ℱ` is quasi-coherent and finite-type for
every invertible sheaf `ℱ` on `U`. -/
theorem isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible_normal
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (U : Y.Opens) (hU_dense : Dense (U : Set Y))
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x)
    (ℱ : InvertibleSheaf U.toScheme) :
    ((pushforward U.ι).obj ℱ.obj).IsQuasicoherent ∧
      ((pushforward U.ι).obj ℱ.obj).IsFiniteType := by
  have hqc_U : QuasiCompact U.ι := by
    refine ⟨fun V hV_open hV_comp ↦ ?_⟩
    have hexW : ∀ x : V, ∃ W : Y.Opens, IsAffineOpen W ∧ x.1 ∈ W ∧ (W : Set Y) ⊆ V := fun x ↦ by
      obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open x.2 hV_open
      exact ⟨W, hW, hxW, hWV⟩
    choose W hW_aff hxW hWV using hexW
    obtain ⟨S, hS⟩ := hV_comp.elim_finite_subcover (fun x : V ↦ (W x : Set Y))
      (fun x ↦ (W x).isOpen) fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
    have hpre_eq : U.ι.base ⁻¹' V = ⋃ x ∈ S, U.ι.base ⁻¹' (W x : Set Y) := by
      apply Set.Subset.antisymm
      · intro u hu
        obtain ⟨x, hxS, hux⟩ := Set.mem_iUnion₂.mp (hS hu)
        exact Set.mem_iUnion₂.mpr ⟨x, hxS, hux⟩
      · refine Set.iUnion₂_subset fun x _ u hu ↦ hWV x hu
    rw [hpre_eq]
    refine S.isCompact_biUnion fun x _ ↦ ?_
    have : IsAffine (W x).toScheme := hW_aff x
    have : IsLocallyNoetherian (W x).toScheme := isLocallyNoetherian_of_isOpenImmersion (W x).ι
    have : IsNoetherian (W x).toScheme := ⟨⟩
    have : TopologicalSpace.NoetherianSpace (W x).toScheme := IsNoetherian.noetherianSpace
    let U_W : (W x).toScheme.Opens := (W x).ι ⁻¹ᵁ U
    have hcomp : IsCompact (U_W : Set (W x).toScheme) :=
      isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (U_W : Set (W x).toScheme))
    have himg : U.ι.base '' (U.ι.base ⁻¹' (W x : Set Y)) = (W x).ι.base '' (U_W : Set (W x).toScheme) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, SetLike.mem_coe, U_W, Scheme.Hom.mem_preimage]
      exact ⟨fun ⟨u, huW, huy⟩ ↦ ⟨⟨y, huy ▸ huW⟩, huy ▸ u.2, rfl⟩,
        fun ⟨w, hwU, hwy⟩ ↦ ⟨⟨y, hwy ▸ hwU⟩, hwy ▸ w.2, rfl⟩⟩
    exact U.ι.isOpenEmbedding.isInducing.isCompact_iff.mpr (himg ▸ hcomp.image (W x).ι.continuous)
  have : QuasiSeparated U.ι := inferInstance
  have hqcoh : ((pushforward U.ι).obj ℱ.obj).IsQuasicoherent :=
    isQuasicoherent_pushforward ℱ.obj U.ι
  refine ⟨hqcoh, ?_⟩
  choose V hxV hV_aff hV_int using exists_isAffineOpen_isIntegral_of_isNormalScheme Y
  have hcov : ⨆ x : Y, V x = ⊤ := eq_top_iff.mpr fun x _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x⟩
  refine isFiniteType_of_isFiniteType_restrict ((pushforward U.ι).obj ℱ.obj) V hcov fun x ↦ ?_
  let : IsLocallyNoetherian (V x).toScheme := isLocallyNoetherian_of_isOpenImmersion (V x).ι
  let : IsNormalScheme (V x).toScheme := IsNormalScheme.opens (V x)
  let : AlgebraicGeometry.IsIntegral (V x).toScheme := hV_int x
  let U_V : (V x).toScheme.Opens := (V x).ι ⁻¹ᵁ U
  have hU_V_ne : (U_V : Set (V x).toScheme).Nonempty := by
    obtain ⟨y, hyV, hyU⟩ := hU_dense.inter_open_nonempty (V x : Set Y) (V x).isOpen ⟨x, hxV x⟩
    exact ⟨⟨y, hyV⟩, hyU⟩
  have hcodim_V : ∀ z ∉ U_V, 2 ≤ Order.coheight z := fun z hz ↦ by
    rw [← coheight_eq_of_isOpenImmersion (V x).ι]
    exact hcodim ((V x).ι z) hz
  have hrest_ι : (U.ι ∣_ V x) ≫ (V x).ι = (U.ι ⁻¹ᵁ V x).ι ≫ U.ι :=
    AlgebraicGeometry.morphismRestrict_ι U.ι (V x)
  have hrange : Set.range (U.ι ∣_ V x) = Set.range U_V.ι := by
    ext z
    simp only [Set.mem_range, Scheme.Opens.range_ι]
    constructor
    · rintro ⟨u, rfl⟩
      change (V x).ι ((U.ι ∣_ V x) u) ∈ U
      rw [← Scheme.Hom.comp_apply, hrest_ι, Scheme.Hom.comp_apply]
      exact ((U.ι ⁻¹ᵁ V x).ι u).2
    · intro hzU
      have hzU' : (V x).ι z ∈ U := hzU
      let u : (U.ι ⁻¹ᵁ V x).toScheme := ⟨⟨(V x).ι z, hzU'⟩, z.2⟩
      refine ⟨u, (V x).ι.isOpenEmbedding.injective ?_⟩
      change (V x).ι ((U.ι ∣_ V x) u) = (V x).ι z
      rw [← Scheme.Hom.comp_apply, hrest_ι, Scheme.Hom.comp_apply]
      rfl
  let e_UV : (U.ι ⁻¹ᵁ V x).toScheme ≅ U_V.toScheme :=
    IsOpenImmersion.isoOfRangeEq (U.ι ∣_ V x) U_V.ι hrange
  have he_UV : e_UV.hom ≫ U_V.ι = U.ι ∣_ V x :=
    IsOpenImmersion.isoOfRangeEq_hom_fac (U.ι ∣_ V x) U_V.ι hrange
  let ℱ_V : InvertibleSheaf U_V.toScheme :=
    (InvertibleSheaf.pullback (e_UV.inv ≫ (U.ι ⁻¹ᵁ V x).ι)).obj ℱ
  have hft_V : ((pushforward U_V.ι).obj ℱ_V.obj).IsFiniteType :=
    (isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible U_V hU_V_ne hcodim_V ℱ_V).2
  have hiso_inv : ((pushforward e_UV.hom).obj (ℱ.obj.restrict (U.ι ⁻¹ᵁ V x).ι)) ≅ ℱ_V.obj :=
    (pushforwardIsoRestrictFunctor e_UV).app _ ≪≫
      (restrictFunctorComp e_UV.inv (U.ι ⁻¹ᵁ V x).ι).symm.app ℱ.obj ≪≫
      (restrictFunctorIsoPullback (e_UV.inv ≫ (U.ι ⁻¹ᵁ V x).ι)).app ℱ.obj
  have hiso_pf : ((pushforward U.ι).obj ℱ.obj).restrict (V x).ι ≅
      (pushforward U_V.ι).obj ℱ_V.obj :=
    (restrictPushforwardIso U.ι (V x)).app ℱ.obj ≪≫
      (pushforwardCongr he_UV.symm).app _ ≪≫
      (pushforwardComp e_UV.hom U_V.ι).symm.app _ ≪≫
      (pushforward U_V.ι).mapIso hiso_inv
  exact SheafOfModules.IsFiniteType.of_iso (R := (V x).toScheme.ringCatSheaf) hiso_pf.symm

end NormalIntegralOpens

section PullbackAction

/-- Functorial group action on `(Scheme.Modules.pullback f).obj ℳ` induced by `ρ : G →* End ℳ`. -/
def pullbackAction {X Y : Scheme.{0}} (f : X ⟶ Y) {G : Type*} [Monoid G]
    {ℳ : Y.Modules} (ρ : G →* CategoryTheory.End ℳ) :
    G →* CategoryTheory.End ((Scheme.Modules.pullback f).obj ℳ) where
  toFun g := End.of ((Scheme.Modules.pullback f).map (ρ g).asHom)
  map_one' := End.ext <| by
    change (Scheme.Modules.pullback f).map (ρ 1).asHom = 𝟙 _
    rw [map_one, End.one_asHom, CategoryTheory.Functor.map_id]
  map_mul' g₁ g₂ := End.ext <| by
    change (Scheme.Modules.pullback f).map (ρ (g₁ * g₂)).asHom =
      (Scheme.Modules.pullback f).map (ρ g₂).asHom ≫ (Scheme.Modules.pullback f).map (ρ g₁).asHom
    rw [map_mul, End.mul_asHom, CategoryTheory.Functor.map_comp]

theorem pullbackAction_asHom {X Y : Scheme.{0}} (f : X ⟶ Y) {G : Type*} [Monoid G]
    {ℳ : Y.Modules} (ρ : G →* CategoryTheory.End ℳ) (g : G) :
    (pullbackAction f ρ g).asHom = (Scheme.Modules.pullback f).map (ρ g).asHom := rfl

theorem sheafEquivariant_pullback_map {X Y : Scheme.{0}} (f : X ⟶ Y) {G : Type*} [Monoid G]
    {ℳ 𝒩 : Y.Modules} {ρM : G →* CategoryTheory.End ℳ} {ρN : G →* CategoryTheory.End 𝒩}
    {φ : ℳ ⟶ 𝒩} (hφ : SheafEquivariant ρM ρN φ) :
    SheafEquivariant (pullbackAction f ρM) (pullbackAction f ρN)
      ((Scheme.Modules.pullback f).map φ) := fun g ↦ by
  dsimp only [pullbackAction_asHom]
  rw [← Functor.map_comp, ← Functor.map_comp, hφ g]

end PullbackAction

end Lib.HilbertModularForms.Silliman.ConstTerm
