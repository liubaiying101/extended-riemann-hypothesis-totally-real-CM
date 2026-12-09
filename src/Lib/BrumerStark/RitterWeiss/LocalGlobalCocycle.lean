module

public import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer

/-!
# Cocycle Corestriction and Pushforward Helpers for Local–Global Compatibility

Helper module for `Lib.BrumerStark.RitterWeiss.LocalGlobalCompat` containing the explicit
2-cocycle lemmas (`cor2_map2_eq_zero`, `cor2_map2_single`, `exists_pushed_idele_cocycle`) shared
by the finite-place and infinite-place compatibility proofs.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory
open scoped NumberField AdicCompletionExtension AdeleGaloisAction Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

theorem unitsRepH2Equiv_zero (K : Type) [Field K] : (unitsRepH2Equiv K) 0 = 0 := by
  have h1 : (unitsRepH2Equiv K) (0 + 0) = (unitsRepH2Equiv K) 0 := by
    congr 1; exact zero_add (0 : ContCohomology.H2 (AbsoluteGaloisGroup K) (UnitsCoeff K))
  exact add_left_cancel (a := (unitsRepH2Equiv K) 0)
    (by rw [← (unitsRepH2Equiv K).map_add 0 0, h1, add_zero])

theorem cor2_map2_eq_zero {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [IsTopologicalGroup G] {H N : Type} [Group H]
    [TopologicalSpace H] [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction H N] [ContinuousSMul H N] {U : Subgroup G} [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) {M : Type} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M] (φ : H →ₜ* G)
    (f : M →+ N) (hf : Continuous f) (heq : ∀ h m, f (φ h • m) = h • f m)
    (c : ContCohomology.Z2 U M) (hz : ∀ s : G, ∀ q : U × U, f (s • c.1 q) = 0) :
    ContCohomology.cocyclesMap2 G M H N φ f hf heq
      (ContCohomology.cocyclesCor2 G M U Quotient.out Quotient.out_eq hU c) = 0 := by
  refine Subtype.ext (funext fun p ↦ ?_)
  rw [ContCohomology.cocyclesMap2_apply, ContCohomology.coe_cocyclesCor2,
    ContCohomology.cochainsCor2_apply, map_sum]
  exact Finset.sum_eq_zero fun u _ ↦ hz (Quotient.out u) _

theorem cor2_map2_single {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [IsTopologicalGroup G] {H N : Type} [Group H]
    [TopologicalSpace H] [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction H N] [ContinuousSMul H N] {U : Subgroup G} [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) {M : Type} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M] (φ : H →ₜ* G)
    (f : M →+ N) (hf : Continuous f) (heq : ∀ h m, f (φ h • m) = h • f m)
    (hmem : ∀ h, φ h ∈ U) (t : G ⧸ U → G) (ht : ∀ u, (t u : G ⧸ U) = u)
    (ht1 : t (QuotientGroup.mk 1) = 1) (c : ContCohomology.Z2 U M) (p : H × H)
    (hz : ∀ u : G ⧸ U, u ≠ QuotientGroup.mk 1 → ∀ q : U × U, f (t u • c.1 q) = 0) :
    (ContCohomology.cocyclesMap2 G M H N φ f hf heq
      (ContCohomology.cocyclesCor2 G M U t ht hU c)).1 p =
      f (c.1 (⟨φ p.1, hmem p.1⟩, ⟨φ p.2, hmem p.2⟩)) := by
  classical
  let : Fintype (G ⧸ U) := Subgroup.fintypeQuotientOfFiniteIndex
  let q1 : G ⧸ U := QuotientGroup.mk 1
  rw [ContCohomology.cocyclesMap2_apply, ContCohomology.coe_cocyclesCor2,
    ContCohomology.cochainsCor2_apply, map_sum, Finset.sum_eq_single q1]
  · have hsm (g : G) (hg : g ∈ U) : g⁻¹ • q1 = q1 := by
      change QuotientGroup.mk (g⁻¹ * 1) = QuotientGroup.mk 1
      rw [mul_one, QuotientGroup.eq]; simpa using hg
    have hl1 : TauCeti.lWord U t q1 (φ p.1) = φ p.1 := by rw [TauCeti.lWord_def, hsm _ (hmem p.1), ht1]; simp
    have hl2 : TauCeti.lWord U t ((φ p.1)⁻¹ • q1) (φ p.2) = φ p.2 := by
      rw [hsm _ (hmem p.1), TauCeti.lWord_def, hsm _ (hmem p.2), ht1]; simp
    rw [ht1, one_smul]
    exact congrArg (fun q ↦ f (c.1 q)) (Prod.ext (Subtype.ext hl1) (Subtype.ext hl2))
  · intro u _ hu; exact hz u hu _
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem exists_pushed_idele_cocycle {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [IsGalois F H] (D : Subgroup (H ≃ₐ[F] H))
    {Kv Lw : Type} [Field Kv] [Field Lw] [Algebra Kv Lw] [FiniteDimensional Kv Lw] [IsGalois Kv Lw]
    (decomp : D →* Gal(Lw/Kv)) (hbij : Function.Bijective decomp)
    (u_map : Rep.res decomp (Rep.ofMulDistribMulAction Gal(Lw/Kv) Lwˣ) ⟶ Rep.res D.subtype (idelesRep F H))
    (u_loc : groupCohomology ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup Kv Lw)).rep
      (unitsFormation Kv)) 2) :
    ∃ (c_loc : groupCohomology.cocycles₂ ((NormalLayer.ofOpenNormal
        (fixingOpenNormalSubgroup Kv Lw)).rep (unitsFormation Kv)))
      (c : groupCohomology.cocycles₂ (((NormalLayer.ofOpenNormal
        (fixingOpenNormalSubgroup F H)).subgroupLayer (D.comap (layerGalEquiv
        (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom)).rep (ideleFormation F))),
      u_loc = groupCohomology.H2π _ c_loc ∧
      ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).subgroupLayer
        (D.comap (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom)).degree =
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup Kv Lw)).degree ∧
      (globalIdeleSubgroupIso F H D 2).inv (groupCohomology.map (MonoidHom.id D) u_map 2
        (groupCohomology.map decomp (𝟙 _) 2 (layerCohomologyEquiv
          (IsSepClosed.lift : Lw →ₐ[Kv] SeparableClosure Kv) 2 u_loc))) =
        groupCohomology.H2π _ c ∧
      ∀ (q₁ q₂ : ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).subgroupLayer
          (D.comap (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom)).Gal),
        let ι_loc : Lw →ₐ[Kv] SeparableClosure Kv := IsSepClosed.lift
        let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
        let _ : NumberField ι.fieldRange := fieldRangeNumberField ι
        let eS : ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).subgroupLayer
          (D.comap (layerGalEquiv (K := F) (L := H) ι).toMonoidHom)).Gal ≃* D :=
            ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).subgroupGalEquiv
              (D.comap (layerGalEquiv (K := F) (L := H) ι).toMonoidHom)).trans
              (subgroupComapEquiv (layerGalEquiv (K := F) (L := H) ι) D)
        let f_tot : ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).subgroupLayer
          (D.comap (layerGalEquiv (K := F) (L := H) ι).toMonoidHom)).Gal →*
          (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup Kv Lw)).Gal :=
            ((layerGalEquiv (K := Kv) (L := Lw) ι_loc).symm : Gal(Lw/Kv) →*
              (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup Kv Lw)).Gal).comp
                (decomp.comp eS.toMonoidHom)
        (ideleCoeffEquivIdeleFormation F).symm ↑(c (q₁, q₂)) =
          ideleCoeffOfIntermediateField F ι.fieldRange (.ofMul (Units.map
            (GlobalNumberFields.adeleEquiv H ι.fieldRange ι.equivFieldRange.toRingEquiv).toMonoidHom
            (Additive.toMul (u_map.hom ((layerCoefficientHom ι_loc).hom
              (c_loc (f_tot q₁, f_tot q₂))))))) := by
  let ι_loc : Lw →ₐ[Kv] SeparableClosure Kv := IsSepClosed.lift
  let L_loc := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup Kv Lw)
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)
  let S' := D.comap (layerGalEquiv ι).toMonoidHom
  let L' := L.subgroupLayer S'; let R := L.subgroupRestriction S'
  let eS : L'.Gal ≃* D := (L.subgroupGalEquiv S').trans
    (subgroupComapEquiv (layerGalEquiv (K := F) (L := H) ι) D)
  obtain ⟨c_loc, hc_loc⟩ : ∃ c : groupCohomology.cocycles₂ (L_loc.rep (unitsFormation Kv)),
      u_loc = groupCohomology.H2π _ c := groupCohomology.H2_induction_on u_loc fun c ↦ ⟨c, rfl⟩
  let f_tot : L'.Gal →* L_loc.Gal := ((layerGalEquiv (K := Kv) (L := Lw) ι_loc).symm :
    Gal(Lw/Kv) →* L_loc.Gal).comp (decomp.comp eS.toMonoidHom)
  let φ_tot_lin : (L_loc.rep (unitsFormation Kv)).V →ₗ[ℤ] (L'.rep (ideleFormation F)).V :=
    (R.repIso (ideleFormation F)).inv.hom.toLinearMap.comp ((globalLayerIdeleEquiv F H).symm.toLinearMap.comp
      (u_map.hom.toLinearMap.comp (layerCoefficientHom ι_loc).hom.toLinearMap))
  let φ_tot : Rep.res f_tot (L_loc.rep (unitsFormation Kv)) ⟶ L'.rep (ideleFormation F) :=
    Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ φ_tot_lin fun γ x ↦ by
      have h1 := Rep.hom_comm_apply (layerCoefficientHom ι_loc) (decomp (eS γ)) x
      have h2 := Rep.hom_comm_apply u_map (eS γ) ((layerCoefficientHom ι_loc).hom x)
      have h3 := LinearMap.congr_fun (globalLayerIdeleEquiv_ρ F H (R.galHom γ))
        ((globalLayerIdeleEquiv F H).symm (u_map.hom ((layerCoefficientHom ι_loc).hom x)))
      have hgal : layerGalEquiv ι (R.galHom γ) = (eS γ : H ≃ₐ[F] H) := by
        rw [L.galHom_subgroupRestriction S']; rfl
      have h4 : (R.repIso (ideleFormation F)).inv.hom (((L.rep (ideleFormation F)).ρ (R.galHom γ))
            ((globalLayerIdeleEquiv F H).symm (u_map.hom ((layerCoefficientHom ι_loc).hom x)))) =
          ((L'.rep (ideleFormation F)).ρ γ) ((R.repIso (ideleFormation F)).inv.hom
            ((globalLayerIdeleEquiv F H).symm (u_map.hom ((layerCoefficientHom ι_loc).hom x)))) :=
        Rep.hom_comm_apply (R.repIso (ideleFormation F)).inv γ
          ((globalLayerIdeleEquiv F H).symm (u_map.hom ((layerCoefficientHom ι_loc).hom x)))
      change (R.repIso (ideleFormation F)).inv.hom ((globalLayerIdeleEquiv F H).symm
          (u_map.hom ((layerCoefficientHom ι_loc).hom (((Rep.res (layerGalEquiv ι_loc).symm
            (L_loc.rep (unitsFormation Kv))).ρ (decomp (eS γ))) x)))) =
        ((L'.rep (ideleFormation F)).ρ γ) ((R.repIso (ideleFormation F)).inv.hom
          ((globalLayerIdeleEquiv F H).symm (u_map.hom ((layerCoefficientHom ι_loc).hom x))))
      rw [h1]; erw [h2]
      have hinv := congrArg (globalLayerIdeleEquiv F H).symm h3
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hinv
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, hgal] at hinv
      exact (congrArg (R.repIso (ideleFormation F)).inv.hom hinv.symm).trans h4
  let c := groupCohomology.mapCocycles₂ f_tot φ_tot c_loc
  refine ⟨c_loc, c, hc_loc, ?_, ?_, ?_⟩
  · rw [NormalLayer.degree_subgroupLayer, Nat.card_congr
      (subgroupComapEquiv (layerGalEquiv (K := F) (L := H) ι) D).toEquiv,
      Nat.card_congr (MulEquiv.ofBijective decomp hbij).toEquiv,
      Nat.card_congr (layerGalEquiv (K := Kv) (L := Lw) ι_loc).symm.toEquiv,
      ← L_loc.degree_eq_natCard_gal]
  · have hy0 : (globalIdeleSubgroupIso F H D 2).hom (groupCohomology.map f_tot φ_tot 2
        (groupCohomology.H2π _ c_loc)) =
        groupCohomology.map (MonoidHom.id D) u_map 2
          (groupCohomology.map decomp (𝟙 _) 2 (layerCohomologyEquiv ι_loc 2 u_loc)) := by
      dsimp only [globalIdeleSubgroupIso, globalSubgroupIso]
      rw [groupCohomology.mapIso_hom, ← ModuleCat.comp_apply, ← groupCohomology.map_comp,
        hc_loc, layerCohomologyEquiv_apply]
      conv_rhs =>
        rw [← ModuleCat.comp_apply, ← groupCohomology.map_comp,
          ← ModuleCat.comp_apply, ← groupCohomology.map_comp]
      refine ConcreteCategory.congr_hom (groupCohomology.map_congr
        (MonoidHom.ext fun d ↦ by
          change (layerGalEquiv (K := Kv) (L := Lw) ι_loc).symm (decomp (eS (eS.symm d))) = _
          rw [eS.apply_symm_apply]; rfl)
        (by
          ext x
          change (globalLayerIdeleEquiv F H) (((R.repIso (ideleFormation F)).inv ≫
              (R.repIso (ideleFormation F)).hom).hom ((globalLayerIdeleEquiv F H).symm
                (u_map.hom ((layerCoefficientHom ι_loc).hom x)))) =
            u_map.hom ((layerCoefficientHom ι_loc).hom x)
          rw [(R.repIso (ideleFormation F)).inv_hom_id]
          exact LinearEquiv.apply_symm_apply _ _) 2) _
    have hy1 := congrArg (globalIdeleSubgroupIso F H D 2).inv hy0
    rw [Iso.hom_inv_id_apply] at hy1
    rw [← hy1, ← ModuleCat.comp_apply, groupCohomology.H2π_comp_map]; rfl
  · intro q₁ q₂; let := fieldRangeNumberField ι
    let hE := fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι
    change (ideleCoeffEquivIdeleFormation F).symm ↑((R.repIso (ideleFormation F)).inv.hom
        ((globalLayerIdeleEquiv F H).symm (u_map.hom ((layerCoefficientHom ι_loc).hom
          (c_loc.1 (f_tot q₁, f_tot q₂)))))) = _
    rw [LayerRestriction.repIso_inv_apply_coe]
    have hae : (GlobalNumberFields.adeleEquiv ι.fieldRange H ι.equivFieldRange.symm).symm =
        GlobalNumberFields.adeleEquiv H ι.fieldRange ι.equivFieldRange.toRingEquiv := by
      rw [GlobalNumberFields.adeleEquiv_symm]; rfl
    change (ideleCoeffEquivIdeleFormation F).symm ↑((ideleLevelEquiv hE) (.ofMul (Units.map
        (GlobalNumberFields.adeleEquiv ι.fieldRange H ι.equivFieldRange.symm).symm.toMonoidHom
        (Additive.toMul (u_map.hom ((layerCoefficientHom ι_loc).hom (c_loc (f_tot q₁, f_tot q₂)))))))) = _
    rw [ideleLevelEquiv_apply_coe, AddEquiv.symm_apply_apply, hae]

theorem infiniteCompletionMap_comp_apply {F K L : Type} [Field F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] (v : InfinitePlace F)
    (u₁ : InfinitePlace K) (u₂ : InfinitePlace L) [u₁.LiesOver v] [u₂.LiesOver v]
    [u₂.LiesOver u₁] (a : v.Completion) :
    (AbsoluteValue.Completion.map u₁.val u₂.val) (algebraMap v.Completion u₁.Completion a) =
      algebraMap v.Completion u₂.Completion a := by
  have h : ((AbsoluteValue.Completion.map u₁.val u₂.val).comp
      (AbsoluteValue.Completion.map v.val u₁.val) : v.Completion → u₂.Completion) =
      AbsoluteValue.Completion.map v.val u₂.val :=
    (AbsoluteValue.Completion.denseRange_coe v.val).equalizer
      ((AbsoluteValue.Completion.continuous_map u₁.val u₂.val).comp
        (AbsoluteValue.Completion.continuous_map v.val u₁.val))
      (AbsoluteValue.Completion.continuous_map v.val u₂.val) (funext fun x ↦ by
        change AbsoluteValue.Completion.map u₁.val u₂.val (AbsoluteValue.Completion.map v.val u₁.val ↑x) =
          AbsoluteValue.Completion.map v.val u₂.val ↑x
        rw [AbsoluteValue.Completion.map_coe, AbsoluteValue.Completion.map_coe,
          AbsoluteValue.Completion.map_coe]
        congr 1; exact (WithAbs.equiv u₂.val).injective (by
          simpa using (IsScalarTower.algebraMap_apply F K L (WithAbs.equiv v.val x)).symm))
  rw [AbsoluteValue.Completion.algebraMap_eq_of_liesOver,
    AbsoluteValue.Completion.algebraMap_eq_of_liesOver]
  exact congrFun h a

theorem exists_algHom_infiniteCompletion_eq {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] (u : InfinitePlace F)
    (φ : L →ₐ[F] SeparableClosure u.Completion) :
    ∃ (w₁ : InfinitePlace L) (_ : w₁.LiesOver u)
      (φ' : w₁.Completion →ₐ[u.Completion] SeparableClosure u.Completion),
      ∀ x : L, φ x = φ' (algebraMap L w₁.Completion x) := by
  classical
  let : Fintype { w : InfinitePlace L // w.LiesOver u } := Fintype.ofFinite _
  let Φ : TensorProduct F u.Completion L →ₐ[u.Completion] SeparableClosure u.Completion :=
    Algebra.TensorProduct.lift (Algebra.ofId u.Completion _) φ fun _ _ ↦ mul_comm _ _
  let Ψ : ((w : { w : InfinitePlace L // w.LiesOver u }) → w.1.Completion) →ₐ[u.Completion]
      SeparableClosure u.Completion :=
    Φ.comp (GlobalNumberFields.infiniteSemilocalEquiv L u).symm.toAlgHom
  let e : { w : InfinitePlace L // w.LiesOver u } →
      ((w : { w : InfinitePlace L // w.LiesOver u }) → w.1.Completion) := fun w ↦ Pi.single w 1
  have hsum : ∑ w, Ψ (e w) = 1 := by
    rw [← map_sum, ← map_one Ψ]; congr 1; ext w'; simp [e, Finset.sum_apply]
  obtain ⟨w₁, hw1_ne⟩ : ∃ w₁, Ψ (e w₁) ≠ 0 := by
    by_contra h; simp only [not_exists, not_not] at h; simp [h] at hsum
  have hw1 : Ψ (e w₁) = 1 := mul_right_cancel₀ hw1_ne <| by
    rw [← map_mul, show e w₁ * e w₁ = e w₁ from by
      ext v; by_cases hv : v = w₁; { subst hv; simp [e] }; { simp [e, hv] }, one_mul]
  let φ' : w₁.1.Completion →ₐ[u.Completion] SeparableClosure u.Completion :=
    { toFun := fun x ↦ Ψ (Pi.single w₁ x)
      map_one' := hw1
      map_mul' := fun x y ↦ (congrArg Ψ (by
        ext v; by_cases hv : v = w₁; { subst hv; simp }; { simp [hv] })).trans (map_mul Ψ _ _)
      map_zero' := by simp
      map_add' := fun x y ↦ (congrArg Ψ (Pi.single_add _ _ _)).trans (map_add Ψ _ _)
      commutes' := fun r ↦ (congrArg Ψ (by
        ext v; by_cases hv : v = w₁; { subst hv; simp [e] }; { simp [e, hv] } :
        Pi.single w₁ (algebraMap u.Completion w₁.1.Completion r) =
          algebraMap u.Completion ((w : { w : InfinitePlace L // w.LiesOver u }) →
            w.1.Completion) r * e w₁)).trans (by rw [map_mul, AlgHom.commutes, hw1, mul_one]) }
  refine ⟨w₁.1, w₁.2, φ', fun x ↦ ?_⟩
  have hx : (1 ⊗ₜ[F] x : TensorProduct F u.Completion L) = (GlobalNumberFields.infiniteSemilocalEquiv L u).symm
      (fun w : { w : InfinitePlace L // w.LiesOver u } ↦ algebraMap L w.1.Completion x) := by
    rw [← GlobalNumberFields.infiniteAdeleSemilocalHom_algebraMap (L := L) (v := u) x,
      ← (GlobalNumberFields.infiniteSemilocalEquiv L u).symm_apply_apply
        (GlobalNumberFields.infiniteAdeleSemilocalHom L u _),
      GlobalNumberFields.infiniteSemilocalEquiv_infiniteAdeleSemilocalHom]; rfl
  have hp : Pi.single w₁ (algebraMap L w₁.1.Completion x) =
      (fun w : { w : InfinitePlace L // w.LiesOver u } ↦ algebraMap L w.1.Completion x) * e w₁ := by
    ext v; by_cases hv : v = w₁; { subst hv; simp [e] }; { simp [e, hv] }
  change φ x = Ψ (Pi.single w₁ (algebraMap L w₁.1.Completion x))
  rw [hp, map_mul, hw1, mul_one]
  change φ x = Φ ((GlobalNumberFields.infiniteSemilocalEquiv L u).symm _)
  rw [← hx]
  exact ((Algebra.TensorProduct.lift_tmul (Algebra.ofId u.Completion _) φ _ 1 x).trans
    (by simp)).symm

end Lib.BrumerStark.RitterWeiss
