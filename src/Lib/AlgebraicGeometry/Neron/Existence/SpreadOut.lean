module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import TauCeti.AlgebraicGeometry.Neron.Model
public import TauCeti.RingTheory.StrictHenselization.Algebra
import Lib.AlgebraicGeometry.Neron.Existence.SpreadOutModel
import Lib.AlgebraicGeometry.Neron.Existence.SpreadOutNeighbourhood
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing

/-!
# Spreading Out Néron Models from `V^sh` to a Finite Étale Local DVR

For a Henselian DVR `V`, spreads out a Néron model over `V^sh` (together with a finite family of
`K`-group endomorphisms) to a finite étale local DVR `V'` extending `V`, preserving the Néron
mapping property over any strict henselization of `V'`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry IsLocalRing TauCeti.AlgebraicGeometry.Neron
open scoped MonObj Obj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

private lemma sqIso_naturality' {S₁ S₂ S₃ S₄ : Scheme.{u}} {a₁ : S₁ ⟶ S₂} {b₁ : S₂ ⟶ S₄}
    {a₂ : S₁ ⟶ S₃} {b₂ : S₃ ⟶ S₄} (h : a₁ ≫ b₁ = a₂ ≫ b₂) {W₁ W₂ : Over S₄} (f : W₁ ⟶ W₂) :
    (Over.pullback a₁).map ((Over.pullback b₁).map f) ≫ (sqIso h W₂).hom =
      (sqIso h W₁).hom ≫ (Over.pullback a₂).map ((Over.pullback b₂).map f) := by
  dsimp [sqIso]
  change (Over.pullback b₁ ⋙ Over.pullback a₁).map f ≫
      (Over.pullbackCompIsoOfEq h).hom.app W₂ ≫ (Over.pullbackCompIsoOfEq (rfl : a₂ ≫ b₂ = a₂ ≫ b₂)).inv.app W₂ =
    ((Over.pullbackCompIsoOfEq h).hom.app W₁ ≫ (Over.pullbackCompIsoOfEq (rfl : a₂ ≫ b₂ = a₂ ≫ b₂)).inv.app W₁) ≫
      (Over.pullback b₂ ⋙ Over.pullback a₂).map f
  rw [(Over.pullbackCompIsoOfEq h).hom.naturality_assoc,
    (Over.pullbackCompIsoOfEq (rfl : a₂ ≫ b₂ = a₂ ≫ b₂)).inv.naturality, Category.assoc]

private lemma exists_spreadOut_generic_dvr {V K B V' E' : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K] [CommRing B] [Algebra V B]
    [CommRing V'] [IsDomain V'] [Algebra V V'] [CommRing E'] [Algebra V' E'] [Algebra V E']
    [IsScalarTower V V' E'] [Algebra K E'] [IsScalarTower V K E']
    {π : V} (hπ : Irreducible π) (hπE' : IsUnit (algebraMap V E' π)) (φ_B : B →ₐ[V] V')
    (A_K : Over (Spec (.of K))) [GrpObj A_K]
    (model : Over (Spec (.of B))) [GrpObj model]
    (gen : (Over.pullback (Spec.algebraMap B (Localization.Away (algebraMap V B π)))).obj model ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (kToAway (K := K) B hπ)))).obj A_K)
    (hgen : IsMonHom gen.hom)
    {Idx : Type*} (φ : Idx → (A_K ⟶ A_K)) (f : Idx → (model ⟶ model)) (hf : ∀ r, IsMonHom (f r))
    (hfg : ∀ r, (Over.pullback (Spec.algebraMap B (Localization.Away (algebraMap V B π)))).map (f r) ≫ gen.hom =
      gen.hom ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (kToAway (K := K) B hπ)))).map (φ r)) :
    let s_B : Spec (.of V') ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom φ_B.toRingHom)
    let 𝒜 : Over (Spec (.of V')) := (Over.pullback s_B).obj model
    ∃ (e : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (Over.pullback (Spec.algebraMap K E')).obj A_K),
      IsMonHom e.hom ∧
      (∀ r, IsMonHom ((Over.pullback s_B).map (f r))) ∧
      (∀ r, (Over.pullback (Spec.algebraMap V' E')).map ((Over.pullback s_B).map (f r)) ≫ e.hom =
        e.hom ≫ (Over.pullback (Spec.algebraMap K E')).map (φ r)) := by
  intro s_B 𝒜
  have h_away_unit : IsUnit (((algebraMap V' E').comp φ_B.toRingHom) (algebraMap V B π)) := by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ_B.commutes,
      ← IsScalarTower.algebraMap_apply V V' E']
    exact hπE'
  let awayToE' : Localization.Away (algebraMap V B π) →+* E' :=
    IsLocalization.Away.lift (algebraMap V B π) h_away_unit
  have h_awayToE'_apply (b : B) :
      awayToE' (algebraMap B (Localization.Away (algebraMap V B π)) b) = algebraMap V' E' (φ_B b) :=
    IsLocalization.Away.lift_eq (algebraMap V B π) h_away_unit b
  let s_away : Spec (.of E') ⟶ Spec (.of (Localization.Away (algebraMap V B π))) :=
    Spec.map (CommRingCat.ofHom awayToE')
  have h_away_V' : s_away ≫ Spec.algebraMap B (Localization.Away (algebraMap V B π)) =
      Spec.algebraMap V' E' ≫ s_B := by
    dsimp only [s_away, s_B]; rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext b; exact h_awayToE'_apply b
  have h_away_K : s_away ≫ Spec.map (CommRingCat.ofHom (kToAway (K := K) B hπ)) = Spec.algebraMap K E' := by
    dsimp only [s_away]; rw [Spec.algebraMap, ← Spec.map_comp]; congr 1
    apply CommRingCat.hom_ext; apply IsLocalization.ringHom_ext (nonZeroDivisors V); ext v
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, kToAway,
      fractionRingLiftOfUnit_algebraMap]
    rw [IsScalarTower.algebraMap_apply V B _ v, h_awayToE'_apply, φ_B.commutes,
      ← IsScalarTower.algebraMap_apply V V' E', IsScalarTower.algebraMap_apply V K E']
  let e : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (Over.pullback (Spec.algebraMap K E')).obj A_K :=
    sqIso h_away_V'.symm model ≪≫ (Over.pullback s_away).mapIso gen ≪≫ (Over.pullbackCompIsoOfEq h_away_K).app A_K
  have he : IsMonHom e.hom :=
    isMonHom_comp' (isMonHom_sqIso h_away_V'.symm model)
      (isMonHom_comp' (isMonHom_overPullback_map s_away hgen)
        (isMonHom_pullbackCompIsoOfEq_hom h_away_K A_K))
  refine ⟨e, he, fun r ↦ isMonHom_overPullback_map s_B (hf r), fun r ↦ ?_⟩
  have hnat1 := sqIso_naturality' h_away_V'.symm (f r)
  have hnat2 : (Over.pullback s_away).map ((Over.pullback (Spec.map (CommRingCat.ofHom (kToAway (K := K) B hπ)))).map (φ r)) ≫
      (Over.pullbackCompIsoOfEq h_away_K).hom.app A_K =
      (Over.pullbackCompIsoOfEq h_away_K).hom.app A_K ≫ (Over.pullback (Spec.algebraMap K E')).map (φ r) :=
    (Over.pullbackCompIsoOfEq h_away_K).hom.naturality (φ r)
  change (Over.pullback (Spec.algebraMap V' E')).map ((Over.pullback s_B).map (f r)) ≫
      (sqIso h_away_V'.symm model).hom ≫ (Over.pullback s_away).map gen.hom ≫
        (Over.pullbackCompIsoOfEq h_away_K).hom.app A_K = _
  rw [← Category.assoc, hnat1, Category.assoc, ← Category.assoc ((Over.pullback s_away).map _),
    ← Functor.map_comp, hfg r, Functor.map_comp, Category.assoc, hnat2]
  rfl

private lemma neronMappingProperty_spreadOut_dvr {V Ω K_sh V' Ω' K'_sh : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field Ω] [IsAlgClosed Ω] [Algebra V Ω] [IsLocalHom (algebraMap V Ω)]
    [Field K_sh] [Algebra (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [IsFractionRing (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V'] [Algebra V V']
    [Field Ω'] [IsAlgClosed Ω'] [Algebra V' Ω'] [IsLocalHom (algebraMap V' Ω')]
    [Field K'_sh] [Algebra (TauCeti.StrictHenselization.algebra V' Ω') K'_sh]
    [IsFractionRing (TauCeti.StrictHenselization.algebra V' Ω') K'_sh]
    {B : TauCeti.StrictHenselization.Neighbourhood V Ω}
    (φ_B : B.obj.left →ₐ[V] V') (ψ : V' →ₐ[V] TauCeti.StrictHenselization.algebra V Ω)
    (hψ_loc : IsLocalHom ψ.toRingHom) (hψ_comp : ψ.comp φ_B = TauCeti.StrictHenselization.stage V Ω B)
    (e_sh : letI : Algebra V' Ω := (TauCeti.StrictHenselization.toTarget V Ω).toRingHom.comp ψ.toRingHom |>.toAlgebra
      letI : Algebra V' (TauCeti.StrictHenselization.algebra V Ω) := ψ.toRingHom.toAlgebra
      TauCeti.StrictHenselization.algebra V' Ω ≃ₐ[V'] TauCeti.StrictHenselization.algebra V Ω)
    (model : Over (Spec (.of B.obj.left)))
    (M_model : Over (Spec (.of (TauCeti.StrictHenselization.algebra V Ω))))
    (shIso : (Over.pullback (Spec.map (CommRingCat.ofHom (TauCeti.StrictHenselization.stage V Ω B).toRingHom))).obj model ≅ M_model)
    (hM : NeronMappingProperty (Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh) M_model) :
    NeronMappingProperty (Spec.algebraMap (TauCeti.StrictHenselization.algebra V' Ω') K'_sh)
      ((Over.pullback (Spec.algebraMap V' (TauCeti.StrictHenselization.algebra V' Ω'))).obj
        ((Over.pullback (Spec.map (CommRingCat.ofHom φ_B.toRingHom))).obj model)) := by
  let : Algebra V' (TauCeti.StrictHenselization.algebra V Ω) := ψ.toRingHom.toAlgebra
  let : Algebra V' Ω := (TauCeti.StrictHenselization.toTarget V Ω).toRingHom.comp ψ.toRingHom |>.toAlgebra
  have : IsLocalHom (algebraMap V' Ω) := ⟨fun x hx ↦
    hψ_loc.map_nonunit x (IsLocalHom.map_nonunit (f := TauCeti.StrictHenselization.toTarget V Ω) (ψ x) hx)⟩
  obtain ⟨e'⟩ := strictHenselization_algEquiv_any (V' := V') (Ω₁ := Ω') (Ω₂ := Ω)
  have hcomp_Vsh : Spec.algebraMap V' (TauCeti.StrictHenselization.algebra V Ω) ≫
      Spec.map (CommRingCat.ofHom φ_B.toRingHom) =
      Spec.map (CommRingCat.ofHom (TauCeti.StrictHenselization.stage V Ω B).toRingHom) := by
    rw [Spec.algebraMap, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext b; exact DFunLike.congr_fun hψ_comp b
  have hM_V' : NeronMappingProperty (Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh)
      ((Over.pullback (Spec.algebraMap V' (TauCeti.StrictHenselization.algebra V Ω))).obj
        ((Over.pullback (Spec.map (CommRingCat.ofHom φ_B.toRingHom))).obj model)) :=
    hM.of_iso (((Over.pullbackCompIsoOfEq hcomp_Vsh).app model ≪≫ shIso).symm)
  exact neronMappingProperty_of_algEquiv (e'.trans e_sh)
    ((Over.pullback (Spec.map (CommRingCat.ofHom φ_B.toRingHom))).obj model) hM_V'

/-- Néron-spread-out model over a finite étale local DVR `V'` extending `V`. -/
structure SpreadOutFiniteEtaleData (V K : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] (A_K : Over (Spec (.of K))) [GrpObj A_K]
    {Idx : Type*} (φ : Idx → (A_K ⟶ A_K)) where
  V' : Type u
  commRing : CommRing V'
  isDomain : IsDomain V'
  dvr : IsDiscreteValuationRing V'
  algebraVV' : Algebra V V'
  finiteVV' : Module.Finite V V'
  etaleVV' : Algebra.Etale V V'
  localHomVV' : IsLocalHom (algebraMap V V')
  finiteResidue : Finite (ResidueField V) → Finite (ResidueField V')
  algebraKE' : Algebra K (FractionRing V')
  scalarTowerVKE' : IsScalarTower V K (FractionRing V')
  model : Over (Spec (.of V'))
  grp : GrpObj model
  smooth : Smooth model.hom
  isSeparated : IsSeparated model.hom
  quasiCompact : QuasiCompact model.hom
  genericIso : letI := algebraKE'
    (Over.pullback (Spec.algebraMap V' (FractionRing V'))).obj model ≅
      (Over.pullback (Spec.algebraMap K (FractionRing V'))).obj A_K
  isMonHom_genericIso : letI := grp; letI := algebraKE'; IsMonHom genericIso.hom
  map : Idx → (model ⟶ model)
  isMonHom_map : letI := grp; ∀ r, IsMonHom (map r)
  generic_map : letI := algebraKE'; ∀ r,
    (Over.pullback (Spec.algebraMap V' (FractionRing V'))).map (map r) ≫ genericIso.hom =
      genericIso.hom ≫ (Over.pullback (Spec.algebraMap K (FractionRing V'))).map (φ r)
  neronMappingProperty : ∀ (Ω' K'_sh : Type u) [Field Ω'] [IsAlgClosed Ω'] [Algebra V' Ω']
    [IsLocalHom (algebraMap V' Ω')] [Field K'_sh]
    [Algebra (TauCeti.StrictHenselization.algebra V' Ω') K'_sh]
    [IsFractionRing (TauCeti.StrictHenselization.algebra V' Ω') K'_sh],
    NeronMappingProperty (Spec.algebraMap (TauCeti.StrictHenselization.algebra V' Ω') K'_sh)
      ((Over.pullback (Spec.algebraMap V' (TauCeti.StrictHenselization.algebra V' Ω'))).obj model)

/-- Over a Henselian DVR `V`, spread out a Néron model over `V^sh` (and a finite family of `K`-group
homomorphisms) to a finite étale local DVR `V'` over `V`, preserving the Néron mapping property over
any strict henselization of `V'`. -/
theorem exists_spreadOut_finiteEtale_local_dvr (V K Ω K_sh : Type u) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [HenselianLocalRing V] [Field K] [Algebra V K] [IsFractionRing V K]
    [Field Ω] [IsAlgClosed Ω] [Algebra V Ω] [IsLocalHom (algebraMap V Ω)]
    [Field K_sh] [Algebra V K_sh] [Algebra K K_sh] [IsScalarTower V K K_sh]
    [Algebra (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [IsScalarTower V (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [IsFractionRing (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    (A_K : Over (Spec (.of K))) [GrpObj A_K] [Smooth A_K.hom] [IsSeparated A_K.hom] [QuasiCompact A_K.hom]
    (M : NeronModel (Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh)
      ((Over.pullback (Spec.algebraMap K K_sh)).obj A_K))
    {Idx : Type*} [Finite Idx] (φ : Idx → (A_K ⟶ A_K)) (hφ : ∀ r, IsMonHom (φ r)) :
    Nonempty (SpreadOutFiniteEtaleData V K A_K φ) := by
  obtain ⟨d⟩ := exists_spreadOut_neighbourhood V K Ω K_sh A_K M φ hφ
  obtain ⟨V', instCR, instDom, instDVR, instAlg, instFin, instEt, instLoc, φ_B, ψ, hψ_loc, hψ_comp, hfin, ⟨e_sh⟩⟩ :=
    exists_finiteEtale_local_dvr_of_neighbourhood V Ω d.B
  have hπ_ne : algebraMap V V' d.π ≠ 0 := fun h ↦
    (TauCeti.StrictHenselization.irreducible_algebraMap V Ω d.irreducible_π).ne_zero
      (by rw [← ψ.commutes, h, map_zero])
  have hπE' : IsUnit (algebraMap V (FractionRing V') d.π) := by
    rw [IsScalarTower.algebraMap_apply V V' (FractionRing V')]
    exact isUnit_iff_ne_zero.mpr fun h ↦ hπ_ne (IsFractionRing.injective V' (FractionRing V') (by simpa using h))
  let instAlgKE : Algebra K (FractionRing V') := (fractionRingLiftOfUnit (K := K) d.irreducible_π hπE').toAlgebra
  have instTower : IsScalarTower V K (FractionRing V') :=
    .of_algebraMap_eq fun v ↦ (fractionRingLiftOfUnit_algebraMap d.irreducible_π hπE' v).symm
  let s_B : Spec (.of V') ⟶ Spec (.of d.B.obj.left) := Spec.map (CommRingCat.ofHom φ_B.toRingHom)
  let 𝒜 : Over (Spec (.of V')) := (Over.pullback s_B).obj d.model
  have hsm : Smooth 𝒜.hom := by
    simpa only [Over.pullback_obj_hom] using inferInstanceAs (Smooth (pullback.snd d.model.hom s_B))
  have hsep : IsSeparated 𝒜.hom := by
    simpa only [Over.pullback_obj_hom] using inferInstanceAs (IsSeparated (pullback.snd d.model.hom s_B))
  have hqc : QuasiCompact 𝒜.hom := by
    simpa only [Over.pullback_obj_hom] using inferInstanceAs (QuasiCompact (pullback.snd d.model.hom s_B))
  obtain ⟨e, he, hf_mon, hfg⟩ := exists_spreadOut_generic_dvr d.irreducible_π hπE' φ_B A_K d.model
    d.genericIso d.isMonHom_genericIso φ d.map d.isMonHom_map d.generic_map
  refine ⟨⟨V', instCR, instDom, instDVR, instAlg, instFin, instEt, instLoc, hfin, instAlgKE, instTower,
    𝒜, inferInstance, hsm, hsep, hqc,
    e, he, fun r ↦ (Over.pullback s_B).map (d.map r), hf_mon, hfg,
    fun Ω' K'_sh _ _ _ _ _ _ _ ↦ neronMappingProperty_spreadOut_dvr φ_B ψ hψ_loc hψ_comp e_sh
      d.model M.model d.shIso M.mappingProperty⟩⟩

end Lib.AlgebraicGeometry.Neron.Existence
