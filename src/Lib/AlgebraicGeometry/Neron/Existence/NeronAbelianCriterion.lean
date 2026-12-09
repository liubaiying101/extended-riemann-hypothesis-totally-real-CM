module

public import Lib.AlgebraicGeometry.Neron.Existence.IdentityComponent
public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.Neron.GroupLaw
import Lib.AlgebraicGeometry.Neron.Existence.PropernessCriterion
import Lib.AlgebraicGeometry.Neron.Existence.SpreadOutHelpers
import Lib.AlgebraicGeometry.Neron.Existence.WeilExtension
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Descent.Affine
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing

/-!
# Néron Mapping Property for Proper Group Schemes and Good-Reduction Criterion

Establishes:
- `neronMappingProperty_of_proper_grpObj` (BLR §1.2 Prop. 8): any smooth proper group scheme over a
  DVR `R` satisfies the Néron mapping property relative to `Spec K ⟶ Spec R`;
- `neronModel_of_abelianScheme`: any abelian scheme `𝒜 / R` with an isomorphism `𝒜_K ≅ A` forms a
  Néron model of `A`;
- `abelianScheme_and_iso_of_proper_specialFiber_identityComponent`: good-reduction criterion showing
  that if the identity component of the special fibre of a Néron model `M` is proper, then
  `identityComponent R M.model` is an abelian scheme, `identityComponentι R M.model` is an
  isomorphism, and `M.model` itself is an abelian scheme over `R`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing
open scoped MonObj Obj
open TauCeti.AlgebraicGeometry.Neron

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

section ProperGrpObjSH

private lemma neronMappingProperty_of_proper_grpObj_strictlyHenselian
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TauCeti.IsStrictlyHenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (𝒜 : Over (Spec (.of R))) [GrpObj 𝒜] [Smooth 𝒜.hom] [IsProper 𝒜.hom] :
    NeronMappingProperty (Spec.algebraMap R K) 𝒜 := by
  refine ⟨fun Y hY ↦ ⟨fun _ _ h ↦ overPullback_map_injective_of_flat_of_isSeparated h, fun fK ↦ ?_⟩⟩
  obtain ⟨φ₀, hK_dom, hs_dom, hcompat⟩ :=
    exists_sPartialMap_codim1_of_proper_model 𝒜.hom ⊤ (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) Y.hom fK
  let φ : SPartialMap Y 𝒜 :=
    ⟨φ₀.domain, φ₀.sDense_domain, φ₀.hom ≫ (⊤ : 𝒜.left.Opens).ι, by rw [Category.assoc]; exact φ₀.over⟩
  obtain ⟨g, hg⟩ := exists_hom_of_codim1_grpObj (SRationalMap.mk φ)
    (fun y hy ↦ SRationalMap.domain_le_domain (hK_dom y hy))
    (fun x hx ↦ SRationalMap.domain_le_domain (hs_dom x hx))
  refine ⟨g, ?_⟩
  obtain ⟨W, hW, _, hWφ, heq⟩ := SRationalMap.mk_eq_iff.mp hg
  have heq' : W.ι ≫ g.left = Y.left.homOfLE hWφ ≫ φ.hom := by
    simp only [SPartialMap.restrict, SPartialMap.ofHom] at heq
    rw [← Y.left.homOfLE_ι_assoc _ g.left]; exact heq
  let ιW : Over.mk (W.ι ≫ Y.hom) ⟶ Y := Over.homMk W.ι rfl
  let ιW_dom : Over.mk (W.ι ≫ Y.hom) ⟶ Over.mk (φ₀.domain.ι ≫ Y.hom) :=
    Over.homMk (Y.left.homOfLE hWφ) (by dsimp; rw [Scheme.homOfLE_ι_assoc])
  have hcomp_eq : (Over.pullback (Spec.algebraMap R K)).map ιW ≫
      (Over.pullback (Spec.algebraMap R K)).map g =
      (Over.pullback (Spec.algebraMap R K)).map ιW ≫ fK := by
    have h1 : ιW ≫ g = ιW_dom ≫
        (Over.homMk (φ₀.hom ≫ (⊤ : 𝒜.left.Opens).ι) φ.over :
          Over.mk (φ₀.domain.ι ≫ Y.hom) ⟶ 𝒜) := Over.OverMorphism.ext heq'
    have h2 : ιW_dom ≫ (Over.homMk φ₀.domain.ι rfl :
        Over.mk (φ₀.domain.ι ≫ Y.hom) ⟶ Over.mk Y.hom) = ιW :=
      Over.OverMorphism.ext (Y.left.homOfLE_ι hWφ)
    rw [← Functor.map_comp, h1, Functor.map_comp, ← hcompat, ← Category.assoc, ← Functor.map_comp, h2]
  let m := ((Over.pullback (Spec.algebraMap R K)).map ιW).left
  have : IsOpenImmersion (TauCeti.genericFiberι R K Y.hom) :=
    TauCeti.isOpenImmersion_genericFiberι R K Y.hom
  have hm_dense : Dense (Set.range m) := by
    let e := TauCeti.genericFiberIsoFiberGenericPoint (K := K) Y.hom
    have hcomp : m ≫ TauCeti.genericFiberι R K Y.hom = TauCeti.genericFiberι R K (W.ι ≫ Y.hom) ≫ W.ι :=
      pullback.lift_fst ..
    have hpre : Set.range m = TauCeti.genericFiberι R K Y.hom ⁻¹' (W : Set Y.left) := by
      ext x; refine ⟨?_, fun hxW ↦ ?_⟩
      · rintro ⟨w, rfl⟩; change TauCeti.genericFiberι R K Y.hom (m w) ∈ W
        rw [← Scheme.Hom.comp_apply, hcomp, Scheme.Hom.comp_apply]
        exact (TauCeti.genericFiberι R K (W.ι ≫ Y.hom) w).2
      · have hx_eq : (W.ι ≫ Y.hom) (⟨_, hxW⟩ : W) =
            (Spec.algebraMap R K) ((TauCeti.genericFiber R K Y.hom).hom x) := by
          have h1 := congrArg (· x) (TauCeti.genericFiberι_toBase R K Y.hom)
          dsimp [TauCeti.genericFiber, Spec.algebraMap] at h1 ⊢; exact h1
        obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.ι ≫ Y.hom)
          (g := Spec.algebraMap R K) ⟨_, hxW⟩ ((TauCeti.genericFiber R K Y.hom).hom x) hx_eq
        exact ⟨z, (TauCeti.genericFiberι R K Y.hom).isOpenEmbedding.injective
          (by rw [← Scheme.Hom.comp_apply, hcomp, Scheme.Hom.comp_apply]; exact congrArg W.ι hz1)⟩
    have he_pre : e.inv ⁻¹' Set.range m = Y.hom.fiberι (genericPoint (Spec (.of R))) ⁻¹' (W : Set Y.left) := by
      ext z; rw [Set.mem_preimage, hpre, Set.mem_preimage, Set.mem_preimage, ← Scheme.Hom.comp_apply,
        TauCeti.genericFiberIsoFiberGenericPoint_inv_genericFiberι]
    refine dense_iff_inter_open.mpr fun U hU ⟨u, hu⟩ ↦ ?_
    obtain ⟨z, hzU, hzW⟩ := (hW (genericPoint (Spec (.of R)))).inter_open_nonempty (e.inv ⁻¹' U)
      (hU.preimage e.inv.continuous) ⟨e.hom u, by simpa [← Scheme.Hom.comp_apply] using hu⟩
    exact ⟨e.inv z, hzU, by change z ∈ e.inv ⁻¹' Set.range m; rw [he_pre]; exact hzW⟩
  have : IsDominant m := ⟨by simpa [DenseRange] using hm_dense⟩
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : TauCeti.AlgebraicGeometry.IsRegular Y.left :=
    ⟨fun x ↦ TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth Y.hom x⟩
  have : IsReduced ((Over.pullback (Spec.algebraMap R K)).obj Y).left :=
    isReduced_of_isOpenImmersion (TauCeti.genericFiberι R K Y.hom)
  have : IsSeparated ((Over.pullback (Spec.algebraMap R K)).obj 𝒜).hom := by dsimp; infer_instance
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated
    ((Over.pullback (Spec.algebraMap R K)).obj 𝒜).hom
    (by rw [Over.w ((Over.pullback (Spec.algebraMap R K)).map g), Over.w fK])
    m (congrArg Over.Hom.left hcomp_eq))

end ProperGrpObjSH

section ProperGrpObj

/-- **BLR §1.2 Proposition 8**: a smooth proper group scheme over a discrete valuation ring `R`
satisfies the Néron mapping property relative to `Spec K ⟶ Spec R`. -/
theorem neronMappingProperty_of_proper_grpObj
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (𝒜 : Over (Spec (.of R))) [GrpObj 𝒜] [Smooth 𝒜.hom] [IsProper 𝒜.hom] :
    NeronMappingProperty (Spec.algebraMap R K) 𝒜 := by
  let Ω := AlgebraicClosure (ResidueField R)
  let : Algebra R Ω := Algebra.compHom Ω (algebraMap R (ResidueField R))
  have : IsLocalHom (algebraMap R Ω) := isLocalHom_algebraMap_algebraicClosure_residueField R
  let R_sh := TauCeti.StrictHenselization.algebra R Ω
  let K_sh : Type u := FractionRing R_sh
  have : TauCeti.IsStrictlyHenselianLocalRing R_sh := isStrictlyHenselianLocalRing_strictHenselization R Ω
  have : Module.FaithfullyFlat R R_sh := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ_Ksh : IsUnit (algebraMap R K_sh π) := by
    rw [IsScalarTower.algebraMap_apply R R_sh K_sh]
    exact isUnit_iff_ne_zero.mpr fun h ↦ (TauCeti.StrictHenselization.irreducible_algebraMap R Ω hπ).ne_zero
      (IsFractionRing.injective R_sh K_sh (h.trans (map_zero _).symm))
  let : Algebra K K_sh := (fractionRingLiftOfUnit (K := K) hπ hπ_Ksh).toAlgebra
  have : IsScalarTower R K K_sh := .of_algebraMap_eq fun r ↦ (fractionRingLiftOfUnit_algebraMap hπ hπ_Ksh r).symm
  let p := Spec.algebraMap R R_sh
  let q := Spec.algebraMap K K_sh
  let j := Spec.algebraMap R K
  let j_sh := Spec.algebraMap R_sh K_sh
  let sKsh := specKshIsoSpecAway R Ω K_sh hπ
  have hsq : IsPullback j_sh q p j := by
    refine (isPullback_spec_away (K := K) R_sh hπ).flip.of_iso sKsh.symm (.refl _) (.refl _) (.refl _) ?_ ?_
      (by simp [p, Spec.algebraMap]) (by simp [j, Spec.algebraMap])
    · simpa [sKsh, j_sh] using (Iso.inv_comp_eq sKsh).mpr
        (specKshIsoSpecAway_hom_comp_specAlgebraMap R Ω K_sh hπ).symm |>.symm
    · simpa [sKsh, q] using (Iso.inv_comp_eq sKsh).mpr
        (specKshIsoSpecAway_hom_comp_kToAway R Ω K_sh K hπ).symm |>.symm
  let 𝒜_sh := (Over.pullback p).obj 𝒜
  let : GrpObj 𝒜_sh := Functor.grpObjObj
  have : Smooth 𝒜_sh.hom := by dsimp [𝒜_sh]; infer_instance
  have : IsProper 𝒜_sh.hom := by dsimp [𝒜_sh]; infer_instance
  refine ⟨fun Y hY ↦ ⟨fun _ _ h ↦ overPullback_map_injective_of_flat_of_isSeparated h, fun fK ↦ ?_⟩⟩
  let Y_sh := (Over.pullback p).obj Y
  have hY_sh : Smooth Y_sh.hom := by dsimp [Y_sh]; infer_instance
  let Φ := Over.pullbackPullbackIsoOfComm hsq.w
  let fK_sh : (Over.pullback j_sh).obj Y_sh ⟶ (Over.pullback j_sh).obj 𝒜_sh :=
    Φ.hom.app Y ≫ (Over.pullback q).map fK ≫ Φ.inv.app 𝒜
  obtain ⟨g_sh, hg_sh⟩ := (neronMappingProperty_of_proper_grpObj_strictlyHenselian 𝒜_sh).surjective
    Y_sh hY_sh fK_sh
  have h_desc : pullback.mapSnd Y.hom p _ (pullback.fst p p) rfl ≫ g_sh.left ≫ pullback.fst 𝒜.hom p =
      pullback.mapSnd Y.hom p _ (pullback.snd p p) pullback.condition.symm ≫
        g_sh.left ≫ pullback.fst 𝒜.hom p := by
    let Z := pullback Y.hom (pullback.fst p p ≫ p)
    let toBase : Z ⟶ Spec (.of R) := pullback.snd Y.hom (pullback.fst p p ≫ p) ≫ pullback.fst p p ≫ p
    have : Flat p := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    have : Flat toBase := MorphismProperty.comp_mem _ _ _ inferInstance
      (MorphismProperty.comp_mem _ _ _ inferInstance inferInstance)
    have h_over (r : pullback p p ⟶ Spec (.of R_sh)) (hr : r ≫ p = pullback.fst p p ≫ p) :
        (pullback.mapSnd Y.hom p _ r hr ≫ g_sh.left ≫ pullback.fst 𝒜.hom p) ≫ 𝒜.hom = toBase := by
      rw [Category.assoc, Category.assoc, pullback.condition (f := 𝒜.hom) (g := p)]
      change pullback.mapSnd Y.hom p _ r hr ≫ (g_sh.left ≫ 𝒜_sh.hom) ≫ p = toBase
      rw [Over.w g_sh]; simp [Y_sh, toBase, hr]
    refine TauCeti.ext_of_genericFiberι_eq R K (IsFractionRing.injective R K) toBase 𝒜.hom
      ((h_over _ rfl).trans (h_over _ pullback.condition.symm).symm) ?_
    let Z_K := (TauCeti.genericFiber R K toBase).left
    let ιZ := TauCeti.genericFiberι R K toBase
    let fZ_K := (TauCeti.genericFiber R K toBase).hom
    have hιZ_base : ιZ ≫ pullback.snd Y.hom (pullback.fst p p ≫ p) ≫ pullback.fst p p ≫ p = fZ_K ≫ j := by
      simpa only [Category.assoc] using TauCeti.genericFiberι_toBase R K toBase
    have h_inv_fst : (Φ.inv.app 𝒜).left ≫ pullback.fst 𝒜_sh.hom j_sh ≫ pullback.fst 𝒜.hom p =
        pullback.fst ((Over.pullback j).obj 𝒜).hom q ≫ pullback.fst 𝒜.hom j := by
      dsimp only [𝒜_sh, Over.pullback_obj_hom]
      rw [← Over.pullbackPullbackIsoOfComm_hom_app_left_fst hsq.w 𝒜, ← Category.assoc, ← Over.comp_left,
        Iso.inv_hom_id_app]; simp
    have h_side (r : pullback p p ⟶ Spec (.of R_sh)) (hr : r ≫ p = pullback.fst p p ≫ p) :
        ιZ ≫ pullback.mapSnd Y.hom p _ r hr ≫ g_sh.left ≫ pullback.fst 𝒜.hom p =
          pullback.lift (ιZ ≫ pullback.fst Y.hom (pullback.fst p p ≫ p)) fZ_K (by
            rw [Category.assoc, pullback.condition (f := Y.hom)]; exact hιZ_base) ≫
            fK.left ≫ pullback.fst 𝒜.hom j := by
      let k := hsq.lift (ιZ ≫ pullback.snd Y.hom (pullback.fst p p ≫ p) ≫ r) fZ_K
        (by simpa only [Category.assoc, hr] using hιZ_base)
      let m : Z_K ⟶ ((Over.pullback j_sh).obj Y_sh).left :=
        pullback.lift (ιZ ≫ pullback.mapSnd Y.hom p _ r hr) k (by simp [k, Y_sh, hsq.lift_fst])
      have hm_fst : m ≫ pullback.fst Y_sh.hom j_sh = ιZ ≫ pullback.mapSnd Y.hom p _ r hr := pullback.lift_fst ..
      have hm_snd : m ≫ pullback.snd Y_sh.hom j_sh = k := pullback.lift_snd ..
      have h_eq : m ≫ (Φ.hom.app Y).left ≫ pullback.fst ((Over.pullback j).obj Y).hom q =
          pullback.lift (ιZ ≫ pullback.fst Y.hom (pullback.fst p p ≫ p)) fZ_K (by
            rw [Category.assoc, pullback.condition (f := Y.hom)]; exact hιZ_base) := by
        apply pullback.hom_ext
        · dsimp only [Y_sh, Over.pullback_obj_hom] at hm_fst ⊢
          rw [Category.assoc, Category.assoc, pullback.lift_fst,
            Over.pullbackPullbackIsoOfComm_hom_app_left_fst hsq.w Y, ← Category.assoc, hm_fst, Category.assoc]
          exact congrArg (ιZ ≫ ·) (pullback.mapSnd_fst ..)
        · dsimp only [Y_sh, Over.pullback_obj_hom] at hm_snd ⊢
          rw [Category.assoc, Category.assoc, pullback.lift_snd,
            pullback.condition (f := pullback.snd Y.hom j) (g := q),
            Over.pullbackPullbackIsoOfComm_hom_app_left_snd_assoc hsq.w Y, ← Category.assoc, hm_snd]
          exact hsq.lift_snd ..
      have hg_left : ((Over.pullback j_sh).map g_sh).left ≫ pullback.fst 𝒜_sh.hom j_sh =
          pullback.fst Y_sh.hom j_sh ≫ g_sh.left := pullback.lift_fst ..
      have hfK_left : ((Over.pullback q).map fK).left ≫ pullback.fst ((Over.pullback j).obj 𝒜).hom q =
          pullback.fst ((Over.pullback j).obj Y).hom q ≫ fK.left := pullback.lift_fst ..
      have h_g : m ≫ pullback.fst Y_sh.hom j_sh ≫ g_sh.left ≫ pullback.fst 𝒜.hom p =
          (m ≫ (Φ.hom.app Y).left ≫ pullback.fst ((Over.pullback j).obj Y).hom q) ≫
            fK.left ≫ pullback.fst 𝒜.hom j := by
        rw [← Category.assoc (pullback.fst Y_sh.hom j_sh), ← hg_left, Category.assoc, hg_sh]
        dsimp only [fK_sh]; simp only [Over.comp_left, Category.assoc, h_inv_fst]
        rw [← Category.assoc ((Over.pullback q).map fK).left, hfK_left, Category.assoc]
      rw [← Category.assoc ιZ, ← hm_fst, Category.assoc, h_g, h_eq]
    exact (h_side (pullback.fst p p) rfl).trans (h_side (pullback.snd p p) pullback.condition.symm).symm
  let g : Y ⟶ 𝒜 := TauCeti.descendHom p g_sh h_desc
  refine ⟨g, ?_⟩
  have : Flat ((Over.pullback j).obj Y).hom := by dsimp; infer_instance
  have : IsSeparated ((Over.pullback j).obj 𝒜).hom := by dsimp; infer_instance
  refine Over.OverMorphism.ext (TauCeti.ext_of_genericFiberι_eq K K_sh (RingHom.injective _)
    ((Over.pullback j).obj Y).hom ((Over.pullback j).obj 𝒜).hom
    ((Over.w ((Over.pullback j).map g)).trans (Over.w fK).symm) ?_)
  have hq_eq : (Over.pullback q).map ((Over.pullback j).map g) = (Over.pullback q).map fK := by
    have hnat : Φ.hom.app Y ≫ (Over.pullback q).map ((Over.pullback j).map g) =
        (Over.pullback j_sh).map ((Over.pullback p).map g) ≫ Φ.hom.app 𝒜 := (Φ.hom.naturality g).symm
    rw [← cancel_epi (Φ.hom.app Y), hnat, TauCeti.pullback_map_descendHom, hg_sh]
    simp only [fK_sh, Category.assoc, Iso.inv_hom_id_app]
    dsimp only [Functor.comp_obj]; rw [Category.comp_id]
  have hq_fst := congrArg (fun k : (Over.pullback q).obj ((Over.pullback j).obj Y) ⟶
      (Over.pullback q).obj ((Over.pullback j).obj 𝒜) ↦
      k.left ≫ pullback.fst ((Over.pullback j).obj 𝒜).hom q) hq_eq
  exact (pullback.lift_fst .. : ((Over.pullback q).map ((Over.pullback j).map g)).left ≫
      pullback.fst ((Over.pullback j).obj 𝒜).hom q = _).symm.trans
    (hq_fst.trans (pullback.lift_fst ..))

end ProperGrpObj

section AbelianCriterion

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- Any abelian scheme `𝒜 / R` whose generic fibre is identified with an abelian variety `A / K`
is a Néron model of `A` over `Spec R`. -/
def neronModel_of_abelianScheme (𝒜 : TauCeti.AlgebraicGeometry.AbelianScheme (Spec (.of R)))
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (e : (Over.pullback (Spec.algebraMap R K)).obj 𝒜.toOver ≅ A.toOver) :
    NeronModel (Spec.algebraMap R K) A.toOver where
  model := 𝒜.toOver
  genericIso := e
  smooth := 𝒜.smooth
  isSeparated := inferInstance
  quasiCompact := inferInstance
  mappingProperty := neronMappingProperty_of_proper_grpObj 𝒜.toOver

@[simp]
theorem neronModel_of_abelianScheme_model
    (𝒜 : TauCeti.AlgebraicGeometry.AbelianScheme (Spec (.of R)))
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (e : (Over.pullback (Spec.algebraMap R K)).obj 𝒜.toOver ≅ A.toOver) :
    (neronModel_of_abelianScheme 𝒜 A e).model = 𝒜.toOver := rfl

@[simp]
theorem neronModel_of_abelianScheme_genericIso
    (𝒜 : TauCeti.AlgebraicGeometry.AbelianScheme (Spec (.of R)))
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (e : (Over.pullback (Spec.algebraMap R K)).obj 𝒜.toOver ≅ A.toOver) :
    (neronModel_of_abelianScheme 𝒜 A e).genericIso = e := rfl

/-- **Good-reduction criterion for Néron models**: if the identity component of the special fibre
of a Néron model `M` of an abelian variety `A / K` is proper over `ResidueField R`, then:
- `identityComponent R M.model` is an `AbelianScheme (Spec (.of R))` with generic fibre `≅ A.toOver`;
- `identityComponentι R M.model` is an isomorphism;
- `M.model` is proper and carries an `AbelianScheme (Spec (.of R))` structure `𝒜` whose base change
  to `K` is isomorphic to `AbelianScheme.ofAbelianVariety A`. -/
theorem abelianScheme_and_iso_of_proper_specialFiber_identityComponent
    {A : TauCeti.AlgebraicGeometry.AbelianVariety K}
    (M : NeronModel (Spec.algebraMap R K) A.toOver)
    (hprop : letI := NeronModel.grpObj M
      IsProper (TauCeti.specialFiber R (identityComponent R M.model).hom).hom) :
    letI := NeronModel.grpObj M
    IsIso (identityComponentι R M.model) ∧ IsProper M.model.hom ∧
      ∃ 𝒜 : TauCeti.AlgebraicGeometry.AbelianScheme (Spec (.of R)), 𝒜.toOver = M.model ∧
        Nonempty (𝒜.baseChange (Spec.algebraMap R K) ≅
          TauCeti.AlgebraicGeometry.AbelianScheme.ofAbelianVariety A) := by
  let : GrpObj M.model := NeronModel.grpObj M
  let G0 := identityComponent R M.model
  let : GrpObj G0 := grpObjIdentityComponent R M.model
  have hGC_M : GeometricallyConnected (TauCeti.genericFiber R K M.model.hom).hom := by
    have : GeometricallyConnected A.toOver.hom :=
      (TauCeti.AlgebraicGeometry.AbelianScheme.ofAbelianVariety A).geometricallyConnected
    have : IsIso M.genericIso.hom.left := ((Over.forget _).mapIso M.genericIso).isIso_hom
    rw [show (TauCeti.genericFiber R K M.model.hom).hom = M.genericIso.hom.left ≫ A.toOver.hom from
      (Over.w M.genericIso.hom).symm]
    exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected _ _).mpr inferInstance
  have hGC_G0 : GeometricallyConnected G0.hom := geometricallyConnected_identityComponent R M.model K
  have hGC_G0_K : GeometricallyConnected (TauCeti.genericFiber R K G0.hom).hom := by
    rw [TauCeti.genericFiber_hom]; infer_instance
  have hGC_G0_s : GeometricallyConnected (TauCeti.specialFiber R G0.hom).hom := by
    rw [TauCeti.specialFiber_hom]; infer_instance
  let e0 : (Over.pullback (Spec.algebraMap R K)).obj G0 ≅ A.toOver :=
    asIso ((Over.pullback (Spec.algebraMap R K)).map (identityComponentι R M.model)) ≪≫ M.genericIso
  have hprop_G0_K : IsProper (TauCeti.genericFiber R K G0.hom).hom := by
    have : IsProper A.toOver.hom := A.isProper
    have : IsIso e0.hom.left := ((Over.forget _).mapIso e0).isIso_hom
    rw [show (TauCeti.genericFiber R K G0.hom).hom = e0.hom.left ≫ A.toOver.hom from
      (Over.w e0.hom).symm]
    exact MorphismProperty.comp_mem _ e0.hom.left A.toOver.hom inferInstance inferInstance
  let 𝒜₀ := abelianSchemeOfProperFibers (K := K) G0
  let N₀ := neronModel_of_abelianScheme 𝒜₀ A e0
  have hι_iso : IsIso (identityComponentι R M.model) := by
    rw [(N₀.eq_extendHom_iff (g := identityComponentι R M.model)).2 (by rw [Category.comp_id]; rfl)]
    exact N₀.isIso_extendHom M (𝟙 A.toOver)
  have hprop_M : IsProper M.model.hom := (MorphismProperty.cancel_left_of_respectsIso @IsProper
    (identityComponentι R M.model).left M.model.hom).mp
    (by rw [Over.w (identityComponentι R M.model)]; exact 𝒜₀.isProper)
  have hGC_M_tot : GeometricallyConnected M.model.hom :=
    (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected
      (identityComponentι R M.model).left M.model.hom).mp
      (by rw [Over.w (identityComponentι R M.model)]; exact 𝒜₀.geometricallyConnected)
  let 𝒜 : TauCeti.AlgebraicGeometry.AbelianScheme (Spec (.of R)) :=
    ⟨M.model, NeronModel.grpObj M, hprop_M, M.smooth, hGC_M_tot⟩
  exact ⟨hι_iso, hprop_M, 𝒜, rfl, ⟨@TauCeti.AlgebraicGeometry.AbelianScheme.isoMk _ _ _ M.genericIso
    (NeronModel.isMonHom_genericIso_hom M)⟩⟩

end AbelianCriterion

end Lib.AlgebraicGeometry.Neron.Existence
