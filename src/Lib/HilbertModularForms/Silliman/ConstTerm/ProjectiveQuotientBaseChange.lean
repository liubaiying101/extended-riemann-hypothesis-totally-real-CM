module

public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactProps
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeomInput
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitSegreQuotient
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Ext
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Projective Quotient and Boundary Base Change along `O →+* R'`

Given a projective scheme `Y_O ⟶ Spec O` over a local Noetherian ring `O` embedded via
`j_O : Y_O ⟶ New.ProjSpace T ⨯ Spec O` with ample line bundle `ℒ_O` (`ℒ_O^{⊗ d} ≅ j_O^* 𝒪(1)`)
and a closed boundary `iBdry_O : Spec A_O ⟶ Y_O` finite over `O`, base-changes the model along
any ring homomorphism `O →+* R'` (`R'` Noetherian):
1. `projSpaceProdSpecBaseChangeIso`: `(ProjSpace T ⨯ Spec O) ×_{Spec O} Spec R' ≅ ProjSpace T ⨯ Spec R'`.
2. `baseChangeProjImmersion`, `baseChangeBoundaryImmersion`, and `nonempty_pullback_baseChangeBoundary_iso_trivial`:
   base-changed closed immersions and triviality of the base-changed line bundle on the boundary.
3. `S7QuotientProjModel` / `mkS7QuotientProjModel`: constructs the projective quotient model from
   `L : S7LevelCoverInput p F 𝔫` via `OrbitSegreQuotient.exists_quotient_ample_bundle_and_projSym`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  MvPolynomial NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
  Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

/-! ### 1. Base Change of `New.ProjSpace T ⨯ Spec O` and Closed Immersions -/

section ProjBaseChange

/-- Canonical isomorphism
`(New.ProjSpace T ⨯ Spec (.of O)) ×_{Spec (.of O)} Spec (.of R') ≅ New.ProjSpace T ⨯ Spec (.of R')`
over `Spec (.of R')` commuting with the `New.ProjSpace T` projection. -/
def projSpaceProdSpecBaseChangeIso (O R' T : Type) [CommRing O] [CommRing R'] [Algebra O R'] :
    pullback (Limits.prod.snd : New.ProjSpace T ⨯ Spec (.of O) ⟶ Spec (.of O))
        (Spec.map (CommRingCat.ofHom (algebraMap O R'))) ≅
      New.ProjSpace T ⨯ Spec (.of R') where
  hom := Limits.prod.lift (pullback.fst _ _ ≫ Limits.prod.fst) (pullback.snd _ _)
  inv := pullback.lift
    (Limits.prod.lift Limits.prod.fst
      (Limits.prod.snd ≫ Spec.map (CommRingCat.ofHom (algebraMap O R'))))
    Limits.prod.snd
    (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · apply Limits.prod.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Limits.prod.lift_fst,
          Limits.prod.lift_fst, Category.id_comp]
      · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Limits.prod.lift_snd,
          Limits.prod.lift_snd_assoc, Category.id_comp, pullback.condition]
    · rw [Category.assoc, pullback.lift_snd, Limits.prod.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, Limits.prod.lift_fst, ← Category.assoc, pullback.lift_fst,
        Limits.prod.lift_fst, Category.id_comp]
    · rw [Category.assoc, Limits.prod.lift_snd, pullback.lift_snd, Category.id_comp]

/-- Base-changed closed immersion `Y_{R'} ⟶ New.ProjSpace T ⨯ Spec (.of R')` from
`j_O : Y_O ⟶ New.ProjSpace T ⨯ Spec (.of O)`. -/
def baseChangeProjImmersion {O R' T : Type} [CommRing O] [CommRing R'] [Algebra O R']
    {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    (j_O : Y_O ⟶ New.ProjSpace T ⨯ Spec (.of O)) :
    pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R'))) ⟶
      New.ProjSpace T ⨯ Spec (.of R') :=
  Limits.prod.lift (pullback.fst s_O _ ≫ j_O ≫ Limits.prod.fst) (pullback.snd s_O _)

theorem isClosedImmersion_baseChangeProjImmersion {O R' T : Type} [CommRing O] [CommRing R']
    [Algebra O R'] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    (j_O : Y_O ⟶ New.ProjSpace T ⨯ Spec (.of O)) [IsClosedImmersion j_O]
    (hj_O : j_O ≫ Limits.prod.snd = s_O) :
    IsClosedImmersion (baseChangeProjImmersion (R' := R') (s_O := s_O) j_O) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap O R'))
  let pbP : Scheme.{0} := pullback (Limits.prod.snd : New.ProjSpace T ⨯ Spec (.of O) ⟶ _) g
  let eP : pbP ≅ New.ProjSpace T ⨯ Spec (.of R') := projSpaceProdSpecBaseChangeIso O R' T
  let m : pullback s_O g ⟶ pbP :=
    pullback.map s_O g Limits.prod.snd g j_O (𝟙 _) (𝟙 _) (by simp [hj_O]) (by simp)
  have hpb : IsPullback (pullback.fst s_O g) m j_O (pullback.fst Limits.prod.snd g) := by
    have hcomm : pullback.fst s_O g ≫ j_O = m ≫ pullback.fst Limits.prod.snd g := by
      dsimp [m]; rw [pullback.lift_fst]
    have houter : IsPullback (pullback.fst s_O g) (m ≫ pullback.snd Limits.prod.snd g)
        (j_O ≫ Limits.prod.snd) g := by
      have hm_snd : m ≫ pullback.snd Limits.prod.snd g = pullback.snd s_O g := by
        dsimp [m]; rw [pullback.lift_snd, Category.comp_id]
      rw [hm_snd, hj_O]
      exact IsPullback.of_hasPullback s_O g
    exact IsPullback.of_bot houter hcomm (IsPullback.of_hasPullback Limits.prod.snd g)
  have hm_cl : IsClosedImmersion m := MorphismProperty.of_isPullback hpb inferInstance
  have hfac : baseChangeProjImmersion (R' := R') (s_O := s_O) j_O = m ≫ eP.hom := by
    apply Limits.prod.hom_ext
    · dsimp [baseChangeProjImmersion, eP, projSpaceProdSpecBaseChangeIso]
      rw [Limits.prod.lift_fst, Category.assoc, Limits.prod.lift_fst]
      change (pullback.fst s_O g ≫ j_O) ≫ Limits.prod.fst =
        m ≫ pullback.fst Limits.prod.snd g ≫ Limits.prod.fst
      rw [hpb.w, Category.assoc]
    · dsimp [baseChangeProjImmersion, m, eP, projSpaceProdSpecBaseChangeIso]
      rw [Limits.prod.lift_snd, Category.assoc, Limits.prod.lift_snd, pullback.lift_snd,
        Category.comp_id]
  rw [hfac]
  infer_instance

/-- Twisting-sheaf comparison for `projSymImmersionExplicit R' T (baseChangeProjImmersion j_O)`. -/
theorem pullback_baseChange_twistingSheaf_iso {O R' T : Type} [CommRing O] [CommRing R']
    [Algebra O R'] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    (j_O : Y_O ⟶ New.ProjSpace T ⨯ Spec (.of O)) (ℒ_O : InvertibleSheaf Y_O) (d : ℕ)
    (hℒ_O : Nonempty ((TauCeti.tensorPow ℒ_O d).obj ≅
      (Scheme.Modules.pullback (projSymImmersionExplicit O T j_O)).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O (T →₀ O)) 1))) :
    let p_O := pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
    let ℒ' := (InvertibleSheaf.pullback p_O).obj ℒ_O
    let jSym := projSymImmersionExplicit R' T (baseChangeProjImmersion (R' := R') (s_O := s_O) j_O)
    Nonempty ((TauCeti.tensorPow ℒ' d).obj ≅
      (Scheme.Modules.pullback jSym).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R' (T →₀ R')) 1)) := by
  intro p_O ℒ' jSym
  obtain ⟨hO⟩ := hℒ_O
  obtain ⟨hpbO⟩ := pullback_projSymImmersionExplicit_twistingSheaf_iso O T j_O
  obtain ⟨hpbR⟩ := pullback_projSymImmersionExplicit_twistingSheaf_iso R' T
    (baseChangeProjImmersion (R' := R') (s_O := s_O) j_O)
  have hclsO : LineBundleClass.mk ℒ_O ^ d =
      LineBundleClass.mk ((InvertibleSheaf.pullback (j_O ≫ Limits.prod.fst)).obj
        (projSpaceTwistingSheafOne T)) := by
    rw [← LineBundleClass.mk_tensorPow]
    exact LineBundleClass.mk_eq_mk_iff.mpr ⟨hO ≪≫ hpbO⟩
  have hfst : baseChangeProjImmersion (R' := R') (s_O := s_O) j_O ≫ Limits.prod.fst =
      p_O ≫ j_O ≫ Limits.prod.fst :=
    Limits.prod.lift_fst _ _
  have hclsR : LineBundleClass.mk (TauCeti.tensorPow ℒ' d) =
      LineBundleClass.mk ((InvertibleSheaf.pullback
        (baseChangeProjImmersion (R' := R') (s_O := s_O) j_O ≫ Limits.prod.fst)).obj
        (projSpaceTwistingSheafOne T)) := by
    have h1 : LineBundleClass.mk (TauCeti.tensorPow ℒ' d) =
        LineBundleClass.pullback p_O (LineBundleClass.mk ℒ_O ^ d) := by
      rw [LineBundleClass.mk_tensorPow, show ℒ' = (InvertibleSheaf.pullback p_O).obj ℒ_O from rfl,
        ← LineBundleClass.pullback_mk, LineBundleClass.pullback_pow]
    have h2 : LineBundleClass.pullback p_O
        (LineBundleClass.mk ((InvertibleSheaf.pullback (j_O ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne T))) =
        LineBundleClass.mk ((InvertibleSheaf.pullback
          (baseChangeProjImmersion (R' := R') (s_O := s_O) j_O ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne T)) := by
      rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, hfst,
        LineBundleClass.pullback_mk]
    exact h1.trans ((congrArg (LineBundleClass.pullback p_O) hclsO).trans h2)
  obtain ⟨hiso⟩ := LineBundleClass.mk_eq_mk_iff.mp hclsR
  exact ⟨hiso ≪≫ hpbR.symm⟩

end ProjBaseChange

/-! ### 2. Boundary Base Change `Spec (A_O ⊗[O] R') ⟶ Y_{R'}` -/

section BoundaryBaseChange

/-- Base-changed boundary ring `A_{R'} := A_O ⊗[O] R'` as an `R'`-algebra via `includeRight`. -/
abbrev bdryExtRing (O A_O R' : Type) [CommRing O] [CommRing A_O] [CommRing R']
    [Algebra O A_O] [Algebra O R'] : Type :=
  A_O ⊗[O] R'

/-- `R'`-algebra structure on `bdryExtRing O A_O R' = A_O ⊗[O] R'` via `includeRight`. -/
@[instance_reducible]
def instAlgebra_R'_bdryExtRing (O A_O R' : Type) [CommRing O] [CommRing A_O] [CommRing R']
    [Algebra O A_O] [Algebra O R'] : Algebra R' (bdryExtRing O A_O R') :=
  (Algebra.TensorProduct.includeRight (R := O) (A := A_O) (B := R')).toRingHom.toAlgebra

attribute [local instance] instAlgebra_R'_bdryExtRing

theorem moduleFinite_R'_bdryExtRing (O A_O R' : Type) [CommRing O] [CommRing A_O] [CommRing R']
    [Algebra O A_O] [Algebra O R'] [Module.Finite O A_O] :
    Module.Finite R' (bdryExtRing O A_O R') := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' O A_O
  let gen : Fin n → bdryExtRing O A_O R' := fun i ↦ f (Pi.single i 1) ⊗ₜ[O] (1 : R')
  refine Module.Finite.of_surjective
    (LinearMap.lsum R' (fun _ : Fin n ↦ R') (bdryExtRing O A_O R') fun i ↦
      (LinearMap.lsmul R' (bdryExtRing O A_O R')).flip (gen i)) ?_
  intro x
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h1 h2 =>
    obtain ⟨c₁, hc₁⟩ := h1; obtain ⟨c₂, hc₂⟩ := h2
    exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂]⟩
  | tmul a r' =>
    obtain ⟨u, hu⟩ := hf a
    have ha : a = ∑ i : Fin n, u i • f (Pi.single i (1 : O)) := by
      rw [← hu]
      conv_lhs => rw [show u = ∑ i : Fin n, u i • Pi.single i (1 : O) from by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [_root_.map_smul]
    refine ⟨fun i ↦ algebraMap O R' (u i) * r', ?_⟩
    rw [ha, TensorProduct.sum_tmul, LinearMap.lsum_apply]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.flip_apply, LinearMap.lsmul_apply, gen]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((1 : A_O) ⊗ₜ[O] (algebraMap O R' (u i) * r')) * (f (Pi.single i 1) ⊗ₜ[O] (1 : R')) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      TensorProduct.smul_tmul, Algebra.smul_def]

theorem isNoetherianRing_bdryExtRing (O A_O R' : Type) [CommRing O] [CommRing A_O] [CommRing R']
    [IsNoetherianRing R'] [Algebra O A_O] [Algebra O R'] [Module.Finite O A_O] :
    IsNoetherianRing (bdryExtRing O A_O R') :=
  have : Module.Finite R' (bdryExtRing O A_O R') := moduleFinite_R'_bdryExtRing O A_O R'
  Algebra.FiniteType.isNoetherianRing R' (bdryExtRing O A_O R')

/-- Base-changed closed boundary immersion `Spec (A_O ⊗[O] R') ⟶ Y_{R'}` along `O →+* R'`. -/
def baseChangeBoundaryImmersion {O A_O R' : Type} [CommRing O] [CommRing A_O] [CommRing R']
    [Algebra O A_O] [Algebra O R'] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    (iBdry_O : Spec (.of A_O) ⟶ Y_O)
    (hiBdry_O : iBdry_O ≫ s_O = Spec.map (CommRingCat.ofHom (algebraMap O A_O))) :
    Spec (.of (bdryExtRing O A_O R')) ⟶
      pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R'))) :=
  (pullbackSpecIso O A_O R').inv ≫
    pullback.map (Spec.map (CommRingCat.ofHom (algebraMap O A_O)))
      (Spec.map (CommRingCat.ofHom (algebraMap O R')))
      s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
      iBdry_O (𝟙 _) (𝟙 _) (by simp [hiBdry_O]) (by simp)

theorem isClosedImmersion_baseChangeBoundaryImmersion {O A_O R' : Type} [CommRing O] [CommRing A_O]
    [CommRing R'] [Algebra O A_O] [Algebra O R'] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    (iBdry_O : Spec (.of A_O) ⟶ Y_O) [IsClosedImmersion iBdry_O]
    (hiBdry_O : iBdry_O ≫ s_O = Spec.map (CommRingCat.ofHom (algebraMap O A_O))) :
    IsClosedImmersion (baseChangeBoundaryImmersion (R' := R') iBdry_O hiBdry_O) := by
  let gA := Spec.map (CommRingCat.ofHom (algebraMap O A_O))
  let gR := Spec.map (CommRingCat.ofHom (algebraMap O R'))
  let m := pullback.map gA gR s_O gR iBdry_O (𝟙 _) (𝟙 _) (by simp [hiBdry_O, gA]) (by simp)
  have hpb : IsPullback (pullback.fst gA gR) m iBdry_O (pullback.fst s_O gR) := by
    have hcomm : pullback.fst gA gR ≫ iBdry_O = m ≫ pullback.fst s_O gR := by
      dsimp [m]; rw [pullback.lift_fst]
    have houter : IsPullback (pullback.fst gA gR) (m ≫ pullback.snd s_O gR) (iBdry_O ≫ s_O) gR := by
      have hm_snd : m ≫ pullback.snd s_O gR = pullback.snd gA gR := by
        dsimp [m]; rw [pullback.lift_snd, Category.comp_id]
      rw [hm_snd, hiBdry_O]
      exact IsPullback.of_hasPullback gA gR
    exact IsPullback.of_bot houter hcomm (IsPullback.of_hasPullback s_O gR)
  have hm_cl : IsClosedImmersion m := MorphismProperty.of_isPullback hpb inferInstance
  change IsClosedImmersion ((pullbackSpecIso O A_O R').inv ≫ m)
  infer_instance

theorem baseChangeBoundaryImmersion_comp_snd {O A_O R' : Type} [CommRing O] [CommRing A_O]
    [CommRing R'] [Algebra O A_O] [Algebra O R'] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    (iBdry_O : Spec (.of A_O) ⟶ Y_O)
    (hiBdry_O : iBdry_O ≫ s_O = Spec.map (CommRingCat.ofHom (algebraMap O A_O))) :
    baseChangeBoundaryImmersion (R' := R') iBdry_O hiBdry_O ≫
        pullback.snd s_O (Spec.map (CommRingCat.ofHom (algebraMap O R'))) =
      Spec.map (CommRingCat.ofHom (algebraMap R' (bdryExtRing O A_O R'))) := by
  dsimp [baseChangeBoundaryImmersion]
  rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullbackSpecIso_inv_snd]
  rfl

/-- Unconditional boundary trivialization `iBdry_{R'}^* ℒ_{R'} ≅ 𝒪_Z` for ANY local ring `O`,
finite `O`-algebra `A_O`, and base change `O →+* R'`. -/
theorem nonempty_pullback_baseChangeBoundary_iso_trivial {O A_O R' : Type} [CommRing O]
    [IsLocalRing O] [CommRing A_O] [CommRing R'] [Algebra O A_O] [Module.Finite O A_O]
    [Algebra O R'] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    (ℒ_O : InvertibleSheaf Y_O) (iBdry_O : Spec (.of A_O) ⟶ Y_O)
    (hiBdry_O : iBdry_O ≫ s_O = Spec.map (CommRingCat.ofHom (algebraMap O A_O))) :
    let p_O := pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
    let ℒ' := (InvertibleSheaf.pullback p_O).obj ℒ_O
    Nonempty ((InvertibleSheaf.pullback (baseChangeBoundaryImmersion (R' := R') iBdry_O hiBdry_O)).obj
        ℒ' ≅ InvertibleSheaf.trivial _) := by
  intro p_O ℒ'
  let gA := Spec.map (CommRingCat.ofHom (algebraMap O A_O))
  let gR := Spec.map (CommRingCat.ofHom (algebraMap O R'))
  have hfin_gA : IsFinite gA :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let gZ : Spec (.of (bdryExtRing O A_O R')) ⟶ Spec (.of A_O) :=
    (pullbackSpecIso O A_O R').inv ≫ pullback.fst gA gR
  have hcomp : baseChangeBoundaryImmersion (R' := R') iBdry_O hiBdry_O ≫ p_O = gZ ≫ iBdry_O := by
    dsimp [baseChangeBoundaryImmersion, p_O, gZ]
    rw [Category.assoc, pullback.lift_fst, Category.assoc]
  obtain ⟨e⟩ := nonempty_pullback_invertibleSheaf_iso_trivial_of_baseChange gA
    ((InvertibleSheaf.pullback iBdry_O).obj ℒ_O) gZ
  have hmk : LineBundleClass.mk
      ((InvertibleSheaf.pullback (baseChangeBoundaryImmersion (R' := R') iBdry_O hiBdry_O)).obj ℒ') =
      LineBundleClass.mk (InvertibleSheaf.trivial _) := by
    rw [show ℒ' = (InvertibleSheaf.pullback p_O).obj ℒ_O from rfl,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp,
      hcomp, ← LineBundleClass.pullback_comp, LineBundleClass.pullback_mk,
      LineBundleClass.pullback_mk]
    exact LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).ι.mapIso e⟩
  obtain ⟨e'⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨ObjectProperty.isoMk _ e'⟩

end BoundaryBaseChange

/-! ### 3. Quotient Projective Model from `S7LevelCoverInput` -/

section QuotientModel

attribute [local instance] MvPolynomial.gradedAlgebra funLeftMulAction

/-- Even-weight projective quotient model over `L.E.O'` extracted automatically from any
`L : S7LevelCoverInput p F 𝔫` via `OrbitSegreQuotient.exists_quotient_ample_bundle_and_projSym`. -/
structure S7QuotientProjModel {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫 : (Ideal (𝓞 F))⁰} (L : S7LevelCoverInput p F 𝔫) : Type 1 where
  vg : GradedVeroneseData L.E.O' (L.G → L.σ) L.G
  hσ : HasInvariantAffineCover L.σY'
  qDesc : quotient L.σY' ⟶ Proj (homogeneousSubmodule vg.T L.E.O')
  T_Ver : Type
  [instFiniteTVer : Finite T_Ver]
  d : ℕ
  hd : 0 < d
  j_Ver : quotient L.σY' ⟶ New.ProjSpace T_Ver ⨯ Spec (.of L.E.O')
  [instReduced : IsReduced (quotient L.σY')]
  [instFiniteProj : IsFinite (projection L.σY' hσ)]
  [instFiniteQDesc : IsFinite qDesc]
  [instProperBase : IsProper (qDesc ≫ Proj.toSpecCoeff (homogeneousSubmodule vg.T L.E.O'))]
  [instClosedJVer : IsClosedImmersion j_Ver]
  hj_Ver_snd : j_Ver ≫ Limits.prod.snd = qDesc ≫ Proj.toSpecCoeff (homogeneousSubmodule vg.T L.E.O')
  ℒ_even : InvertibleSheaf (quotient L.σY')
  hℒ_even_iso : Nonempty ((TauCeti.tensorPow ℒ_even d).obj ≅
    (Scheme.Modules.pullback (projSymImmersionExplicit L.E.O' T_Ver j_Ver)).obj
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule L.E.O' (T_Ver →₀ L.E.O')) 1))

attribute [instance] S7QuotientProjModel.instFiniteTVer S7QuotientProjModel.instFiniteProj
  S7QuotientProjModel.instFiniteQDesc S7QuotientProjModel.instProperBase
  S7QuotientProjModel.instClosedJVer

/-- Structure morphism `quotient L.σY' ⟶ Spec (.of L.E.O')`. -/
def S7QuotientProjModel.sBase {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫}
    (Q : S7QuotientProjModel L) : quotient L.σY' ⟶ Spec (.of L.E.O') :=
  Q.qDesc ≫ Proj.toSpecCoeff (homogeneousSubmodule Q.vg.T L.E.O')

/-- Unconditional existence of `S7QuotientProjModel L` from `S7LevelCoverInput`. -/
theorem nonempty_s7QuotientProjModel {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫 : (Ideal (𝓞 F))⁰} (L : S7LevelCoverInput p F 𝔫) :
    Nonempty (S7QuotientProjModel L) := by
  classical
  obtain ⟨vg, hσ, qDesc, T', _, d, hd, _, j_Ver, hred, hfin_π, hfin_q, hprop_q, _, _, _,
      hjV_cl, hjV_snd, _, hiso_2d⟩ :=
    exists_quotient_ample_bundle_and_projSym L.E.O' L.G L.σ L.σY' L.hσY'_over L.f_theta L.hf_over
  let ℒ_base : InvertibleSheaf (quotient L.σY') :=
    (InvertibleSheaf.pullback (qDesc ≫ (projSpaceProdSpecIsoProjMvPoly L.E.O' vg.T).inv ≫
      Limits.prod.fst)).obj (projSpaceTwistingSheafOne vg.T)
  exact ⟨{ vg := vg
           hσ := hσ
           qDesc := qDesc
           T_Ver := Fin 2 → T'
           d := d
           hd := hd
           j_Ver := j_Ver
           instReduced := hred
           instFiniteProj := hfin_π
           instFiniteQDesc := hfin_q
           instProperBase := hprop_q
           instClosedJVer := hjV_cl
           hj_Ver_snd := hjV_snd
           ℒ_even := TauCeti.tensorPow ℒ_base 2
           hℒ_even_iso := hiso_2d }⟩

/-- Unconditional construction of `S7QuotientProjModel L` from `S7LevelCoverInput`. -/
def mkS7QuotientProjModel {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫 : (Ideal (𝓞 F))⁰} (L : S7LevelCoverInput p F 𝔫) :
    S7QuotientProjModel L :=
  (nonempty_s7QuotientProjModel L).some

end QuotientModel

end Lib.HilbertModularForms.Silliman.ConstTerm
