module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.SchemeBaseChangeNormality
public import Lib.HilbertModularForms.Silliman.ConstTerm.MuNOrbitCoverGlobal
public import Lib.HilbertModularForms.Silliman.ConstTerm.ProjectiveQuotientBaseChange
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Unramified `O_unr` Level Cover `S7LevelCoverInput`

Base-changes the global `μ_𝔫`-level cover `MuNGlobalCover U.G 𝔫` over `O_glob = CycAway` along
`U.S.toUnr : U.G.OGlob →+* U.S.OUnr` to construct `S7LevelCoverInput p F 𝔫`:
- `isNormalScheme_pullback_dedekind_to_adicCompletion` transfers normality (hence `IsReduced`);
- `pullbackAutAction` pulls back the finite `G`-action over `Spec U.S.OUnr`;
- `projMvPolyBaseChangeIso` pulls back `f_theta` to a finite projective morphism
  `Y'_unr ⟶ Proj U.S.OUnr[X_σ]` over `Spec U.S.OUnr`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] MvPolynomial.gradedAlgebra

section BaseChangeHelpers

/-- Base change of an `S`-scheme automorphism group action `σ : G →* Aut X` along `g : S' ⟶ S`. -/
def pullbackAutHom {X S S' : Scheme.{0}} {sX : X ⟶ S} (g : S' ⟶ S) (α : Aut X)
    (hα : α.asIso.hom ≫ sX = sX) : pullback sX g ⟶ pullback sX g :=
  pullback.lift (pullback.fst sX g ≫ α.asIso.hom) (pullback.snd sX g)
    (by rw [Category.assoc, hα, pullback.condition])

private lemma pullbackAutHom_one {X S S' : Scheme.{0}} {sX : X ⟶ S} (g : S' ⟶ S) :
    pullbackAutHom (sX := sX) g (1 : Aut X) (Category.id_comp sX) = 𝟙 (pullback sX g) := by
  apply pullback.hom_ext
  · dsimp only [pullbackAutHom]; rw [pullback.lift_fst, Category.id_comp]; exact Category.comp_id _
  · dsimp only [pullbackAutHom]; rw [pullback.lift_snd, Category.id_comp]

private lemma pullbackAutHom_mul {X S S' : Scheme.{0}} {sX : X ⟶ S} (g : S' ⟶ S)
    (α β : Aut X) (hα : α.asIso.hom ≫ sX = sX) (hβ : β.asIso.hom ≫ sX = sX) :
    pullbackAutHom (sX := sX) g (α * β)
        (by change (β.asIso.hom ≫ α.asIso.hom) ≫ sX = sX; rw [Category.assoc, hα, hβ]) =
      pullbackAutHom (sX := sX) g β hβ ≫ pullbackAutHom (sX := sX) g α hα := by
  apply pullback.hom_ext
  · dsimp only [pullbackAutHom]
    rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    change pullback.fst sX g ≫ (β.asIso.hom ≫ α.asIso.hom) = _
    rw [Category.assoc]
  · dsimp only [pullbackAutHom]
    rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]

private lemma pullbackAutHom_congr {X S S' : Scheme.{0}} {sX : X ⟶ S} (g : S' ⟶ S)
    {α β : Aut X} (h : α = β) (hα : α.asIso.hom ≫ sX = sX) (hβ : β.asIso.hom ≫ sX = sX) :
    pullbackAutHom (sX := sX) g α hα = pullbackAutHom (sX := sX) g β hβ := by
  subst h; rfl

/-- Pulled-back group action `G →* Aut (pullback sX g)` over `S'`. -/
def pullbackAutAction {G : Type} [Group G] {X S S' : Scheme.{0}} {sX : X ⟶ S} (g : S' ⟶ S)
    (σ : G →* Aut X) (hσ : ∀ a : G, (σ a).asIso.hom ≫ sX = sX) :
    G →* Aut (pullback sX g) where
  toFun a :=
    ⟨{ hom := pullbackAutHom (sX := sX) g (σ a) (hσ a)
       inv := pullbackAutHom (sX := sX) g (σ a⁻¹) (hσ a⁻¹)
       hom_inv_id := by
         rw [← pullbackAutHom_mul]
         exact (pullbackAutHom_congr g (by rw [← map_mul, inv_mul_cancel, map_one]) _
           (Category.id_comp sX)).trans (pullbackAutHom_one g)
       inv_hom_id := by
         rw [← pullbackAutHom_mul]
         exact (pullbackAutHom_congr g (by rw [← map_mul, mul_inv_cancel, map_one]) _
           (Category.id_comp sX)).trans (pullbackAutHom_one g) }⟩
  map_one' := by
    apply Aut.ext; apply Iso.ext
    exact (pullbackAutHom_congr g (map_one σ) (hσ 1) (Category.id_comp sX)).trans
      (pullbackAutHom_one g)
  map_mul' a b := by
    apply Aut.ext; apply Iso.ext
    exact (pullbackAutHom_congr g (map_mul σ a b) (hσ (a * b)) _).trans
      (pullbackAutHom_mul g (σ a) (σ b) (hσ a) (hσ b))

theorem pullbackAutAction_over {G : Type} [Group G] {X S S' : Scheme.{0}} {sX : X ⟶ S}
    (g : S' ⟶ S) (σ : G →* Aut X) (hσ : ∀ a : G, (σ a).asIso.hom ≫ sX = sX) (a : G) :
    (pullbackAutAction (sX := sX) g σ hσ a).asIso.hom ≫ pullback.snd sX g = pullback.snd sX g := by
  dsimp only [pullbackAutAction, pullbackAutHom]
  exact pullback.lift_snd _ _ _

/-- Base-change isomorphism
`Proj O[X_T] ×_{Spec O} Spec R' ≅ Proj R'[X_T]` over `Spec R'`. -/
def projMvPolyBaseChangeIso (O R' T : Type) [CommRing O] [CommRing R'] [Algebra O R'] :
    pullback (Proj.toSpecCoeff (homogeneousSubmodule T O))
        (Spec.map (CommRingCat.ofHom (algebraMap O R'))) ≅
      Proj (homogeneousSubmodule T R') :=
  let eO := projSpaceProdSpecIsoProjMvPoly O T
  let g := Spec.map (CommRingCat.ofHom (algebraMap O R'))
  have heO_hom : eO.hom ≫ Proj.toSpecCoeff (homogeneousSubmodule T O) =
      (Limits.prod.snd : New.ProjSpace T ⨯ Spec (.of O) ⟶ Spec (.of O)) :=
    projSpaceProdSpecIsoProjMvPoly_hom_toSpecCoeff O T
  have heO_inv : eO.inv ≫ (Limits.prod.snd : New.ProjSpace T ⨯ Spec (.of O) ⟶ Spec (.of O)) =
      Proj.toSpecCoeff (homogeneousSubmodule T O) := by
    rw [← heO_hom, Iso.inv_hom_id_assoc]
  let ePB : pullback (Proj.toSpecCoeff (homogeneousSubmodule T O)) g ≅
      pullback (Limits.prod.snd : New.ProjSpace T ⨯ Spec (.of O) ⟶ Spec (.of O)) g :=
    { hom := pullback.map _ g _ g eO.inv (𝟙 _) (𝟙 _) (by simpa using heO_inv.symm) (by simp)
      inv := pullback.map _ g _ g eO.hom (𝟙 _) (𝟙 _) (by simpa using heO_hom.symm) (by simp)
      hom_inv_id := by apply pullback.hom_ext <;> simp [eO]
      inv_hom_id := by apply pullback.hom_ext <;> simp [eO] }
  ePB ≪≫ projSpaceProdSpecBaseChangeIso O R' T ≪≫ projSpaceProdSpecIsoProjMvPoly R' T

theorem projMvPolyBaseChangeIso_hom_toSpecCoeff (O R' T : Type) [CommRing O] [CommRing R']
    [Algebra O R'] :
    (projMvPolyBaseChangeIso O R' T).hom ≫ Proj.toSpecCoeff (homogeneousSubmodule T R') =
      pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule T O))
        (Spec.map (CommRingCat.ofHom (algebraMap O R'))) := by
  dsimp only [projMvPolyBaseChangeIso, Iso.trans_hom, projSpaceProdSpecBaseChangeIso]
  rw [Category.assoc, Category.assoc, projSpaceProdSpecIsoProjMvPoly_hom_toSpecCoeff,
    Limits.prod.lift_snd, pullback.lift_snd, Category.comp_id]

end BaseChangeHelpers

section UnramifiedLevelCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Unconditional `S7LevelCoverInput p F 𝔫` constructed by base-changing `MuNGlobalCover U.G 𝔫`
along `U.S.toUnr : U.G.OGlob →+* U.S.OUnr` (works for ANY `m_aux` with `¬ p ∣ m_aux` and ANY
nonzero ideal `𝔫`, even or odd!). -/
def mkS7LevelCoverInputOfSetup {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    S7LevelCoverInput p F 𝔫 := by
  let M := U.G
  let C := mkMuNGlobalCover M 𝔫
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : IsDedekindDomain M.OGlob := M.isDedekindDomain_OGlob
  letI : CharZero M.OGlob := M.charZero_OGlob
  letI : Algebra M.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  haveI : U.S.𝔭.IsPrime := U.S.h𝔭_prime
  let gUnr : Spec (.of U.S.OUnr) ⟶ Spec (.of M.OGlob) :=
    Spec.map (CommRingCat.ofHom (algebraMap M.OGlob U.S.OUnr))
  let Y'_unr : Scheme.{0} := pullback C.sY' gUnr
  haveI hnorm : IsNormalScheme Y'_unr :=
    isNormalScheme_pullback_dedekind_to_adicCompletion U.S.𝔭 U.S.h𝔭_ne_bot C.sY'
  haveI hred : IsReduced Y'_unr := inferInstance
  let sY'_unr : Y'_unr ⟶ Spec (.of U.S.OUnr) := pullback.snd C.sY' gUnr
  let σY'_unr : C.G →* Aut Y'_unr := pullbackAutAction (sX := C.sY') gUnr C.σY' C.hσY'_over
  have hσY'_unr_over : ∀ g : C.G, (σY'_unr g).asIso.hom ≫ sY'_unr = sY'_unr :=
    pullbackAutAction_over (sX := C.sY') gUnr C.σY' C.hσY'_over
  let m : Y'_unr ⟶ pullback (Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr :=
    pullback.map C.sY' gUnr (Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr
      C.f_theta (𝟙 _) (𝟙 _) (by simp [C.hf_over]) (by simp)
  have hpb : IsPullback (pullback.fst C.sY' gUnr) m C.f_theta
      (pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr) := by
    have hcomm : pullback.fst C.sY' gUnr ≫ C.f_theta =
        m ≫ pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr := by
      dsimp only [m]; rw [pullback.lift_fst]
    have houter : IsPullback (pullback.fst C.sY' gUnr)
        (m ≫ pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr)
        (C.f_theta ≫ Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr := by
      have hm_snd : m ≫ pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr =
          pullback.snd C.sY' gUnr := by
        dsimp only [m]; rw [pullback.lift_snd, Category.comp_id]
      rw [hm_snd, C.hf_over]
      exact IsPullback.of_hasPullback C.sY' gUnr
    exact IsPullback.of_bot houter hcomm
      (IsPullback.of_hasPullback (Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr)
  haveI hm_fin : IsFinite m := MorphismProperty.of_isPullback hpb inferInstance
  let eP := projMvPolyBaseChangeIso M.OGlob U.S.OUnr C.σ
  let f_theta_unr : Y'_unr ⟶ Proj (homogeneousSubmodule C.σ U.S.OUnr) := m ≫ eP.hom
  haveI hf_fin : IsFinite f_theta_unr :=
    MorphismProperty.comp_mem @IsFinite _ _ hm_fin inferInstance
  have hf_over : f_theta_unr ≫ Proj.toSpecCoeff (homogeneousSubmodule C.σ U.S.OUnr) = sY'_unr := by
    dsimp only [f_theta_unr, eP, m, sY'_unr]
    rw [Category.assoc, projMvPolyBaseChangeIso_hom_toSpecCoeff, pullback.lift_snd, Category.comp_id]
  exact
    { E := U.E
      G := C.G
      H₁ := C.H₁
      eDia := C.eDia
      σ := C.σ
      Y' := Y'_unr
      sY' := sY'_unr
      σY' := σY'_unr
      hσY'_over := hσY'_unr_over
      f_theta := f_theta_unr
      instFiniteF := hf_fin
      hf_over := hf_over }

/-- Unconditional `S7LevelCoverInput p F 𝔫` (instantiated with `m_aux = 1`). -/
def mkS7LevelCoverInput (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) : S7LevelCoverInput p F 𝔫 :=
  mkS7LevelCoverInputOfSetup
    (mkS7CommonUnramifiedSetup P p 1 (Nat.Prime.not_dvd_one Fact.out)) 𝔫

end UnramifiedLevelCover

end Lib.HilbertModularForms.Silliman.ConstTerm
