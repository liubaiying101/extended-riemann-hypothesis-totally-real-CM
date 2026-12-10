module

public import Lib.HilbertModularForms.Silliman.ConstTerm.LinearizationBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.YTrueOpen
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TrueLevelCover
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.SchemeBaseChangeNormality
import Mathlib.Tactic.HaveI

/-!
# `O_unr` Base Change of the Abelian Open and Codimension `≥ 2`

Base-changes `yTrueAbelianOpenOfField U.G 𝔫 D` along `U.S.toUnr : U.G.OGlob →+* U.S.OUnr`:
1. `*OfField`: generic in any orbit function-field family `D`;
2. `*OfFam`: untwisted torsion family `T` (`levelCoverOfFam U 𝔫 T`);
3. `levelCoverTrue*` and `mkS7HodgeSheafODataTrue`: specialized to the twisted `μ`-model cover
   `levelCoverTrue U 𝔫 = levelCoverOfField U 𝔫 (orbitFieldFamμ U.G 𝔫)` over `L^μ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits NumberField
  TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section TrueCoverCodim

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Bundled normality and invariant-dense-codimension-`≥ 2` open data for an `S7LevelCoverInput`,
matching the fields `hNormalY'`, `U'`, `hU'_inv`, `hU'_dense`, `hU'_codim` of `S7HodgeSheafOData`. -/
structure S7LevelCoverOpenData {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (L : S7LevelCoverInput p F 𝔫) : Type 2 where
  hNormalY' : IsNormalScheme L.Y'
  U' : L.Y'.Opens
  hU'_inv : U'.IsInvariant L.σY'
  hU'_dense : Dense (U' : Set L.Y')
  hU'_codim : ∀ x ∉ U', 2 ≤ Order.coheight x

/-! ### Core `O_unr` base-change theorems for any orbit function-field family `D` -/

/-- Flat base-change projection `(levelCoverOfField U 𝔫 D).Y' ⟶ yTrueOfField U.G 𝔫 D`. -/
def levelCoverOfFieldToGlobal (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    (levelCoverOfField U 𝔫 D).Y' ⟶ yTrueOfField U.G 𝔫 D :=
  letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  pullback.fst (trueGlobalCoverOfField U.G 𝔫 D).sY'
    (Spec.map (CommRingCat.ofHom (algebraMap U.G.OGlob U.S.OUnr)))

theorem flat_levelCoverOfFieldToGlobal (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    Flat (levelCoverOfFieldToGlobal U 𝔫 D) := by
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let gUnr : Spec (.of U.S.OUnr) ⟶ Spec (.of U.G.OGlob) :=
    Spec.map (CommRingCat.ofHom (algebraMap U.G.OGlob U.S.OUnr))
  have : Flat gUnr := Flat.SpecMap_iff.mpr U.S.flat_toUnr
  exact MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (trueGlobalCoverOfField U.G 𝔫 D).sY' gUnr).flip inferInstance

/-- Base-changed abelian open `U' ⊆ (levelCoverOfField U 𝔫 D).Y'`. -/
def levelCoverOfFieldAbelianOpen (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    (levelCoverOfField U 𝔫 D).Y'.Opens :=
  levelCoverOfFieldToGlobal U 𝔫 D ⁻¹ᵁ yTrueAbelianOpenOfField U.G 𝔫 D

theorem isNormalScheme_levelCoverOfField (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    IsNormalScheme (levelCoverOfField U 𝔫 D).Y' := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsDedekindDomain U.G.OGlob := U.G.isDedekindDomain_OGlob
  let : CharZero U.G.OGlob := U.G.charZero_OGlob
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  have : U.S.𝔭.IsPrime := U.S.h𝔭_prime
  exact isNormalScheme_pullback_dedekind_to_adicCompletion U.S.𝔭 U.S.h𝔭_ne_bot
    (trueGlobalCoverOfField U.G 𝔫 D).sY'

theorem isInvariant_levelCoverOfFieldAbelianOpen (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    (levelCoverOfFieldAbelianOpen U 𝔫 D).IsInvariant (levelCoverOfField U 𝔫 D).σY' := by
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let gUnr : Spec (.of U.S.OUnr) ⟶ Spec (.of U.G.OGlob) :=
    Spec.map (CommRingCat.ofHom (algebraMap U.G.OGlob U.S.OUnr))
  exact isInvariant_preimage_pullbackAutAction gUnr (trueGlobalCoverOfField U.G 𝔫 D).σY'
    (trueGlobalCoverOfField U.G 𝔫 D).hσY'_over (isInvariant_yTrueAbelianOpenOfField U.G 𝔫 D)

theorem dense_levelCoverOfFieldAbelianOpen (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    Dense (levelCoverOfFieldAbelianOpen U 𝔫 D : Set (levelCoverOfField U 𝔫 D).Y') := by
  let M := U.G
  let L := levelCoverOfField U 𝔫 D
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  have : Flat (levelCoverOfFieldToGlobal U 𝔫 D) := flat_levelCoverOfFieldToGlobal U 𝔫 D
  have : IsProper (yTrueBaseOfField M 𝔫 D) := isProper_yTrueBaseOfField M 𝔫 D
  have : IsLocallyNoetherian (yTrueOfField M 𝔫 D) :=
    LocallyOfFiniteType.isLocallyNoetherian (yTrueBaseOfField M 𝔫 D)
  have : IsProper L.sY' := by
    rw [← L.hf_over]
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance
      (isProper_proj_toSpecCoeff L.E.O' L.σ)
  have : IsLocallyNoetherian L.Y' := LocallyOfFiniteType.isLocallyNoetherian L.sY'
  exact dense_preimage_of_flat_noetherian (levelCoverOfFieldToGlobal U 𝔫 D)
    (dense_yTrueAbelianOpenOfField M 𝔫 D)

theorem two_le_coheight_levelCoverOfFieldAbelianOpen (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    ∀ x ∉ levelCoverOfFieldAbelianOpen U 𝔫 D, 2 ≤ Order.coheight x := by
  have : Flat (levelCoverOfFieldToGlobal U 𝔫 D) := flat_levelCoverOfFieldToGlobal U 𝔫 D
  exact two_le_coheight_preimage_of_flat (levelCoverOfFieldToGlobal U 𝔫 D)
    (two_le_coheight_yTrueAbelianOpenOfField hg U.G 𝔫 D)

/-- Restricted base-change projection `U'.toScheme ⟶ (yTrueAbelianOpenOfField U.G 𝔫 D).toScheme`. -/
def levelCoverOfFieldOpenProj (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    (levelCoverOfFieldAbelianOpen U 𝔫 D).toScheme ⟶ (yTrueAbelianOpenOfField U.G 𝔫 D).toScheme :=
  (levelCoverOfFieldToGlobal U 𝔫 D).resLE (yTrueAbelianOpenOfField U.G 𝔫 D)
    (levelCoverOfFieldAbelianOpen U 𝔫 D) le_rfl

theorem levelCoverOfFieldOpenProj_act (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData U.G 𝔫 (orbitBaseClass 𝔫 o))
    (g : TrueCoverGroup U.G 𝔫) :
    (restrictAction (levelCoverOfField U 𝔫 D).σY'
        (isInvariant_levelCoverOfFieldAbelianOpen U 𝔫 D) g).asIso.hom ≫
        levelCoverOfFieldOpenProj U 𝔫 D =
      levelCoverOfFieldOpenProj U 𝔫 D ≫
        (restrictAction (yTrueActOfField U.G 𝔫 D)
          (isInvariant_yTrueAbelianOpenOfField U.G 𝔫 D) g).asIso.hom := by
  let C := trueGlobalCoverOfField U.G 𝔫 D
  let gC : C.G := g
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let gUnr : Spec (.of U.S.OUnr) ⟶ Spec (.of U.G.OGlob) :=
    Spec.map (CommRingCat.ofHom (algebraMap U.G.OGlob U.S.OUnr))
  let U_glob : C.Y'.Opens := yTrueAbelianOpenOfField U.G 𝔫 D
  let hU_glob : U_glob.IsInvariant C.σY' := isInvariant_yTrueAbelianOpenOfField U.G 𝔫 D
  let p_unr : pullback C.sY' gUnr ⟶ C.Y' := pullback.fst C.sY' gUnr
  let σ_unr := pullbackAutAction (sX := C.sY') gUnr C.σY' C.hσY'_over
  let U' : (pullback C.sY' gUnr).Opens := p_unr ⁻¹ᵁ U_glob
  let hU' : U'.IsInvariant σ_unr := isInvariant_levelCoverOfFieldAbelianOpen U 𝔫 D
  change (restrictAction σ_unr hU' gC).asIso.hom ≫ p_unr.resLE U_glob U' le_rfl =
    p_unr.resLE U_glob U' le_rfl ≫ (restrictAction C.σY' hU_glob gC).asIso.hom
  rw [← cancel_mono U_glob.ι, Category.assoc, Category.assoc,
    restrictAction_hom_ι C.σY' hU_glob gC, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
    restrictAction_hom_ι σ_unr hU' gC, Category.assoc, Scheme.Hom.resLE_comp_ι_assoc]
  exact congrArg (U'.ι ≫ ·)
    (pullback.lift_fst (pullback.fst C.sY' gUnr ≫ (C.σY' gC).asIso.hom)
      (pullback.snd C.sY' gUnr) (by rw [Category.assoc, C.hσY'_over gC, pullback.condition]))

/-- Bundled unconditional open + codimension-`≥ 2` data for `levelCoverOfField U 𝔫 D`. -/
def levelCoverOfFieldOpenData (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    S7LevelCoverOpenData (levelCoverOfField U 𝔫 D) where
  hNormalY' := isNormalScheme_levelCoverOfField U 𝔫 D
  U' := levelCoverOfFieldAbelianOpen U 𝔫 D
  hU'_inv := isInvariant_levelCoverOfFieldAbelianOpen U 𝔫 D
  hU'_dense := dense_levelCoverOfFieldAbelianOpen U 𝔫 D
  hU'_codim := two_le_coheight_levelCoverOfFieldAbelianOpen hg U 𝔫 D

/-- Assembles `S7HodgeSheafOData (levelCoverOfField U 𝔫 D) Q` from any global linearized invertible
sheaf on `(yTrueAbelianOpenOfField U.G 𝔫 D).toScheme`. -/
def mkS7HodgeSheafODataOfField (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData U.G 𝔫 (orbitBaseClass 𝔫 o))
    (Q : S7QuotientProjModel (levelCoverOfField U 𝔫 D))
    (ω_glob : InvertibleSheaf (yTrueAbelianOpenOfField U.G 𝔫 D).toScheme)
    (lin_glob : SheafLinearization
      (restrictAction (yTrueActOfField U.G 𝔫 D)
        (isInvariant_yTrueAbelianOpenOfField U.G 𝔫 D)) ω_glob.obj)
    (m : ℕ) (hm : 0 < m) : S7HodgeSheafOData (levelCoverOfField U 𝔫 D) Q where
  hNormalY' := isNormalScheme_levelCoverOfField U 𝔫 D
  U' := levelCoverOfFieldAbelianOpen U 𝔫 D
  hU'_inv := isInvariant_levelCoverOfFieldAbelianOpen U 𝔫 D
  hU'_dense := dense_levelCoverOfFieldAbelianOpen U 𝔫 D
  hU'_codim := two_le_coheight_levelCoverOfFieldAbelianOpen hg U 𝔫 D
  ω := (InvertibleSheaf.pullback (levelCoverOfFieldOpenProj U 𝔫 D)).obj ω_glob
  linω := lin_glob.pullback (levelCoverOfFieldOpenProj U 𝔫 D) (levelCoverOfFieldOpenProj_act U 𝔫 D)
  m := m
  hm := hm

/-! ### Generic torsion family `T` (`levelCoverOfFam U 𝔫 T`) -/

abbrev levelCoverOfFamToGlobal (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (T : TorsFam P 𝔫) : (levelCoverOfFam U 𝔫 T).Y' ⟶ yTrue U.G 𝔫 T :=
  levelCoverOfFieldToGlobal U 𝔫 (fun o ↦ orbitFieldDataOfFam U.G 𝔫 (orbitBaseClass 𝔫 o) T)
theorem flat_levelCoverOfFamToGlobal (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (T : TorsFam P 𝔫) : Flat (levelCoverOfFamToGlobal U 𝔫 T) :=
  flat_levelCoverOfFieldToGlobal U 𝔫 (fun o ↦ orbitFieldDataOfFam U.G 𝔫 (orbitBaseClass 𝔫 o) T)
abbrev levelCoverOfFamAbelianOpen (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (T : TorsFam P 𝔫) : (levelCoverOfFam U 𝔫 T).Y'.Opens :=
  levelCoverOfFieldAbelianOpen U 𝔫 (fun o ↦ orbitFieldDataOfFam U.G 𝔫 (orbitBaseClass 𝔫 o) T)
theorem isNormalScheme_levelCoverOfFam (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (T : TorsFam P 𝔫) : IsNormalScheme (levelCoverOfFam U 𝔫 T).Y' :=
  isNormalScheme_levelCoverOfField U 𝔫 (fun o ↦ orbitFieldDataOfFam U.G 𝔫 (orbitBaseClass 𝔫 o) T)
theorem isInvariant_levelCoverOfFamAbelianOpen (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (T : TorsFam P 𝔫) :
    (levelCoverOfFamAbelianOpen U 𝔫 T).IsInvariant (levelCoverOfFam U 𝔫 T).σY' :=
  isInvariant_levelCoverOfFieldAbelianOpen U 𝔫
    (fun o ↦ orbitFieldDataOfFam U.G 𝔫 (orbitBaseClass 𝔫 o) T)
theorem dense_levelCoverOfFamAbelianOpen (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (T : TorsFam P 𝔫) :
    Dense (levelCoverOfFamAbelianOpen U 𝔫 T : Set (levelCoverOfFam U 𝔫 T).Y') :=
  dense_levelCoverOfFieldAbelianOpen U 𝔫 (fun o ↦ orbitFieldDataOfFam U.G 𝔫 (orbitBaseClass 𝔫 o) T)
theorem two_le_coheight_levelCoverOfFamAbelianOpen (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (T : TorsFam P 𝔫) :
    ∀ x ∉ levelCoverOfFamAbelianOpen U 𝔫 T, 2 ≤ Order.coheight x :=
  two_le_coheight_levelCoverOfFieldAbelianOpen hg U 𝔫
    (fun o ↦ orbitFieldDataOfFam U.G 𝔫 (orbitBaseClass 𝔫 o) T)
abbrev levelCoverOfFamOpenProj (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (T : TorsFam P 𝔫) :
    (levelCoverOfFamAbelianOpen U 𝔫 T).toScheme ⟶ (yTrueAbelianOpen U.G 𝔫 T).toScheme :=
  levelCoverOfFieldOpenProj U 𝔫 (fun o ↦ orbitFieldDataOfFam U.G 𝔫 (orbitBaseClass 𝔫 o) T)
theorem levelCoverOfFamOpenProj_act (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (T : TorsFam P 𝔫) (g : TrueCoverGroup U.G 𝔫) :
    (restrictAction (levelCoverOfFam U 𝔫 T).σY'
        (isInvariant_levelCoverOfFamAbelianOpen U 𝔫 T) g).asIso.hom ≫
        levelCoverOfFamOpenProj U 𝔫 T =
      levelCoverOfFamOpenProj U 𝔫 T ≫
        (restrictAction (yTrueAct U.G 𝔫 T) (isInvariant_yTrueAbelianOpen U.G 𝔫 T) g).asIso.hom :=
  levelCoverOfFieldOpenProj_act U 𝔫 (fun o ↦ orbitFieldDataOfFam U.G 𝔫 (orbitBaseClass 𝔫 o) T) g
def levelCoverOfFamOpenData (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (T : TorsFam P 𝔫) :
    S7LevelCoverOpenData (levelCoverOfFam U 𝔫 T) :=
  levelCoverOfFieldOpenData hg U 𝔫 (fun o ↦ orbitFieldDataOfFam U.G 𝔫 (orbitBaseClass 𝔫 o) T)
def mkS7HodgeSheafODataOfFam (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (T : TorsFam P 𝔫)
    (Q : S7QuotientProjModel (levelCoverOfFam U 𝔫 T))
    (ω_glob : InvertibleSheaf (yTrueAbelianOpen U.G 𝔫 T).toScheme)
    (lin_glob : SheafLinearization
      (restrictAction (yTrueAct U.G 𝔫 T) (isInvariant_yTrueAbelianOpen U.G 𝔫 T)) ω_glob.obj)
    (m : ℕ) (hm : 0 < m) : S7HodgeSheafOData (levelCoverOfFam U 𝔫 T) Q :=
  mkS7HodgeSheafODataOfField hg U 𝔫 (fun o ↦ orbitFieldDataOfFam U.G 𝔫 (orbitBaseClass 𝔫 o) T) Q
    ω_glob lin_glob m hm

/-! ### Specializations to twisted `μ`-model `levelCoverTrue U 𝔫` -/

/-- Flat base-change projection `(levelCoverTrue U 𝔫).Y' ⟶ yTrueμ U.G 𝔫`. -/
abbrev levelCoverTrueToGlobal (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    (levelCoverTrue U 𝔫).Y' ⟶ yTrueμ U.G 𝔫 :=
  levelCoverOfFieldToGlobal U 𝔫 (orbitFieldFamμ U.G 𝔫)

/-- Base-changed abelian open `U' ⊆ (levelCoverTrue U 𝔫).Y'`. -/
abbrev levelCoverTrueAbelianOpen (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    (levelCoverTrue U 𝔫).Y'.Opens :=
  levelCoverOfFieldAbelianOpen U 𝔫 (orbitFieldFamμ U.G 𝔫)

theorem isNormalScheme_levelCoverTrue (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) : IsNormalScheme (levelCoverTrue U 𝔫).Y' :=
  isNormalScheme_levelCoverOfField U 𝔫 (orbitFieldFamμ U.G 𝔫)

theorem isInvariant_levelCoverTrueAbelianOpen (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    (levelCoverTrueAbelianOpen U 𝔫).IsInvariant (levelCoverTrue U 𝔫).σY' :=
  isInvariant_levelCoverOfFieldAbelianOpen U 𝔫 (orbitFieldFamμ U.G 𝔫)

theorem dense_levelCoverTrueAbelianOpen (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    Dense (levelCoverTrueAbelianOpen U 𝔫 : Set (levelCoverTrue U 𝔫).Y') :=
  dense_levelCoverOfFieldAbelianOpen U 𝔫 (orbitFieldFamμ U.G 𝔫)

/-- **Unconditional boundary codimension `≥ 2` on `levelCoverTrue U 𝔫`** (`2 ≤ [F : ℚ]`). -/
theorem two_le_coheight_levelCoverTrueAbelianOpen (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    ∀ x ∉ levelCoverTrueAbelianOpen U 𝔫, 2 ≤ Order.coheight x :=
  two_le_coheight_levelCoverOfFieldAbelianOpen hg U 𝔫 (orbitFieldFamμ U.G 𝔫)

/-- Bundled unconditional open + codimension-`≥ 2` data for `levelCoverTrue U 𝔫`. -/
def levelCoverTrueOpenData (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    S7LevelCoverOpenData (levelCoverTrue U 𝔫) :=
  levelCoverOfFieldOpenData hg U 𝔫 (orbitFieldFamμ U.G 𝔫)

/-- Assembles `S7HodgeSheafOData (levelCoverTrue U 𝔫) Q` from any global linearized invertible
sheaf on `(yTrueAbelianOpenμ U.G 𝔫).toScheme`. -/
def mkS7HodgeSheafODataTrue (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (Q : S7QuotientProjModel (levelCoverTrue U 𝔫))
    (ω_glob : InvertibleSheaf (yTrueAbelianOpenμ U.G 𝔫).toScheme)
    (lin_glob : SheafLinearization
      (restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)) ω_glob.obj)
    (m : ℕ) (hm : 0 < m) : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q :=
  mkS7HodgeSheafODataOfField hg U 𝔫 (orbitFieldFamμ U.G 𝔫) Q ω_glob lin_glob m hm

end TrueCoverCodim

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
