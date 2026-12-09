module

public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
public import Lib.HilbertModularForms.Silliman.ConstTerm.DisjointLinearization
public import Lib.HilbertModularForms.Silliman.ConstTerm.FullCover.FullCoverHodge
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLin
public import Lib.HilbertModularForms.Silliman.ConstTerm.LinearizationBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.MuNExactCoverGlobal
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitAbelianOpen
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitHodgeSheafO
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.SchemeBaseChangeNormality
import Mathlib.Tactic.HaveI

/-!
# Gluing and Flat Base-Change Compatibility for `TrueCoverHodgeLinInput`

Links per-orbit `mkOrbitHodgeLinearization` data over `OGlob` to `TrueCoverHodgeLinInput.ofYOrb`
and `S7HodgeSheafOData`:
1. `mkOrbToAug` & `mkOrbToAug_toNull`: restricts a morphism `Y_orb ⟶ M.Y c` into `augMinCompactOpen`
   and records compatibility with `rmMinCompactAugToNull`.
2. `pullback_augMinCompactHodgeOpen_iso_globalHodgeLine`: identifies
   `orbToAug^* (augMinCompactHodgeOpen (M.X c) (M.C_aug c) (M.hA3 c))` with
   `globalHodgeLine U₀ ((rmAbelianScheme (M.X c)).baseChange u) g`.
3. `mkTrueCoverGluedHodgeSheaf` (`ω_glob`), `mkTrueCoverGluedHodgeLin` (`lin_glob`),
   `mkTrueCoverGluedPullbackIso`, `mkTrueCoverGluedFactorHodgeIso` (`horbIso`), and
   `lineBundleClass_mkTrueCoverGluedHodgeSheaf_invariant`.
4. `mkTrueCoverHodgeSheafOData`: flat base change along `U.S.toUnr` (`U.S.flat_toUnr`) producing
   `S7HodgeSheafOData (mkS7LevelCoverInputOfGlobalCover U 𝔫 C) Q`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits NumberField
  TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.FullCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
open scoped Classical Function nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section FactorToAug

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Preimage inclusion `U_orb ≤ toMinCompact⁻¹ (augMinCompactOpen (M.X c) (M.C_aug c))` from
compatibility with `rmMinCompactAugToNull`. -/
theorem opens_le_preimage_augMinCompactOpen (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) {Y_orb : Scheme.{0}}
    (toMinCompact : Y_orb ⟶ M.Y c) (toNull : Y_orb ⟶ (M.C0_aug c).scheme.left)
    (htocomp : toMinCompact ≫ rmMinCompactAugToNull (M.X c) (M.C_aug c) = toNull)
    (U_orb : Y_orb.Opens) (hle : U_orb ≤ toNull ⁻¹ᵁ rmAugCuspLocusCompl (M.C0_aug c)) :
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    U_orb ≤ toMinCompact ⁻¹ᵁ augMinCompactOpen (M.X c) (M.C_aug c) := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  intro x hx
  change rmMinCompactAugToNull (M.X c) (M.C_aug c) (toMinCompact x) ∈
    rmAugCuspLocusCompl (M.C0_aug c)
  rw [← Scheme.Hom.comp_apply, htocomp]
  exact hle hx

/-- Restricted per-orbit factor morphism `orbToAug : U_orb.toScheme ⟶ augMinCompactOpen`. -/
def mkOrbToAug (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    {Y_orb : Scheme.{0}} (toMinCompact : Y_orb ⟶ M.Y c)
    (toNull : Y_orb ⟶ (M.C0_aug c).scheme.left)
    (htocomp : toMinCompact ≫ rmMinCompactAugToNull (M.X c) (M.C_aug c) = toNull)
    (U_orb : Y_orb.Opens) (hle : U_orb ≤ toNull ⁻¹ᵁ rmAugCuspLocusCompl (M.C0_aug c)) :
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    U_orb.toScheme ⟶ (augMinCompactOpen (M.X c) (M.C_aug c)).toScheme :=
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  toMinCompact.resLE (augMinCompactOpen (M.X c) (M.C_aug c)) U_orb
    (opens_le_preimage_augMinCompactOpen M c toMinCompact toNull htocomp U_orb hle)

/-- Compatibility `horbToNull` of `mkOrbToAug` with `rmMinCompactAugToNull`. -/
theorem mkOrbToAug_toNull (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    {Y_orb : Scheme.{0}} (toMinCompact : Y_orb ⟶ M.Y c)
    (toNull : Y_orb ⟶ (M.C0_aug c).scheme.left)
    (htocomp : toMinCompact ≫ rmMinCompactAugToNull (M.X c) (M.C_aug c) = toNull)
    (U_orb : Y_orb.Opens) (hle : U_orb ≤ toNull ⁻¹ᵁ rmAugCuspLocusCompl (M.C0_aug c)) :
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    mkOrbToAug M c toMinCompact toNull htocomp U_orb hle ≫
        (augMinCompactOpen (M.X c) (M.C_aug c)).ι ≫
        rmMinCompactAugToNull (M.X c) (M.C_aug c) =
      U_orb.ι ≫ toNull := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  dsimp only [mkOrbToAug]
  rw [Scheme.Hom.resLE_comp_ι_assoc, htocomp]

/-- Canonical identification of `orbToAug^* (augMinCompactHodgeOpen (M.X c) (M.C_aug c) (M.hA3 c))`
with `globalHodgeLine U₀ ((rmAbelianScheme (M.X c)).baseChange u) g` whenever `u = orbToAug ≫ φ`. -/
theorem pullback_augMinCompactHodgeOpen_iso_globalHodgeLine
    (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    {U₀ : Scheme.{0}}
    (orbToAug : letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
      U₀ ⟶ (augMinCompactOpen (M.X c) (M.C_aug c)).toScheme)
    (u : U₀ ⟶ (M.X c).U_ab.toScheme)
    (hu : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
      letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
      orbToAug ≫ finiteToAbelianOfRmMinCompactAug (M.X c) (M.C_aug c) (M.hA3 c) = u) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
    haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (M.X c)).toOver.hom :=
      (M.X c).relDim
    haveI : SmoothOfRelativeDimension (Module.finrank ℚ F)
        ((rmAbelianScheme (M.X c)).baseChange u).toOver.hom :=
      smooth_baseChange (rmAbelianScheme (M.X c)) (Module.finrank ℚ F) u
    Nonempty (((InvertibleSheaf.pullback orbToAug).obj
        (augMinCompactHodgeOpen (M.X c) (M.C_aug c) (M.hA3 c))).obj ≅
      (globalHodgeLine U₀ ((rmAbelianScheme (M.X c)).baseChange u) (Module.finrank ℚ F)).obj) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  let φ := finiteToAbelianOfRmMinCompactAug (M.X c) (M.C_aug c) (M.hA3 c)
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (M.X c)).toOver.hom :=
    (M.X c).relDim
  have : SmoothOfRelativeDimension (Module.finrank ℚ F)
      ((rmAbelianScheme (M.X c)).baseChange u).toOver.hom :=
    smooth_baseChange (rmAbelianScheme (M.X c)) (Module.finrank ℚ F) u
  have hcls : LineBundleClass.mk ((InvertibleSheaf.pullback orbToAug).obj
        (augMinCompactHodgeOpen (M.X c) (M.C_aug c) (M.hA3 c))) =
      LineBundleClass.mk
        (globalHodgeLine U₀ ((rmAbelianScheme (M.X c)).baseChange u) (Module.finrank ℚ F)) := by
    have h1 : LineBundleClass.mk (augMinCompactHodgeOpen (M.X c) (M.C_aug c) (M.hA3 c)) =
        LineBundleClass.pullback φ (LineBundleClass.mk
          (globalHodgeLine (M.X c).U_ab.toScheme (rmAbelianScheme (M.X c))
            (Module.finrank ℚ F))) := (LineBundleClass.pullback_mk _ _).symm
    rw [← LineBundleClass.pullback_mk, h1, LineBundleClass.pullback_comp, hu,
      LineBundleClass.pullback_mk]
    exact LineBundleClass.mk_eq_mk_iff.mpr
      ⟨((ObjectProperty.ι _).mapIso
        (globalHodgeLineBaseChangeIso u (rmAbelianScheme (M.X c)) (Module.finrank ℚ F)))⟩
  exact LineBundleClass.mk_eq_mk_iff.mp hcls

end FactorToAug

section DisjointOrbitGluing

variable {U_glob : Scheme.{0}} {G : Type} [Group G] (σ_glob : G →* Aut U_glob)
  {O : Type} {Q : O → Type}
  (W : (Σ o : O, Q o) → U_glob.Opens)
  (hdisj : Pairwise (Disjoint on W)) (hcover : ⨆ idx, W idx = ⊤)
  (U₀ : O → Scheme.{0}) (subIso : ∀ idx : Σ o : O, Q o, (W idx).toScheme ≅ U₀ idx.1)
  (ω₀ : ∀ o : O, InvertibleSheaf (U₀ o))

/-- Glued Hodge invertible sheaf `ω_glob : InvertibleSheaf U_glob` from per-orbit `ω₀ o` across
the disjoint open cover `W ⟨o, q⟩ ≅ U₀ o`. -/
def mkTrueCoverGluedHodgeSheaf : InvertibleSheaf U_glob :=
  invertibleSheafDisjointGlue W hdisj hcover
    fun idx ↦ (InvertibleSheaf.pullback (subIso idx).hom).obj (ω₀ idx.1)

/-- Glued `G`-linearization `lin_glob : SheafLinearization σ_glob ω_glob.obj` via
`DisjointFiberLinData.toSheafLinearization`. -/
def mkTrueCoverGluedHodgeLin
    (B : O → Type) [∀ o, Group (B o)]
    (σ₀ : ∀ o, B o →* Aut (U₀ o))
    (lin₀ : ∀ o, SheafLinearization (σ₀ o) (ω₀ o).obj)
    (D : DisjointFiberLinData σ_glob W U₀ (fun idx ↦ (subIso idx).hom)
      (fun o ↦ (ω₀ o).obj) B σ₀ lin₀) :
    SheafLinearization σ_glob
      (mkTrueCoverGluedHodgeSheaf W hdisj hcover U₀ subIso ω₀).obj :=
  D.toSheafLinearization

/-- Canonical pullback isomorphism identifying `((subIso ⟨o, q⟩).inv ≫ (W ⟨o, q⟩).ι)^* ω_glob`
with `ω₀ o` on every component `⟨o, q⟩`. -/
theorem mkTrueCoverGluedPullbackIso (o : O) (q : Q o) :
    Nonempty (((InvertibleSheaf.pullback ((subIso ⟨o, q⟩).inv ≫ (W ⟨o, q⟩).ι)).obj
        (mkTrueCoverGluedHodgeSheaf W hdisj hcover U₀ subIso ω₀)).obj ≅
      (ω₀ o).obj) := by
  have hcls : LineBundleClass.mk
        ((InvertibleSheaf.pullback ((subIso ⟨o, q⟩).inv ≫ (W ⟨o, q⟩).ι)).obj
          (mkTrueCoverGluedHodgeSheaf W hdisj hcover U₀ subIso ω₀)) =
      LineBundleClass.mk (ω₀ o) := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_comp]
    dsimp only [mkTrueCoverGluedHodgeSheaf]
    rw [pullback_invertibleSheafDisjointGlue, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp, Iso.inv_hom_id, LineBundleClass.pullback_id]
  exact LineBundleClass.mk_eq_mk_iff.mp hcls

/-- **Exact `horbIso` adapter for `TrueCoverHodgeLinInput.ofYOrb`:** from a per-orbit Hodge
isomorphism `orbToAug^* L ≅ ω₀ o` on `U₀ o`, produces the glued-sheaf comparison isomorphism
`orbToAug^* L ≅ ((subIso ⟨o, q⟩).inv ≫ (W ⟨o, q⟩).ι)^* ω_glob` for all `o, q`. -/
theorem mkTrueCoverGluedFactorHodgeIso {V : Scheme.{0}} (o : O) (q : Q o)
    (orbToAug : U₀ o ⟶ V) (L : InvertibleSheaf V)
    (hiso : Nonempty (((InvertibleSheaf.pullback orbToAug).obj L).obj ≅ (ω₀ o).obj)) :
    Nonempty (((InvertibleSheaf.pullback orbToAug).obj L).obj ≅
      ((InvertibleSheaf.pullback ((subIso ⟨o, q⟩).inv ≫ (W ⟨o, q⟩).ι)).obj
        (mkTrueCoverGluedHodgeSheaf W hdisj hcover U₀ subIso ω₀)).obj) := by
  obtain ⟨e₁⟩ := hiso
  obtain ⟨e₂⟩ := mkTrueCoverGluedPullbackIso W hdisj hcover U₀ subIso ω₀ o q
  exact ⟨e₁ ≪≫ e₂.symm⟩

/-- Strict `G`-invariance of `LineBundleClass.mk ω_glob` from `B o`-invariance of `ω₀ o`. -/
theorem lineBundleClass_mkTrueCoverGluedHodgeSheaf_invariant
    (B : O → Type) [∀ o, Group (B o)]
    (σ₀ : ∀ o, B o →* Aut (U₀ o))
    (lin₀ : ∀ o, SheafLinearization (σ₀ o) (ω₀ o).obj)
    (D : DisjointFiberLinData σ_glob W U₀ (fun idx ↦ (subIso idx).hom)
      (fun o ↦ (ω₀ o).obj) B σ₀ lin₀)
    (hinv₀ : ∀ o (b : B o),
      LineBundleClass.pullback (σ₀ o b⁻¹).asIso.hom (LineBundleClass.mk (ω₀ o)) =
        LineBundleClass.mk (ω₀ o))
    (g : G) :
    LineBundleClass.pullback (σ_glob g⁻¹).asIso.hom
        (LineBundleClass.mk (mkTrueCoverGluedHodgeSheaf W hdisj hcover U₀ subIso ω₀)) =
      LineBundleClass.mk (mkTrueCoverGluedHodgeSheaf W hdisj hcover U₀ subIso ω₀) := by
  rw [LineBundleClass.pullback_mk]
  refine lineBundleClass_eq_of_disjointOpenCover W hdisj hcover _ _ fun idx ↦ ?_
  let idx' : Σ o : O, Q o := ⟨idx.1, D.actQ idx.1 g⁻¹ idx.2⟩
  rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, ← D.hφ g⁻¹ idx,
    ← LineBundleClass.pullback_comp]
  dsimp only [mkTrueCoverGluedHodgeSheaf]
  rw [pullback_invertibleSheafDisjointGlue, pullback_invertibleSheafDisjointGlue]
  rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp, D.hcomm g idx, ← LineBundleClass.pullback_comp,
    hinv₀ idx.1 (D.γ g idx)]

end DisjointOrbitGluing

section FlatBaseChangeOData

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- **Flat base-change adapter `mkTrueCoverHodgeSheafOData`:** turns ANY `MuNGlobalCover U.G 𝔫`
equipped with an invariant dense codim-`≥ 2` open `U_glob` over `OGlob` and a linearized invertible
sheaf `(ω_glob, lin_glob)` into `S7HodgeSheafOData (mkS7LevelCoverInputOfGlobalCover U 𝔫 C) Q`
over `O_unr` via flat base change along `U.S.toUnr` (`U.S.flat_toUnr`). -/
def mkTrueCoverHodgeSheafOData (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (C : MuNGlobalCover U.G 𝔫)
    (Q : S7QuotientProjModel (mkS7LevelCoverInputOfGlobalCover U 𝔫 C))
    (U_glob : C.Y'.Opens)
    (hU_glob_inv : U_glob.IsInvariant C.σY')
    (hU_glob_dense : Dense (U_glob : Set C.Y'))
    (hU_glob_codim : ∀ x ∉ U_glob, 2 ≤ Order.coheight x)
    (ω_glob : InvertibleSheaf U_glob.toScheme)
    (lin_glob : SheafLinearization (restrictAction C.σY' hU_glob_inv) ω_glob.obj)
    (m : ℕ) (hm : 0 < m) :
    S7HodgeSheafOData (mkS7LevelCoverInputOfGlobalCover U 𝔫 C) Q := by
  let M := U.G
  let L := mkS7LevelCoverInputOfGlobalCover U 𝔫 C
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : IsDedekindDomain M.OGlob := M.isDedekindDomain_OGlob
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  letI : CharZero M.OGlob := M.charZero_OGlob
  letI : Algebra M.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  haveI : U.S.𝔭.IsPrime := U.S.h𝔭_prime
  let gUnr : Spec (.of U.S.OUnr) ⟶ Spec (.of M.OGlob) :=
    Spec.map (CommRingCat.ofHom (algebraMap M.OGlob U.S.OUnr))
  haveI : Flat gUnr := Flat.SpecMap_iff.mpr U.S.flat_toUnr
  let p_unr : L.Y' ⟶ C.Y' := pullback.fst C.sY' gUnr
  haveI : Flat p_unr :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback C.sY' gUnr).flip inferInstance
  haveI : IsLocallyNoetherian C.Y' := LocallyOfFiniteType.isLocallyNoetherian C.sY'
  haveI : IsProper L.sY' := by
    rw [← L.hf_over]
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance
      (isProper_proj_toSpecCoeff L.E.O' L.σ)
  haveI : IsLocallyNoetherian L.Y' := LocallyOfFiniteType.isLocallyNoetherian L.sY'
  let U' : L.Y'.Opens := p_unr ⁻¹ᵁ U_glob
  have hU'_inv : U'.IsInvariant L.σY' :=
    isInvariant_preimage_pullbackAutAction gUnr C.σY' C.hσY'_over hU_glob_inv
  have hU'_dense : Dense (U' : Set L.Y') :=
    dense_preimage_of_flat_noetherian p_unr hU_glob_dense
  have hU'_codim : ∀ x ∉ U', 2 ≤ Order.coheight x :=
    two_le_coheight_preimage_of_flat p_unr hU_glob_codim
  let pU : U'.toScheme ⟶ U_glob.toScheme := p_unr.resLE U_glob U' le_rfl
  have hpU_eq : ∀ g : L.G,
      (restrictAction L.σY' hU'_inv g).asIso.hom ≫ pU =
        pU ≫ (restrictAction C.σY' hU_glob_inv g).asIso.hom := fun g ↦ by
    rw [← cancel_mono U_glob.ι, Category.assoc, Category.assoc]
    have hr1 : (restrictAction C.σY' hU_glob_inv g).asIso.hom ≫ U_glob.ι =
        U_glob.ι ≫ (C.σY' g).asIso.hom := restrictAction_hom_ι C.σY' hU_glob_inv g
    have hr2 : (restrictAction L.σY' hU'_inv g).asIso.hom ≫ U'.ι =
        U'.ι ≫ (L.σY' g).asIso.hom := restrictAction_hom_ι L.σY' hU'_inv g
    rw [hr1]
    dsimp only [pU]
    rw [Scheme.Hom.resLE_comp_ι, ← Category.assoc, hr2, Category.assoc,
      Scheme.Hom.resLE_comp_ι_assoc]
    exact congrArg (U'.ι ≫ ·)
      (pullback.lift_fst (pullback.fst C.sY' gUnr ≫ (C.σY' g).asIso.hom)
        (pullback.snd C.sY' gUnr) (by rw [Category.assoc, C.hσY'_over g, pullback.condition]))
  have hNormY' : IsNormalScheme L.Y' :=
    isNormalScheme_pullback_dedekind_to_adicCompletion U.S.𝔭 U.S.h𝔭_ne_bot C.sY'
  exact
    { hNormalY' := hNormY'
      U' := U'
      hU'_inv := hU'_inv
      hU'_dense := hU'_dense
      hU'_codim := hU'_codim
      ω := (InvertibleSheaf.pullback pU).obj ω_glob
      linω := lin_glob.pullback pU hpU_eq
      m := m
      hm := hm }

end FlatBaseChangeOData

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
