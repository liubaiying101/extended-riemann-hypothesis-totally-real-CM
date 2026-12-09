module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonFrontier
public import Lib.HilbertModularForms.Silliman.ConstTerm.DisjointLinearization
public import Lib.HilbertModularForms.Silliman.ConstTerm.ExactCoverAbelianOpen
public import Lib.HilbertModularForms.Silliman.ConstTerm.LinearizationBaseChange
public import Lib.HilbertModularForms.Silliman.Rationality.Interface
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.SchemeBaseChangeNormality
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# `G`-Linearized Hodge Sheaf `ω_{U'}` and `S7HodgeSheafOData` on the Exact `μ_𝔫`-Cover

Constructs `S7HodgeSheafOData L Q` from:
1. `s7CommonKeyFormulaPkg_of_hodgeKey`: promotes `CharZeroHodgeKeyProp` to
   `S7CommonKeyFormulaPkg M` over a common base `M.OGlob`.
2. `exactCoverHodgeSheaf` & `exactCoverHodgeLin`: glues `orbitGaloisHodgeOpen M 𝔫 c₀ (1, 1)` and
   its per-orbit `OrbitBorelGroup`-linearization across `(o, q)` via `invertibleSheafDisjointGlue`
   and `DisjointFiberLinData.toSheafLinearization`.
3. `mkS7HodgeSheafOData`: flat base change along `U.S.toUnr` (`U.S.flat_toUnr`) via
   `SheafLinearization.pullback`, producing `S7HodgeSheafOData L Q`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits NumberField
  TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Function nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section KeyFormula

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Upgrades Track `S8a`'s `CharZeroHodgeKeyProp` directly into `S7CommonKeyFormulaPkg M`. -/
def s7CommonKeyFormulaPkg_of_hodgeKey {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (hg : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (hKey : Rationality.CharZeroHodgeKeyProp) :
    S7CommonKeyFormulaPkg M where
  keyFormula c := by
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
    exact Rationality.charZeroKeyFormulaPkg_of_prop hKey hg M.hιO (M.X c) (M.C_aug c) (M.hA3 c)

end KeyFormula

section ExactCoverHodgeGluing

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Glued Hodge invertible sheaf `ω_glob` on `(exactCoverAbelianOpen M 𝔫 KD).toScheme`. -/
def exactCoverHodgeSheaf (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o)) :
    InvertibleSheaf (exactCoverAbelianOpen M 𝔫 KD).toScheme :=
  invertibleSheafDisjointGlue (exactCoverSubOpen M 𝔫 KD)
    (pairwise_disjoint_exactCoverSubOpen M 𝔫 KD) (iSup_exactCoverSubOpen M 𝔫 KD)
    fun idx ↦ (InvertibleSheaf.pullback (exactCoverSubOpenIso M 𝔫 KD idx).hom).obj
      (orbitGaloisHodgeOpen M 𝔫 (orbitBaseClass 𝔫 idx.1) (1, 1))

/-- Glued `C.G`-linearization on `exactCoverHodgeSheaf M 𝔫 KD` from per-orbit
`OrbitBorelGroup`-linearizations on `orbitGaloisHodgeOpen M 𝔫 (orbitBaseClass 𝔫 o) (1, 1)`. -/
def exactCoverHodgeLin (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o))
    (hlin : ∀ o : OrbitIndex 𝔫,
      SheafLinearization
        (restrictAction (orbitBorelAct M 𝔫 (orbitBaseClass 𝔫 o) (KD o))
          (isInvariant_orbitGaloisAbelianOpen M 𝔫 o (KD o)))
        (orbitGaloisHodgeOpen M 𝔫 (orbitBaseClass 𝔫 o) (1, 1)).obj) :
    SheafLinearization
      (restrictAction (mkExactMuNGlobalCover M 𝔫 KD).σY' (isInvariant_exactCoverAbelianOpen M 𝔫 KD))
      (exactCoverHodgeSheaf M 𝔫 KD).obj := by
  let C := mkExactMuNGlobalCover M 𝔫 KD
  let U := exactCoverAbelianOpen M 𝔫 KD
  have hU := isInvariant_exactCoverAbelianOpen M 𝔫 KD
  let W := exactCoverSubOpen M 𝔫 KD
  let U₀ : OrbitIndex 𝔫 → Scheme.{0} :=
    fun o ↦ (orbitGaloisAbelianOpen M 𝔫 (orbitBaseClass 𝔫 o)).toScheme
  let f : ∀ idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫, (W idx).toScheme ⟶ U₀ idx.1 :=
    fun idx ↦ (exactCoverSubOpenIso M 𝔫 KD idx).hom
  let ℳ₀ : ∀ o : OrbitIndex 𝔫, (U₀ o).Modules :=
    fun o ↦ (orbitGaloisHodgeOpen M 𝔫 (orbitBaseClass 𝔫 o) (1, 1)).obj
  let B : OrbitIndex 𝔫 → Type :=
    fun o ↦ OrbitBorelGroup M 𝔫 (orbitBaseClass 𝔫 o) (KD o)
  let σ₀ : ∀ o, B o →* Aut (U₀ o) :=
    fun o ↦ restrictAction (orbitBorelAct M 𝔫 (orbitBaseClass 𝔫 o) (KD o))
      (isInvariant_orbitGaloisAbelianOpen M 𝔫 o (KD o))
  let actQ (o : OrbitIndex 𝔫) : C.G →* Equiv.Perm (OrbitQ 𝔫) :=
    { toFun := fun g ↦ MulAction.toPerm ((g.1 o).1.2 : NarrowRayClassGroup 𝔫)
      map_one' := by
        ext q
        change (1 : NarrowRayClassGroup 𝔫) • q = q
        exact one_smul _ q
      map_mul' := fun g₁ g₂ ↦ by
        ext q
        change ((g₁.1 o).1.2 * (g₂.1 o).1.2) • q = (g₁.1 o).1.2 • ((g₂.1 o).1.2 • q)
        exact mul_smul _ _ q }
  let φ (g : C.G) (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
      (W idx).toScheme ⟶ (W ⟨idx.1, actQ idx.1 g idx.2⟩).toScheme :=
    (exactCoverSubOpenIso M 𝔫 KD idx).hom ≫
      (σ₀ idx.1 ((g.1 idx.1).1.1 idx.2)).asIso.hom ≫
      (exactCoverSubOpenIso M 𝔫 KD ⟨idx.1, actQ idx.1 g idx.2⟩).inv
  have hφ (g : C.G) (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
      φ g idx ≫ (W ⟨idx.1, actQ idx.1 g idx.2⟩).ι =
        (W idx).ι ≫ (restrictAction C.σY' hU g).asIso.hom := by
    rw [← cancel_mono U.ι]
    have hrU : (restrictAction C.σY' hU g).asIso.hom ≫ U.ι = U.ι ≫ (C.σY' g).asIso.hom :=
      restrictAction_hom_ι C.σY' hU g
    have hr0 : (σ₀ idx.1 ((g.1 idx.1).1.1 idx.2)).asIso.hom ≫
        (orbitGaloisAbelianOpen M 𝔫 (orbitBaseClass 𝔫 idx.1)).ι =
        (orbitGaloisAbelianOpen M 𝔫 (orbitBaseClass 𝔫 idx.1)).ι ≫
          (orbitBorelAct M 𝔫 (orbitBaseClass 𝔫 idx.1) (KD idx.1) ((g.1 idx.1).1.1 idx.2)).asIso.hom :=
      restrictAction_hom_ι _ _ _
    dsimp only [φ]
    simp only [Category.assoc]
    rw [hrU, ← exactCoverSubOpenIso_hom_comp M 𝔫 KD ⟨idx.1, actQ idx.1 g idx.2⟩,
      Iso.inv_hom_id_assoc, ← Category.assoc ((σ₀ idx.1 _).asIso.hom), hr0, Category.assoc]
    have hact : ((orbitBorelAct M 𝔫 (orbitBaseClass 𝔫 idx.1) (KD idx.1) ((g.1 idx.1).1.1 idx.2)).asIso.hom ≫
        exactCoverCompι M 𝔫 KD idx.1 (actQ idx.1 g idx.2)) =
        exactCoverCompι M 𝔫 KD idx.1 idx.2 ≫ (C.σY' g).asIso.hom :=
      (exactCoverCompι_act M 𝔫 KD g idx.1 idx.2).symm
    rw [hact, ← Category.assoc, ← Category.assoc, Category.assoc (exactCoverSubOpenIso M 𝔫 KD idx).hom,
      exactCoverSubOpenIso_hom_comp M 𝔫 KD idx, Category.assoc]
  let γ (g : C.G) (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) : B idx.1 :=
    (g.1 idx.1).1.1 ((g.1 idx.1).1.2⁻¹ • idx.2)
  have hγ_one (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) : γ 1 idx = 1 := rfl
  have hγ_mul (g₁ g₂ : C.G) (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
      γ (g₁ * g₂) idx = γ g₁ idx * γ g₂ ⟨idx.1, actQ idx.1 g₁⁻¹ idx.2⟩ := by
    change (g₁.1 idx.1).1.1 ((g₂.1 idx.1).1.2 • (((g₁.1 idx.1).1.2 * (g₂.1 idx.1).1.2)⁻¹ • idx.2)) *
        (g₂.1 idx.1).1.1 (((g₁.1 idx.1).1.2 * (g₂.1 idx.1).1.2)⁻¹ • idx.2) =
      (g₁.1 idx.1).1.1 ((g₁.1 idx.1).1.2⁻¹ • idx.2) *
        (g₂.1 idx.1).1.1 ((g₂.1 idx.1).1.2⁻¹ • ((g₁.1 idx.1).1.2⁻¹ • idx.2))
    rw [mul_inv_rev, mul_smul, smul_inv_smul]
  have hcomm (g : C.G) (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
      φ g⁻¹ idx ≫ f ⟨idx.1, actQ idx.1 g⁻¹ idx.2⟩ = f idx ≫ (σ₀ idx.1 (γ g idx)⁻¹).asIso.hom := by
    dsimp only [φ, f]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
  let D : DisjointFiberLinData (restrictAction C.σY' hU) W U₀ f ℳ₀ B σ₀ hlin :=
    { actQ := actQ, φ := φ, hφ := hφ, γ := γ, hγ_one := hγ_one, hγ_mul := hγ_mul, hcomm := hcomm }
  exact D.toSheafLinearization

/-- **Unconditional `S7HodgeSheafOData L Q`** on `L := mkS7LevelCoverInputOfGlobalCover U 𝔫
(mkExactMuNGlobalCover U.G 𝔫 KD)` by flat base change along `U.S.toUnr` (`U.S.flat_toUnr`). -/
def mkS7HodgeSheafOData (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data U.G 𝔫 (orbitBaseClass 𝔫 o))
    (Q : S7QuotientProjModel (mkS7LevelCoverInputOfGlobalCover U 𝔫 (mkExactMuNGlobalCover U.G 𝔫 KD)))
    (hcodim : ∀ o : OrbitIndex 𝔫,
      ∀ y ∉ orbitGaloisAbelianOpen U.G 𝔫 (orbitBaseClass 𝔫 o), 2 ≤ Order.coheight y)
    (hlin : ∀ o : OrbitIndex 𝔫,
      SheafLinearization
        (restrictAction (orbitBorelAct U.G 𝔫 (orbitBaseClass 𝔫 o) (KD o))
          (isInvariant_orbitGaloisAbelianOpen U.G 𝔫 o (KD o)))
        (orbitGaloisHodgeOpen U.G 𝔫 (orbitBaseClass 𝔫 o) (1, 1)).obj)
    (m : ℕ) (hm : 0 < m) :
    S7HodgeSheafOData (mkS7LevelCoverInputOfGlobalCover U 𝔫 (mkExactMuNGlobalCover U.G 𝔫 KD)) Q := by
  let M := U.G
  let C := mkExactMuNGlobalCover M 𝔫 KD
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
  let U_glob := exactCoverAbelianOpen M 𝔫 KD
  have hU_glob_inv := isInvariant_exactCoverAbelianOpen M 𝔫 KD
  let U' : L.Y'.Opens := p_unr ⁻¹ᵁ U_glob
  have hU'_inv : U'.IsInvariant L.σY' :=
    isInvariant_preimage_pullbackAutAction gUnr C.σY' C.hσY'_over hU_glob_inv
  have hU'_dense : Dense (U' : Set L.Y') :=
    dense_preimage_of_flat_noetherian p_unr (dense_exactCoverAbelianOpen M 𝔫 KD)
  have hU'_codim : ∀ x ∉ U', 2 ≤ Order.coheight x :=
    two_le_coheight_preimage_of_flat p_unr (two_le_coheight_exactCoverAbelianOpen M 𝔫 KD hcodim)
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
      ω := (InvertibleSheaf.pullback pU).obj (exactCoverHodgeSheaf M 𝔫 KD)
      linω := (exactCoverHodgeLin M 𝔫 KD hlin).pullback pU hpU_eq
      m := m
      hm := hm }

end ExactCoverHodgeGluing

end Lib.HilbertModularForms.Silliman.ConstTerm
