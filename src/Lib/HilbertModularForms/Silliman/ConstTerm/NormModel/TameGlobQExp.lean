module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexFunctionFieldEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.LevelQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.Setup
public import Lib.HilbertModularForms.Silliman.ConstTerm.PullbackAffineSections
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNullFiniteCriterion
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Global Base `q`-Expansions `qExp_C_glob`, `qExp_Uab_glob`, `qExp_Y_glob` (`TameGlobQExp`)

Builds compatible `M.KGlob`-algebra `q`-expansions on `(M.C c).scheme.left`, `(M.X c).U_ab`,
and `M.Y c` into `Frac(FormalQSeries F (rmLevelLiftQLattice ...) M.KGlob)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section Helpers

theorem exists_functionField_hom_of_dominant_Spec {L : Type} [Field L]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] (f : Spec (.of L) ⟶ Y) [IsDominant f] :
    ∃ ψ : Y.functionField ⟶ CommRingCat.of L,
      Spec.map ψ ≫ Y.fromSpecStalk (genericPoint Y) = f := by
  have hgen : f (IsLocalRing.closedPoint L) = genericPoint Y := by
    have hpt : (IsLocalRing.closedPoint L : Spec (.of L)) = genericPoint (Spec (.of L)) :=
      @Subsingleton.elim (PrimeSpectrum L) inferInstance _ _
    rw [hpt]; exact f.genericPoint_eq_of_isDominant
  let ψ : Y.functionField ⟶ CommRingCat.of L :=
    Y.presheaf.stalkSpecializes (specializes_of_eq hgen) ≫ Scheme.stalkClosedPointTo f
  refine ⟨ψ, ?_⟩
  dsimp only [ψ, Scheme.stalkClosedPointTo]
  rw [Spec.map_comp_assoc, Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    show Spec.map (f.stalkMap (IsLocalRing.closedPoint L)) ≫ Y.fromSpecStalk (f (IsLocalRing.closedPoint L)) =
      (Spec (.of L)).fromSpecStalk (IsLocalRing.closedPoint L) ≫ f from Scheme.SpecMap_stalkMap_fromSpecStalk f,
    ← Spec_stalkClosedPointIso, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

theorem exists_functionField_iso_of_isOpenImmersion {U Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral U] [AlgebraicGeometry.IsIntegral Z] (j : U ⟶ Z) [IsOpenImmersion j] :
    ∃ e : Z.functionField ≅ U.functionField,
      Spec.map e.hom ≫ Z.fromSpecStalk (genericPoint Z) = U.fromSpecStalk (genericPoint U) ≫ j ∧
      e.hom = dominantFunctionFieldMap j := by
  have hgen : j (genericPoint U) = genericPoint Z := genericPoint_eq_of_isOpenImmersion j
  let e_sp : Z.functionField ≅ Z.presheaf.stalk (j (genericPoint U)) :=
    { hom := Z.presheaf.stalkSpecializes (specializes_of_eq hgen)
      inv := Z.presheaf.stalkSpecializes (specializes_of_eq hgen.symm)
      hom_inv_id := by rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl]
      inv_hom_id := by rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl] }
  let e : Z.functionField ≅ U.functionField := e_sp ≪≫ asIso (j.stalkMap (genericPoint U))
  refine ⟨e, ?_, ?_⟩
  · change Spec.map (Z.presheaf.stalkSpecializes (specializes_of_eq hgen) ≫ j.stalkMap (genericPoint U)) ≫ _ = _
    rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  · rfl

lemma specMap_toStalkO {O : Type} [CommRing O] {Y : Scheme.{0}} (s : Y ⟶ Spec (.of O))
    (x : Y) :
    Spec.map (CommRingCat.ofHom (toStalkO s x)) = Y.fromSpecStalk x ≫ s := by
  apply AlgebraicGeometry.ext_to_Spec
  change (Scheme.ΓSpecIso (.of O)).inv ≫ (Spec.map (CommRingCat.ofHom (toStalkO s x))).appTop =
    (Scheme.ΓSpecIso (.of O)).inv ≫ (Y.fromSpecStalk x ≫ s).appTop
  rw [← Scheme.ΓSpecIso_inv_naturality, Scheme.Hom.comp_appTop, ← Category.assoc]
  change CommRingCat.ofHom (toStalkO s x) ≫ (Scheme.ΓSpecIso _).inv =
    CommRingCat.ofHom (toGlobalO s) ≫ (Y.fromSpecStalk x).appTop
  rw [Scheme.fromSpecStalk_appTop]
  ext o
  change ((Scheme.ΓSpecIso (.of (Y.presheaf.stalk x))).inv)
      ((Y.presheaf.germ ⊤ x trivial) (toGlobalO s o)) =
    ((Y.presheaf.germ ⊤ x trivial ≫ (Scheme.ΓSpecIso (.of (Y.presheaf.stalk x))).inv) ≫
      (Spec (.of (Y.presheaf.stalk x))).presheaf.map (homOfLE le_top).op) (toGlobalO s o)
  have hid : (Spec (.of (Y.presheaf.stalk x))).presheaf.map
      (homOfLE (le_top : (⊤ : (Spec (.of (Y.presheaf.stalk x))).Opens) ≤ ⊤)).op = 𝟙 _ := by
    rw [show (homOfLE (le_top : (⊤ : (Spec (.of (Y.presheaf.stalk x))).Opens) ≤ ⊤)) = 𝟙 ⊤ from rfl, op_id]
    exact (Spec (.of (Y.presheaf.stalk x))).presheaf.map_id _
  rw [hid, Category.comp_id]; rfl

lemma germ_toOpenO_eq_toStalkO {O : Type} [CommRing O] {Y : Scheme.{0}} [IrreducibleSpace Y]
    (s : Y ⟶ Spec (.of O)) (W : Y.Opens) (hx : genericPoint Y ∈ W) (o : O) :
    letI : Nonempty W := ⟨⟨genericPoint Y, hx⟩⟩
    (Y.germToFunctionField W).hom (toOpenO s W o) = toStalkO s (genericPoint Y) o := by
  let : Nonempty W := ⟨⟨genericPoint Y, hx⟩⟩
  change (Y.presheaf.map (homOfLE le_top).op ≫ Y.presheaf.germ W (genericPoint Y) hx)
      (toGlobalO s o) = _
  rw [Y.presheaf.germ_res]; rfl

end Helpers

section TameGlobQExp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem isIntegral_C_glob (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (M.C c).scheme.left := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Countable M.OGlob := M.countable_OGlob
  exact isIntegral_rmLevelClosure (M.C c)

theorem isIntegral_C_aug_glob (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (M.C_aug c).scheme.left := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : Countable M.OGlob := M.countable_OGlob
  have : CharZero M.OGlob := M.charZero_OGlob
  exact isIntegral_rmAugLevelClosure (M.X c) (M.C_aug c)

theorem isIntegral_Y_glob (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (M.Y c) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : Countable M.OGlob := M.countable_OGlob
  have : CharZero M.OGlob := M.charZero_OGlob
  exact isIntegral_rmMinCompactAug (M.X c) (M.C_aug c)

theorem isIntegral_Uab_glob (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := by
  let : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
  have : Nonempty (M.X c).U_ab := ⟨⟨(M.X c).U_ab.ι ((M.X c).ηU (M.X c).τ₀ (IsLocalRing.closedPoint ℂ)), by
    have h := Set.mem_range_self (f := (M.X c).U_ab.ι) ((M.X c).ηU (M.X c).τ₀ (IsLocalRing.closedPoint ℂ))
    rwa [Scheme.Opens.range_ι] at h⟩⟩
  exact isIntegral_of_isOpenImmersion (M.X c).U_ab.ι

/-- Global `RMLevelClosureQExpData` on `(M.C c).scheme.left` for `M : S7CommonGlobalModels`. -/
def rmLevelQExpData (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
    RMLevelClosureQExpData M.ιO (M.C c) :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
  let hζ := exists_zetaLevel_in_OGlob M c
  mkRMLevelClosureQExpData M.hιO hζ.choose hζ.choose_spec (M.C c)

def ψ_Y_to_C_aug (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : AlgebraicGeometry.IsIntegral (M.C_aug c).scheme.left := isIntegral_C_aug_glob M c
    (M.Y c).functionField ⟶ CommRingCat.of (M.C_aug c).scheme.left.functionField :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  letI : AlgebraicGeometry.IsIntegral (M.C_aug c).scheme.left := isIntegral_C_aug_glob M c
  letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsProper (M.C_aug c).scheme.hom := isProper_rmAugLevelClosure (M.C_aug c)
  let : IsLocallyNoetherian (M.C_aug c).scheme.left := LocallyOfFiniteType.isLocallyNoetherian (M.C_aug c).scheme.hom
  let D := rmAugMinCompactData (M.X c) (M.C_aug c)
  have : IsDominant D.genMap.toNormalization := inferInstance
  (exists_functionField_hom_of_dominant_Spec D.genMap.toNormalization).choose

lemma ψ_Y_to_C_aug_spec (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : AlgebraicGeometry.IsIntegral (M.C_aug c).scheme.left := isIntegral_C_aug_glob M c
    Spec.map (ψ_Y_to_C_aug M c) ≫ (M.Y c).fromSpecStalk (genericPoint (M.Y c)) =
      (rmAugMinCompactData (M.X c) (M.C_aug c)).genMap.toNormalization := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : AlgebraicGeometry.IsIntegral (M.C_aug c).scheme.left := isIntegral_C_aug_glob M c
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  have : IsProper (M.C_aug c).scheme.hom := isProper_rmAugLevelClosure (M.C_aug c)
  have : IsLocallyNoetherian (M.C_aug c).scheme.left := LocallyOfFiniteType.isLocallyNoetherian (M.C_aug c).scheme.hom
  dsimp only [ψ_Y_to_C_aug]
  exact (exists_functionField_hom_of_dominant_Spec
    (rmAugMinCompactData (M.X c) (M.C_aug c)).genMap.toNormalization).choose_spec

/-- Canonical embedding `K(M.Y c) →+* K((M.X c).U_ab)`. -/
def ψ_Y_to_Uab (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
    (M.Y c).functionField →+* (M.X c).U_ab.toScheme.functionField :=
  letI : AlgebraicGeometry.IsIntegral (M.C_aug c).scheme.left := isIntegral_C_aug_glob M c
  letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  have hgraph_eq : rmAugGraphSection (M.X c) (M.C_aug c) =
      (rmAugOpenAbelianIso (M.X c) (M.C_aug c)).inv ≫ (rmAugOpenAbelianLocus (M.X c) (M.C_aug c)).ι :=
    (IsOpenImmersion.lift_fac _ _ _).symm
  have : IsOpenImmersion (rmAugGraphSection (M.X c) (M.C_aug c)) := by rw [hgraph_eq]; infer_instance
  ((ψ_Y_to_C_aug M c) ≫ dominantFunctionFieldMap (rmAugGraphSection (M.X c) (M.C_aug c))).hom

def e_C_Uab (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
    letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
    (M.C c).scheme.left.functionField ≅ (M.X c).U_ab.toScheme.functionField :=
  letI : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
  letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  (exists_functionField_iso_of_isOpenImmersion (M.X c).U_ab.ι).choose

/-- Canonical isomorphism `K((M.X c).U_ab) →+* K((M.C c).scheme.left)`. -/
def ψ_Uab_to_C (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
    letI : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
    (M.X c).U_ab.toScheme.functionField →+* (M.C c).scheme.left.functionField :=
  letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  letI : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
  (e_C_Uab M c).inv.hom

theorem ψ_Uab_to_C_comp_dominant (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
    letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
    (ψ_Uab_to_C M c).comp (dominantFunctionFieldMap (M.X c).U_ab.ι).hom = RingHom.id _ := by
  let : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  have he := (exists_functionField_iso_of_isOpenImmersion (M.X c).U_ab.ι).choose_spec.2
  dsimp only [ψ_Uab_to_C]
  rw [← he]
  change ((e_C_Uab M c).hom ≫ (e_C_Uab M c).inv).hom = RingHom.id _
  rw [Iso.hom_inv_id]; rfl

/-- Canonical embedding `K(M.Y c) →+* K((M.C c).scheme.left)`. -/
def ψ_Y_to_C (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
    (M.Y c).functionField →+* (M.C c).scheme.left.functionField :=
  letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  letI : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
  (ψ_Uab_to_C M c).comp (ψ_Y_to_Uab M c)

/-- Global `q`-expansion on `(M.C c).scheme.left.functionField`. -/
def qExp_C_glob (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
    letI : IsDomain (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) M.KGlob) :=
      isDomain_formalQSeries
    (M.C c).scheme.left.functionField →+*
      FractionRing (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) M.KGlob) :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
  (rmLevelQExpData M c).qExp

/-- Global `q`-expansion on `(M.X c).U_ab.toScheme.functionField`. -/
def qExp_Uab_glob (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
    letI : IsDomain (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) M.KGlob) :=
      isDomain_formalQSeries
    (M.X c).U_ab.toScheme.functionField →+*
      FractionRing (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) M.KGlob) :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  letI : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
  (qExp_C_glob M c).comp (ψ_Uab_to_C M c)

/-- Global `q`-expansion on `(M.Y c).functionField`. -/
def qExp_Y_glob (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) M.KGlob) :=
      isDomain_formalQSeries
    (M.Y c).functionField →+*
      FractionRing (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) M.KGlob) :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  (qExp_Uab_glob M c).comp (ψ_Y_to_Uab M c)

/-- Structure ring map `M.OGlob →+* (M.Y c).functionField`. -/
def φO_Y_glob (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    M.OGlob →+* (M.Y c).functionField :=
  letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  toStalkO (M.sY c) (genericPoint (M.Y c))

theorem φO_Y_glob_spec (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    Spec.map (CommRingCat.ofHom (φO_Y_glob M c)) =
      (M.Y c).fromSpecStalk (genericPoint (M.Y c)) ≫ M.sY c := by
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  exact specMap_toStalkO (M.sY c) (genericPoint (M.Y c))

theorem ψ_Y_to_C_comp_φO (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    (ψ_Y_to_C M c).comp (φO_Y_glob M c) = (rmLevelQExpData M c).φO := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
  let : AlgebraicGeometry.IsIntegral (M.C_aug c).scheme.left := isIntegral_C_aug_glob M c
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  have hgraph_eq : rmAugGraphSection (M.X c) (M.C_aug c) =
      (rmAugOpenAbelianIso (M.X c) (M.C_aug c)).inv ≫ (rmAugOpenAbelianLocus (M.X c) (M.C_aug c)).ι :=
    (IsOpenImmersion.lift_fac _ _ _).symm
  have h_op : IsOpenImmersion (rmAugGraphSection (M.X c) (M.C_aug c)) := by rw [hgraph_eq]; infer_instance
  have : IsDominant (rmAugGraphSection (M.X c) (M.C_aug c)) := inferInstance
  have h1 : (rmAugMinCompactData (M.X c) (M.C_aug c)).genMap.toNormalization ≫ M.sY c =
      (M.C_aug c).scheme.left.fromSpecStalk (genericPoint (M.C_aug c).scheme.left) ≫ (M.C_aug c).scheme.hom := by
    have : IsProper (M.C_aug c).scheme.hom := isProper_rmAugLevelClosure (M.C_aug c)
    have : IsLocallyNoetherian (M.C_aug c).scheme.left := LocallyOfFiniteType.isLocallyNoetherian (M.C_aug c).scheme.hom
    change ((rmAugMinCompactData (M.X c) (M.C_aug c)).genMap.toNormalization ≫
        (rmAugMinCompactData (M.X c) (M.C_aug c)).genMap.fromNormalization) ≫ (M.C0_aug c).scheme.hom = _
    rw [(rmAugMinCompactData (M.X c) (M.C_aug c)).genMap.toNormalization_fromNormalization]
    change ((M.C_aug c).scheme.left.fromSpecStalk (genericPoint _) ≫ (rmAugProjNull (M.C_aug c)).left) ≫
      (M.C0_aug c).scheme.hom = _
    rw [Category.assoc, Over.w (rmAugProjNull (M.C_aug c))]
  have h2 : rmAugGraphSection (M.X c) (M.C_aug c) ≫ (M.C_aug c).scheme.hom =
      (M.X c).U_ab.ι ≫ (M.C c).scheme.hom := by
    rw [← Over.w (rmAugProj1 (M.C_aug c)), ← Category.assoc, rmAugGraphSection_comp_proj1]
  have hsp : Spec.map (CommRingCat.ofHom ((ψ_Y_to_C M c).comp (φO_Y_glob M c))) =
      Spec.map (CommRingCat.ofHom (rmLevelQExpData M c).φO) := by
    change Spec.map (CommRingCat.ofHom (φO_Y_glob M c) ≫ CommRingCat.ofHom (ψ_Y_to_C M c)) = _
    rw [Spec.map_comp, φO_Y_glob_spec, (rmLevelQExpData M c).hφO]
    have he2 := specMap_dominantFunctionFieldMap_comp_fromSpecStalk (rmAugGraphSection (M.X c) (M.C_aug c))
    have he3 : Spec.map (e_C_Uab M c).hom ≫ (M.C c).scheme.left.fromSpecStalk (genericPoint (M.C c).scheme.left) =
        (M.X c).U_ab.toScheme.fromSpecStalk (genericPoint (M.X c).U_ab.toScheme) ≫ (M.X c).U_ab.ι :=
      (exists_functionField_iso_of_isOpenImmersion (M.X c).U_ab.ι).choose_spec.1
    change Spec.map ((ψ_Y_to_C_aug M c ≫ dominantFunctionFieldMap (rmAugGraphSection (M.X c) (M.C_aug c))) ≫
        (e_C_Uab M c).inv) ≫ (M.Y c).fromSpecStalk (genericPoint (M.Y c)) ≫ M.sY c = _
    have h_mid : (Spec.map (ψ_Y_to_C_aug M c) ≫ (M.Y c).fromSpecStalk (genericPoint (M.Y c))) ≫ M.sY c =
        (M.C_aug c).scheme.left.fromSpecStalk (genericPoint (M.C_aug c).scheme.left) ≫ (M.C_aug c).scheme.hom :=
      (congrArg (· ≫ M.sY c) (ψ_Y_to_C_aug_spec M c)).trans h1
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
      ← Category.assoc (Spec.map (ψ_Y_to_C_aug M c)), h_mid,
      ← Category.assoc (Spec.map (dominantFunctionFieldMap _)),
      he2, Category.assoc, h2,
      ← Category.assoc ((M.X c).U_ab.toScheme.fromSpecStalk (genericPoint _)) (M.X c).U_ab.ι,
      ← he3, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
      Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  exact congrArg CommRingCat.Hom.hom (Quiver.Hom.op_inj (Scheme.Spec.map_injective hsp))

/-- Fraction-field structure map `M.KGlob →+* (M.Y c).functionField`. -/
def φK_Y_glob (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    M.KGlob →+* (M.Y c).functionField :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
  letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  IsFractionRing.lift (g := φO_Y_glob M c) fun a b hab ↦ by
    have h1 := congrArg (qExp_Y_glob M c) hab
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    let : IsDomain (FormalQSeries F M_lev M.KGlob) := isDomain_formalQSeries
    have hO (o : M.OGlob) : qExp_Y_glob M c (φO_Y_glob M c o) =
        algebraMap (FormalQSeries F M_lev M.KGlob) _
          (FormalQSeries.constHom (algebraMap M.OGlob M.KGlob o)) := by
      change (rmLevelQExpData M c).qExp (((ψ_Y_to_C M c).comp (φO_Y_glob M c)) o) = _
      rw [ψ_Y_to_C_comp_φO]; exact (rmLevelQExpData M c).hqExp_O o
    rw [hO a, hO b] at h1
    have h2 := IsFractionRing.injective (FormalQSeries F M_lev M.KGlob) _ h1
    have h3 : algebraMap M.OGlob M.KGlob a = algebraMap M.OGlob M.KGlob b := by
      have hc := congrArg (fun f : FormalQSeries F M_lev M.KGlob ↦ f.coeff (PosSupport.zero M_lev)) h2
      classical
      change (if PosSupport.zero M_lev = PosSupport.zero M_lev then algebraMap M.OGlob M.KGlob a else 0) =
        (if PosSupport.zero M_lev = PosSupport.zero M_lev then algebraMap M.OGlob M.KGlob b else 0) at hc
      simpa using hc
    exact IsFractionRing.injective M.OGlob M.KGlob h3

theorem qExp_Y_glob_φK (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    (k : letI : IsDomain M.OGlob := M.isDomain_OGlob; M.KGlob) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev M.KGlob) := isDomain_formalQSeries
    qExp_Y_glob M c (φK_Y_glob M c k) =
      algebraMap (FormalQSeries F M_lev M.KGlob) _ (FormalQSeries.constHom k) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev M.KGlob) := isDomain_formalQSeries
  let φ_Q : M.KGlob →+* FractionRing (FormalQSeries F M_lev M.KGlob) :=
    (algebraMap (FormalQSeries F M_lev M.KGlob) _).comp FormalQSeries.constHom
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := M.OGlob) k
  rw [map_div₀, map_div₀]
  dsimp only [φK_Y_glob]
  erw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
  have hO (o : M.OGlob) : qExp_Y_glob M c (φO_Y_glob M c o) = φ_Q (algebraMap M.OGlob M.KGlob o) := by
    change (rmLevelQExpData M c).qExp (((ψ_Y_to_C M c).comp (φO_Y_glob M c)) o) = _
    rw [ψ_Y_to_C_comp_φO]; exact (rmLevelQExpData M c).hqExp_O o
  rw [hO a, hO b]; exact (map_div₀ φ_Q _ _).symm

end TameGlobQExp

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
