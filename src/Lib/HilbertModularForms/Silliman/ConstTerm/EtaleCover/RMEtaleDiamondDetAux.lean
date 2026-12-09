module

public import Lib.HilbertModularForms.Geometry.Engine.RMTorsionTwoFlat
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleAbelianQuotientPrincipal
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondComplex
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondHodge
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.StabilizerRigidity
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Lib.Adelic.Adeles.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Lift
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

/-!
# Auxiliary Lemmas for RM Endomorphism Determinant (`RMEtaleDiamondDetAux`)

Provides:
- `scheme_eq_zero_of_basicOpen_eq_bot`: on any reduced scheme, a global section with empty
  `basicOpen` vanishes.
- `rmActionOfConcreteFamily` & `rmActionBaseChange`: `RMAction F` on `rmAbelianScheme X` and its
  base changes.
- `abelianBaseChangeCompIso`, `hodgeIso_of_etaleIsog_conj`, `expMap_rmAct_eq`, and
  `rmIntAction_det_eq_norm`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open scoped NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

section BasicOpenZero

private lemma spec_eq_zero_of_basicOpen_eq_bot (R : CommRingCat.{0}) [IsReduced (Spec R)]
    (f : Γ(Spec R, ⊤)) (hf : (Spec R).basicOpen f = ⊥) : f = 0 := by
  let e := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  have : _root_.IsReduced Γ(Spec R, ⊤) := inferInstance
  have : _root_.IsReduced R := ⟨fun x ⟨n, hn⟩ ↦ e.injective <| by
    have h0 : e x = 0 := isNilpotent_iff_eq_zero.mp ⟨n, by rw [← map_pow, hn, map_zero]⟩
    simpa [map_zero] using h0⟩
  have hr : ((Scheme.ΓSpecIso R).hom.hom f) = 0 := by
    rw [← isNilpotent_iff_eq_zero, ← PrimeSpectrum.basicOpen_eq_bot_iff]
    ext x
    simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hx
    let A := CommRingCat.of (Localization.AtPrime x.asIdeal)
    let φ : Spec A ⟶ Spec R :=
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime x.asIdeal)))
    have htop : New.LandsIn φ ⊤ := New.landsIn_iff_mem.mpr trivial
    have hl : New.LandsIn φ ((Spec R).basicOpen f) := by
      refine (New.PointFn.landsIn_basicOpen htop f).mpr ?_
      rw [New.PointFn.ofSection_eq htop f]
      dsimp only [New.PointFn.evalSection]
      have hnat : φ.appLE ⊤ ⊤ htop ≫ (Scheme.ΓSpecIso A).hom =
          (Scheme.ΓSpecIso R).hom ≫
            CommRingCat.ofHom (algebraMap R (Localization.AtPrime x.asIdeal)) := by
        have happ : φ.appLE ⊤ ⊤ htop = φ.appTop := rfl
        rw [happ]
        exact Scheme.ΓSpecIso_naturality _
      have h1 : ((Scheme.ΓSpecIso A).hom.hom ((φ.appLE ⊤ ⊤ htop).hom f)) =
          algebraMap R (Localization.AtPrime x.asIdeal) ((Scheme.ΓSpecIso R).hom.hom f) :=
        ConcreteCategory.congr_hom hnat f
      change IsUnit ((Scheme.ΓSpecIso A).hom.hom ((φ.appLE ⊤ ⊤ htop).hom f))
      rw [h1]
      exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime x.asIdeal) x.asIdeal _).mpr hx
    rw [hf] at hl
    exact (New.landsIn_iff_mem.mp hl)
  have hinv := ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).hom_inv_id f
  have h0 : (Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom.hom f) = 0 := by rw [hr, map_zero]
  simpa using hinv.symm.trans h0

/-- On any reduced scheme `Y`, a global section with empty `basicOpen` vanishes. -/
lemma scheme_eq_zero_of_basicOpen_eq_bot {Y : Scheme.{0}} [IsReduced Y] (r : Γ(Y, ⊤))
    (hr : Y.basicOpen r = ⊥) : r = 0 := by
  let 𝒰 := Y.affineCover
  let U : 𝒰.I₀ → Y.Opens := fun i ↦ (𝒰.f i).opensRange
  have hi : ⊤ ≤ ⨆ i, U i := le_of_eq 𝒰.iSup_opensRange.symm
  have hr' := Y.sheaf.eq_of_locally_eq' U ⊤ (fun _ ↦ homOfLE le_top) hi r 0 fun i ↦ ?_
  · simpa using hr'
  · let fi := 𝒰.f i
    have : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (Spec _))
    have : IsOpenImmersion fi := inferInstance
    have hred : IsReduced (𝒰.X i) := isReduced_of_isOpenImmersion fi
    have hbot : (𝒰.X i).basicOpen (fi.appTop r) = ⊥ := by
      have h1 : fi.appTop r =
          (𝒰.X i).presheaf.map (eqToHom (by simp : fi ⁻¹ᵁ ⊤ = ⊤).symm).op (fi.app ⊤ r) := rfl
      rw [h1, Scheme.basicOpen_res, ← Scheme.preimage_basicOpen, hr]
      ext x; simp
    have hspec : fi.appTop r = 0 := @spec_eq_zero_of_basicOpen_eq_bot _ hred (fi.appTop r) hbot
    rw [map_zero]
    have hiso : IsIso (fi.app (U i)) := fi.isIso_app (U i) le_rfl
    have hinj : Function.Injective (fi.app (U i)).hom := by
      intro x y hxy
      have hx := ConcreteCategory.congr_hom (IsIso.hom_inv_id (fi.app (U i))) x
      have hy := ConcreteCategory.congr_hom (IsIso.hom_inv_id (fi.app (U i))) y
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_id, RingHom.id_apply] at hx hy
      rw [← hx, ← hy, hxy]
    apply hinj
    rw [map_zero]
    have hcomm : Y.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op ≫ fi.app (U i) =
        fi.appTop ≫ (𝒰.X i).presheaf.map (homOfLE le_top).op := by
      rw [← fi.appLE_eq_app]
      have h1 := fi.map_appLE (U := U i) (U' := ⊤) (V := fi ⁻¹ᵁ U i) le_rfl
        (homOfLE (le_top : U i ≤ ⊤)).op
      have h2 := fi.appLE_map (U := ⊤) (V := ⊤) (V' := fi ⁻¹ᵁ U i) (e := by simp)
        (homOfLE (le_top : fi ⁻¹ᵁ U i ≤ ⊤)).op
      rw [Scheme.Hom.appTop]
      exact h1.trans h2.symm
    have hnat := ConcreteCategory.congr_hom hcomm r
    change (fi.app (U i)).hom ((Y.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op).hom r) =
      ((𝒰.X i).presheaf.map (homOfLE le_top).op).hom (fi.appTop.hom r) at hnat
    rw [hspec, map_zero] at hnat
    exact hnat

end BasicOpenZero

section RMConcreteFamilyAction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Endomorphism of `rmAbelianScheme X` given by scalar multiplication by `a : 𝓞 F` via
`X.rmModule`. -/
def rmActHom {P : (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ} [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (a : 𝓞 F) :
    rmAbelianScheme X ⟶ rmAbelianScheme X :=
  letI : GrpObj X.A_U := rmAbelianGrpObj X
  AbelianScheme.homMk (A := rmAbelianScheme X) (B := rmAbelianScheme X) (a • (𝟙 X.A_U))
    (by
      change η[X.A_U] ≫ (a • (𝟙 X.A_U)) = η[X.A_U]
      rw [New.ModuleObj.comp_smul, Category.comp_id]
      change a • (0 : _ ⟶ X.A_U) = (0 : _ ⟶ X.A_U)
      rw [smul_zero])
    (by
      change μ[X.A_U] ≫ (a • (𝟙 X.A_U)) = ((a • (𝟙 X.A_U)) ⊗ₘ (a • (𝟙 X.A_U))) ≫ μ[X.A_U]
      rw [New.ModuleObj.comp_smul, Category.comp_id]
      have hmul : μ[X.A_U] = (fst X.A_U X.A_U : _ ⟶ X.A_U) + (snd X.A_U X.A_U : _ ⟶ X.A_U) := by
        rw [← Category.id_comp μ[X.A_U], ← lift_fst_snd]
        exact (Hom.mul_def (fst X.A_U X.A_U) (snd X.A_U X.A_U)).symm
      have hlhs : a • μ[X.A_U] = a • (fst X.A_U X.A_U) + a • (snd X.A_U X.A_U) := by
        rw [hmul, smul_add]
      have hrhs : ((a • (𝟙 X.A_U)) ⊗ₘ (a • (𝟙 X.A_U))) ≫ μ[X.A_U] =
          a • (fst X.A_U X.A_U) + a • (snd X.A_U X.A_U) := by
        have ht : ((a • (𝟙 X.A_U)) ⊗ₘ (a • (𝟙 X.A_U))) =
            lift (fst X.A_U X.A_U ≫ (a • (𝟙 X.A_U))) (snd X.A_U X.A_U ≫ (a • (𝟙 X.A_U))) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [ht, ← Hom.mul_def (fst X.A_U X.A_U ≫ (a • (𝟙 X.A_U)))
          (snd X.A_U X.A_U ≫ (a • (𝟙 X.A_U))), New.ModuleObj.comp_smul, New.ModuleObj.comp_smul,
          Category.comp_id, Category.comp_id]
        rfl
      rw [hlhs, hrhs])

/-- The canonical `RMAction F (rmAbelianScheme X)` on the universal RM abelian scheme `X`. -/
def rmActionOfConcreteFamily {P : (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ} [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) : RMAction F (rmAbelianScheme X) where
  act := rmActHom X
  act_one := by
    apply AbelianScheme.toOverHom_injective
    have hhom : AbelianScheme.toOverHom (rmActHom X 1) = (1 : 𝓞 F) • (𝟙 X.A_U) := by
      dsimp only [rmActHom]; exact AbelianScheme.toOverHom_homMk _ _ _
    rw [hhom, AbelianScheme.toOverHom_id, one_smul]
    rfl
  act_mul a b := by
    apply AbelianScheme.toOverHom_injective
    have hhom : ∀ x, AbelianScheme.toOverHom (rmActHom X x) = x • (𝟙 X.A_U) := fun x ↦ by
      dsimp only [rmActHom]; exact AbelianScheme.toOverHom_homMk _ _ _
    rw [AbelianScheme.toOverHom_comp, hhom (a * b), hhom a, hhom b]
    change (a * b) • (𝟙 X.A_U) = (b • (𝟙 X.A_U)) ≫ (a • (𝟙 X.A_U))
    rw [New.ModuleObj.comp_smul, Category.comp_id, mul_smul]
  act_add a b := by
    let _ : GrpObj X.A_U := rmAbelianGrpObj X
    have hhom : ∀ x, AbelianScheme.toOverHom (rmActHom X x) = x • (𝟙 X.A_U) := fun x ↦ by
      dsimp only [rmActHom]; exact AbelianScheme.toOverHom_homMk _ _ _
    rw [hhom (a + b), hhom a, hhom b]
    change (a + b) • (𝟙 X.A_U) = lift (a • (𝟙 X.A_U)) (b • (𝟙 X.A_U)) ≫ μ[X.A_U]
    rw [add_smul, ← Hom.mul_def]
    rfl

/-- Pullback of an `RMAction` along a base-change morphism `q : S' ⟶ S₀`. -/
def rmActionBaseChange {S₀ S' : Scheme.{0}} {A₀ : AbelianScheme S₀}
    (rm : RMAction F A₀) (q : S' ⟶ S₀) : RMAction F (A₀.baseChange q) where
  act a := (AbelianScheme.baseChangeFunctor q).map (rm.act a)
  act_one := by
    change (AbelianScheme.baseChangeFunctor q).map (rm.act 1) =
      𝟙 ((AbelianScheme.baseChangeFunctor q).obj A₀)
    rw [rm.act_one, CategoryTheory.Functor.map_id]
  act_mul a b := by
    change (AbelianScheme.baseChangeFunctor q).map (rm.act (a * b)) =
      (AbelianScheme.baseChangeFunctor q).map (rm.act b) ≫
        (AbelianScheme.baseChangeFunctor q).map (rm.act a)
    rw [rm.act_mul, CategoryTheory.Functor.map_comp]
  act_add a b := by
    have hbc : ∀ x : A₀ ⟶ A₀,
        AbelianScheme.toOverHom ((AbelianScheme.baseChangeFunctor q).map x) =
          (Over.pullback q).map (AbelianScheme.toOverHom x) := fun _ ↦ rfl
    change AbelianScheme.toOverHom ((AbelianScheme.baseChangeFunctor q).map (rm.act (a + b))) =
      lift (AbelianScheme.toOverHom ((AbelianScheme.baseChangeFunctor q).map (rm.act a)))
        (AbelianScheme.toOverHom ((AbelianScheme.baseChangeFunctor q).map (rm.act b))) ≫
          μ[(A₀.baseChange q).toOver]
    rw [hbc (rm.act (a + b)), hbc (rm.act a), hbc (rm.act b), rm.act_add, Functor.map_comp]
    have hμ : μ[(A₀.baseChange q).toOver] =
        Functor.LaxMonoidal.μ (Over.pullback q) A₀.toOver A₀.toOver ≫
          (Over.pullback q).map μ[A₀.toOver] :=
      Functor.obj.μ_def (F := Over.pullback q) A₀.toOver
    rw [hμ]
    erw [← Category.assoc]
    congr 1
    have hδ : (Over.pullback q).map (lift (AbelianScheme.toOverHom (rm.act a))
          (AbelianScheme.toOverHom (rm.act b))) ≫
        Functor.OplaxMonoidal.δ (Over.pullback q) A₀.toOver A₀.toOver =
        lift ((Over.pullback q).map (AbelianScheme.toOverHom (rm.act a)))
          ((Over.pullback q).map (AbelianScheme.toOverHom (rm.act b))) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Functor.OplaxMonoidal.δ_fst, ← Functor.map_comp, lift_fst, lift_fst]
      · rw [Category.assoc, Functor.OplaxMonoidal.δ_snd, ← Functor.map_comp, lift_snd, lift_snd]
    calc (Over.pullback q).map (lift _ _)
        = (Over.pullback q).map (lift _ _) ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = (Over.pullback q).map (lift _ _) ≫
          (Functor.OplaxMonoidal.δ (Over.pullback q) A₀.toOver A₀.toOver ≫
            Functor.LaxMonoidal.μ (Over.pullback q) A₀.toOver A₀.toOver) := by
          rw [Functor.Monoidal.δ_μ]
      _ = ((Over.pullback q).map (lift _ _) ≫
          Functor.OplaxMonoidal.δ (Over.pullback q) A₀.toOver A₀.toOver) ≫
          Functor.LaxMonoidal.μ (Over.pullback q) A₀.toOver A₀.toOver := (Category.assoc _ _ _).symm
      _ = lift _ _ ≫ Functor.LaxMonoidal.μ (Over.pullback q) A₀.toOver A₀.toOver := by rw [hδ]

lemma hodgeIso_of_etaleIsog_conj {S : Scheme.{0}} {B₁ B₂ : AbelianScheme S} (g : ℕ)
    [SmoothOfRelativeDimension g B₁.toOver.hom] [SmoothOfRelativeDimension g B₂.toOver.hom]
    (e : B₁ ≅ B₂) [Etale (AbelianScheme.toOverHom e.hom).left]
    (ψ₁ : B₁ ⟶ B₁) (ψ₂ : B₂ ⟶ B₂)
    [Etale (AbelianScheme.toOverHom ψ₁).left] [Etale (AbelianScheme.toOverHom ψ₂).left]
    (hcomm : ψ₁ ≫ e.hom = e.hom ≫ ψ₂) :
    hodgeIso_of_etaleIsog S g ψ₂ =
      hodgeIso_of_etaleIsog S g e.hom ≪≫ hodgeIso_of_etaleIsog S g ψ₁ ≪≫
        (hodgeIso_of_etaleIsog S g e.hom).symm := by
  have : Etale (AbelianScheme.toOverHom (ψ₁ ≫ e.hom)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]
    exact MorphismProperty.comp_mem @Etale _ _ inferInstance inferInstance
  have : Etale (AbelianScheme.toOverHom (e.hom ≫ ψ₂)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]
    exact MorphismProperty.comp_mem @Etale _ _ inferInstance inferInstance
  have h1 : hodgeIso_of_etaleIsog S g (ψ₁ ≫ e.hom) =
      hodgeIso_of_etaleIsog S g (e.hom ≫ ψ₂) := by
    congr 1
  rw [hodgeIso_of_etaleIsog_comp S g ψ₁ e.hom,
    hodgeIso_of_etaleIsog_comp S g e.hom ψ₂] at h1
  ext1
  have h2 := congrArg (fun k : _ ≅ _ ↦ k.hom ≫ (hodgeIso_of_etaleIsog S g e.hom).inv) h1
  simpa [Category.assoc] using h2.symm

def abelianBaseChangeCompIso {S₀ S₁ S₂ : Scheme.{0}} (A : AbelianScheme S₀)
    (f : S₁ ⟶ S₀) (g : S₂ ⟶ S₁) : (A.baseChange f).baseChange g ≅ A.baseChange (g ≫ f) :=
  letI : MonObj A.toOver := inferInstance
  let e : (A.baseChange (g ≫ f)).toOver ≅ ((A.baseChange f).baseChange g).toOver :=
    (Over.pullbackComp g f).app A.toOver
  have h1 : η[(A.baseChange (g ≫ f)).toOver] ≫ e.hom =
      η[((A.baseChange f).baseChange g).toOver] := by
    change (Functor.LaxMonoidal.ε (Over.pullback (g ≫ f)) ≫
        (Over.pullback (g ≫ f)).map η[A.toOver]) ≫ (Over.pullbackComp g f).hom.app A.toOver = _
    rw [Category.assoc]
    have hnat := ((Over.pullbackComp g f).hom.naturality η[A.toOver])
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    rw [hnat, ← Category.assoc, NatTrans.IsMonoidal.unit (τ := (Over.pullbackComp g f).hom),
      Functor.LaxMonoidal.comp_ε, Category.assoc, ← Functor.map_comp]
    rfl
  have h2 : μ[(A.baseChange (g ≫ f)).toOver] ≫ e.hom =
      (e.hom ⊗ₘ e.hom) ≫ μ[((A.baseChange f).baseChange g).toOver] := by
    change (Functor.LaxMonoidal.μ (Over.pullback (g ≫ f)) A.toOver A.toOver ≫
        (Over.pullback (g ≫ f)).map μ[A.toOver]) ≫ (Over.pullbackComp g f).hom.app A.toOver = _
    rw [Category.assoc]
    have hnat := ((Over.pullbackComp g f).hom.naturality μ[A.toOver])
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    rw [hnat, ← Category.assoc, NatTrans.IsMonoidal.tensor (τ := (Over.pullbackComp g f).hom),
      Category.assoc, Functor.LaxMonoidal.comp_μ, Category.assoc, ← Functor.map_comp]
    rfl
  letI : IsMonHom (e.hom : (A.baseChange (g ≫ f)).toOver ⟶
      ((A.baseChange f).baseChange g).toOver) := ⟨h1, h2⟩
  (AbelianScheme.isoMk (A := A.baseChange (g ≫ f)) (B := (A.baseChange f).baseChange g) e).symm

/-- Naturality of `abelianBaseChangeCompIso` combined with an equality `g ≫ f = h`. -/
lemma abelianBaseChangeCompIso_eq_naturality {S₀ S₁ S₂ : Scheme.{0}} (A : AbelianScheme S₀)
    (f : S₁ ⟶ S₀) (g : S₂ ⟶ S₁) {h : S₂ ⟶ S₀} (hfg : g ≫ f = h) (φ : A ⟶ A) :
    let e := abelianBaseChangeCompIso A f g ≪≫ eqToIso (congrArg A.baseChange hfg)
    (AbelianScheme.baseChangeFunctor g).map ((AbelianScheme.baseChangeFunctor f).map φ) ≫
      e.hom = e.hom ≫ (AbelianScheme.baseChangeFunctor h).map φ := by
  cases hfg
  intro e
  have he : e.hom = (abelianBaseChangeCompIso A f g).hom := by simp [e]
  rw [he]
  apply AbelianScheme.toOverHom_injective
  erw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp]
  dsimp only [abelianBaseChangeCompIso, Iso.symm_hom]
  erw [AbelianScheme.toOverHom_isoMk_inv, AbelianScheme.toOverHom_baseChangeFunctor_map,
    AbelianScheme.toOverHom_baseChangeFunctor_map, AbelianScheme.toOverHom_baseChangeFunctor_map]
  exact (Over.pullbackComp g f).inv.naturality (AbelianScheme.toOverHom φ)

lemma expMap_rmAct_eq {P : (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ} [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F) (α : 𝓞 F)
    (z : RMComplexSpace F) :
    (X.u τ).expMap (rmIntAction α z) =
      (X.u τ).expMap z ≫ (Over.pullback (X.ηU τ)).map (α • 𝟙 X.A_U) := by
  rw [X.u_smul τ α z]
  let f := X.ηU τ
  apply ((Over.mapPullbackAdj f).homEquiv _ _).symm.injective
  let equiv := ((Over.mapPullbackAdj f).homEquiv (𝟙_ (Over (Spec (.of ℂ)))) X.A_U)
  let y : (Over.map f).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ X.A_U := equiv.symm ((X.u τ).expMap z)
  have hy : (Over.map f).map ((X.u τ).expMap z) ≫ (Over.mapPullbackAdj f).counit.app X.A_U =
      y := (Adjunction.homEquiv_counit _ _ _ _).symm
  have hsm : α • (X.u τ).expMap z = equiv (α • y) := rfl
  have heq : equiv.symm (α • (X.u τ).expMap z) = α • y := by
    rw [hsm, equiv.symm_apply_apply]
  calc (Over.map f).map (α • (X.u τ).expMap z) ≫ (Over.mapPullbackAdj f).counit.app X.A_U
      = equiv.symm (α • (X.u τ).expMap z) := (Adjunction.homEquiv_counit _ _ _ _).symm
    _ = α • y := heq
    _ = y ≫ (α • 𝟙 X.A_U) := by rw [New.ModuleObj.comp_smul, Category.comp_id]
    _ = ((Over.map f).map ((X.u τ).expMap z) ≫ (Over.mapPullbackAdj f).counit.app X.A_U) ≫
        (α • 𝟙 X.A_U) := by rw [hy]
    _ = (Over.map f).map ((X.u τ).expMap z) ≫
        ((Over.mapPullbackAdj f).counit.app X.A_U ≫ (α • 𝟙 X.A_U)) := Category.assoc _ _ _
    _ = (Over.map f).map ((X.u τ).expMap z) ≫
        ((Over.map f).map ((Over.pullback f).map (α • 𝟙 X.A_U)) ≫
          (Over.mapPullbackAdj f).counit.app X.A_U) := by
        have hnat : (Over.map f).map ((Over.pullback f).map (α • 𝟙 X.A_U)) ≫
            (Over.mapPullbackAdj f).counit.app X.A_U =
            (Over.mapPullbackAdj f).counit.app X.A_U ≫ (α • 𝟙 X.A_U) :=
          (Over.mapPullbackAdj f).counit.naturality (α • 𝟙 X.A_U)
        rw [hnat]
    _ = (Over.map f).map ((X.u τ).expMap z ≫ (Over.pullback f).map (α • 𝟙 X.A_U)) ≫
        (Over.mapPullbackAdj f).counit.app X.A_U := by
        rw [Functor.map_comp, Category.assoc]

lemma card_infinitePlace_eq_finrank :
    Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  have he1 : InfinitePlace F ≃ (F →+* ℂ) :=
    Equiv.ofBijective InfinitePlace.embedding
      ⟨InfinitePlace.embedding_injective F, fun φ ↦
        ⟨InfinitePlace.mk φ,
          InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
  rw [Fintype.card_congr he1]
  exact NumberField.Embeddings.card F ℂ

lemma rmIntAction_det_eq_norm (α : 𝓞 F) :
    (rmIntAction α).toLinearMap.det = ((Algebra.norm ℤ α : ℤ) : ℂ) := by
  let b := Pi.basisFun ℂ (InfinitePlace F)
  have hmat : LinearMap.toMatrix b b (rmIntAction α).toLinearMap =
      Matrix.diagonal fun w : InfinitePlace F ↦ (realEmb w (α : F) : ℂ) := by
    ext w₁ w₂
    simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_apply, ContinuousLinearMap.coe_coe,
      rmIntAction, ContinuousLinearMap.pi_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.basisFun_repr, Pi.single_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    by_cases h : w₁ = w₂ <;> simp [h]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal,
    ← Complex.ofReal_prod, prod_realEmb_eq_norm_rat, ← Algebra.coe_norm_int]
  norm_cast

end RMConcreteFamilyAction

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
