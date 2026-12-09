module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.AffineGluing
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CechBaseChange
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FieldFiberDualityInput
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HigherDirectImageCech
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TopDirectImageIso
public import TauCeti.LinearAlgebra.ExteriorPower.Invertible
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GrauertConstantDim
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDim
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear

/-!
# Alternating Gluing on Affine Opens & Affine Bijectivity of `exposedIterCupExt`

1. `altMapOfAffineOpens`: glues a compatible family of `Γ(S, U)`-alternating maps
   `(Γ(E, U)) [⋀^Fin g]→ₗ[Γ(S, U)] Γ(G, U)` on affine opens `U ⊆ S` to all opens `W : S.Opensᵒᵖ`.
2. `exposedIterCupExt_bijective_over_affine`: over an affine open `U ⊆ S` of a reduced locally
   Noetherian scheme `S` with `IsUnit (2 : Γ(S, U))`, the exposed exterior iterated cup product
   `⋀[Γ(S, U)]^g H¹(π⁻¹ U, 𝒪) →ₗ[Γ(S, U)] H^g(π⁻¹ U, 𝒪)` is bijective.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section AffineOpenGluingAlt

private lemma map_update_eq {α β : Type*} {g : ℕ} [DecidableEq (Fin g)] (f : α → β)
    (m : Fin g → α) (i : Fin g) (x : α) :
    (fun j ↦ f (Function.update m i x j)) = Function.update (fun j ↦ f (m j)) i (f x) := by
  ext j; by_cases hj : j = i <;> simp [hj]

variable {S : Scheme.{0}} {E G : S.Modules} {g : ℕ}
  (ψ : ∀ (U : S.Opens) (_ : IsAffineOpen U), (Γ(E, U)) [⋀^Fin g]→ₗ[Γ(S, U)] Γ(G, U))
  (hcompat : ∀ {V U : S.Opens} (_ : IsAffineOpen V) (_ : IsAffineOpen U) (hVU : V ≤ U)
    (m : Fin g → Γ(E, U)), G.presheaf.map (homOfLE hVU).op (ψ U ‹_› m) =
      ψ V ‹_› (fun i ↦ E.presheaf.map (homOfLE hVU).op (m i)))

section
include ψ hcompat

lemma existsUnique_gluing_affineOpens_alt (W : S.Opens) (m : Fin g → Γ(E, W)) :
    ∃! t : Γ(G, W),
      ∀ (U : S.Opens) (hU : IsAffineOpen U) (hUW : U ≤ W),
        G.presheaf.map (homOfLE hUW).op t =
          ψ U hU (fun i ↦ E.presheaf.map (homOfLE hUW).op (m i)) := by
  let I := { U : S.Opens // IsAffineOpen U ∧ U ≤ W }
  let cov : I → S.Opens := fun i ↦ i.1
  have hcov : W ≤ ⨆ i : I, cov i := by
    intro x hxW
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
    exact Opens.mem_iSup.mpr ⟨⟨U, hU, hUW⟩, hxU⟩
  let sf : ∀ i : I, Γ(G, cov i) :=
    fun i ↦ ψ i.1 i.2.1 (fun k ↦ E.presheaf.map (homOfLE i.2.2).op (m k))
  have hcomp : TopCat.Presheaf.IsCompatible G.presheaf cov sf := by
    intro i j
    apply TopCat.Presheaf.section_ext ⟨G.presheaf, G.isSheaf⟩ (cov i ⊓ cov j)
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVij⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open hx (cov i ⊓ cov j).isOpen
    have hVij' : V ≤ cov i ⊓ cov j := hVij
    have hVi : V ≤ cov i := hVij'.trans inf_le_left
    have hVj : V ≤ cov j := hVij'.trans inf_le_right
    have hL : G.presheaf.map (homOfLE hVij').op
          (G.presheaf.map (Opens.infLELeft (cov i) (cov j)).op (sf i)) =
        ψ V hV (fun k ↦ E.presheaf.map (homOfLE (hVi.trans i.2.2)).op (m k)) := by
      rw [← ConcreteCategory.comp_apply, ← G.presheaf.map_comp]
      dsimp only [sf]
      rw [show (Opens.infLELeft (cov i) (cov j)).op ≫ (homOfLE hVij').op =
        (homOfLE hVi).op from rfl, hcompat hV i.2.1 hVi]
      congr 1; ext k
      rw [← ConcreteCategory.comp_apply, ← E.presheaf.map_comp]; rfl
    have hR : G.presheaf.map (homOfLE hVij').op
          (G.presheaf.map (Opens.infLERight (cov i) (cov j)).op (sf j)) =
        ψ V hV (fun k ↦ E.presheaf.map (homOfLE (hVj.trans j.2.2)).op (m k)) := by
      rw [← ConcreteCategory.comp_apply, ← G.presheaf.map_comp]
      dsimp only [sf]
      rw [show (Opens.infLERight (cov i) (cov j)).op ≫ (homOfLE hVij').op =
        (homOfLE hVj).op from rfl, hcompat hV j.2.1 hVj]
      congr 1; ext k
      rw [← ConcreteCategory.comp_apply, ← E.presheaf.map_comp]; rfl
    rw [← TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE hVij') x hxV,
      ← TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE hVij') x hxV, hL, hR]
  obtain ⟨t, ht, huniq⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨G.presheaf, G.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat S) cov W
    (fun i ↦ homOfLE i.2.2) hcov sf hcomp
  exact ⟨t, fun U hU hUW ↦ ht ⟨U, hU, hUW⟩, fun t' ht' ↦ huniq t' fun i ↦ ht' i.1 i.2.1 i.2.2⟩

def altMapOfAffineOpensFun (W : S.Opens) (m : Fin g → Γ(E, W)) : Γ(G, W) :=
  (existsUnique_gluing_affineOpens_alt ψ hcompat W m).choose

lemma altMapOfAffineOpensFun_res (W : S.Opens) (m : Fin g → Γ(E, W))
    (U : S.Opens) (hU : IsAffineOpen U) (hUW : U ≤ W) :
    G.presheaf.map (homOfLE hUW).op (altMapOfAffineOpensFun ψ hcompat W m) =
      ψ U hU (fun i ↦ E.presheaf.map (homOfLE hUW).op (m i)) :=
  (existsUnique_gluing_affineOpens_alt ψ hcompat W m).choose_spec.1 U hU hUW

lemma altMapOfAffineOpensFun_update_add (W : S.Opens) {inst : DecidableEq (Fin g)}
    (m : Fin g → Γ(E, W)) (i : Fin g) (x y : Γ(E, W)) :
    altMapOfAffineOpensFun ψ hcompat W (@Function.update _ _ inst m i (x + y)) =
      altMapOfAffineOpensFun ψ hcompat W (@Function.update _ _ inst m i x) +
        altMapOfAffineOpensFun ψ hcompat W (@Function.update _ _ inst m i y) :=
  letI := inst
  (existsUnique_gluing_affineOpens_alt ψ hcompat W (Function.update m i (x + y))).unique
    (altMapOfAffineOpensFun_res ψ hcompat W (Function.update m i (x + y))) fun U hU hUW ↦ by
      rw [map_add, altMapOfAffineOpensFun_res ψ hcompat W _ U hU hUW,
        altMapOfAffineOpensFun_res ψ hcompat W _ U hU hUW,
        map_update_eq, map_update_eq, map_update_eq, map_add, AlternatingMap.map_update_add]

lemma altMapOfAffineOpensFun_update_smul (W : S.Opens) {inst : DecidableEq (Fin g)}
    (m : Fin g → Γ(E, W)) (i : Fin g) (r : Γ(S, W)) (x : Γ(E, W)) :
    altMapOfAffineOpensFun ψ hcompat W (@Function.update _ _ inst m i (r • x)) =
      r • altMapOfAffineOpensFun ψ hcompat W (@Function.update _ _ inst m i x) :=
  letI := inst
  (existsUnique_gluing_affineOpens_alt ψ hcompat W (Function.update m i (r • x))).unique
    (altMapOfAffineOpensFun_res ψ hcompat W (Function.update m i (r • x))) fun U hU hUW ↦ by
      rw [G.map_smul, altMapOfAffineOpensFun_res ψ hcompat W _ U hU hUW,
        map_update_eq, map_update_eq, E.map_smul, AlternatingMap.map_update_smul]

lemma altMapOfAffineOpensFun_eq_zero (W : S.Opens) (m : Fin g → Γ(E, W)) {i j : Fin g} (hij : m i = m j) (hm : i ≠ j) :
    altMapOfAffineOpensFun ψ hcompat W m = 0 :=
  (existsUnique_gluing_affineOpens_alt ψ hcompat W m).unique (altMapOfAffineOpensFun_res ψ hcompat W m) fun U hU hUW ↦ by
    rw [map_zero]; exact ((ψ U hU).map_eq_zero_of_eq _ (by simp [hij]) hm).symm

/-- Glue a compatible family of `Γ(S, U)`-alternating maps on affine opens to an alternating map
`(E.val.obj W) [⋀^Fin g]→ₗ[S.sheaf.obj.obj W] G.val.obj W` on every open `W : S.Opensᵒᵖ`. -/
def altMapOfAffineOpens (W : S.Opensᵒᵖ) :
    (E.val.obj W) [⋀^Fin g]→ₗ[S.sheaf.obj.obj W] G.val.obj W where
  toFun m := altMapOfAffineOpensFun ψ hcompat W.unop m
  map_update_add' := fun {inst} m i x y ↦ @altMapOfAffineOpensFun_update_add S E G g ψ hcompat W.unop inst m i x y
  map_update_smul' := fun {inst} m i r x ↦ @altMapOfAffineOpensFun_update_smul S E G g ψ hcompat W.unop inst m i r x
  map_eq_zero_of_eq' := fun m {_ _} hij hm ↦ altMapOfAffineOpensFun_eq_zero ψ hcompat W.unop m hij hm

lemma altMapOfAffineOpens_res {W₁ W₂ : S.Opensᵒᵖ} (f : W₁ ⟶ W₂) (m : Fin g → E.val.obj W₁) :
    G.val.map f (altMapOfAffineOpens ψ hcompat W₁ m) =
      altMapOfAffineOpens ψ hcompat W₂ (fun i ↦ E.val.map f (m i)) := by
  have hle : W₂.unop ≤ W₁.unop := leOfHom f.unop
  refine (existsUnique_gluing_affineOpens_alt ψ hcompat W₂.unop
    (fun i ↦ E.val.map f (m i))).unique ?_ (altMapOfAffineOpensFun_res ψ hcompat W₂.unop _)
  intro U hU hUW₂
  change G.presheaf.map (homOfLE hUW₂).op
      (G.presheaf.map f (altMapOfAffineOpensFun ψ hcompat W₁.unop m)) = _
  rw [← ConcreteCategory.comp_apply, ← G.presheaf.map_comp,
    show f ≫ (homOfLE hUW₂).op = (homOfLE (hUW₂.trans hle)).op from rfl,
    altMapOfAffineOpensFun_res ψ hcompat W₁.unop m U hU (hUW₂.trans hle)]
  congr 1; ext i
  let x : Γ(E, W₁.unop) := m i
  have hi : E.presheaf.map (homOfLE hUW₂).op (E.presheaf.map f x) =
      E.presheaf.map (homOfLE (hUW₂.trans hle)).op x := by
    rw [← ConcreteCategory.comp_apply, ← E.presheaf.map_comp]; rfl
  exact hi.symm

lemma altMapOfAffineOpens_eq (U : S.Opens) (hU : IsAffineOpen U) (m : Fin g → Γ(E, U)) :
    altMapOfAffineOpens ψ hcompat (op U) m = ψ U hU m := by
  have h := altMapOfAffineOpensFun_res ψ hcompat U m U hU le_rfl
  rw [show (homOfLE (le_refl U)).op = 𝟙 (op U) from rfl, G.presheaf.map_id,
    ConcreteCategory.id_apply] at h
  change altMapOfAffineOpensFun ψ hcompat U m = _; rw [h]; congr 1; ext i
  rw [E.presheaf.map_id, ConcreteCategory.id_apply]

end
end AffineOpenGluingAlt

section LocalIterCupBijective

private lemma smooth_baseChange_loc {S S' : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (f : S' ⟶ S) :
    SmoothOfRelativeDimension g (A.baseChange f).toOver.hom := by
  rw [AbelianScheme.smoothOfRelativeDimension_iff]; intro q; rw [AbelianScheme.relativeDimension_baseChange]
  exact (AbelianScheme.smoothOfRelativeDimension_iff (A := A) (n := g)).mp ‹_› _

private lemma rankAtStalk_ext_of_proj {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (n : ℕ) (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (⋀[R]^n M) p = (Module.rankAtStalk (R := R) M p).choose n :=
  exteriorPower.rankAtStalk_eq_choose n p

private lemma finrank_fiber_unit_baseChange {S : Scheme.{0}} (A : AbelianScheme S)
    {n r : ℕ} {U : S.Opens} (hU : IsAffineOpen U)
    (hfib : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ S),
      letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
      letI : Module K (Cohomology (SheafOfModules.unit (A.baseChange f).toScheme.ringCatSheaf) n) :=
        cohomologyBaseModule K (A.baseChange f).toScheme _ n
      Module.finrank K (Cohomology (SheafOfModules.unit (A.baseChange f).toScheme.ringCatSheaf) n) = r) :
    let AU := A.baseChange hU.fromSpec
    ∀ p : PrimeSpectrum Γ(S, U),
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (AU.toScheme ↘ Spec (.of Γ(S, U)))
          (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField))))).obj
            (SheafOfModules.unit AU.toScheme.ringCatSheaf)) n) = r := by
  intro AU p
  let K := p.asIdeal.ResidueField
  let fp : Spec (.of K) ⟶ Spec (.of Γ(S, U)) := Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) K))
  let eBC : (Limits.pullback AU.toOver.hom fp) ≅ (A.baseChange (fp ≫ hU.fromSpec)).toScheme :=
    pullbackLeftPullbackSndIso A.toOver.hom hU.fromSpec fp
  let _ : (Limits.pullback AU.toOver.hom fp).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  let _ : (A.baseChange (fp ≫ hU.fromSpec)).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange (fp ≫ hU.fromSpec)).toOver.hom⟩
  have : eBC.hom.IsOver (Spec (.of K)) := ⟨pullbackLeftPullbackSndIso_hom_snd A.toOver.hom hU.fromSpec fp⟩
  let _ : Module K (Cohomology ((Scheme.Modules.pullback (pullback.fst AU.toOver.hom fp)).obj
      (SheafOfModules.unit AU.toScheme.ringCatSheaf)) n) := cohomologyBaseModule K (Limits.pullback AU.toOver.hom fp) _ n
  let _ : Module K (Cohomology (SheafOfModules.unit (A.baseChange (fp ≫ hU.fromSpec)).toScheme.ringCatSheaf) n) :=
    cohomologyBaseModule K (A.baseChange (fp ≫ hU.fromSpec)).toScheme _ n
  let eMod : (Scheme.Modules.pullback (pullback.fst AU.toOver.hom fp)).obj
        (SheafOfModules.unit AU.toScheme.ringCatSheaf) ≅
      (Scheme.Modules.pullback eBC.hom).obj
        (SheafOfModules.unit (A.baseChange (fp ≫ hU.fromSpec)).toScheme.ringCatSheaf) :=
    Scheme.Modules.pullbackObjUnitIso (pullback.fst AU.toOver.hom fp) ≪≫ (Scheme.Modules.pullbackObjUnitIso eBC.hom).symm
  let e1 := cohomologyBaseLinearEquivOfIso K eMod n
  let e2 := eBC.hom.cohomologyPullbackBaseLinearEquivOfIsIso K
    (SheafOfModules.unit (A.baseChange (fp ≫ hU.fromSpec)).toScheme.ringCatSheaf) n
  exact (e1.trans e2).finrank_eq.trans (hfib K (fp ≫ hU.fromSpec))

/-- Over every affine open `U ⊆ S` where `2` is a unit, the exposed exterior iterated cup
product `⋀[Γ(S, U)]^g H¹(π⁻¹ U, 𝒪) →ₗ[Γ(S, U)] H^g(π⁻¹ U, 𝒪)` is bijective. -/
theorem exposedIterCupExt_bijective_over_affine {S : Scheme.{0}} [IsLocallyNoetherian S]
    [IsReduced S] (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    {M : InvertibleSheaf A.toScheme} {d : ℕ} {s : Fin d → Γ(M.obj, ⊤)}
    (hF : FieldFiberDualityInput A g M s) {U : S.Opens} (hU : IsAffineOpen U)
    (h2U : IsUnit (2 : Γ(S, U))) :
    let W := A.toOver.hom ⁻¹ᵁ U
    letI : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
    haveI : CompactSpace W.toScheme := compactSpace_preimage_of_affine A hU
    haveI : IsSeparated (W.toScheme ↘ Spec (.of Γ(S, U))) := isSeparated_preimage_of_affine A hU
    Function.Bijective (exposedIterCupExt Γ(S, U) W.toScheme h2U g) := by
  dsimp only
  let R : Type := Γ(S, U)
  let W := A.toOver.hom ⁻¹ᵁ U
  let instW : W.toScheme.Over (Spec (.of R)) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
  have : CompactSpace W.toScheme := compactSpace_preimage_of_affine A hU
  have : IsSeparated (W.toScheme ↘ Spec (.of R)) := isSeparated_preimage_of_affine A hU
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : _root_.IsReduced R := IsReduced.component_reduced U
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let AU := A.baseChange hU.fromSpec
  let _ : AU.toScheme.Over (Spec (.of R)) := ⟨AU.toOver.hom⟩
  have : CompactSpace AU.toScheme := QuasiCompact.compactSpace_of_compactSpace AU.toOver.hom
  have : IsSeparated (AU.toScheme ↘ Spec (.of R)) := inferInstanceAs (IsSeparated AU.toOver.hom)
  have hfib1 : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ S),
      letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
      letI : Module K (Cohomology (SheafOfModules.unit (A.baseChange f).toScheme.ringCatSheaf) 1) :=
        cohomologyBaseModule K (A.baseChange f).toScheme _ 1
      Module.finrank K (Cohomology (SheafOfModules.unit (A.baseChange f).toScheme.ringCatSheaf) 1) = g := by
    intro K _ f; have := smooth_baseChange_loc A g f; exact finrank_cohomology_one_abelian_field K (A.baseChange f) g
  have hfibg : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ S),
      letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
      letI : Module K (Cohomology (SheafOfModules.unit (A.baseChange f).toScheme.ringCatSheaf) g) :=
        cohomologyBaseModule K (A.baseChange f).toScheme _ g
      Module.finrank K (Cohomology (SheafOfModules.unit (A.baseChange f).toScheme.ringCatSheaf) g) = 1 :=
    fun K _ f ↦ hF.finrank_unit_top K f
  have hfp1 := finrank_fiber_unit_baseChange A hU hfib1
  have hfpg := finrank_fiber_unit_baseChange A hU hfibg
  let T_AU : FiniteLocallyFreeSheaf AU.toScheme :=
    (InvertibleSheaf.toFiniteLocallyFree AU.toScheme).obj (InvertibleSheaf.trivial AU.toScheme)
  let eT_AU : T_AU.obj ≅ SheafOfModules.unit AU.toScheme.ringCatSheaf :=
    eqToIso (InvertibleSheaf.trivial_obj AU.toScheme) ≪≫ TauCeti.SheafOfModules.freePUnitIsoUnit AU.toScheme.ringCatSheaf
  have hfib_flf : ∀ (n r : ℕ),
      (∀ p : PrimeSpectrum R, Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (AU.toScheme ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
              (SheafOfModules.unit AU.toScheme.ringCatSheaf)) n) = r) →
      ∀ p : PrimeSpectrum R, Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (AU.toScheme ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj T_AU.obj) n) = r := by
    intro n r hr p
    let f_p := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
    let _ : (Limits.pullback AU.toOver.hom f_p).Over (Spec (.of p.asIdeal.ResidueField)) := ⟨pullback.snd _ _⟩
    let eMod := (Scheme.Modules.pullback (pullback.fst AU.toOver.hom f_p)).mapIso eT_AU
    exact (cohomologyBaseLinearEquivOfIso p.asIdeal.ResidueField eMod n).finrank_eq.trans (hr p)
  obtain ⟨hfin1T, hproj1T, hrk1T, -⟩ := grauert_constant_fiber_dim_affine AU T_AU 1 g (hfib_flf 1 g hfp1)
  obtain ⟨hfingT, hprojgT, hrkgT, -⟩ := grauert_constant_fiber_dim_affine AU T_AU g 1 (hfib_flf g 1 hfpg)
  let _ : Module R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) 1) := cohomologyBaseModule R AU.toScheme _ 1
  let _ : Module R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g) := cohomologyBaseModule R AU.toScheme _ g
  let eC1 := cohomologyBaseLinearEquivOfIso R eT_AU 1
  let eCg := cohomologyBaseLinearEquivOfIso R eT_AU g
  have hfin1 : Module.Finite R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) 1) := Module.Finite.equiv eC1
  have hproj1 : Module.Projective R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) 1) := Module.Projective.of_equiv eC1
  have hrk1 : ∀ p : PrimeSpectrum R,
      Module.rankAtStalk (R := R) (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) 1) p = g :=
    fun p ↦ (congrFun (Module.rankAtStalk_eq_of_equiv eC1.symm) p).trans (hrk1T p)
  have hfing : Module.Finite R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g) := Module.Finite.equiv eCg
  have hprojg : Module.Projective R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g) := Module.Projective.of_equiv eCg
  have hrkg : ∀ p : PrimeSpectrum R,
      Module.rankAtStalk (R := R) (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g) p = 1 :=
    fun p ↦ (congrFun (Module.rankAtStalk_eq_of_equiv eCg.symm) p).trans (hrkgT p)
  have hrkExt : ∀ p : PrimeSpectrum R,
      Module.rankAtStalk (R := R) (⋀[R]^g (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) 1)) p =
      Module.rankAtStalk (R := R) (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g) p := by
    intro p; rw [rankAtStalk_ext_of_proj g p, hrk1 p, Nat.choose_self, hrkg p]
  have := smooth_baseChange_loc A g hU.fromSpec
  have hAU_bij : Function.Bijective (exposedIterCupExt R AU.toScheme h2U g) := by
    refine bijective_of_residueField_baseChange_injective_proj
      (exposedIterCupExt R AU.toScheme h2U g) hrkExt fun p ↦ ?_
    let K := p.asIdeal.ResidueField
    let fp : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let Ap := AU.baseChange fp
    let g_p : Ap.toScheme ⟶ AU.toScheme := pullback.fst AU.toOver.hom fp
    let Hp : IsPullback g_p (Ap.toScheme ↘ Spec (.of K)) AU.toOver.hom fp := IsPullback.of_hasPullback AU.toOver.hom fp
    let _ : Ap.toScheme.Over (Spec (.of K)) := ⟨Ap.toOver.hom⟩
    have : CompactSpace Ap.toScheme := QuasiCompact.compactSpace_of_compactSpace Ap.toOver.hom
    have : IsSeparated (Ap.toScheme ↘ Spec (.of K)) := inferInstanceAs (IsSeparated Ap.toOver.hom)
    have := smooth_baseChange_loc AU g fp
    have hb1 : Function.Bijective (cechPullbackBaseChange R K g_p Hp 1) :=
      cechPullbackBaseChange_bijective R K AU g_p Hp 1 g hfp1
    have hbg : Function.Bijective (cechPullbackBaseChange R K g_p Hp g) :=
      cechPullbackBaseChange_bijective R K AU g_p Hp g 1 hfpg
    have hcomm := cechPullbackBaseChange_iterCupExt R K g_p Hp h2U g
    let _ : Module K (Cohomology (SheafOfModules.unit Ap.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule K Ap.toScheme _ 1
    let _ : Module K (Cohomology (SheafOfModules.unit Ap.toScheme.ringCatSheaf) g) :=
      cohomologyBaseModule K Ap.toScheme _ g
    have hinjR : Function.Injective
        (((exposedIterCupExt K Ap.toScheme (by simpa only [map_ofNat] using h2U.map (algebraMap R K)) g).comp
          (exteriorPower.map g (cechPullbackBaseChange R K g_p Hp 1))).comp
            (TauCeti.exteriorPower.equivBaseChange K g).symm.toLinearMap) := by
      have hinjF := exposedIterCupExt_injective_field K Ap
        (by simpa only [map_ofNat] using h2U.map (algebraMap R K)) g
      have hinjMap : Function.Injective (exteriorPower.map g (cechPullbackBaseChange R K g_p Hp 1)) :=
        ((LinearEquiv.ofBijective _ hb1).exteriorPower g).bijective.injective
      exact hinjF.comp (hinjMap.comp (TauCeti.exteriorPower.equivBaseChange K g).symm.injective)
    rw [← hcomm, LinearMap.coe_comp] at hinjR
    exact hinjR.of_comp
  have : IsAffine U.toScheme := hU
  have hpbRest := (isPullback_morphismRestrict A.toOver.hom U).flip
  let gU : AU.toScheme ⟶ W.toScheme :=
    hpbRest.lift (pullback.fst A.toOver.hom hU.fromSpec) (AU.toOver.hom ≫ hU.isoSpec.inv)
      (by rw [Category.assoc]; exact pullback.condition)
  have hgU_fst : gU ≫ (A.toOver.hom ⁻¹ᵁ U).ι = pullback.fst A.toOver.hom hU.fromSpec :=
    hpbRest.lift_fst _ _ _
  have hgU_snd : gU ≫ (A.toOver.hom ∣_ U) = AU.toOver.hom ≫ hU.isoSpec.inv :=
    hpbRest.lift_snd _ _ _
  have hpb' : IsPullback gU AU.toOver.hom (A.toOver.hom ∣_ U) hU.isoSpec.inv :=
    IsPullback.of_right (by rw [hgU_fst]; exact IsPullback.of_hasPullback _ _)
      hgU_snd hpbRest
  have : IsIso gU := MorphismProperty.of_isPullback hpb'.flip inferInstance
  let gInv : W.toScheme ⟶ AU.toScheme := inv gU
  have hsp : Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (.of R)) := by
    change Spec.map (𝟙 (.of R)) = _; exact Spec.map_id _
  have hgInv_isOver : gInv.IsOver (Spec (.of R)) := ⟨by
    have hgU_over : gU ≫ (W.toScheme ↘ Spec (.of R)) = AU.toOver.hom := by
      change gU ≫ (A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom = AU.toOver.hom
      rw [← Category.assoc, hgU_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change gInv ≫ AU.toOver.hom = _
    rw [← hgU_over, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]⟩
  have hgInv_over : gInv ≫ AU.toOver.hom =
      (W.toScheme ↘ Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R R)) := by
    rw [hsp, Category.comp_id]; exact hgInv_isOver.1
  have HgInv : IsPullback gInv (W.toScheme ↘ Spec (.of R)) AU.toOver.hom
      (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by rw [hsp]; infer_instance
    exact IsPullback.of_horiz_isIso ⟨hgInv_over⟩
  have hbij_bc (n r : ℕ)
      (hr : ∀ p : PrimeSpectrum R,
        Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (AU.toScheme ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
              (SheafOfModules.unit AU.toScheme.ringCatSheaf)) n) = r) :
      Function.Bijective (@exposedCechPullbackHom R _ W.toScheme AU.toScheme instW _ _ _ _ _
        gInv hgInv_isOver n) := by
    let _ : Module R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) n) := cohomologyBaseModule R AU.toScheme _ n
    let _ : Module R (Cohomology (SheafOfModules.unit W.toScheme.ringCatSheaf) n) := cohomologyBaseModule R W.toScheme _ n
    have hbc := cechPullbackBaseChange_bijective R R AU gInv HgInv n r hr
    let eLid := (TensorProduct.lid R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) n)).symm
    have heq : overOfBaseChange R R (Y := W.toScheme) = instW := by
      dsimp only [overOfBaseChange, instW]; congr 1; rw [hsp, Category.comp_id]; rfl
    have hbc_over : ∀ (o₁ o₂ : W.toScheme.Over (Spec (.of R))), o₁ = o₂ →
        ∀ (h1 : IsSeparated o₁.hom) (h2 : IsSeparated o₂.hom)
          (o1 : @Scheme.Hom.IsOver _ _ gInv (Spec (.of R)) o₁ _) (o2 : @Scheme.Hom.IsOver _ _ gInv (Spec (.of R)) o₂ _)
          (u : Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) n),
          @exposedCechPullbackHom R _ W.toScheme AU.toScheme o₁ _ _ _ h1 _ gInv o1 n u =
            @exposedCechPullbackHom R _ W.toScheme AU.toScheme o₂ _ _ _ h2 _ gInv o2 n u := by
      rintro o₁ _ rfl _ _ _ _ _; rfl
    have hfun : (⇑(@exposedCechPullbackHom R _ W.toScheme AU.toScheme instW _ _ _ _ _ gInv hgInv_isOver n)) =
        ⇑(cechPullbackBaseChange R R gInv HgInv n) ∘ ⇑eLid := by
      funext u; dsimp only [Function.comp_apply, eLid, TensorProduct.lid_symm_apply]
      exact (hbc_over instW (overOfBaseChange R R) heq.symm _ (isSeparatedOfBaseChange R R)
        hgInv_isOver (isOverOfBaseChange R R gInv HgInv) u).trans
        ((one_smul R _).symm.trans (cechPullbackBaseChange_tmul R R gInv HgInv n 1 u).symm)
    rw [hfun]; exact hbc.comp eLid.bijective
  let _ : Module R (Cohomology (SheafOfModules.unit W.toScheme.ringCatSheaf) 1) := cohomologyBaseModule R W.toScheme _ 1
  let _ : Module R (Cohomology (SheafOfModules.unit W.toScheme.ringCatSheaf) g) := cohomologyBaseModule R W.toScheme _ g
  have hpb1 := hbij_bc 1 g hfp1
  have hpbg := hbij_bc g 1 hfpg
  have hL_bij : Function.Bijective ((exposedCechPullbackHom R gInv g).comp (exposedIterCupExt R AU.toScheme h2U g)) :=
    hpbg.comp hAU_bij
  rw [exposedCechPullbackHom_iterCupExt R h2U gInv g] at hL_bij
  exact (Function.Bijective.of_comp_iff (exposedIterCupExt R W.toScheme h2U g)
    ((LinearEquiv.ofBijective _ hpb1).exteriorPower g).bijective).mp hL_bij

end LocalIterCupBijective
end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
