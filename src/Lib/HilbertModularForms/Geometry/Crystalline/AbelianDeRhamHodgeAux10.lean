module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux1
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux9
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux4
import Mathlib.Tactic.Lemma

/-!
# Auxiliary Lemmas for Char-2-Safe Degree-1 Hodge Degeneration (Part 10)

The `(1,1)` Künneth 2-form vanishing lemma `abelian_twoForm_eq_zero` and the translation-invariant
splitting `abelian_invariant_split` of `Ω¹_{A/R}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules MonoidalCategory
open CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- **(1,1) Künneth cross-term.** A global `2`-form `β` on `A` with `m^*β = p₁^*β + p₂^*β` vanishes
(in all characteristics, via injectivity of `Λ²N₀ → N₀ ⊗ N₀`). -/
lemma abelian_twoForm_eq_zero (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R)) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    letI : (A.prod A).toScheme.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
    let p₁ : (A.prod A).toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom A.toOver.hom
    let p₂ : (A.prod A).toScheme ⟶ A.toScheme := pullback.snd A.toOver.hom A.toOver.hom
    let m : (A.prod A).toScheme ⟶ A.toScheme := μ[A.toOver].left
    haveI : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩
    haveI : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
    haveI : m.IsOver (Spec (.of R)) := ⟨Over.w μ[A.toOver]⟩
    ∀ β : Γ(TauCeti.AlgebraicGeometry.differentialForms R (A.toScheme ↘ Spec (.of R)) 2, ⊤),
      TauCeti.AlgebraicGeometry.differentialFormsPullback R m 2 β =
        TauCeti.AlgebraicGeometry.differentialFormsPullback R p₁ 2 β +
          TauCeti.AlgebraicGeometry.differentialFormsPullback R p₂ 2 β → β = 0 := by
  intro p₁ p₂ m β hβ
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let _ : (A.prod A).toScheme.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
  obtain ⟨N₀, _, _, _, _, eA, eP, hm, h1, h2⟩ := abelian_omega_setup R A h0
  have : IsIso (A.toScheme ↘ Spec (.of R)).appTop := isIso_appTop_abelian_of_h0 A h0
  have : IsIso ((A.prod A).toScheme ↘ Spec (.of R)).appTop := (abelian_prod_h0 R A h0).1
  have : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩
  have : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
  have : m.IsOver (Spec (.of R)) := ⟨Over.w μ[A.toOver]⟩
  let eTwoA := eTwoY A.toScheme N₀ eA
  let eTwoP := eTwoY (A.prod A).toScheme (N₀ ⊞ N₀) eP
  have hθ2 := hβ
  rw [← eTwoA.apply_symm_apply β] at hθ2
  rw [eTwoY_pullback (R := R) m (Over.w μ[A.toOver]) eA eP _ hm,
    eTwoY_pullback (R := R) p₁ rfl eA eP _ h1,
    eTwoY_pullback (R := R) p₂ pullback.condition.symm eA eP _ h2, ← _root_.map_add] at hθ2
  have hθ := exteriorPower_sq_add_eq_zero N₀ (eTwoA.symm β) (eTwoP.injective hθ2)
  rw [← eTwoA.apply_symm_apply β, hθ, _root_.map_zero]

/-- Translation-invariant splitting of `Ω¹_{A/R}`: maps `a j : Ω¹ ⟶ 𝒪`, `b j : 𝒪 ⟶ Ω¹` with
`∑ a j ≫ b j = 𝟙`, each `a j` admitting `α_P = (0, a j)` on `A ×_R A` compatible with `p₁`, `p₂`, `m`. -/
lemma abelian_invariant_split (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R)) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    letI : (A.prod A).toScheme.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
    let p₁ : (A.prod A).toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom A.toOver.hom
    let p₂ : (A.prod A).toScheme ⟶ A.toScheme := pullback.snd A.toOver.hom A.toOver.hom
    let m : (A.prod A).toScheme ⟶ A.toScheme := μ[A.toOver].left
    haveI : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩
    haveI : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
    haveI : m.IsOver (Spec (.of R)) := ⟨Over.w μ[A.toOver]⟩
    ∃ (k : ℕ) (a : Fin k → (TauCeti.AlgebraicGeometry.differentialForms R
        (A.toScheme ↘ Spec (.of R)) 1 ⟶ unitMod A.toScheme))
      (b : Fin k → (unitMod A.toScheme ⟶
        TauCeti.AlgebraicGeometry.differentialForms R (A.toScheme ↘ Spec (.of R)) 1)),
      ∑ j, a j ≫ b j = 𝟙 _ ∧ ∀ j, ∃ αP : TauCeti.AlgebraicGeometry.differentialForms R
          ((A.prod A).toScheme ↘ Spec (.of R)) 1 ⟶ unitMod (A.prod A).toScheme,
        TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R p₁ 1 ≫ αP = 0 ∧
        TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R p₂ 1 ≫ αP =
          (Scheme.Modules.pullback p₂).map (a j) ≫ (pullbackObjUnitIso p₂).hom ∧
        TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R m 1 ≫ αP =
          (Scheme.Modules.pullback m).map (a j) ≫ (pullbackObjUnitIso m).hom := by
  intro p₁ p₂ m
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let _ : (A.prod A).toScheme.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
  have : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩
  have : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
  have : m.IsOver (Spec (.of R)) := ⟨Over.w μ[A.toOver]⟩
  obtain ⟨N₀, _, _, _, _, eA, eP, hm, h1, h2⟩ := abelian_omega_setup R A h0
  obtain ⟨k, aa, bb, hab⟩ := finiteProjective_retract N₀
  let X := A.toScheme; let P := (A.prod A).toScheme
  let π := X ↘ Spec (.of R); let πP := P ↘ Spec (.of R)
  let Fπ := Scheme.Modules.pullback π; let FπP := Scheme.Modules.pullback πP
  let M₁ := tilde (R := .of R) N₀
  let tH : tilde (R := .of R) (ModuleCat.of R R) ⟶ 𝟙_ (Spec (.of R)).Modules := (tildeSelf (R := .of R)).hom
  let tI : 𝟙_ (Spec (.of R)).Modules ⟶ tilde (R := .of R) (ModuleCat.of R R) := (tildeSelf (R := .of R)).inv
  let DX := TauCeti.AlgebraicGeometry.differentialFormsOneIso R X
  let DP := TauCeti.AlgebraicGeometry.differentialFormsOneIso R P
  have hkey : ∀ (g : P ⟶ X) [g.IsOver (Spec (.of R))] (hg : g ≫ π = πP) (f_ι : N₀ ⟶ N₀ ⊞ N₀)
      (hleg : OmegaLegEq R g hg eA eP f_ι) (T : tilde (R := .of R) (N₀ ⊞ N₀) ⟶ 𝟙_ (Spec (.of R)).Modules),
      TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R g 1 ≫ DP.hom ≫ eP.inv ≫
          FπP.map T ≫ (pullbackObjUnitIso πP).hom =
        (Scheme.Modules.pullback g).map (DX.hom ≫ eA.inv) ≫
          (Scheme.Modules.pullbackComp g π).hom.app M₁ ≫
          (Scheme.Modules.pullbackCongr hg.symm).inv.app M₁ ≫
          FπP.map (tilde.map f_ι ≫ T) ≫ (pullbackObjUnitIso πP).hom := fun g _ hg f_ι hleg T ↦ by
    have hcot : cotangentMap R g = (Scheme.Modules.pullback g).map eA.inv ≫
        (Scheme.Modules.pullbackComp g π).hom.app M₁ ≫
        (Scheme.Modules.pullbackCongr hg.symm).inv.app M₁ ≫ FπP.map (tilde.map f_ι) ≫ eP.hom := by
      dsimp only [π, πP, M₁]; rw [← hleg]; simp
    rw [← Category.assoc (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R g 1) DP.hom,
      TauCeti.AlgebraicGeometry.differentialFormsPullbackHom_one, Category.assoc, hcot]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp, DX]
  have hunit : ∀ (g : P ⟶ X) [g.IsOver (Spec (.of R))] (hg : g ≫ π = πP),
      (Scheme.Modules.pullbackComp g π).hom.app _ ≫
          (Scheme.Modules.pullbackCongr hg.symm).inv.app _ ≫ (pullbackObjUnitIso πP).hom =
        (Scheme.Modules.pullback g).map (pullbackObjUnitIso π).hom ≫ (pullbackObjUnitIso g).hom :=
    fun g _ hg ↦ by
      rw [← pullbackObjUnitIso_congr hg.symm, Iso.inv_hom_id_app_assoc, ← pullbackObjUnitIso_comp,
        Iso.hom_inv_id_app_assoc]
  have hcompat : ∀ (g : P ⟶ X) [g.IsOver (Spec (.of R))] (hg : g ≫ π = πP) (f_ι : N₀ ⟶ N₀ ⊞ N₀)
      (hleg : OmegaLegEq R g hg eA eP f_ι) (hf_ι : f_ι ≫ biprod.snd = 𝟙 N₀) (j : Fin k),
      TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R g 1 ≫ (DP.hom ≫ eP.inv ≫
          FπP.map (tilde.map (biprod.snd ≫ aa j) ≫ tH) ≫ (pullbackObjUnitIso πP).hom) =
        (Scheme.Modules.pullback g).map (DX.hom ≫ eA.inv ≫ Fπ.map (tilde.map (aa j) ≫ tH) ≫
          (pullbackObjUnitIso π).hom) ≫ (pullbackObjUnitIso g).hom :=
    fun g _ hg f_ι hleg hf_ι j ↦ by
      rw [hkey g hg f_ι hleg]
      have hT : tilde.map f_ι ≫ tilde.map (biprod.snd ≫ aa j) ≫ tH = tilde.map (aa j) ≫ tH := by
        erw [← Category.assoc, ← (tilde.functor (.of R)).map_comp, ← Category.assoc, hf_ι,
          Category.id_comp]; rfl
      have hn1 := (Scheme.Modules.pullbackComp g π).hom.naturality (tilde.map (aa j) ≫ tH)
      have hn2 := (Scheme.Modules.pullbackCongr hg.symm).inv.naturality (tilde.map (aa j) ≫ tH)
      simp only [Functor.comp_map] at hn1
      rw [hT, ← reassoc_of% hn2, ← reassoc_of% hn1, hunit g hg]
      simp only [Functor.map_comp, Category.assoc, Fπ]
  refine ⟨k, fun j ↦ DX.hom ≫ eA.inv ≫ Fπ.map (tilde.map (aa j) ≫ tH) ≫ (pullbackObjUnitIso π).hom,
    fun j ↦ (pullbackObjUnitIso π).inv ≫ Fπ.map (tI ≫ tilde.map (bb j)) ≫ eA.hom ≫ DX.inv, ?_,
    fun j ↦ ⟨DP.hom ≫ eP.inv ≫ FπP.map (tilde.map (biprod.snd ≫ aa j) ≫ tH) ≫
      (pullbackObjUnitIso πP).hom, ?_, hcompat p₂ _ _ h2 biprod.inr_snd j,
      hcompat m _ _ hm (by rw [Preadditive.add_comp, biprod.inl_snd, biprod.inr_snd, zero_add]) j⟩⟩
  · have hterm (j : Fin k) : (DX.hom ≫ eA.inv ≫ Fπ.map (tilde.map (aa j) ≫ tH) ≫
          (pullbackObjUnitIso π).hom) ≫ ((pullbackObjUnitIso π).inv ≫
          Fπ.map (tI ≫ tilde.map (bb j)) ≫ eA.hom ≫ DX.inv) =
        DX.hom ≫ eA.inv ≫ Fπ.map ((tilde.functor (.of R)).map (aa j ≫ bb j)) ≫ eA.hom ≫ DX.inv := by
      have hti : tH ≫ tI = 𝟙 _ := (tildeSelf (R := .of R)).hom_inv_id
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Fπ.map_comp_assoc, Category.assoc, reassoc_of% hti, (tilde.functor (.of R)).map_comp]; rfl
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Preadditive.comp_sum, ← Preadditive.comp_sum,
      ← Preadditive.sum_comp]
    erw [← Fπ.map_sum, ← (tilde.functor (.of R)).map_sum, hab]
    erw [(tilde.functor (.of R)).map_id, (Scheme.Modules.pullback π).map_id, Category.id_comp,
      eA.inv_hom_id_assoc, DX.hom_inv_id]
  · rw [hkey p₁ _ _ h1]
    have hT : tilde.map (biprod.inl : N₀ ⟶ N₀ ⊞ N₀) ≫ tilde.map (biprod.snd ≫ aa j) ≫ tH = 0 := by
      erw [← Category.assoc, ← (tilde.functor (.of R)).map_comp, ← Category.assoc, biprod.inl_snd,
        zero_comp, Functor.map_zero]; rfl
    rw [hT, Functor.map_zero, zero_comp, comp_zero, comp_zero, comp_zero]

end Lib.HilbertModularForms.Geometry.Crystalline
