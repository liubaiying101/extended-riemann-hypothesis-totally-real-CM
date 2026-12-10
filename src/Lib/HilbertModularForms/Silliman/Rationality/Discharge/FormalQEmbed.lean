module

public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGAGA
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Formal `q`-Series Lattice Embedding and Chart Helpers (`FormalQEmbed`)

Support lemmas for `ExtQExpCompat`:
1. `formalQSeriesEmbed`, `formalQSeriesEmbed_injective`, `isConvergentQSeries_embed`.
2. `extractRatio_ℂ_baseChange_tmul`, `eval_evC_mvPoly`, `isPreconnected_halfSpaceSet`,
   `isPeriodic_const_an_ext_atImInfty`.
3. `exists_V0_ratio_of_W0`: clearing denominators for `r_O ∈ Γ(Y0Ext_O ep, W0_ext ep)` in
   `Γ(C_ext_O ep, V0_ext ep)` with `qO_V0_ext ep (ν0 b) ≠ 0`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain Limits NumberField
  NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section FormalQSeriesInclusion

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Canonical ring inclusion `FormalQSeries F M₁ R →+* FormalQSeries F M₂ R` for `M₁ ≤ M₂`. -/
def formalQSeriesEmbed {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ (M₂ : FractionalIdeal (𝓞 F)⁰ F))
    (R : Type*) [CommRing R] : FormalQSeries F M₁ R →+* FormalQSeries F M₂ R where
  toFun f := ⟨fun ν ↦ if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0⟩
  map_one' := by
    ext ν
    change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then
        (if (⟨ν.1, h, ν.2.2⟩ : PosSupport M₁) = PosSupport.zero M₁ then (1 : R) else 0) else 0) =
      if ν = PosSupport.zero M₂ then (1 : R) else 0
    by_cases h0 : ν.1 = 0
    · simp only [PosSupport.zero, Subtype.ext_iff, h0]
      split_ifs with hm
      · rfl
      · exact False.elim (hm (FractionalIdeal.zero_mem _))
    · split_ifs <;> first
        | rfl
        | exact absurd (congrArg (Subtype.val : PosSupport M₁ → F) ‹_›) h0
        | exact absurd (congrArg (Subtype.val : PosSupport M₂ → F) ‹_›) h0
  map_zero' := by ext ν; change (if h : ν.1 ∈ _ then (0 : R) else 0) = 0; split_ifs <;> rfl
  map_add' f g := by
    ext ν
    change (if h : ν.1 ∈ _ then f.coeff ⟨ν.1, h, ν.2.2⟩ + g.coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
      (if h : ν.1 ∈ _ then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0) +
        (if h : ν.1 ∈ _ then g.coeff ⟨ν.1, h, ν.2.2⟩ else 0)
    split_ifs <;> simp
  map_mul' f g := by
    ext ν
    change (if h : ν.1 ∈ _ then ∑ p ∈ posPairs M₁ ⟨ν.1, h, ν.2.2⟩, f.coeff p.1 * g.coeff p.2 else 0) =
      ∑ p ∈ posPairs M₂ ν,
        (if h₁ : p.1.1 ∈ _ then f.coeff ⟨p.1.1, h₁, p.1.2.2⟩ else 0) *
          (if h₂ : p.2.1 ∈ _ then g.coeff ⟨p.2.1, h₂, p.2.2.2⟩ else 0)
    split_ifs with hν
    · let emb : PosSupport M₁ × PosSupport M₁ → PosSupport M₂ × PosSupport M₂ :=
        fun p ↦ (⟨p.1.1, hM p.1.2.1, p.1.2.2⟩, ⟨p.2.1, hM p.2.2.1, p.2.2.2⟩)
      let rev : PosSupport M₂ × PosSupport M₂ → PosSupport M₁ × PosSupport M₁ :=
        fun p ↦ if h : p.1.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) ∧ p.2.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
          then (⟨p.1.1, h.1, p.1.2.2⟩, ⟨p.2.1, h.2, p.2.2.2⟩) else (PosSupport.zero M₁, PosSupport.zero M₁)
      have hsplit : (∑ p ∈ posPairs M₂ ν,
          (if h₁ : p.1.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨p.1.1, h₁, p.1.2.2⟩ else 0) *
            (if h₂ : p.2.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then g.coeff ⟨p.2.1, h₂, p.2.2.2⟩ else 0)) =
          ∑ p ∈ (posPairs M₂ ν).filter (fun p ↦ p.1.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) ∧
              p.2.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)),
            (if h₁ : p.1.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨p.1.1, h₁, p.1.2.2⟩ else 0) *
              (if h₂ : p.2.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then g.coeff ⟨p.2.1, h₂, p.2.2.2⟩ else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases h1 : p.1.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) <;>
          by_cases h2 : p.2.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) <;> simp [h1, h2]
      rw [hsplit]
      refine Finset.sum_nbij' emb rev ?_ ?_ ?_ ?_ ?_
      · intro p hp
        have hp' : p.1.1 + p.2.1 = ν.1 := FormalQSeries.mem_posPairs.mp hp
        exact Finset.mem_filter.mpr ⟨FormalQSeries.mem_posPairs.mpr hp', p.1.2.1, p.2.2.1⟩
      · intro p hp
        obtain ⟨hp_mem, h1, h2⟩ := Finset.mem_filter.mp hp
        have hrev : rev p = (⟨p.1.1, h1, p.1.2.2⟩, ⟨p.2.1, h2, p.2.2.2⟩) := by
          dsimp only [rev]; split_ifs with h
          · rfl
          · exact False.elim (h ⟨h1, h2⟩)
        rw [hrev]
        have hp' : p.1.1 + p.2.1 = ν.1 := FormalQSeries.mem_posPairs.mp hp_mem
        exact FormalQSeries.mem_posPairs.mpr hp'
      · intro p _; dsimp only [rev, emb]; split_ifs with h
        · rfl
        · exact False.elim (h ⟨p.1.2.1, p.2.2.1⟩)
      · intro p hp
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
        dsimp only [emb, rev]; split_ifs with h
        · rfl
        · exact False.elim (h ⟨h1, h2⟩)
      · intro p _; simp [emb, p.1.2.1, p.2.2.1]
    · symm; refine Finset.sum_eq_zero fun p hp ↦ ?_
      by_cases h1 : p.1.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) <;>
        by_cases h2 : p.2.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
      · exact absurd ((FormalQSeries.mem_posPairs.mp hp) ▸ Submodule.add_mem _ h1 h2) hν
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]

lemma formalQSeriesEmbed_injective {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ (M₂ : FractionalIdeal (𝓞 F)⁰ F))
    (R : Type*) [CommRing R] : Function.Injective (formalQSeriesEmbed hM R) := by
  intro f g hfg; ext ν
  have h := congrArg (fun s : FormalQSeries F M₂ R ↦ s.coeff ⟨ν.1, hM ν.2.1, ν.2.2⟩) hfg
  change (if h : ν.1 ∈ _ then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
    if h : ν.1 ∈ _ then g.coeff ⟨ν.1, h, ν.2.2⟩ else 0 at h
  simpa [ν.2.1] using h

lemma isConvergentQSeries_embed {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ (M₂ : FractionalIdeal (𝓞 F)⁰ F))
    {f : FormalQSeries F M₁ ℂ} {Ffn : HilbertHalfSpace F → ℂ}
    (hf : IsConvergentQSeries f Ffn) :
    IsConvergentQSeries (formalQSeriesEmbed hM ℂ f) Ffn := fun τ ↦ by
  let ι : PosSupport M₁ → PosSupport M₂ := fun ν ↦ ⟨ν.1, hM ν.2.1, ν.2.2⟩
  have hι : Function.Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : PosSupport M₂ → F) h)
  have hnorm_zero : ∀ ν : PosSupport M₂, ν ∉ Set.range ι →
      ‖(formalQSeriesEmbed hM ℂ f).coeff ν * eF ν.1 τ‖ = 0 := fun ν hν ↦ by
    have hnotin : ν.1 ∉ (M₁ : FractionalIdeal (𝓞 F)⁰ F) := fun hm ↦ hν ⟨⟨ν.1, hm, ν.2.2⟩, rfl⟩
    change ‖(if h : ν.1 ∈ _ then _ else 0) * eF ν.1 τ‖ = 0; simp [hnotin]
  have hterm_zero : ∀ ν : PosSupport M₂, ν ∉ Set.range ι →
      (formalQSeriesEmbed hM ℂ f).coeff ν * eF ν.1 τ = 0 := fun ν hν ↦ by
    have hnotin : ν.1 ∉ (M₁ : FractionalIdeal (𝓞 F)⁰ F) := fun hm ↦ hν ⟨⟨ν.1, hm, ν.2.2⟩, rfl⟩
    change (if h : ν.1 ∈ _ then _ else 0) * eF ν.1 τ = 0; simp [hnotin]
  refine ⟨(Function.Injective.summable_iff hι hnorm_zero).mp ?_,
      (Function.Injective.hasSum_iff hι hterm_zero).mp ?_⟩
  · have heq : ((fun x : PosSupport M₂ ↦ ‖(formalQSeriesEmbed hM ℂ f).coeff x * eF x.1 τ‖) ∘ ι) =
        (fun ν : PosSupport M₁ ↦ ‖f.coeff ν * eF ν.1 τ‖) :=
      funext fun ν ↦ by
        change ‖(if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then
          f.coeff ⟨ν.1, h, ν.2.2⟩ else 0) * eF ν.1 τ‖ = ‖f.coeff ν * eF ν.1 τ‖
        simp [ν.2.1]
    rw [heq]; exact (hf τ).1
  · have heq : ((fun x : PosSupport M₂ ↦ (formalQSeriesEmbed hM ℂ f).coeff x * eF x.1 τ) ∘ ι) =
        (fun ν : PosSupport M₁ ↦ f.coeff ν * eF ν.1 τ) :=
      funext fun ν ↦ by
        change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then
          f.coeff ⟨ν.1, h, ν.2.2⟩ else 0) * eF ν.1 τ = f.coeff ν * eF ν.1 τ
        simp [ν.2.1]
    rw [heq]; exact (hf τ).2

end FormalQSeriesInclusion

section ChartAndRatioHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

lemma extractRatio_ℂ_baseChange_tmul (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D)
    (s_O : Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤)) :
    letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
    letI : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤
    letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    letI : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule ℂ (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj ⊤
    letI : Algebra (K_ext ep) ℂ := (ιK_ext ep).toAlgebra
    let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
    let s_C := extBaseChangeSectionsEquiv ep D (1 ⊗ₜ[K_ext ep] ((1 : K_ext ep) ⊗ₜ[O_ext ep] s_O))
    extractRatio_ℂ ep D j₀ s_C =
      ((pY0ℂ ep).appLE (W0_ext ep) (W_ℂ ep j₀.1) le_rfl).hom (extractRatio_W0_ext ep D s_O) := by
  let : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
  let : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤
  let : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  let : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule ℂ (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj ⊤
  let : Algebra (K_ext ep) ℂ := (ιK_ext ep).toAlgebra
  let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
  let s_C := extBaseChangeSectionsEquiv ep D (1 ⊗ₜ[K_ext ep] ((1 : K_ext ep) ⊗ₜ[O_ext ep] s_O))
  rw [extractRatio_ℂ_eq_iff ep hD j₀ s_C]
  let φ := (monoidalTensorPowIso (InvertibleSheaf.pullback (pY0ℂ ep)) (L0Ext_O ep) D).hom.hom
  have hsC : s_C = φ.app ⊤ ((pY0ℂ ep).pullbackSectionsLE (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤ ⊤
      (Scheme.Hom.preimage_top _).ge s_O) := by
    dsimp only [s_C]; rw [extBaseChangeSectionsEquiv_tmul, one_smul]
  have hnat := ConcreteCategory.congr_hom (φ.val.naturality (homOfLE le_top : W_ℂ ep j₀.1 ⟶ ⊤).op)
    ((pY0ℂ ep).pullbackSectionsLE (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤ ⊤
      (Scheme.Hom.preimage_top _).ge s_O)
  change φ.app (W_ℂ ep j₀.1) (((InvertibleSheaf.pullback (pY0ℂ ep)).obj
      (TauCeti.tensorPow (L0Ext_O ep) D)).obj.presheaf.map (homOfLE le_top : W_ℂ ep j₀.1 ⟶ ⊤).op _) =
    (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj.presheaf.map (homOfLE le_top : W_ℂ ep j₀.1 ⟶ ⊤).op
      (φ.app ⊤ _) at hnat
  rw [hsC, ← hnat]
  have hpb_res : ((InvertibleSheaf.pullback (pY0ℂ ep)).obj
        (TauCeti.tensorPow (L0Ext_O ep) D)).obj.presheaf.map (homOfLE le_top : W_ℂ ep j₀.1 ⟶ ⊤).op
        ((pY0ℂ ep).pullbackSectionsLE (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge s_O) =
      (pY0ℂ ep).pullbackSectionsLE (TauCeti.tensorPow (L0Ext_O ep) D).obj (W0_ext ep) (W_ℂ ep j₀.1) le_rfl
        ((TauCeti.tensorPow (L0Ext_O ep) D).obj.presheaf.map (homOfLE le_top : W0_ext ep ⟶ ⊤).op s_O) := by
    rw [Scheme.Hom.pullbackSectionsLE_map (pY0ℂ ep) (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤
      (W_ℂ ep j₀.1) (le_trans le_top (Scheme.Hom.preimage_top _).ge)
      (homOfLE le_top : W0_ext ep ⟶ ⊤) le_rfl s_O]
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply]
    change (((Scheme.Modules.pullback (pY0ℂ ep)).obj _).presheaf.map _
        (((Scheme.Modules.pullback (pY0ℂ ep)).obj _).presheaf.map _ _)) = _
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, homOfLE_comp]
    congr 2
  rw [hpb_res, extractRatio_W0_ext_spec,
    ((pY0ℂ ep).pullbackSectionsLE (TauCeti.tensorPow (L0Ext_O ep) D).obj (W0_ext ep) (W_ℂ ep j₀.1) le_rfl).map_smulₛₗ]
  refine ((φ.val.app (op (W_ℂ ep j₀.1))).hom.map_smul _ _).trans (congrArg (_ • ·) ?_)
  change (monoidalTensorPowIso (InvertibleSheaf.pullback (pY0ℂ ep)) (L0Ext_O ep) D).hom.hom.app (W_ℂ ep j₀.1)
      ((pY0ℂ ep).pullbackSectionsLE (TauCeti.tensorPow (L0Ext_O ep) D).obj (W0_ext ep) (W_ℂ ep j₀.1) le_rfl
        (sectionTensorPow (L0Ext_O ep) D (g1_W0_ext ep))) = _
  erw [monoidalTensorPowIso_pullback_sectionTensorPow]; dsimp only [s_gen_ℂ]; congr 1
  have hg1 : g1_ext ep = g1_ext_i ep j₀.1 := rfl
  change (pY0ℂ ep).pullbackSectionsLE (L0Ext_O ep).obj (W0_ext ep) (W_ℂ ep j₀.1) le_rfl
      ((L0Ext_O ep).obj.presheaf.map (homOfLE le_top : W0_ext ep ⟶ ⊤).op (g1_ext ep)) =
    ((InvertibleSheaf.pullback (pY0ℂ ep)).obj (L0Ext_O ep)).obj.presheaf.map
      (homOfLE le_top : W_ℂ ep j₀.1 ⟶ ⊤).op
      ((pY0ℂ ep).pullbackSectionsLE (L0Ext_O ep).obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge (g1_ext_i ep j₀.1))
  rw [← hg1, Scheme.Hom.pullbackSectionsLE_map (pY0ℂ ep) (L0Ext_O ep).obj ⊤ (W_ℂ ep j₀.1)
    (le_trans le_top (Scheme.Hom.preimage_top _).ge) (homOfLE le_top : W0_ext ep ⟶ ⊤) le_rfl (g1_ext ep)]
  rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply]
  change ((Scheme.Modules.pullback (pY0ℂ ep)).obj (L0Ext_O ep).obj).presheaf.map _ _ =
    ((Scheme.Modules.pullback (pY0ℂ ep)).obj (L0Ext_O ep).obj).presheaf.map _
      (((Scheme.Modules.pullback (pY0ℂ ep)).obj (L0Ext_O ep).obj).presheaf.map _ _)
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, homOfLE_comp]

lemma eval_evC_mvPoly (ep : ExtParams P 𝔫 cl)
    (Q : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)))
    {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep (Sum.inl (Sum.inl 0))) :
    let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
    have : Finite (ExtIndex ep) := ep.instFiniteExt
    let π₀ := Classical.choose (Classical.choose_spec
      ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart (Sum.inl (Sum.inl 0))))
    let τ : HilbertHalfSpace F := fun p ↦ UpperHalfPlane.ofComplex (z p)
    (evC_ext ep j₀.1 (((pC_extℂ ep).appLE (V0_ext ep) (V_ℂ ep j₀.1) le_rfl).hom (π₀ Q))).eval hz =
      MvPolynomial.eval₂ (ιO_ext ep)
        (fun k ↦ rmExtNullCoords ep τ k * (rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)))⁻¹) Q := by
  intro j₀ _ π₀ τ
  have hspec : Spec.map (CommRingCat.ofHom (π₀.comp MvPolynomial.C)) =
      Spec.map ((Scheme.ΓSpecIso (.of (O_ext ep))).inv ≫ (C_ext_O ep).scheme.hom.appLE ⊤ (V0_ext ep) le_top) := by
    have hπ₀ := Classical.choose_spec (Classical.choose_spec
      ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart (Sum.inl (Sum.inl 0))))
    change New.specMap (π₀.comp MvPolynomial.C) = _; rw [hπ₀.2.1]
    have hU : IsAffineOpen (V0_ext ep) := isAffineOpen_V0_ext ep
    have hcomp := (isAffineOpen_top (Spec (.of (O_ext ep)))).SpecMap_appLE_fromSpec (C_ext_O ep).scheme.hom hU le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at hcomp; exact hcomp.symm
  have hbase_O (o : O_ext ep) : π₀ (MvPolynomial.C o) =
      ((C_ext_O ep).scheme.hom.appLE ⊤ (V0_ext ep) le_top).hom ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o) :=
    congrArg (fun φ : CommRingCat.of (O_ext ep) ⟶ Γ((C_ext_O ep).scheme.left, V0_ext ep) ↦ φ o) (Spec.map_inj.mp hspec)
  have hbase_C (o : O_ext ep) :
      ((pC_extℂ ep).appLE (V0_ext ep) (V_ℂ ep j₀.1) le_rfl).hom (π₀ (MvPolynomial.C o)) =
        ((sC_extℂ ep).appLE ⊤ (V_ℂ ep j₀.1) le_top).hom ((Scheme.ΓSpecIso (.of ℂ)).inv (ιO_ext ep o)) := by
    rw [hbase_O]
    have hpb := (Scheme.Hom.appLE_comp_appLE (pC_extℂ ep) (C_ext_O ep).scheme.hom ⊤ (V0_ext ep)
      (V_ℂ ep j₀.1) le_top le_rfl).trans
      (congrArg (fun f : C_ext_ℂ ep ⟶ Spec (.of (O_ext ep)) ↦ f.appLE ⊤ (V_ℂ ep j₀.1) le_top) pullback.condition)
    have hpb' := hpb.trans (Scheme.Hom.appLE_comp_appLE (sC_extℂ ep)
      (Spec.map (CommRingCat.ofHom (ιO_ext ep))) ⊤ ⊤ (V_ℂ ep j₀.1) le_top le_top).symm
    change ((C_ext_O ep).scheme.hom.appLE ⊤ (V0_ext ep) le_top ≫ (pC_extℂ ep).appLE _ _ _).hom _ = _
    rw [hpb', CommRingCat.comp_apply]; congr 1
    have hmap : ((Spec.map (CommRingCat.ofHom (ιO_ext ep))).appTop).hom ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o) =
        (Scheme.ΓSpecIso (.of ℂ)).inv (ιO_ext ep o) :=
      congrArg (fun φ : CommRingCat.of (O_ext ep) ⟶ _ ↦ φ.hom o)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (ιO_ext ep))).symm
    exact hmap
  have hevalC : ((pC_extℂ ep).appLE (V0_ext ep) (V_ℂ ep j₀.1) le_rfl).hom (π₀ Q) =
      MvPolynomial.eval₂ (RingHom.comp (sC_extℂ ep |>.appLE ⊤ (V_ℂ ep j₀.1) le_top).hom
        ((Scheme.ΓSpecIso (.of ℂ)).inv.hom.comp (ιO_ext ep))) (extRatioC ep j₀) Q := by
    induction Q using MvPolynomial.induction_on with
    | C o => simp only [MvPolynomial.eval₂_C, RingHom.comp_apply]; exact hbase_C o
    | add p q hp hq => simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
    | mul_X p a hp =>
      simp only [map_mul, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; congr 1
      change ((pC_extℂ ep).appLE (V0_ext ep) (V_ℂ ep j₀.1) le_rfl).hom (π₀ (MvPolynomial.X a)) =
        ((pC_extℂ ep).app (V_O ep j₀.1)).hom (π₀ (MvPolynomial.X a))
      rw [Scheme.Hom.app_eq_appLE]
  let _ := cExtCAlgebra ep (V_ℂ ep j₀.1)
  rw [hevalC]
  let ev_C : Γ(C_ext_ℂ ep, V_ℂ ep j₀.1) →+* ℂ :=
    (openHolEvalAlgHom hz).toRingHom.comp (evC_ext ep j₀.1).toRingHom
  change ev_C _ = _; rw [MvPolynomial.hom_eval₂]; congr 1
  · ext o; change ((openHolEvalAlgHom hz).comp (evC_ext ep j₀.1))
      (algebraMap ℂ Γ(C_ext_ℂ ep, V_ℂ ep j₀.1) (ιO_ext ep o)) = ιO_ext ep o
    rw [AlgHom.commutes]; rfl
  · funext a; change (evC_ext ep j₀.1 (extRatioC ep j₀ a)).eval hz = _
    rw [extRatioC_eval ep j₀ a hz, div_eq_mul_inv]; rfl

omit [NumberField.IsTotallyReal F] in
lemma isPreconnected_halfSpaceSet : IsPreconnected (halfSpaceSet F) := by
  have hconv : Convex ℝ (halfSpaceSet F) := fun x hx y hy a b ha hb hab p ↦ by
    change 0 < (a • x p + b • y p).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha0
    · rw [zero_mul, zero_add]; have hb1 : b = 1 := by linarith
      rw [hb1, one_mul]; exact hy p
    · exact add_pos_of_pos_of_nonneg (mul_pos ha0 (hx p)) (mul_nonneg hb (hy p).le)
  exact hconv.isPreconnected

lemma isPeriodic_const_an_ext_atImInfty (hF : 2 ≤ Module.finrank ℚ F)
    (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep) {d : ℕ} (hd : 0 < d)
    (s : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) (extIndexInOne ep * d)).obj, ⊤)) :
    (an_ext hF ep pkg hd s).1 =O[atImInfty] fun _ ↦ (1 : ℂ) := by
  have h1 := ((mem_classicalSubgroupForms_iff.mp (an_ext hF ep pkg hd s).2).2.2 1 (one_mem (GL2Plus F)))
  have hsl : slash (((extIndexInOne ep * d * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)) (1 : GL (Fin 2) F)
      (an_ext hF ep pkg hd s).1 = (an_ext hF ep pkg hd s).1 := by
    ext z; simp [slash, automorphyFactor, detNormFactor]
  rwa [hsl] at h1

lemma exists_V0_ratio_of_W0 (ep : ExtParams P 𝔫 cl) (r_O : Γ(Y0Ext_O ep, W0_ext ep)) :
    ∃ p_V0 b_V0 : Γ((C_ext_O ep).scheme.left, V0_ext ep),
      r_O * ((ν0Ext (C_ext_O ep)).app (V0_ext ep)).hom b_V0 =
        ((ν0Ext (C_ext_O ep)).app (V0_ext ep)).hom p_V0 ∧
      qO_V0_ext ep (((ν0Ext (C_ext_O ep)).app (V0_ext ep)).hom b_V0) ≠ 0 := by
  have : IsProper (C_ext_O ep).scheme.hom := isProper_rmExtNullClosure (C_ext_O ep)
  have : IsLocallyNoetherian (C_ext_O ep).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (C_ext_O ep).scheme.hom
  let genMap := (C_ext_O ep).scheme.left.fromSpecStalk (genericPoint (C_ext_O ep).scheme.left)
  let : Algebra Γ((C_ext_O ep).scheme.left, V0_ext ep)
      Γ(Spec (C_ext_O ep).scheme.left.functionField, genMap ⁻¹ᵁ V0_ext ep) :=
    (genMap.app (V0_ext ep)).hom.toAlgebra
  let : Algebra Γ((C_ext_O ep).scheme.left, V0_ext ep) (C_ext_O ep).scheme.left.functionField :=
    ((C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep)).hom.toAlgebra
  have : IsFractionRing Γ((C_ext_O ep).scheme.left, V0_ext ep) (C_ext_O ep).scheme.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen _ (V0_ext ep) (isAffineOpen_V0_ext ep)
  let φn := (genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom
  let r_K : (C_ext_O ep).scheme.left.functionField := genMapAppEquiv_ext ep (φn r_O).1
  obtain ⟨p_V0, b_V0, hb_nzd, hr_K⟩ := IsFractionRing.div_surjective (A := Γ((C_ext_O ep).scheme.left, V0_ext ep)) r_K
  have hgen_ν (x : Γ((C_ext_O ep).scheme.left, V0_ext ep)) :
      (φn (((ν0Ext (C_ext_O ep)).app (V0_ext ep)).hom x)).1 = (genMap.app (V0_ext ep)).hom x := by
    have happ := genMap.fromNormalization_app (isAffineOpen_V0_ext ep)
    have hcomp := congrArg (· ≫ φn) happ
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hcomp
    exact congrArg (fun ψ ↦ (ψ x).1) hcomp
  have key_app (x : Γ((C_ext_O ep).scheme.left, V0_ext ep)) :
      (genMapAppEquiv_ext ep) ((genMap.app (V0_ext ep)).hom x) =
        algebraMap Γ((C_ext_O ep).scheme.left, V0_ext ep) _ x := by
    have hη : genericPoint (C_ext_O ep).scheme.left ∈ V0_ext ep :=
      TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (V0_ext ep)
    have htop : genMap ⁻¹ᵁ V0_ext ep = ⊤ :=
      TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top hη
    have : IsIso ((Spec (C_ext_O ep).scheme.left.functionField).presheaf.map
        (homOfLE (le_top : genMap ⁻¹ᵁ V0_ext ep ≤ ⊤)).op) := by
      rw [show homOfLE (le_top : genMap ⁻¹ᵁ V0_ext ep ≤ ⊤) = eqToHom htop from Subsingleton.elim _ _,
        eqToHom_op, eqToHom_map]; infer_instance
    let ι := (Scheme.ΓSpecIso (C_ext_O ep).scheme.left.functionField).inv ≫
      (Spec (C_ext_O ep).scheme.left.functionField).presheaf.map
        (homOfLE (le_top : genMap ⁻¹ᵁ V0_ext ep ≤ ⊤)).op
    have key := Scheme.fromSpecStalk_app (X := (C_ext_O ep).scheme.left) hη
    rw [key, CommRingCat.comp_apply]; exact ConcreteCategory.congr_hom (asIso ι).hom_inv_id _
  refine ⟨p_V0, b_V0, ?_, ?_⟩
  · apply (ConcreteCategory.bijective_of_isIso φn).1
    apply Subtype.ext; apply (genMapAppEquiv_ext ep).injective
    have hh1 : (φn (r_O * ((ν0Ext (C_ext_O ep)).app (V0_ext ep)).hom b_V0)).1 =
        (φn r_O).1 * (genMap.app (V0_ext ep)).hom b_V0 := by
      have hm : φn (r_O * ((ν0Ext (C_ext_O ep)).app (V0_ext ep)).hom b_V0) =
          φn r_O * φn (((ν0Ext (C_ext_O ep)).app (V0_ext ep)).hom b_V0) :=
        φn.hom.map_mul r_O _
      exact (congrArg Subtype.val hm).trans (congrArg ((φn r_O).1 * ·) (hgen_ν b_V0))
    rw [hh1, hgen_ν p_V0, map_mul]
    change r_K * (genMapAppEquiv_ext ep) ((genMap.app (V0_ext ep)).hom b_V0) =
      (genMapAppEquiv_ext ep) ((genMap.app (V0_ext ep)).hom p_V0)
    rw [key_app b_V0, key_app p_V0, ← hr_K,
      div_mul_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb_nzd)]
  · intro h0
    have hν0 : ((ν0Ext (C_ext_O ep)).app (V0_ext ep)).hom b_V0 = 0 :=
      qO_V0_ext_injective ep (h0.trans (map_zero _).symm)
    have hb0' := hgen_ν b_V0
    have h0n : (φn (((ν0Ext (C_ext_O ep)).app (V0_ext ep)).hom b_V0)).1 = 0 := by
      rw [hν0]; exact congrArg Subtype.val (φn.hom.map_zero)
    have hk : (genMapAppEquiv_ext ep) ((genMap.app (V0_ext ep)).hom b_V0) = 0 := by
      rw [← hb0', h0n, map_zero]
    rw [key_app b_V0] at hk
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb_nzd hk

end ChartAndRatioHelpers

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
