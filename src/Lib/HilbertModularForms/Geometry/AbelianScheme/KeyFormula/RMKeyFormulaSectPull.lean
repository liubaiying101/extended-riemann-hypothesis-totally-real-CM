module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectCoords
import Lib.AlgebraicGeometry.AbelianScheme.PicardLift
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
import Mathlib.Tactic.Lemma

/-!
# RM Key Formula Section Bridges: Pullback Compatibility and `Pic` Injectivity

* `exists_iso_pullback_lineBundleToModule_coord`: for any linear system `L` on `X` and morphism
  `p : Y ⟶ X`, there is an isomorphism `p^* (lineBundleToModule L) ≅ lineBundleToModule (L.pull p)`
  sending every pulled-back coordinate section to a single global unit `u : Γ(Y, ⊤)ˣ` times the
  corresponding coordinate section of `L.pull p`.
* `lineBundleToClass_eq_iff`, `isIsomorphic_of_nonempty_iso_lineBundleToModule`: consequences of
  `Lib.AlgebraicGeometry.AbelianScheme.newPicToLineBundleClass_injective` (from `PicardLift.lean`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine New New.LineBundle New.PointFn

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- Two `New.LineBundle`s on `X` map to the same `LineBundleClass X` iff they are isomorphic. -/
theorem lineBundleToClass_eq_iff {X : Scheme.{0}} {ι κ : Type}
    (L : LineBundle X ι) (M : LineBundle X κ) :
    lineBundleToClass L = lineBundleToClass M ↔ L.IsIsomorphic M := by
  rw [← newPicToLineBundleClass_picClass, ← newPicToLineBundleClass_picClass,
    (Lib.AlgebraicGeometry.AbelianScheme.newPicToLineBundleClass_injective X).eq_iff,
    Multiplicative.ofAdd.injective.eq_iff, LineBundle.picClass_eq_iff]

/-- If `lineBundleToModule L` and `lineBundleToModule M` are isomorphic as `𝒪_X`-modules, then
`L.IsIsomorphic M`. -/
theorem isIsomorphic_of_nonempty_iso_lineBundleToModule {X : Scheme.{0}} {ι κ : Type}
    {L : LineBundle X ι} {M : LineBundle X κ}
    (h : Nonempty (lineBundleToModule L ≅ lineBundleToModule M)) :
    L.IsIsomorphic M := by
  rw [← lineBundleToClass_eq_iff, lineBundleToClass, lineBundleToClass,
    LineBundleClass.mk_eq_mk_iff]
  exact h

private lemma mod_presheaf_map_comp_apply {X : Scheme.{0}} (M : X.Modules)
    {A B C : X.Opens} (f : C ≤ B) (g : B ≤ A) (m : Γ(M, A)) :
    M.presheaf.map (homOfLE f).op (M.presheaf.map (homOfLE g).op m) =
      M.presheaf.map (homOfLE (f.trans g)).op m := by
  rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]; rfl

private lemma mod_presheaf_map_smul {X : Scheme.{0}} (M : X.Modules) {A B : X.Opens}
    (f : B ≤ A) (r : Γ(X, A)) (m : Γ(M, A)) :
    M.presheaf.map (homOfLE f).op (r • m) =
      X.presheaf.map (homOfLE f).op r • M.presheaf.map (homOfLE f).op m :=
  (M.val.map (homOfLE f).op).hom.map_smul r m

/-- Pullback of `lineBundleToModule L` along `p : Y ⟶ X` is isomorphic to
`lineBundleToModule (L.pull p)` compatibly with all coordinate sections up to a single global
unit `u : Γ(Y, ⊤)ˣ`. -/
theorem exists_iso_pullback_lineBundleToModule_coord {X Y : Scheme.{0}} {κ : Type}
    (L : LineBundle X κ) (hL : L.IsLinearSystem) (p : Y ⟶ X) :
    ∃ (e : (Scheme.Modules.pullback p).obj (lineBundleToModule L) ≅
        lineBundleToModule (L.pull p))
      (u : Γ(Y, ⊤)ˣ), ∀ j : κ,
        e.hom.app ⊤ (p.pullbackSections (lineBundleToModule L) ⊤
          (lineBundleCoordSection L hL j)) =
          (u : Γ(Y, ⊤)) • lineBundleCoordSection (L.pull p) (hL.pull p) j := by
  let M : X.Modules := lineBundleToModule L
  let M' : Y.Modules := lineBundleToModule (L.pull p)
  let N : Y.Modules := (Scheme.Modules.pullback p).obj M
  obtain ⟨e⟩ := nonempty_iso_pullback_lineBundleToModule L p
  change N ≅ M' at e
  let τ : κ → Γ(M', ⊤) := fun j ↦
    e.hom.app ⊤ (p.pullbackSections M ⊤ (lineBundleCoordSection L hL j))
  let σ : κ → Γ(M', ⊤) := fun j ↦ lineBundleCoordSection (L.pull p) (hL.pull p) j
  let W : κ → Y.Opens := (L.pull p).opens
  have hσ_loc (j : κ) : M'.nonvanishingLocus (σ j) = W j :=
    nonvanishingLocus_lineBundleCoordSection (L.pull p) (hL.pull p) j
  have hτ_loc (j : κ) : M'.nonvanishingLocus (τ j) = W j := by
    have h1 : M'.nonvanishingLocus (τ j) =
        N.nonvanishingLocus (p.pullbackSections M ⊤ (lineBundleCoordSection L hL j)) := by
      change M'.nonvanishingLocus (e.hom.app (p ⁻¹ᵁ ⊤)
        (p.pullbackSections M ⊤ (lineBundleCoordSection L hL j))) = _
      exact Scheme.Modules.nonvanishingLocus_hom_app e _
    rw [h1, Scheme.Hom.nonvanishingLocus_pullbackSections,
      nonvanishingLocus_lineBundleCoordSection L hL j]
    rfl
  have hbσ (j : κ) : Function.Bijective fun r : Γ(Y, W j) ↦
      r • M'.presheaf.map (homOfLE le_top : W j ⟶ ⊤).op (σ j) :=
    (Scheme.Modules.le_nonvanishingLocus_iff (σ j) (homOfLE le_top : W j ⟶ ⊤)).mp
      (hσ_loc j).ge (W j) (𝟙 (W j))
  have hbτ (j : κ) : Function.Bijective fun r : Γ(Y, W j) ↦
      r • M'.presheaf.map (homOfLE le_top : W j ⟶ ⊤).op (τ j) :=
    (Scheme.Modules.le_nonvanishingLocus_iff (τ j) (homOfLE le_top : W j ⟶ ⊤)).mp
      (hτ_loc j).ge (W j) (𝟙 (W j))
  choose u hu using fun j : κ ↦ (hbσ j).2 (M'.presheaf.map (homOfLE le_top : W j ⟶ ⊤).op (τ j))
  choose v hv using fun j : κ ↦ (hbτ j).2 (M'.presheaf.map (homOfLE le_top : W j ⟶ ⊤).op (σ j))
  have huv (j : κ) : u j * v j = 1 := (hbτ j).1 <| by
    dsimp only at hu hv
    change (u j * v j) • M'.presheaf.map (homOfLE le_top : W j ⟶ ⊤).op (τ j) =
      (1 : Γ(Y, W j)) • M'.presheaf.map (homOfLE le_top : W j ⟶ ⊤).op (τ j)
    rw [mul_smul, hv j, hu j, one_smul]
  have hratio (i j : κ) : ∃ f' : Γ(Y, W i),
      M'.presheaf.map (homOfLE le_top : W i ⟶ ⊤).op (τ j) =
        f' • M'.presheaf.map (homOfLE le_top : W i ⟶ ⊤).op (τ i) ∧
      M'.presheaf.map (homOfLE le_top : W i ⟶ ⊤).op (σ j) =
        f' • M'.presheaf.map (homOfLE le_top : W i ⟶ ⊤).op (σ i) := by
    obtain ⟨f, hf_of, hf_eq⟩ := lineBundleCoordSection_res_eq_smul L hL i j
    let f' : Γ(Y, W i) := p.appLE (L.opens i) (W i) le_rfl f
    refine ⟨f', ?_, ?_⟩
    · have hpb := congrArg (p.pullbackSectionsLE M (L.opens i) (W i) le_rfl) hf_eq
      rw [p.pullbackSectionsLE_map M (U := ⊤) (V := W i) (le_top : W i ≤ p ⁻¹ᵁ ⊤)
          (homOfLE le_top : L.opens i ⟶ ⊤) (le_rfl : W i ≤ p ⁻¹ᵁ L.opens i)
          (lineBundleCoordSection L hL j),
        map_smulₛₗ,
        p.pullbackSectionsLE_map M (U := ⊤) (V := W i) (le_top : W i ≤ p ⁻¹ᵁ ⊤)
          (homOfLE le_top : L.opens i ⟶ ⊤) (le_rfl : W i ≤ p ⁻¹ᵁ L.opens i)
          (lineBundleCoordSection L hL i)] at hpb
      replace hpb : N.presheaf.map (homOfLE (le_top : W i ≤ p ⁻¹ᵁ ⊤)).op
            (p.pullbackSections M ⊤ (lineBundleCoordSection L hL j)) =
          f' • N.presheaf.map (homOfLE (le_top : W i ≤ p ⁻¹ᵁ ⊤)).op
            (p.pullbackSections M ⊤ (lineBundleCoordSection L hL i)) :=
        (p.pullbackSectionsLE_apply M ⊤ (W i) le_top (lineBundleCoordSection L hL j)).symm.trans
          (hpb.trans (congrArg (f' • ·)
            (p.pullbackSectionsLE_apply M ⊤ (W i) le_top (lineBundleCoordSection L hL i))))
      have hpb' := congrArg (e.hom.app (W i)) hpb
      have hnat (k : κ) : e.hom.app (W i) (N.presheaf.map (homOfLE le_top : W i ⟶ ⊤).op
            (p.pullbackSections M ⊤ (lineBundleCoordSection L hL k))) =
          M'.presheaf.map (homOfLE le_top : W i ⟶ ⊤).op (τ k) := by
        have h := e.hom.mapPresheaf.naturality_apply (homOfLE le_top : W i ⟶ ⊤).op
          (p.pullbackSections M ⊤ (lineBundleCoordSection L hL k))
        simpa [Scheme.Modules.mapPresheaf_app, τ] using h
      have hsmul : e.hom.app (W i) (f' • N.presheaf.map (homOfLE (le_top : W i ≤ p ⁻¹ᵁ ⊤)).op
            (p.pullbackSections M ⊤ (lineBundleCoordSection L hL i))) =
          f' • e.hom.app (W i) (N.presheaf.map (homOfLE (le_top : W i ≤ p ⁻¹ᵁ ⊤)).op
            (p.pullbackSections M ⊤ (lineBundleCoordSection L hL i))) :=
        (e.hom.val.app (op (W i))).hom.map_smul f' _
      rw [hsmul] at hpb'
      have heq_sec (k : κ) : N.presheaf.map (homOfLE (le_top : W i ≤ p ⁻¹ᵁ ⊤)).op
            (p.pullbackSections M ⊤ (lineBundleCoordSection L hL k)) =
          N.presheaf.map (homOfLE le_top : W i ⟶ ⊤).op
            (p.pullbackSections M ⊤ (lineBundleCoordSection L hL k)) := by
        congr 2
      rw [heq_sec j, heq_sec i, hnat j, hnat i] at hpb'
      exact hpb'
    · obtain ⟨g, hg_of, hg_eq⟩ := lineBundleCoordSection_res_eq_smul (L.pull p) (hL.pull p) i j
      have hgf : g = f' := ofSection_injective_on fun A t ht ↦ by
        dsimp only [f']
        rw [hg_of A t ht, ofSection_appLE p (W := W i) le_rfl f ht]
        exact (hf_of A (t ≫ p) ht).symm
      rw [← hgf]
      exact hg_eq
  have hcomp : TopCat.Presheaf.IsCompatible Y.presheaf W u := fun i j ↦ by
    obtain ⟨f', hτ_f, hσ_f⟩ := hratio i j
    have hτ_f' := congrArg (M'.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op) hτ_f
    have hσ_f' := congrArg (M'.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op) hσ_f
    have hui := congrArg (M'.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op) (hu i)
    have huj := congrArg (M'.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op) (hu j)
    simp only [mod_presheaf_map_smul, mod_presheaf_map_comp_apply] at hτ_f' hσ_f' hui huj
    have hle : W i ⊓ W j ≤ M'.nonvanishingLocus
        (M'.presheaf.map (homOfLE le_top : W i ⊓ W j ⟶ ⊤).op (σ j)) := by
      rw [Scheme.Modules.nonvanishingLocus_map, hσ_loc j]
      exact le_inf le_rfl inf_le_right
    refine (Scheme.Modules.injective_smul_of_le_nonvanishingLocus hle ?_).symm
    calc Y.presheaf.map (homOfLE inf_le_right).op (u j) •
          M'.presheaf.map (homOfLE le_top : W i ⊓ W j ⟶ ⊤).op (σ j)
        = M'.presheaf.map (homOfLE le_top : W i ⊓ W j ⟶ ⊤).op (τ j) := huj
      _ = Y.presheaf.map (homOfLE inf_le_left).op f' •
            M'.presheaf.map (homOfLE le_top : W i ⊓ W j ⟶ ⊤).op (τ i) := hτ_f'
      _ = Y.presheaf.map (homOfLE inf_le_left).op f' •
            (Y.presheaf.map (homOfLE inf_le_left).op (u i) •
              M'.presheaf.map (homOfLE le_top : W i ⊓ W j ⟶ ⊤).op (σ i)) := by
          rw [← hui]
      _ = Y.presheaf.map (homOfLE inf_le_left).op (u i) •
            (Y.presheaf.map (homOfLE inf_le_left).op f' •
              M'.presheaf.map (homOfLE le_top : W i ⊓ W j ⟶ ⊤).op (σ i)) :=
          smul_comm _ _ _
      _ = Y.presheaf.map (homOfLE inf_le_left).op (u i) •
            M'.presheaf.map (homOfLE le_top : W i ⊓ W j ⟶ ⊤).op (σ j) := by
          rw [← hσ_f']
  have hcov : (⊤ : Y.Opens) ≤ ⨆ i : κ, W i := (L.pull p).cover.ge
  obtain ⟨(u0 : Γ(Y, ⊤)), hu0, -⟩ :=
    Y.sheaf.existsUnique_gluing' W ⊤ (fun i ↦ homOfLE le_top) hcov u hcomp
  have hv_comp : TopCat.Presheaf.IsCompatible Y.presheaf W v := fun i j ↦ by
    have hcomp' : Y.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (u i) =
        Y.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (u j) := hcomp i j
    have hvi : Y.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (u i) *
        Y.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (v i) = 1 := by
      rw [← map_mul, huv i, map_one]
    have hvj : Y.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (u j) *
        Y.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (v j) = 1 := by
      rw [← map_mul, huv j, map_one]
    change Y.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (v i) =
      Y.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (v j)
    calc Y.presheaf.map (homOfLE inf_le_left).op (v i)
        = (Y.presheaf.map (homOfLE inf_le_right).op (u j) *
            Y.presheaf.map (homOfLE inf_le_right).op (v j)) *
            Y.presheaf.map (homOfLE inf_le_left).op (v i) := by rw [hvj, one_mul]
      _ = Y.presheaf.map (homOfLE inf_le_right).op (v j) *
            (Y.presheaf.map (homOfLE inf_le_left).op (u i) *
            Y.presheaf.map (homOfLE inf_le_left).op (v i)) := by
          rw [← hcomp']; ring
      _ = Y.presheaf.map (homOfLE inf_le_right).op (v j) := by rw [hvi, mul_one]
  obtain ⟨(v0 : Γ(Y, ⊤)), hv0, -⟩ :=
    Y.sheaf.existsUnique_gluing' W ⊤ (fun i ↦ homOfLE le_top) hcov v hv_comp
  have huv0 : u0 * v0 = 1 := Y.sheaf.eq_of_locally_eq' W ⊤ (fun i ↦ homOfLE le_top) hcov _ _ fun i ↦ by
    rw [map_mul, hu0 i, hv0 i, huv i, map_one]
  let uUnit : Γ(Y, ⊤)ˣ := ⟨u0, v0, huv0, mul_comm u0 v0 ▸ huv0⟩
  refine ⟨e, uUnit, fun j ↦ ?_⟩
  let MSh : TopCat.Sheaf AddCommGrpCat.{0} Y := ⟨M'.val.presheaf, M'.isSheaf⟩
  refine MSh.eq_of_locally_eq' W ⊤ (fun i ↦ homOfLE le_top) hcov _ _ fun i ↦ ?_
  obtain ⟨f', hτ_f, hσ_f⟩ := hratio i j
  change M'.presheaf.map (homOfLE le_top : W i ⟶ ⊤).op (τ j) =
    M'.presheaf.map (homOfLE le_top : W i ⟶ ⊤).op ((uUnit : Γ(Y, ⊤)) • σ j)
  rw [mod_presheaf_map_smul]
  change M'.presheaf.map (homOfLE le_top : W i ⟶ ⊤).op (τ j) =
    Y.presheaf.map (homOfLE le_top : W i ⟶ ⊤).op u0 •
      M'.presheaf.map (homOfLE le_top : W i ⟶ ⊤).op (σ j)
  have hu0' (i : κ) : Y.presheaf.map (homOfLE le_top : W i ⟶ ⊤).op u0 = u i := hu0 i
  rw [hu0' i, hτ_f, ← hu i, smul_comm, ← hσ_f]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
