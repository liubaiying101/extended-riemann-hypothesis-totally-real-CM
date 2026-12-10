module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.BaseChangeSetup
public import Mathlib.Basic.Complex.Basic
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AffineDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OpenDescent
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Elementary `Aut(ℂ/K)`-Descent of Scheme Morphisms

For any characteristic-zero field `K`, algebraically closed extension `L / K` (in particular
`L = ℂ`), and arbitrary `Spec (.of K)`-schemes `fX : X ⟶ Spec (.of K)` and `fY : Y ⟶ Spec (.of K)`
(without finiteness, quasi-compactness, or separatedness hypotheses):
1. `existsUnique_descend_schemeHom_of_autInvariant`: every `Aut(L/K)`-equivariant `Spec L`-morphism
   `fL : X_L ⟶ Y_L` descends uniquely to a `K`-morphism `fK : X ⟶ Y`.
2. `descend_schemeIso_of_autInvariant`: every `Aut(L/K)`-equivariant `Spec L`-isomorphism
   `eL : X_L ≅ Y_L` descends to a `K`-isomorphism `eK : X ≅ Y`.
3. `complex_existsUnique_descend_schemeHom_of_autInvariant` and
   `complex_descend_schemeIso_of_autInvariant`: `ℂ`-specializations for `[Field K] [Algebra K ℂ]`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

section Descent

variable {K L : Type u} [Field K] [CharZero K] [Field L] [IsAlgClosed L] [Algebra K L]

/-- **Elementary `Aut(L/K)`-descent of scheme morphisms:** for any `K`-schemes `X, Y`, every
`Aut(L/K)`-equivariant `Spec L`-morphism `fL : X_L ⟶ Y_L` descends uniquely to a `K`-morphism
`fK : X ⟶ Y`. -/
theorem existsUnique_descend_schemeHom_of_autInvariant {X Y : Scheme.{u}}
    (fX : X ⟶ Spec (.of K)) (fY : Y ⟶ Spec (.of K))
    (fL : pullback fX (specAlgMap K L) ⟶ pullback fY (specAlgMap K L))
    (hfL_snd : fL ≫ pullback.snd fY (specAlgMap K L) = pullback.snd fX (specAlgMap K L))
    (hfL_aut : ∀ σ : L ≃ₐ[K] L, (autAction fX σ).hom ≫ fL = fL ≫ (autAction fY σ).hom) :
    ∃! fK : {g : X ⟶ Y // g ≫ fY = fX}, baseChangeMap (L := L) fK.1 fK.2 = fL := by
  have hW_desc (j : Y.affineCover.I₀) :
      ∃! Wj : X.Opens, pullback.fst fX (specAlgMap K L) ⁻¹ᵁ Wj =
        fL ⁻¹ᵁ (pullback.fst fY (specAlgMap K L) ⁻¹ᵁ (Y.affineCover.f j).opensRange) := by
    apply existsUnique_descend_open_of_autInvariant (L := L) fX
    intro σ
    ext w
    change pullback.fst fY (specAlgMap K L) (fL ((autAction fX σ).hom w)) ∈
        (Y.affineCover.f j).opensRange ↔
      pullback.fst fY (specAlgMap K L) (fL w) ∈ (Y.affineCover.f j).opensRange
    rw [← Scheme.Hom.comp_apply (f := (autAction fX σ).hom) (g := fL), hfL_aut σ,
      Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (f := (autAction fY σ).hom),
      autAction_hom_fst]
  choose W hW _ using hW_desc
  let 𝒰 : X.OpenCover :=
    { I₀ := Σ j : Y.affineCover.I₀, (W j).toScheme.affineCover.I₀
      X p := (W p.1).toScheme.affineCover.X p.2
      f p := (W p.1).toScheme.affineCover.f p.2 ≫ (W p.1).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x ↦ ?_, fun _ ↦ inferInstance⟩
        obtain ⟨w, rfl⟩ := pullback_fst_surjective (L := L) fX x
        let j := Y.affineCover.idx (pullback.fst fY (specAlgMap K L) (fL w))
        have hw : w ∈ pullback.fst fX (specAlgMap K L) ⁻¹ᵁ W j := by
          rw [hW j]
          exact Y.affineCover.covers (pullback.fst fY (specAlgMap K L) (fL w))
        let x' : (W j).toScheme := ⟨pullback.fst fX (specAlgMap K L) w, hw⟩
        let k := (W j).toScheme.affineCover.idx x'
        obtain ⟨u, hu⟩ := (W j).toScheme.affineCover.covers x'
        exact ⟨⟨j, k⟩, u, by rw [Scheme.Hom.comp_apply, hu]; rfl⟩ }
  have hloc (p : 𝒰.I₀) :
      ∃ (hp : 𝒰.X p ⟶ Y) (hhp : hp ≫ fY = 𝒰.f p ≫ fX),
        baseChangeMap (L := L) hp hhp = baseChangeMap (L := L) (𝒰.f p) rfl ≫ fL := by
    rcases p with ⟨j, k⟩
    let U := 𝒰.X ⟨j, k⟩
    let ιU : U ⟶ X := 𝒰.f ⟨j, k⟩
    let V := Y.affineCover.X j
    let ιV : V ⟶ Y := Y.affineCover.f j
    have hrange : Set.range (baseChangeMap (L := L) ιU rfl ≫ fL ≫
        pullback.fst fY (specAlgMap K L)) ⊆ Set.range ιV := by
      rintro _ ⟨u', rfl⟩
      have huW : baseChangeMap (L := L) ιU rfl u' ∈ pullback.fst fX (specAlgMap K L) ⁻¹ᵁ W j := by
        change pullback.fst fX (specAlgMap K L) (baseChangeMap (L := L) ιU rfl u') ∈ W j
        rw [← Scheme.Hom.comp_apply, baseChangeMap_fst, Scheme.Hom.comp_apply]
        change ((W j).toScheme.affineCover.f k ≫ (W j).ι) _ ∈ W j
        rw [Scheme.Hom.comp_apply]
        exact ((W j).toScheme.affineCover.f k _).2
      rw [hW j] at huW
      exact huW
    let lV : pullback (ιU ≫ fX) (specAlgMap K L) ⟶ V :=
      IsOpenImmersion.lift ιV (baseChangeMap (L := L) ιU rfl ≫ fL ≫
        pullback.fst fY (specAlgMap K L)) hrange
    have hlV : lV ≫ ιV = baseChangeMap (L := L) ιU rfl ≫ fL ≫
        pullback.fst fY (specAlgMap K L) := IsOpenImmersion.lift_fac ..
    let fLp : pullback (ιU ≫ fX) (specAlgMap K L) ⟶ pullback (ιV ≫ fY) (specAlgMap K L) :=
      pullback.lift lV (pullback.snd (ιU ≫ fX) (specAlgMap K L)) <|
        calc lV ≫ ιV ≫ fY
            = (lV ≫ ιV) ≫ fY := (Category.assoc ..).symm
          _ = baseChangeMap (L := L) ιU rfl ≫ fL ≫ pullback.fst fY (specAlgMap K L) ≫ fY := by
                rw [hlV]; simp only [Category.assoc]
          _ = baseChangeMap (L := L) ιU rfl ≫ fL ≫
                pullback.snd fY (specAlgMap K L) ≫ specAlgMap K L := by
                rw [pullback.condition]
          _ = pullback.snd (ιU ≫ fX) (specAlgMap K L) ≫ specAlgMap K L := by
                rw [← Category.assoc fL, hfL_snd, baseChangeMap_snd_assoc]
    have hfLp_comp : fLp ≫ baseChangeMap (L := L) ιV rfl =
        baseChangeMap (L := L) ιU rfl ≫ fL := by
      apply pullback.hom_ext
      · simp [fLp, hlV]
      · simp [fLp, hfL_snd]
    have hfLp_aut (σ : L ≃ₐ[K] L) :
        (autAction (ιU ≫ fX) σ).hom ≫ fLp = fLp ≫ (autAction (ιV ≫ fY) σ).hom := by
      rw [← cancel_mono (baseChangeMap (L := L) (fX := ιV ≫ fY) (fY := fY) ιV rfl)]
      calc ((autAction (ιU ≫ fX) σ).hom ≫ fLp) ≫ baseChangeMap (L := L) ιV rfl
          = (autAction (ιU ≫ fX) σ).hom ≫ fLp ≫ baseChangeMap (L := L) ιV rfl := Category.assoc ..
        _ = (autAction (ιU ≫ fX) σ).hom ≫ baseChangeMap (L := L) ιU rfl ≫ fL := by rw [hfLp_comp]
        _ = ((autAction (ιU ≫ fX) σ).hom ≫ baseChangeMap (L := L) ιU rfl) ≫ fL :=
              (Category.assoc ..).symm
        _ = (baseChangeMap (L := L) ιU rfl ≫ (autAction fX σ).hom) ≫ fL := by
              rw [autAction_baseChangeMap]
        _ = baseChangeMap (L := L) ιU rfl ≫ (autAction fX σ).hom ≫ fL := Category.assoc ..
        _ = baseChangeMap (L := L) ιU rfl ≫ fL ≫ (autAction fY σ).hom := by rw [hfL_aut σ]
        _ = (baseChangeMap (L := L) ιU rfl ≫ fL) ≫ (autAction fY σ).hom := (Category.assoc ..).symm
        _ = (fLp ≫ baseChangeMap (L := L) ιV rfl) ≫ (autAction fY σ).hom := by rw [hfLp_comp]
        _ = fLp ≫ baseChangeMap (L := L) ιV rfl ≫ (autAction fY σ).hom := Category.assoc ..
        _ = fLp ≫ (autAction (ιV ≫ fY) σ).hom ≫ baseChangeMap (L := L) ιV rfl := by
              rw [autAction_baseChangeMap]
        _ = (fLp ≫ (autAction (ιV ≫ fY) σ).hom) ≫ baseChangeMap (L := L) ιV rfl :=
              (Category.assoc ..).symm
    obtain ⟨gK, hgK, hgK_bc⟩ := exists_descend_affine_of_autInvariant (L := L) (ιU ≫ fX) (ιV ≫ fY)
      fLp (pullback.lift_snd ..) hfLp_aut
    refine ⟨gK ≫ ιV, by rw [Category.assoc, hgK], ?_⟩
    rw [← baseChangeMap_comp (L := L) gK hgK ιV rfl, hgK_bc, hfLp_comp]
  choose h hh hbc using hloc
  have hcompat (p q : 𝒰.I₀) : pullback.fst (𝒰.f p) (𝒰.f q) ≫ h p =
      pullback.snd (𝒰.f p) (𝒰.f q) ≫ h q := by
    have hq_eq : (pullback.snd (𝒰.f p) (𝒰.f q) ≫ 𝒰.f q) ≫ fX =
        pullback.fst (𝒰.f p) (𝒰.f q) ≫ 𝒰.f p ≫ fX := by
      rw [← pullback.condition, Category.assoc]
    apply schemeHom_ext_of_baseChange (L := L)
      (fX := pullback.fst (𝒰.f p) (𝒰.f q) ≫ 𝒰.f p ≫ fX) (fY := fY)
      (hg₁ := by rw [Category.assoc, hh p])
      (hg₂ := by rw [Category.assoc, hh q, ← Category.assoc, hq_eq])
    have h1 : baseChangeMap (L := L) (pullback.fst (𝒰.f p) (𝒰.f q) ≫ h p)
        (by rw [Category.assoc, hh p]) =
        baseChangeMap (L := L) (pullback.fst (𝒰.f p) (𝒰.f q) ≫ 𝒰.f p) (Category.assoc _ _ _) ≫ fL := by
      calc baseChangeMap (L := L) (pullback.fst (𝒰.f p) (𝒰.f q) ≫ h p) _
          = baseChangeMap (L := L) (pullback.fst (𝒰.f p) (𝒰.f q)) rfl ≫
              baseChangeMap (L := L) (h p) (hh p) := (baseChangeMap_comp ..).symm
        _ = baseChangeMap (L := L) (pullback.fst (𝒰.f p) (𝒰.f q)) rfl ≫
              baseChangeMap (L := L) (𝒰.f p) rfl ≫ fL := by rw [hbc p]
        _ = (baseChangeMap (L := L) (pullback.fst (𝒰.f p) (𝒰.f q)) rfl ≫
              baseChangeMap (L := L) (𝒰.f p) rfl) ≫ fL := (Category.assoc ..).symm
        _ = _ := by rw [baseChangeMap_comp]
    have h2 : baseChangeMap (L := L) (pullback.snd (𝒰.f p) (𝒰.f q) ≫ h q)
        (by rw [Category.assoc, hh q, ← Category.assoc, hq_eq]) =
        baseChangeMap (L := L) (pullback.snd (𝒰.f p) (𝒰.f q) ≫ 𝒰.f q) hq_eq ≫ fL := by
      calc baseChangeMap (L := L) (pullback.snd (𝒰.f p) (𝒰.f q) ≫ h q) _
          = baseChangeMap (L := L) (pullback.snd (𝒰.f p) (𝒰.f q))
              (by rw [← Category.assoc, hq_eq]) ≫ baseChangeMap (L := L) (h q) (hh q) :=
              (baseChangeMap_comp ..).symm
        _ = baseChangeMap (L := L) (pullback.snd (𝒰.f p) (𝒰.f q))
              (by rw [← Category.assoc, hq_eq]) ≫ baseChangeMap (L := L) (𝒰.f q) rfl ≫ fL := by
              rw [hbc q]
        _ = (baseChangeMap (L := L) (pullback.snd (𝒰.f p) (𝒰.f q))
              (by rw [← Category.assoc, hq_eq]) ≫ baseChangeMap (L := L) (𝒰.f q) rfl) ≫ fL :=
              (Category.assoc ..).symm
        _ = _ := by rw [baseChangeMap_comp]
    rw [h1, h2]
    congr 1
    apply pullback.hom_ext <;> simp [pullback.condition]
  let fK : X ⟶ Y := 𝒰.glueMorphisms h hcompat
  have hfK : fK ≫ fY = fX := by
    apply 𝒰.hom_ext
    intro p
    rw [Scheme.Cover.ι_glueMorphisms_assoc, hh p]
  have hfK_bc : baseChangeMap (L := L) fK hfK = fL := by
    let 𝒰L : (pullback fX (specAlgMap K L)).OpenCover :=
      { I₀ := 𝒰.I₀
        X p := pullback (𝒰.f p ≫ fX) (specAlgMap K L)
        f p := baseChangeMap (L := L) (𝒰.f p) rfl
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          refine ⟨fun w ↦ ?_, fun p ↦ inferInstance⟩
          let p := 𝒰.idx (pullback.fst fX (specAlgMap K L) w)
          have hw : w ∈ Set.range (baseChangeMap (L := L) (𝒰.f p) rfl) := by
            rw [baseChangeMap_range_of_isOpenImmersion]
            exact 𝒰.covers (pullback.fst fX (specAlgMap K L) w)
          obtain ⟨u', hu'⟩ := hw
          exact ⟨p, u', hu'⟩ }
    apply 𝒰L.hom_ext
    intro p
    change baseChangeMap (L := L) (𝒰.f p) rfl ≫ baseChangeMap (L := L) fK hfK =
      baseChangeMap (L := L) (𝒰.f p) rfl ≫ fL
    rw [baseChangeMap_comp, ← hbc p]
    congr 1
    exact 𝒰.ι_glueMorphisms h hcompat p
  exact ⟨⟨fK, hfK⟩, hfK_bc, fun ⟨g, hg⟩ hgb ↦ Subtype.ext <|
    schemeHom_ext_of_baseChange (L := L) hg hfK (hgb.trans hfK_bc.symm)⟩

/-- **Isomorphism descent:** an `Aut(L/K)`-equivariant `Spec L`-isomorphism `eL : X_L ≅ Y_L`
descends to a `K`-isomorphism `eK : X ≅ Y`. -/
theorem descend_schemeIso_of_autInvariant {X Y : Scheme.{u}}
    (fX : X ⟶ Spec (.of K)) (fY : Y ⟶ Spec (.of K))
    (eL : pullback fX (specAlgMap K L) ≅ pullback fY (specAlgMap K L))
    (heL_snd : eL.hom ≫ pullback.snd fY (specAlgMap K L) = pullback.snd fX (specAlgMap K L))
    (heL_aut : ∀ σ : L ≃ₐ[K] L, (autAction fX σ).hom ≫ eL.hom = eL.hom ≫ (autAction fY σ).hom) :
    ∃ (eK : X ≅ Y) (heK : eK.hom ≫ fY = fX),
      baseChangeMap (L := L) eK.hom heK = eL.hom ∧
      (∀ (heK' : eK.inv ≫ fX = fY), baseChangeMap (L := L) eK.inv heK' = eL.inv) := by
  have heL_inv_snd : eL.inv ≫ pullback.snd fX (specAlgMap K L) =
      pullback.snd fY (specAlgMap K L) := by
    rw [Iso.inv_comp_eq, heL_snd]
  have heL_inv_aut (σ : L ≃ₐ[K] L) :
      (autAction fY σ).hom ≫ eL.inv = eL.inv ≫ (autAction fX σ).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, heL_aut σ, Iso.inv_hom_id_assoc]
  obtain ⟨⟨g, hg⟩, hgbc, -⟩ := existsUnique_descend_schemeHom_of_autInvariant (L := L)
    fX fY eL.hom heL_snd heL_aut
  obtain ⟨⟨h, hh⟩, hhbc, -⟩ := existsUnique_descend_schemeHom_of_autInvariant (L := L)
    fY fX eL.inv heL_inv_snd heL_inv_aut
  have hgh : g ≫ h = 𝟙 X := schemeHom_ext_of_baseChange (L := L)
    (by rw [Category.assoc, hh, hg]) (Category.id_comp fX) (by
      rw [← baseChangeMap_comp (L := L) g hg h hh, hgbc, hhbc, Iso.hom_inv_id, baseChangeMap_id])
  have hhg : h ≫ g = 𝟙 Y := schemeHom_ext_of_baseChange (L := L)
    (by rw [Category.assoc, hg, hh]) (Category.id_comp fY) (by
      rw [← baseChangeMap_comp (L := L) h hh g hg, hhbc, hgbc, Iso.inv_hom_id, baseChangeMap_id])
  exact ⟨⟨g, h, hgh, hhg⟩, hg, hgbc, fun _ ↦ hhbc⟩

end Descent

section ComplexSpecialization

variable {K : Type} [Field K] [Algebra K ℂ]

/-- **`ℂ`-specialization of `existsUnique_descend_schemeHom_of_autInvariant`.** -/
theorem complex_existsUnique_descend_schemeHom_of_autInvariant {X Y : Scheme.{0}}
    (fX : X ⟶ Spec (.of K)) (fY : Y ⟶ Spec (.of K))
    (fℂ : pullback fX (specAlgMap K ℂ) ⟶ pullback fY (specAlgMap K ℂ))
    (hfℂ_snd : fℂ ≫ pullback.snd fY (specAlgMap K ℂ) = pullback.snd fX (specAlgMap K ℂ))
    (hfℂ_aut : ∀ σ : ℂ ≃ₐ[K] ℂ, (autAction fX σ).hom ≫ fℂ = fℂ ≫ (autAction fY σ).hom) :
    ∃! fK : {g : X ⟶ Y // g ≫ fY = fX}, baseChangeMap (L := ℂ) fK.1 fK.2 = fℂ := by
  have : CharZero K := RingHom.charZero (algebraMap K ℂ)
  exact existsUnique_descend_schemeHom_of_autInvariant (L := ℂ) fX fY fℂ hfℂ_snd hfℂ_aut

/-- **`ℂ`-specialization of `descend_schemeIso_of_autInvariant`.** -/
theorem complex_descend_schemeIso_of_autInvariant {X Y : Scheme.{0}}
    (fX : X ⟶ Spec (.of K)) (fY : Y ⟶ Spec (.of K))
    (eℂ : pullback fX (specAlgMap K ℂ) ≅ pullback fY (specAlgMap K ℂ))
    (heℂ_snd : eℂ.hom ≫ pullback.snd fY (specAlgMap K ℂ) = pullback.snd fX (specAlgMap K ℂ))
    (heℂ_aut : ∀ σ : ℂ ≃ₐ[K] ℂ, (autAction fX σ).hom ≫ eℂ.hom = eℂ.hom ≫ (autAction fY σ).hom) :
    ∃ (eK : X ≅ Y) (heK : eK.hom ≫ fY = fX),
      baseChangeMap (L := ℂ) eK.hom heK = eℂ.hom ∧
      (∀ (heK' : eK.inv ≫ fX = fY), baseChangeMap (L := ℂ) eK.inv heK' = eℂ.inv) := by
  have : CharZero K := RingHom.charZero (algebraMap K ℂ)
  exact descend_schemeIso_of_autInvariant (L := ℂ) fX fY eℂ heℂ_snd heℂ_aut

end ComplexSpecialization

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
