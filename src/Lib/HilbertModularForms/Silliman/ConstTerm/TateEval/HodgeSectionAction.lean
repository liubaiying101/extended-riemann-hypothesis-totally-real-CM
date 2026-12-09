module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSheafO
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.HodgePull
import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeWeightLiftO
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Section-Level Formulas for the `G`-Action on `ℳ_{Y'}`

Write `ℳ_{Y'} := U'.ι_* ω^{⊗ k}` so that `Γ(H.ℳ_O k, V) = Γ(ℳ_{Y'}, π ⁻¹ᵁ V)`.
1. `hodgeActY H k g V`: the action of `g` on `Γ(ℳ_{Y'}, π ⁻¹ᵁ V)` (retyped from `H.ρℳ_O k`).
2. `hodgeActY_eq_alpha`, `hodgeActY_restrict`: it is the restriction of the adjoint
   `α_g = homEquiv (β g)` of the linearization (used by `pullCuspSection_linAction`).
3. `hodgeActY_smul`: it is semilinear over `Γ(L.Y', π ⁻¹ᵁ V)` along `σ_{g⁻¹}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.InvariantQuotient
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section HodgeSectionAction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}

/-- `ℳ_{Y'} := U'.ι_* ω^{⊗ k}` on `L.Y'`. -/
abbrev hodgeℳY (H : S7HodgeSheafOData L Q) (k : ℕ) : L.Y'.Modules :=
  (Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj

theorem appLE_eq_of_eq {X Y : Scheme.{0}} {k₁ k₂ : X ⟶ Y} (hk : k₁ = k₂) (U : Y.Opens)
    (V : X.Opens) (e₁ : V ≤ k₁ ⁻¹ᵁ U) (e₂ : V ≤ k₂ ⁻¹ᵁ U) : k₁.appLE U V e₁ = k₂.appLE U V e₂ := by
  subst hk; rfl

theorem preimage_projection_aut (g : L.G) (V : (quotient L.σY').Opens) :
    projection L.σY' Q.hσ ⁻¹ᵁ V = (L.σY' g⁻¹).asIso.hom ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V) := by
  rw [← Scheme.Hom.comp_preimage, asIso_hom_projection]

theorem preimage_U'_aut (H : S7HodgeSheafOData L Q) (g : L.G) (V : (quotient L.σY').Opens) :
    H.U'.ι ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V) =
      (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom ⁻¹ᵁ
        (H.U'.ι ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V)) := by
  simp only [← Scheme.Hom.comp_preimage, restrictAction_hom_ι_assoc, asIso_hom_projection]

theorem presheaf_map_eqToHom_eqToHom {X : Scheme.{0}} (M : X.Modules) {U V : X.Opens}
    (h₁ : V = U) (h₂ : U = V) (x : Γ(M, U)) :
    M.presheaf.map (eqToHom h₂).op (M.presheaf.map (eqToHom h₁).op x) = x := by
  subst h₁
  simp

/-- Retyping `Γ(H.ℳ_O k, V) = Γ(ℳ_{Y'}, π ⁻¹ᵁ V)`. -/
abbrev hodgeSecY (H : S7HodgeSheafOData L Q) (k : ℕ) (V : (quotient L.σY').Opens)
    (s : Γ(H.ℳ_O k, V)) : Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V) := s

/-- Retyping `Γ(ℳ_{Y'}, π ⁻¹ᵁ V) = Γ(H.ℳ_O k, V)`. -/
abbrev hodgeSecO (H : S7HodgeSheafOData L Q) (k : ℕ) (V : (quotient L.σY').Opens)
    (s : Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V)) : Γ(H.ℳ_O k, V) := s

/-- Retyping `Γ(ℳ_{Y'}, π ⁻¹ᵁ V) = Γ(ω^{⊗ k}, U'.ι ⁻¹ᵁ π ⁻¹ᵁ V)`. -/
abbrev hodgeSecω (H : S7HodgeSheafOData L Q) (k : ℕ) (V : (quotient L.σY').Opens)
    (s : Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V)) :
    Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V)) := s

/-- The `g`-action on `Γ(ℳ_{Y'}, π ⁻¹ᵁ V)` transported from `H.ρℳ_O k`. -/
def hodgeActY (H : S7HodgeSheafOData L Q) (k : ℕ) (g : L.G) (V : (quotient L.σY').Opens) :
    Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V) →+ Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V) where
  toFun s := hodgeSecY H k V ((H.ρℳ_O k g).asHom.app V (hodgeSecO H k V s))
  map_zero' := map_zero (ConcreteCategory.hom ((H.ρℳ_O k g).asHom.app V))
  map_add' _ _ := map_add (ConcreteCategory.hom ((H.ρℳ_O k g).asHom.app V)) _ _

/-- **Section-level formula:** the action of `g` is the restriction of `α_g = homEquiv (β g)`. -/
theorem hodgeActY_eq_alpha (H : S7HodgeSheafOData L Q) (k : ℕ) (g : L.G)
    (V : (quotient L.σY').Opens) (s : Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V)) :
    hodgeSecω H k V (hodgeActY H k g V s) =
      ((TauCeti.tensorPow H.ω k).obj).presheaf.map (eqToHom (preimage_U'_aut H g V)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom).homEquiv _ _
            ((H.linω.tensorPow k).β g)).app (H.U'.ι ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V))
              (hodgeSecω H k V s)) := by
  let jπ := hodgeOpenProj H
  let eC := hodgePushforwardCompIso H k
  have hρ : (H.ρℳ_O k g).asHom =
      eC.hom ≫ ((H.linω.tensorPow k).pushforwardAction jπ (hodgeOpenProj_inv H) g).asHom ≫
        eC.inv := rfl
  change ((H.ρℳ_O k g).asHom.app V (hodgeSecO H k V s) : Γ((TauCeti.tensorPow H.ω k).obj,
    H.U'.ι ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V))) = _
  rw [hρ, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
  rfl

/-- Restriction of the `g`-action along `σ_{g⁻¹}` equals `α_g`. -/
theorem hodgeActY_restrict (H : S7HodgeSheafOData L Q) (k : ℕ) (g : L.G)
    (V : (quotient L.σY').Opens) (s : Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V)) :
    ((TauCeti.tensorPow H.ω k).obj).presheaf.map (eqToHom (preimage_U'_aut H g V).symm).op
        (hodgeSecω H k V (hodgeActY H k g V s)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction
          (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom).homEquiv _ _
            ((H.linω.tensorPow k).β g)).app (H.U'.ι ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V))
              (hodgeSecω H k V s) := by
  rw [hodgeActY_eq_alpha]
  exact presheaf_map_eqToHom_eqToHom _ _ _ _

/-- **Semilinearity:** for `b : Γ(L.Y', π ⁻¹ᵁ V)`, `g • (b • s) = (σ_{g⁻¹})^♯ b • (g • s)`. -/
theorem hodgeActY_smul (H : S7HodgeSheafOData L Q) (k : ℕ) (g : L.G)
    (V : (quotient L.σY').Opens) (b : Γ(L.Y', projection L.σY' Q.hσ ⁻¹ᵁ V))
    (s : Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V)) :
    hodgeActY H k g V (b • s) =
      (L.Y'.presheaf.map (eqToHom (preimage_projection_aut (Q := Q) g V)).op
          ((L.σY' g⁻¹).asIso.hom.app (projection L.σY' Q.hσ ⁻¹ᵁ V) b)) • hodgeActY H k g V s := by
  let W := projection L.σY' Q.hσ ⁻¹ᵁ V
  let X : H.U'.toScheme.Opens := H.U'.ι ⁻¹ᵁ W
  let fU := (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom
  let ω_k := (TauCeti.tensorPow H.ω k).obj
  let α := (Scheme.Modules.pullbackPushforwardAdjunction fU).homEquiv _ _
    ((H.linω.tensorPow k).β g)
  let sω : Γ(ω_k, X) := hodgeSecω H k V s
  let bU : Γ(H.U'.toScheme, X) := H.U'.ι.app W b
  have hsm : hodgeSecω H k V (b • s) = bU • sω := rfl
  let aω : Γ(ω_k, fU ⁻¹ᵁ X) := α.app X sω
  let aL : Γ(ω_k, fU ⁻¹ᵁ X) := α.app X (bU • sω)
  have hα : aL = fU.app X bU • aω := Scheme.Modules.Hom.app_smul α bU sω
  have hmor : H.U'.ι.app (projection L.σY' Q.hσ ⁻¹ᵁ V) ≫
      (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom.app
        (H.U'.ι ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V)) ≫
      H.U'.toScheme.presheaf.map (eqToHom (preimage_U'_aut H g V)).op =
      (L.σY' g⁻¹).asIso.hom.app (projection L.σY' Q.hσ ⁻¹ᵁ V) ≫
        L.Y'.presheaf.map (eqToHom (preimage_projection_aut (Q := Q) g V)).op ≫
        H.U'.ι.app (projection L.σY' Q.hσ ⁻¹ᵁ V) := by
    simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Hom.appLE_map_assoc,
      Scheme.Hom.appLE_comp_appLE]
    exact appLE_eq_of_eq (restrictAction_hom_ι L.σY' H.hU'_inv g⁻¹) _ _ _ _
  have hring : H.U'.toScheme.presheaf.map (eqToHom (preimage_U'_aut H g V)).op (fU.app X bU) =
      H.U'.ι.app W (L.Y'.presheaf.map (eqToHom (preimage_projection_aut (Q := Q) g V)).op
        ((L.σY' g⁻¹).asIso.hom.app W b)) :=
    ConcreteCategory.congr_hom hmor b
  have hL := hodgeActY_eq_alpha H k g V (b • s)
  have hR := hodgeActY_eq_alpha H k g V s
  change hodgeSecω H k V (hodgeActY H k g V (b • s)) =
    (H.U'.ι.app W (L.Y'.presheaf.map (eqToHom (preimage_projection_aut (Q := Q) g V)).op
      ((L.σY' g⁻¹).asIso.hom.app W b))) • hodgeSecω H k V (hodgeActY H k g V s)
  rw [hL, hR, ← hring, hsm]
  change ω_k.presheaf.map (eqToHom (preimage_U'_aut H g V)).op aL = _
  rw [hα]
  exact PresheafOfModules.map_smul ω_k.val (eqToHom (preimage_U'_aut H g V)).op _ _

end HodgeSectionAction

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
