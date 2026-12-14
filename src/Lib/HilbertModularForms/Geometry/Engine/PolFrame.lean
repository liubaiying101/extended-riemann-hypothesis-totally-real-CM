module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Local Frames of a Line Bundle

Provides the `KeyFormula`/`Crystalline`-free local frame primitives for a sheaf of modules `M` on
a scheme `X`:
1. `frameSection`, `restrictAppIso_inv_frameSection`, `bijective_smul_frameSection`: the generating
   section over an open `V` induced by a trivialization `𝒪_V ≅ M|_V`.
2. `PolFrames M U`, `PolFrames.sec`, `PolFrames.map_sec`, `PolFrames.unit`, `PolFrames.changeUnit`,
   `PolFrames.comap`, `PolFrames.ofTriv`: local generating frames over a family of opens `U`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory Limits
  Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry

universe u

namespace Lib.HilbertModularForms.Geometry.Crystalline

lemma isIso_homOfLE_of_eq {Z : Scheme.{u}} {U V : Z.Opens} (h : U = V) :
    IsIso (homOfLE h.le) := ⟨⟨homOfLE h.ge, rfl, rfl⟩⟩

def frameSection {Z : Scheme.{u}} (M : Z.Modules) {V : Z.Opens}
    (u : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι) : Γ(M, V) :=
  letI : IsIso (homOfLE (V.ι_image_le ⊤)) := isIso_homOfLE_of_eq (by simp : V.ι ''ᵁ ⊤ = V)
  (inv (M.presheaf.map (homOfLE (V.ι_image_le ⊤)).op))
    ((M.restrictAppIso V.ι ⊤).hom (u.hom.val.app (op ⊤) (1 : Γ(V.toScheme, ⊤))))

lemma restrictAppIso_inv_frameSection {Z : Scheme.{u}} (M : Z.Modules) {V : Z.Opens}
    (u : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι) :
    letI : IsIso (homOfLE (V.ι_image_le ⊤)) := isIso_homOfLE_of_eq (by simp : V.ι ''ᵁ ⊤ = V)
    (M.restrictAppIso V.ι ⊤).inv
        (M.presheaf.map (homOfLE (V.ι_image_le ⊤)).op (frameSection M u)) =
      u.hom.val.app (op ⊤) (1 : Γ(V.toScheme, ⊤)) := by
  have : IsIso (homOfLE (V.ι_image_le ⊤)) := isIso_homOfLE_of_eq (by simp : V.ι ''ᵁ ⊤ = V)
  dsimp only [frameSection]
  rw [← ConcreteCategory.comp_apply (inv (M.presheaf.map (homOfLE (V.ι_image_le ⊤)).op))
      (M.presheaf.map (homOfLE (V.ι_image_le ⊤)).op), IsIso.inv_hom_id]
  exact Iso.hom_inv_id_apply (M.restrictAppIso V.ι ⊤) _

lemma bijective_smul_frameSection {Z : Scheme.{u}} (M : Z.Modules) {V W : Z.Opens}
    (u : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι) (i : W ⟶ V) :
    Function.Bijective fun r : Γ(Z, W) ↦ r • M.presheaf.map i.op (frameSection M u) := by
  let W' : V.toScheme.Opens := V.ι ⁻¹ᵁ W
  let φ : (𝟙_ V.toScheme.Modules) ⟶ (M.restrict V.ι : V.toScheme.Modules) := u.hom
  have : IsIso φ := u.isIso_hom
  have hW'_eq : V.ι ''ᵁ W' = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr i.le]
  have : IsIso (homOfLE hW'_eq.le) := isIso_homOfLE_of_eq hW'_eq
  have : IsIso (homOfLE (V.ι_image_le ⊤)) := isIso_homOfLE_of_eq (by simp : V.ι ''ᵁ ⊤ = V)
  have hu_one : (M.restrictAppIso V.ι W').inv
      (M.presheaf.map (homOfLE hW'_eq.le).op (M.presheaf.map i.op (frameSection M u))) =
      φ.app W' (1 : Γ(V.toScheme, W')) := by
    have hnat : (M.restrictAppIso V.ι W').inv
          (M.presheaf.map (V.ι.opensFunctor.map (homOfLE (le_top : W' ≤ ⊤))).op
            (M.presheaf.map (homOfLE (V.ι_image_le ⊤)).op (frameSection M u))) =
        (M.restrict V.ι).presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op
          ((M.restrictAppIso V.ι ⊤).inv
            (M.presheaf.map (homOfLE (V.ι_image_le ⊤)).op (frameSection M u))) := rfl
    have hmap : M.presheaf.map (homOfLE hW'_eq.le).op (M.presheaf.map i.op (frameSection M u)) =
        M.presheaf.map (V.ι.opensFunctor.map (homOfLE (le_top : W' ≤ ⊤))).op
          (M.presheaf.map (homOfLE (V.ι_image_le ⊤)).op (frameSection M u)) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [hmap, hnat, restrictAppIso_inv_frameSection]
    have hnat_u := (φ.mapPresheaf.naturality_apply (homOfLE (le_top : W' ≤ ⊤)).op
      (1 : Γ(V.toScheme, ⊤))).symm
    change (M.restrict V.ι).presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op
        (φ.app ⊤ (1 : Γ(V.toScheme, ⊤))) =
      φ.app W' ((V.toScheme.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op) 1) at hnat_u
    rwa [map_one] at hnat_u
  have hbij_u : Function.Bijective fun r : Γ(V.toScheme, W') ↦
      r • φ.app W' (1 : Γ(V.toScheme, W')) := by
    have hfun : (fun r : Γ(V.toScheme, W') ↦ r • φ.app W' (1 : Γ(V.toScheme, W'))) =
        φ.app W' := funext fun r ↦ by
      have hs := φ.app_smul (U := W') r (1 : Γ(V.toScheme, W'))
      erw [smul_eq_mul, mul_one] at hs; exact hs.symm
    rw [hfun]
    exact ConcreteCategory.bijective_of_isIso ((Scheme.Modules.sectionsFunctor W').map φ)
  have hcomp : (fun r : Γ(V.toScheme, W') ↦ r • u.hom.val.app (op W') (1 : Γ(V.toScheme, W'))) ∘
        (V.ι.appIso W').hom ∘ (Z.presheaf.map (homOfLE hW'_eq.le).op).hom =
      (M.restrictAppIso V.ι W').inv ∘ M.presheaf.map (homOfLE hW'_eq.le).op ∘
        fun r : Γ(Z, W) ↦ r • M.presheaf.map i.op (frameSection M u) := funext fun r ↦ by
    dsimp only [Function.comp_apply]
    rw [M.map_smul, Scheme.Modules.smul_restrictAppIso_inv_apply, hu_one]
    rfl
  have hlhs : Function.Bijective ((M.restrictAppIso V.ι W').inv ∘
      M.presheaf.map (homOfLE hW'_eq.le).op ∘
      fun r : Γ(Z, W) ↦ r • M.presheaf.map i.op (frameSection M u)) := by
    rw [← hcomp]
    exact hbij_u.comp ((ConcreteCategory.bijective_of_isIso (V.ι.appIso W').hom).comp
      (ConcreteCategory.bijective_of_isIso _))
  exact Function.Bijective.of_comp_left
    (Function.Bijective.of_comp_left hlhs (ConcreteCategory.bijective_of_isIso _).injective)
    (ConcreteCategory.bijective_of_isIso _).injective

end Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

open Lib.HilbertModularForms.Geometry.Crystalline

/-- Two free generators of the sections of `M` over `W` differ by a unique unit. -/
lemma existsUnique_unit_smul_of_bijective {X : Scheme.{u}} (M : X.Modules) {W : X.Opens}
    (a b : Γ(M, W)) (ha : Function.Bijective fun r : Γ(X, W) ↦ r • a)
    (hb : Function.Bijective fun r : Γ(X, W) ↦ r • b) :
    ∃! r : Γ(X, W)ˣ, (r : Γ(X, W)) • a = b := by
  obtain ⟨c, hc⟩ := ha.2 b
  obtain ⟨d, hd⟩ := hb.2 a
  dsimp only at hc hd
  have hdc : d * c = 1 := ha.1 (by
    dsimp only
    rw [mul_smul, hc, hd, one_smul])
  refine ⟨⟨c, d, mul_comm c d ▸ hdc, hdc⟩, hc, fun r hr ↦ Units.ext ?_⟩
  exact ha.1 (hr.trans hc.symm)

/-- A system of local frames of `M` for the family `U`: sections `s i ∈ Γ(M, U i)` whose
restriction to every open `W ⊆ U i` freely generates `Γ(M, W)`. -/
structure PolFrames {X : Scheme.{u}} (M : X.Modules) {ι : Type u} (U : ι → X.Opens) where
  /-- The frame on `U i`. -/
  s : ∀ i, Γ(M, U i)
  bij : ∀ (i : ι) (W : X.Opens) (h : W ≤ U i),
    Function.Bijective fun r : Γ(X, W) ↦ r • M.presheaf.map (homOfLE h).op (s i)

namespace PolFrames

variable {X : Scheme.{u}} {M : X.Modules} {ι : Type u} {U : ι → X.Opens}

/-- The restriction of the frame `s i` to `W ⊆ U i`. -/
def sec (F : PolFrames M U) (i : ι) (W : X.Opens) (h : W ≤ U i) : Γ(M, W) :=
  M.presheaf.map (homOfLE h).op (F.s i)

lemma map_sec (F : PolFrames M U) (i : ι) {W V : X.Opens} (h : W ≤ U i) (h' : V ⟶ W) :
    M.presheaf.map h'.op (F.sec i W h) = F.sec i V (h'.le.trans h) := by
  dsimp only [sec]
  rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
  rfl

/-- The transition unit `g_{ij}` on `W ⊆ U i ⊓ U j`: `g_{ij} s_i = s_j`. -/
def unit (F : PolFrames M U) (W : X.Opens) (i j : ι) (hi : W ≤ U i) (hj : W ≤ U j) :
    Γ(X, W)ˣ :=
  (existsUnique_unit_smul_of_bijective M (F.sec i W hi) (F.sec j W hj) (F.bij i W hi)
    (F.bij j W hj)).choose

lemma unit_smul (F : PolFrames M U) (W : X.Opens) (i j : ι) (hi : W ≤ U i) (hj : W ≤ U j) :
    (F.unit W i j hi hj : Γ(X, W)) • F.sec i W hi = F.sec j W hj :=
  (existsUnique_unit_smul_of_bijective M (F.sec i W hi) (F.sec j W hj) (F.bij i W hi)
    (F.bij j W hj)).choose_spec.1

lemma unit_unique (F : PolFrames M U) (W : X.Opens) (i j : ι) (hi : W ≤ U i) (hj : W ≤ U j)
    (r : Γ(X, W)ˣ) (hr : (r : Γ(X, W)) • F.sec i W hi = F.sec j W hj) :
    r = F.unit W i j hi hj :=
  (existsUnique_unit_smul_of_bijective M (F.sec i W hi) (F.sec j W hj) (F.bij i W hi)
    (F.bij j W hj)).choose_spec.2 r hr

lemma map_smul_sec (F : PolFrames M U) (i : ι) {W V : X.Opens} (h : W ≤ U i) (h' : V ⟶ W)
    (r : Γ(X, W)ˣ) :
    ((Units.map (X.presheaf.map h'.op).hom.toMonoidHom r : Γ(X, V)ˣ) : Γ(X, V)) •
        F.sec i V (h'.le.trans h) =
      M.presheaf.map h'.op ((r : Γ(X, W)) • F.sec i W h) := by
  rw [Scheme.Modules.map_smul, F.map_sec]
  rfl

/-- The unit `u_i` on `U i` comparing two systems of frames: `u_i s_i = s'_i`. -/
def changeUnit (F F' : PolFrames M U) (i : ι) : Γ(X, U i)ˣ :=
  (existsUnique_unit_smul_of_bijective M (F.sec i (U i) le_rfl) (F'.sec i (U i) le_rfl)
    (F.bij i (U i) le_rfl) (F'.bij i (U i) le_rfl)).choose

/-- Restriction of a system of frames to a refinement `W k ⊆ U (τ k)`. -/
def comap {κ : Type u} {W : κ → X.Opens} (F : PolFrames M U) (τ : κ → ι)
    (hle : ∀ k, W k ≤ U (τ k)) : PolFrames M W where
  s k := F.sec (τ k) (W k) (hle k)
  bij k V h := by
    have h1 := F.bij (τ k) V (h.trans (hle k))
    have h2 : M.presheaf.map (homOfLE h).op (F.sec (τ k) (W k) (hle k)) =
        M.presheaf.map (homOfLE (h.trans (hle k))).op (F.s (τ k)) :=
      F.map_sec (τ k) (hle k) (homOfLE h)
    rw [h2]
    exact h1

/-- Frames from local trivializations of `M`. -/
def ofTriv (t : ∀ i, SheafOfModules.unit (U i).toScheme.ringCatSheaf ≅ M.restrict (U i).ι) :
    PolFrames M U where
  s i := frameSection M (t i)
  bij i _ h := bijective_smul_frameSection M (t i) (homOfLE h)

end PolFrames

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
