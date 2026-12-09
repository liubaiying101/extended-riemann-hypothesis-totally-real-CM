module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeWeightLiftO
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.ClosedPointEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.PuncturedTransport

/-!
# Hodge Section Pullback and Equivariance on `S7LevelCoverInput`

Extracts `pullHodgeSection` and its algebraic/equivariance laws (`zero`, `add`, `smul`, `dia`)
together with `pullCuspSection_zero` and `pullCuspSection_add` over an abstract
`S7LevelCoverInput`, keeping `levelCoverTrue` opaque so elaboration stays fast.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsLocalRing Limits MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section AbstractPullHodge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Pull a section of `H.ℰ_O r` over `V` up to `(H.ω^{⊗ (2*r+1)})` over `H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V)`. -/
def pullHodgeSection {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (H : S7HodgeSheafOData L Q) (r : Fin H.m) (V : (quotient L.σY').Opens)
    (s : Γ(H.ℰ_O r, V)) :
    Γ((TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj,
      H.U'.ι ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V)) :=
  ((TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj).presheaf.map
    (eqToHom (Scheme.Hom.comp_preimage H.U'.ι (projection L.σY' Q.hσ) V).symm).op
    ((hodgePushforwardCompIso H (2 * r.1 + 1)).hom.app V ((H.ℰ_O_incl r).app V s))

lemma pullHodgeSection_zero {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (H : S7HodgeSheafOData L Q) (r : Fin H.m) (V : (quotient L.σY').Opens) :
    pullHodgeSection H r V 0 = 0 := by
  unfold pullHodgeSection
  have h1 : (hodgePushforwardCompIso H (2 * r.1 + 1)).hom.app V ((H.ℰ_O_incl r).app V 0) =
      (0 : Γ((TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj, hodgeOpenProj H ⁻¹ᵁ V)) := by
    rw [map_zero, map_zero]; rfl
  erw [h1, map_zero]

lemma pullHodgeSection_add {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (H : S7HodgeSheafOData L Q) (r : Fin H.m) (V : (quotient L.σY').Opens)
    (s₁ s₂ : Γ(H.ℰ_O r, V)) :
    pullHodgeSection H r V (s₁ + s₂) =
      pullHodgeSection H r V s₁ + pullHodgeSection H r V s₂ := by
  unfold pullHodgeSection
  have h1 : (hodgePushforwardCompIso H (2 * r.1 + 1)).hom.app V
        ((H.ℰ_O_incl r).app V (s₁ + s₂)) =
      ((hodgePushforwardCompIso H (2 * r.1 + 1)).hom.app V ((H.ℰ_O_incl r).app V s₁) +
        (hodgePushforwardCompIso H (2 * r.1 + 1)).hom.app V ((H.ℰ_O_incl r).app V s₂) :
        Γ((TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj, hodgeOpenProj H ⁻¹ᵁ V)) := by
    rw [map_add, map_add]
  erw [h1, map_add]

theorem pullHodgeSection_smul {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (H : S7HodgeSheafOData L Q) (r : Fin H.m) (V : (quotient L.σY').Opens)
    (a : Γ(quotient L.σY', V)) (s : Γ(H.ℰ_O r, V)) :
    let π := projection L.σY' Q.hσ
    pullHodgeSection H r V (a • s) =
      (H.U'.ι.app (π ⁻¹ᵁ V) (π.app V a)) • pullHodgeSection H r V s := by
  let π := projection L.σY' Q.hσ
  let jπ := hodgeOpenProj H
  let ℳ := (TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj
  have hpre : jπ ⁻¹ᵁ V = H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V) := Scheme.Hom.comp_preimage H.U'.ι π V
  dsimp only [pullHodgeSection]
  let m0 : Γ(ℳ, jπ ⁻¹ᵁ V) :=
    (hodgePushforwardCompIso H (2 * r.1 + 1)).hom.app V ((H.ℰ_O_incl r).app V s)
  have hm : (hodgePushforwardCompIso H (2 * r.1 + 1)).hom.app V
        ((H.ℰ_O_incl r).app V (a • s)) =
      (jπ.app V a) • m0 := by
    rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]; rfl
  rw [hm]
  erw [PresheafOfModules.map_smul ℳ.val (eqToHom hpre.symm).op (jπ.app V a) m0]
  congr 1
  change H.U'.toScheme.presheaf.map (eqToHom (rfl : H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V) = _)).op
      (H.U'.ι.app (π ⁻¹ᵁ V) (π.app V a)) = _
  rw [eqToHom_refl, op_id, H.U'.toScheme.presheaf.map_id, CommRingCat.id_apply]

theorem pullHodgeSection_dia {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (H : S7HodgeSheafOData L Q) (r : Fin H.m) (g : L.G)
    {V₁ V₂ : (quotient L.σY').Opens} (hV : V₁ = V₂) (s : Γ(H.ℰ_O r, V₁)) :
    let π := projection L.σY' Q.hσ
    let σU := restrictAction L.σY' H.hU'_inv
    have hWU : (σU g⁻¹).asIso.hom ⁻¹ᵁ (H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V₂)) = H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V₁) := by
      rw [← Scheme.Hom.comp_preimage, restrictAction_hom_ι, Scheme.Hom.comp_preimage,
        ← Scheme.Hom.comp_preimage (L.σY' g⁻¹).asIso.hom π V₂, asIso_hom_projection, hV]
    (((TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj).presheaf.map (eqToHom hWU).op
        (pullHodgeSection H r V₁ (((H.ρℰ_O r (L.eDia (QuotientGroup.mk g))).asHom.app V₁) s)) :
        Γ((Scheme.Modules.pushforward (σU g⁻¹).asIso.hom).obj
          (TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj, H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V₂))) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (σU g⁻¹).asIso.hom).homEquiv _ _
        ((H.linω.tensorPow (2 * r.1 + 1)).β g)).app (H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V₂))
        (pullHodgeSection H r V₂ ((H.ℰ_O r).presheaf.map (eqToHom hV.symm).op s)) := by
  subst hV
  let π := projection L.σY' Q.hσ
  let σU := restrictAction L.σY' H.hU'_inv
  let fU : H.U'.toScheme ⟶ H.U'.toScheme := (σU g⁻¹).asIso.hom
  let jπ := hodgeOpenProj H
  let ℳ := (TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj
  let eC := hodgePushforwardCompIso H (2 * r.1 + 1)
  have hρℰ_incl : (H.ρℰ_O r (L.eDia (QuotientGroup.mk g))).asHom ≫ H.ℰ_O_incl r =
      H.ℰ_O_incl r ≫ (H.ρℳ_O (2 * r.1 + 1) g).asHom := by
    have : (H.ℳ_O (2 * r.1 + 1)).IsQuasicoherent :=
      (H.isQuasicoherent_and_isFiniteType_ℳ_O (2 * r.1 + 1)).1
    have hsymm : L.eDia.symm (L.eDia (QuotientGroup.mk g)) = QuotientGroup.mk g :=
      L.eDia.symm_apply_apply _
    change (residualQuotientSheafAction L.H₁ (H.ℳ_O (2 * r.1 + 1)) (H.ρℳ_O (2 * r.1 + 1))
        (L.eDia.symm (L.eDia (QuotientGroup.mk g)))).asHom ≫
        isotypicSheafIncl L.H₁ 1 (H.ℳ_O (2 * r.1 + 1)) ((H.ρℳ_O (2 * r.1 + 1)).comp L.H₁.subtype) = _
    rw [hsymm]
    exact residualQuotientSheafAction_comp_incl L.H₁ (H.ℳ_O (2 * r.1 + 1)) (H.ρℳ_O (2 * r.1 + 1)) g
  have hρℳ_eC : (H.ρℳ_O (2 * r.1 + 1) g).asHom ≫ eC.hom =
      eC.hom ≫ ((H.linω.tensorPow (2 * r.1 + 1)).pushforwardAction jπ (hodgeOpenProj_inv H) g).asHom := by
    change (eC.hom ≫ ((H.linω.tensorPow (2 * r.1 + 1)).pushforwardAction jπ
        (hodgeOpenProj_inv H) g).asHom ≫ eC.inv) ≫ eC.hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hcomp_eq : (H.ρℰ_O r (L.eDia (QuotientGroup.mk g))).asHom ≫ H.ℰ_O_incl r ≫ eC.hom =
      (H.ℰ_O_incl r ≫ eC.hom) ≫
        ((H.linω.tensorPow (2 * r.1 + 1)).pushforwardAction jπ (hodgeOpenProj_inv H) g).asHom := by
    rw [← Category.assoc, hρℰ_incl, Category.assoc, hρℳ_eC, ← Category.assoc]
  have happ_eq := congrArg (fun φ : H.ℰ_O r ⟶ _ ↦ φ.app V₁ s) hcomp_eq
  dsimp only [pullHodgeSection]
  have hs_id : (H.ℰ_O r).presheaf.map (eqToHom (rfl : V₁ = V₁)).op s = s :=
    ConcreteCategory.congr_hom ((H.ℰ_O r).presheaf.map_id (.op V₁)) s
  rw [hs_id]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at happ_eq
  erw [happ_eq]
  generalize hx : eC.hom.app V₁ ((H.ℰ_O_incl r).app V₁ s) = x at happ_eq ⊢
  let α := (Scheme.Modules.pullbackPushforwardAdjunction fU).homEquiv ℳ ℳ
    ((H.linω.tensorPow (2 * r.1 + 1)).β g)
  have hpre_fU : jπ ⁻¹ᵁ V₁ = fU ⁻¹ᵁ (jπ ⁻¹ᵁ V₁) := by
    rw [← Scheme.Hom.comp_preimage, hodgeOpenProj_inv H g⁻¹]
  have hpf_unfold : ((H.linω.tensorPow (2 * r.1 + 1)).pushforwardAction jπ
        (hodgeOpenProj_inv H) g).asHom.app V₁ x =
      ℳ.presheaf.map (eqToHom hpre_fU).op (α.app (jπ ⁻¹ᵁ V₁) x) := by
    change ((Scheme.Modules.pushforward jπ).map α ≫
        (Scheme.Modules.pushforwardComp fU jπ).hom.app ℳ ≫
        (Scheme.Modules.pushforwardCongr (hodgeOpenProj_inv H g⁻¹)).hom.app ℳ).app V₁ x = _
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  erw [hpf_unfold]
  have hpre : jπ ⁻¹ᵁ V₁ = H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V₁) := Scheme.Hom.comp_preimage H.U'.ι π V₁
  have hWU' : fU ⁻¹ᵁ (H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V₁)) = H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V₁) := by
    rw [← Scheme.Hom.comp_preimage, restrictAction_hom_ι, Scheme.Hom.comp_preimage,
      ← Scheme.Hom.comp_preimage (L.σY' g⁻¹).asIso.hom π V₁, asIso_hom_projection]
  have hmap3 : ∀ (y : Γ(ℳ, fU ⁻¹ᵁ (jπ ⁻¹ᵁ V₁))),
      ℳ.presheaf.map (eqToHom hWU').op
        (ℳ.presheaf.map (eqToHom hpre.symm).op (ℳ.presheaf.map (eqToHom hpre_fU).op y)) =
      ℳ.presheaf.map ((TopologicalSpace.Opens.map fU.base).map (eqToHom hpre.symm)).op y := by
    intro y
    rw [← ConcreteCategory.comp_apply, ← ℳ.presheaf.map_comp, ← op_comp,
      ← ConcreteCategory.comp_apply, ← ℳ.presheaf.map_comp, ← op_comp]
    congr 2
  have hnat' : α.app (H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V₁)) (ℳ.presheaf.map (eqToHom hpre.symm).op x) =
      (((Scheme.Modules.pushforward fU).obj ℳ).presheaf.map (eqToHom hpre.symm).op)
        (α.app (jπ ⁻¹ᵁ V₁) x) :=
    ConcreteCategory.congr_hom (α.val.naturality (eqToHom hpre.symm).op) x
  exact (hmap3 (α.app (jπ ⁻¹ᵁ V₁) x)).trans hnat'.symm

lemma pullCuspSection_zero
    {L : S7LevelCoverInput p F 𝔫} {Q_m : S7QuotientProjModel L} (H_m : S7HodgeSheafOData L Q_m)
    {T : Type} [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsLocalRing T]
    {z : L.Y'} {W : L.Y'.Opens} (hzW : z ∈ W)
    {I_aug : Ideal T} (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z))
      (L.Y'.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ H_m.U'.toScheme)
    (hι_z : ι_z ≫ H_m.U'.ι =
      (formalPuncturedCusp T I_aug).ι ≫ Spec.map (CommRingCat.ofHom (e.toRingHom.comp
        (algebraMap (L.Y'.presheaf.stalk z) _))) ≫ L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H_m.ω ≅ InvertibleSheaf.trivial _) (k : ℕ) :
    pullCuspSection H_m hzW e ι_z hι_z triv_z k 0 = 0 := by
  dsimp only [pullCuspSection]
  have h1 : (((Scheme.Modules.pullbackPushforwardAdjunction ι_z).unit.app _).app _) (0 :
      Γ((TauCeti.tensorPow H_m.ω k).obj, H_m.U'.ι ⁻¹ᵁ W)) = 0 := map_zero _
  erw [h1, map_zero, map_zero]; rfl

lemma pullCuspSection_add
    {L : S7LevelCoverInput p F 𝔫} {Q_m : S7QuotientProjModel L} (H_m : S7HodgeSheafOData L Q_m)
    {T : Type} [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsLocalRing T]
    {z : L.Y'} {W : L.Y'.Opens} (hzW : z ∈ W)
    {I_aug : Ideal T} (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z))
      (L.Y'.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ H_m.U'.toScheme)
    (hι_z : ι_z ≫ H_m.U'.ι =
      (formalPuncturedCusp T I_aug).ι ≫ Spec.map (CommRingCat.ofHom (e.toRingHom.comp
        (algebraMap (L.Y'.presheaf.stalk z) _))) ≫ L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H_m.ω ≅ InvertibleSheaf.trivial _) (k : ℕ)
    (s₁ s₂ : Γ((TauCeti.tensorPow H_m.ω k).obj, H_m.U'.ι ⁻¹ᵁ W)) :
    pullCuspSection H_m hzW e ι_z hι_z triv_z k (s₁ + s₂) =
      pullCuspSection H_m hzW e ι_z hι_z triv_z k s₁ +
        pullCuspSection H_m hzW e ι_z hι_z triv_z k s₂ := by
  dsimp only [pullCuspSection]
  have h1 : (((Scheme.Modules.pullbackPushforwardAdjunction ι_z).unit.app
        (TauCeti.tensorPow H_m.ω k).obj).app (H_m.U'.ι ⁻¹ᵁ W)) (s₁ + s₂) =
      (((Scheme.Modules.pullbackPushforwardAdjunction ι_z).unit.app
        (TauCeti.tensorPow H_m.ω k).obj).app (H_m.U'.ι ⁻¹ᵁ W)) s₁ +
        (((Scheme.Modules.pullbackPushforwardAdjunction ι_z).unit.app
          (TauCeti.tensorPow H_m.ω k).obj).app (H_m.U'.ι ⁻¹ᵁ W)) s₂ :=
    map_add _ s₁ s₂
  erw [h1, map_add, map_add]; rfl

end AbstractPullHodge

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
