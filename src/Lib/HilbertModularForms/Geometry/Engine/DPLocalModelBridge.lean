module

public import Lib.HilbertModularForms.Geometry.DelignePappas.HodgeDeformation
public import Lib.HilbertModularForms.Geometry.DelignePappas.SpecialFiberNormal
import Lib.HilbertModularForms.Geometry.DelignePappas.DPLocalModelTotalNormal
import Lib.HilbertModularForms.Geometry.DelignePappas.FlatLCI
import Lib.HilbertModularForms.Geometry.DelignePappas.SeparableSmooth
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.CohenMacaulay

/-!
# Deligne–Pappas Local-Model Bridge over Finite Étale `ℤ_[p]`-DVRs (`p = 2` & `p ∣ d_F` Safe)

Transfers flatness, Cohen–Macaulayness, total-space normality, special-fiber normality,
geometric unibranching, and codimension-`≥ 2` smoothness from `DPLocalModel F p` along finite étale
base changes `Spec O ⟶ Spec ℤ_[p]` (such as `O = ℤ_[p][ζ_m]` for `p ∤ m`) to any RM moduli open
admitting a `LocalModelDiagram`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.DelignePappas

namespace Lib.HilbertModularForms.Geometry.Engine

theorem isNormalScheme_dpLocalModel_baseChange_etale (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [Algebra ℤ_[p] O]
    [Etale (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] O)))] :
    let f : Spec (.of O) ⟶ Spec (.of ℤ_[p]) := Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] O))
    IsNormalScheme (pullback (DPLocalModelToSpec F p) f) ∧
      (pullback (DPLocalModelToSpec F p) f).IsCohenMacaulay ∧
      Flat (pullback.snd (DPLocalModelToSpec F p) f) := by
  intro f
  have hnorm : IsNormalScheme (DPLocalModel F p) := isNormalScheme_DPLocalModel_aux F p
  have hcm : (DPLocalModel F p).IsCohenMacaulay := isCohenMacaulay_DPLocalModel F p
  have hflat : Flat (DPLocalModelToSpec F p) := flat_DPLocalModel F p
  have het : Etale (pullback.fst (DPLocalModelToSpec F p) f) := inferInstance
  have hsm : Smooth (pullback.fst (DPLocalModelToSpec F p) f) := inferInstance
  refine ⟨isNormalScheme_iff_forall_stalk.mpr fun x ↦ ?_,
    Scheme.IsCohenMacaulay.of_smooth (pullback.fst (DPLocalModelToSpec F p) f),
    inferInstance⟩
  exact ((pullback.fst (DPLocalModelToSpec F p) f).isDomain_and_isIntegrallyClosed_stalk_iff_of_etale
    x).mp ⟨inferInstance, inferInstance⟩

theorem isNormalScheme_dpSpecialFiber_baseChange_etale (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra (ZMod p) k]
    [Etale (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k)))] :
    let f : Spec (.of k) ⟶ Spec (.of (ZMod p)) :=
      Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k))
    IsNormalScheme (pullback (DPLocalModelSpecialFiberToSpec F p) f) ∧
      (pullback (DPLocalModelSpecialFiberToSpec F p) f).IsCohenMacaulay ∧
      AlgebraicGeometry.IsGeometricallyUnibranch
        (pullback (DPLocalModelSpecialFiberToSpec F p) f) := by
  intro f
  have hnorm : IsNormalScheme (DPLocalModelSpecialFiber F p) :=
    isNormalScheme_DPLocalModelSpecialFiber F p
  have hcm : (DPLocalModelSpecialFiber F p).IsCohenMacaulay :=
    isCohenMacaulay_DPLocalModelSpecialFiber F p
  have het : Etale (pullback.fst (DPLocalModelSpecialFiberToSpec F p) f) := inferInstance
  have hsm : Smooth (pullback.fst (DPLocalModelSpecialFiberToSpec F p) f) := inferInstance
  have hnormPb : IsNormalScheme (pullback (DPLocalModelSpecialFiberToSpec F p) f) :=
    isNormalScheme_iff_forall_stalk.mpr fun x ↦
      ((pullback.fst (DPLocalModelSpecialFiberToSpec F p)
        f).isDomain_and_isIntegrallyClosed_stalk_iff_of_etale x).mp
        ⟨inferInstance, inferInstance⟩
  exact ⟨hnormPb,
    Scheme.IsCohenMacaulay.of_smooth (pullback.fst (DPLocalModelSpecialFiberToSpec F p) f),
    AlgebraicGeometry.IsGeometricallyUnibranch.of_isNormalScheme _⟩

theorem flat_cohenMacaulay_normal_of_dpLocalModelDiagram (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [Algebra ℤ_[p] O]
    [Etale (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] O)))]
    {M : Scheme.{0}} [IsLocallyNoetherian M]
    (D : LocalModelDiagram M
      (pullback (DPLocalModelToSpec F p) (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] O))))
      (Spec (.of O)))
    (hL : D.localModelToBase =
      pullback.snd (DPLocalModelToSpec F p) (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] O)))) :
    Flat D.toBase ∧ M.IsCohenMacaulay ∧ IsNormalScheme M := by
  obtain ⟨hnorm, hcm, hflat⟩ := isNormalScheme_dpLocalModel_baseChange_etale F p (O := O)
  have hflatL : Flat D.localModelToBase := hL ▸ hflat
  have : IsLocallyNoetherian
      (pullback (DPLocalModelToSpec F p) (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] O)))) :=
    hcm.toIsLocallyNoetherian
  exact ⟨flat_toBase_of_flat_localModel D, isCohenMacaulay_of_localModel D,
    isNormalScheme_of_localModel D⟩

theorem specialFiber_normal_unibranch_of_dpLocalModelDiagram (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra (ZMod p) k]
    [Etale (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k)))]
    {M : Scheme.{0}} [IsLocallyNoetherian M]
    (D : LocalModelDiagram M
      (pullback (DPLocalModelSpecialFiberToSpec F p)
        (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k))))
      (Spec (.of k))) :
    M.IsCohenMacaulay ∧ IsNormalScheme M ∧ AlgebraicGeometry.IsGeometricallyUnibranch M := by
  obtain ⟨hnorm, hcm, _⟩ := isNormalScheme_dpSpecialFiber_baseChange_etale F p (k := k)
  have : IsLocallyNoetherian
      (pullback (DPLocalModelSpecialFiberToSpec F p)
        (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k)))) :=
    hcm.toIsLocallyNoetherian
  exact ⟨isCohenMacaulay_of_localModel D, isNormalScheme_of_localModel D,
    isGeometricallyUnibranch_of_localModel D⟩

theorem isIntegral_of_connected_isNormalScheme {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormalScheme X] [ConnectedSpace X] :
    IsIntegral X :=
  have := irreducibleSpace_of_connected_of_isDomain_stalk X fun _ ↦ inferInstance
  have := IsNormalScheme.isReduced X
  isIntegral_of_irreducibleSpace_of_isReduced X

theorem specialFiber_irreducible_of_connected_dpLocalModel (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra (ZMod p) k]
    [Etale (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k)))]
    {M : Scheme.{0}} [IsLocallyNoetherian M] [ConnectedSpace M]
    (D : LocalModelDiagram M
      (pullback (DPLocalModelSpecialFiberToSpec F p)
        (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k))))
      (Spec (.of k))) :
    IrreducibleSpace M ∧ IsIntegral M := by
  have hnorm : IsNormalScheme M := (specialFiber_normal_unibranch_of_dpLocalModelDiagram F p D).2.1
  have hint : IsIntegral M := isIntegral_of_connected_isNormalScheme
  exact ⟨inferInstance, hint⟩

theorem two_le_coheight_notMem_smoothLocus_of_dpSpecialFiber (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] {x : DPLocalModelSpecialFiber F p}
    (hx : x ∉ dpSpecialFiberSmoothLocus F p) :
    2 ≤ Order.coheight x :=
  two_le_coheight_of_notMem_smoothLocus_specialFiber F p x hx

end Lib.HilbertModularForms.Geometry.Engine
