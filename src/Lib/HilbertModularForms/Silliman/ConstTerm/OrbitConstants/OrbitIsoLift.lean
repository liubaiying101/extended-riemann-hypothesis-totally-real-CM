module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.OrbitKerIdeal
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AdelicCoords
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.MoebiusExpPair
import Lib.HilbertModularForms.Silliman.ConstTerm.RMAlgebraicityAux
import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberAutOrbit
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Orbit `σ`-Conjugate Fiber Isomorphism `ψ_j : A_j ≅ A_j^σ` (`Constants/OrbitIsoLift`)

Constructs `exists_orbit_moebius_sigma_iso`: for each orbit factor `j = (g, q)`, lifts the
relative Möbius isogeny `φ_j : A₁ ⟶ A_j` along `specMap σ`, proves `ker(φ_j) = ker(φ_{j, σ})` via
`exists_ker_ideal_of_orbit_moebius`, and produces the additive isomorphism `ψ_j : A_j ≅ A_j^σ`
with `(hbc₁.pullSection x ≫ φ_j) ≫ ψ_j.hom = hbc_j.pullSection (x ≫ φ_j)` and the exact
`(4 * q * M_ker ^ 2)` Picard identity.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Limits MonoidalCategory NumberField Over TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.LineBundle New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section OrbitIsoLift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Constructs the additive isomorphism `ψ_j : A_j ≅ A_j^σ` for each orbit factor `j`, with
explicit uniformization map `φ_j`, compatibility with `hbc₁.pullSection`, and the `4 * q * M_ker^2`
Picard relation. -/
theorem exists_orbit_moebius_sigma_iso (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j₀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (τ₀ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ)
    (hx : specMap σ.toRingHom ≫ (M.X (orbitClass 𝔫 c₀ j₀.2)).ηU
        (orbitElem M 𝔫 c₀ j₀.1 j₀.2 • τ₀) =
      (M.X (orbitClass 𝔫 c₀ j₀.2)).ηU (orbitElem M 𝔫 c₀ j₀.1 j₀.2 • τ₀)) :
    let c₁ := orbitClass 𝔫 c₀ j₀.2
    let c_q := orbitClass 𝔫 c₀ j.2
    let τ₁ := orbitElem M 𝔫 c₀ j₀.1 j₀.2 • τ₀
    let τ_j := orbitElem M 𝔫 c₀ j.1 j.2 • τ₀
    let γ' := orbitElem M 𝔫 c₀ j.1 j.2 * (orbitElem M 𝔫 c₀ j₀.1 j₀.2)⁻¹
    ∃ (s₁ M_ker q : ℕ) (u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (s' : 𝔸ᶠ[𝓞 F, F]ˣ)
      (φ : (M.X c₁).fiber ((M.X c₁).ηU τ₁) ⟶ (M.X c_q).fiber ((M.X c_q).ηU τ_j))
      (φ_dual : (M.X c_q).fiber ((M.X c_q).ηU τ_j) ⟶ (M.X c₁).fiber ((M.X c₁).ηU τ₁))
      (ψ : (M.X c_q).fiber ((M.X c_q).ηU τ_j) ≅
        (M.X c_q).fiber (specMap σ.toRingHom ≫ (M.X c_q).ηU τ_j)),
      s₁ ≠ 0 ∧ M_ker ≠ 0 ∧ q ≠ 0 ∧ u' ∈ K1 𝔫 ∧
      diagEmb γ' * componentRep P c₁ = componentRep P c_q * u' * (scalarGL s')⁻¹ ∧
      (∀ v ∈ polarizationLattice (P.t c₁ : FractionalIdeal (𝓞 F)⁰ F),
        (s₁ : F) • (v ᵥ* ((γ'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) ∈
          polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F)) ∧
      IsAdditive φ ∧ IsAdditive φ_dual ∧ IsAdditive ψ.hom ∧
      (∀ z : RMComplexSpace F,
        ((M.X c₁).u τ₁).expMap z ≫ φ = ((M.X c_q).u τ_j).expMap (rmMoebiusMap (s₁ : F) γ' τ₁ z)) ∧
      φ ≫ φ_dual = M_ker • 𝟙 ((M.X c₁).fiber ((M.X c₁).ηU τ₁)) ∧
      φ_dual ≫ φ = M_ker • 𝟙 ((M.X c_q).fiber ((M.X c_q).ηU τ_j)) ∧
      (∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (M.X c₁).fiber ((M.X c₁).ηU τ₁),
        ((rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c₁) hx).pullSection x ≫ φ) ≫ ψ.hom =
          (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c_q)
            (rfl : specMap σ.toRingHom ≫ (M.X c_q).ηU τ_j = specMap σ.toRingHom ≫ (M.X c_q).ηU τ_j)).pullSection
            (x ≫ φ)) ∧
      (4 * q * M_ker ^ 2) •
          (((M.X c_q).fiberBundle (specMap σ.toRingHom ≫ (M.X c_q).ηU τ_j)).pull ψ.hom.left).picClass =
        (4 * q * M_ker ^ 2) • ((M.X c_q).fiberBundle ((M.X c_q).ηU τ_j)).picClass := by
  intro c₁ c_q τ₁ τ_j γ'
  have hγ' : γ' ∈ GL2Plus F :=
    (GL2Plus F).mul_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2)
      ((GL2Plus F).inv_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ j₀.1 j₀.2))
  have hτ_eq : γ' • τ₁ = τ_j := by
    dsimp only [γ', τ₁, τ_j]
    rw [← gl2_mul_smul, mul_assoc, inv_mul_cancel, mul_one]
  suffices hmain : ∀ τ₂ : HilbertHalfSpace F, γ' • τ₁ = τ₂ →
      ∃ (s₁ M_ker q : ℕ) (u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (s' : 𝔸ᶠ[𝓞 F, F]ˣ)
        (φ : (M.X c₁).fiber ((M.X c₁).ηU τ₁) ⟶ (M.X c_q).fiber ((M.X c_q).ηU τ₂))
        (φ_dual : (M.X c_q).fiber ((M.X c_q).ηU τ₂) ⟶ (M.X c₁).fiber ((M.X c₁).ηU τ₁))
        (ψ : (M.X c_q).fiber ((M.X c_q).ηU τ₂) ≅
          (M.X c_q).fiber (specMap σ.toRingHom ≫ (M.X c_q).ηU τ₂)),
        s₁ ≠ 0 ∧ M_ker ≠ 0 ∧ q ≠ 0 ∧ u' ∈ K1 𝔫 ∧
        diagEmb γ' * componentRep P c₁ = componentRep P c_q * u' * (scalarGL s')⁻¹ ∧
        (∀ v ∈ polarizationLattice (P.t c₁ : FractionalIdeal (𝓞 F)⁰ F),
          (s₁ : F) • (v ᵥ* ((γ'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) ∈
            polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F)) ∧
        IsAdditive φ ∧ IsAdditive φ_dual ∧ IsAdditive ψ.hom ∧
        (∀ z : RMComplexSpace F,
          ((M.X c₁).u τ₁).expMap z ≫ φ = ((M.X c_q).u τ₂).expMap (rmMoebiusMap (s₁ : F) γ' τ₁ z)) ∧
        φ ≫ φ_dual = M_ker • 𝟙 ((M.X c₁).fiber ((M.X c₁).ηU τ₁)) ∧
        φ_dual ≫ φ = M_ker • 𝟙 ((M.X c_q).fiber ((M.X c_q).ηU τ₂)) ∧
        (∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (M.X c₁).fiber ((M.X c₁).ηU τ₁),
          ((rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c₁) hx).pullSection x ≫ φ) ≫ ψ.hom =
            (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c_q)
              (rfl : specMap σ.toRingHom ≫ (M.X c_q).ηU τ₂ = specMap σ.toRingHom ≫ (M.X c_q).ηU τ₂)).pullSection
              (x ≫ φ)) ∧
        (4 * q * M_ker ^ 2) •
            (((M.X c_q).fiberBundle (specMap σ.toRingHom ≫ (M.X c_q).ηU τ₂)).pull ψ.hom.left).picClass =
          (4 * q * M_ker ^ 2) • ((M.X c_q).fiberBundle ((M.X c_q).ηU τ₂)).picClass from
    hmain τ_j hτ_eq
  rintro _ rfl
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  obtain ⟨u', s', hu', hdecomp⟩ := orbitElem_rel_adelic_decomp M 𝔫 c₀ j₀ j
  obtain ⟨φ₀, φd₀, s₁, M_ker, q, a, hs₁, hM_ker, hq, hs₁_lat, hφ₀_add, hφd₀_add, hφ₀_lin, hφd₀_lin,
      hφ₀_exp, h_l₀, h_r₀, h_pic₀⟩ :=
    exists_rm_moebius_isogeny_pair_exp (hr3₁ := M.hr3 c₁) (M.hpad c₁) (hr3₂ := M.hr3 c_q)
      (M.hpad c_q) (M.isUnit_card_base c₁) (M.isUnit_card_base c_q) (M.X c₁) (M.X c_q) hγ' τ₁
  have hs₁_lat' : ∀ v ∈ polarizationLattice (P.t c₁ : FractionalIdeal (𝓞 F)⁰ F),
      (s₁ : F) • (v ᵥ* ((γ'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) ∈
        polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F) := fun v hv ↦ by
    rw [Matrix.coe_units_inv]; exact hs₁_lat v hv
  let X₁ := M.X c₁; let X₂ := M.X c_q
  let A₁ := X₁.fiber (X₁.ηU τ₁); let A₂ := X₂.fiber (X₂.ηU (γ' • τ₁))
  let A₂σ := X₂.fiber (specMap σ.toRingHom ≫ X₂.ηU (γ' • τ₁))
  let : IsAdditive φ₀ := hφ₀_add
  let : IsLinear (R := 𝓞 F) φ₀ := ⟨fun d ↦ by rw [hφ₀_lin d, ModuleObj.comp_smul, Category.comp_id]⟩
  let : IsLinear (R := 𝓞 F) φd₀ := ⟨fun d ↦ by rw [hφd₀_lin d, ModuleObj.comp_smul, Category.comp_id]⟩
  let p₁ := X₁.fiberMap hx
  let p₂ := X₂.fiberMap (rfl : specMap σ.toRingHom ≫ X₂.ηU (γ' • τ₁) = specMap σ.toRingHom ≫ X₂.ηU (γ' • τ₁))
  have h1 := rmConcreteFamily_fiberMap_isGroupBaseChange X₁ hx
  have h2 := rmConcreteFamily_fiberMap_isGroupBaseChange X₂
    (rfl : specMap σ.toRingHom ≫ X₂.ηU (γ' • τ₁) = specMap σ.toRingHom ≫ X₂.ηU (γ' • τ₁))
  let φ_σ : A₁ ⟶ A₂σ :=
    Over.homMk (h2.isPullback.lift (p₁.left ≫ φ₀.left) A₁.hom (by rw [Category.assoc, φ₀.w, p₁.w]; rfl))
      (h2.isPullback.lift_snd _ _ _)
  have hφ_σ_p : (Over.map (specMap σ.toRingHom)).map φ_σ ≫ p₂ = p₁ ≫ φ₀ :=
    OverMorphism.ext (h2.isPullback.lift_fst _ _ _)
  have hφ_σ_p_left : φ_σ.left ≫ p₂.left = p₁.left ≫ φ₀.left := congrArg CommaMorphism.left hφ_σ_p
  let φ_dual_σ : A₂σ ⟶ A₁ :=
    Over.homMk (h1.isPullback.lift (p₂.left ≫ φd₀.left) A₂σ.hom (by rw [Category.assoc, φd₀.w, p₂.w]; rfl))
      (h1.isPullback.lift_snd _ _ _)
  have hφd_σ_p : (Over.map (specMap σ.toRingHom)).map φ_dual_σ ≫ p₁ = p₂ ≫ φd₀ :=
    OverMorphism.ext (h1.isPullback.lift_fst _ _ _)
  have hφ_σ_add : IsAdditive φ_σ := isAdditive_of_universal <| h2.pointEquiv.injective <| by
    have h_ev (w : A₁ ⊗ A₁ ⟶ A₁) : h2.pointEquiv (w ≫ φ_σ) = h1.pointEquiv w ≫ φ₀ := by
      rw [IsGroupBaseChange.pointEquiv_apply, IsGroupBaseChange.pointEquiv_apply,
        CategoryTheory.Functor.map_comp, Category.assoc, hφ_σ_p, Category.assoc]
    rw [h_ev, h2.pointEquiv.map_add, h_ev, h_ev, h1.pointEquiv.map_add, add_comp]
  have h_lσ : φ_σ ≫ φ_dual_σ = M_ker • 𝟙 A₁ := h1.pointEquiv.injective <| by
    rw [IsGroupBaseChange.pointEquiv_apply, CategoryTheory.Functor.map_comp, Category.assoc,
      hφd_σ_p, ← Category.assoc, hφ_σ_p, Category.assoc, h_l₀, map_nsmul,
      IsGroupBaseChange.pointEquiv_apply, CategoryTheory.Functor.map_id, Category.id_comp,
      comp_nsmul, Category.comp_id]
  have h_rσ : φ_dual_σ ≫ φ_σ = M_ker • 𝟙 A₂σ := h2.pointEquiv.injective <| by
    rw [IsGroupBaseChange.pointEquiv_apply, CategoryTheory.Functor.map_comp, Category.assoc,
      hφ_σ_p, ← Category.assoc, hφd_σ_p, Category.assoc, h_r₀, map_nsmul,
      IsGroupBaseChange.pointEquiv_apply, CategoryTheory.Functor.map_id, Category.id_comp,
      comp_nsmul, Category.comp_id]
  have hφ_σ_act (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A₁) :
      h1.pullSection x ≫ φ_σ = h2.pullSection (x ≫ φ₀) := by
    apply OverMorphism.ext
    refine h2.isPullback.hom_ext ?_ ((Over.w _).trans (Over.w _).symm)
    change ((h1.pullSection x).left ≫ φ_σ.left) ≫ p₂.left = (h2.pullSection (x ≫ φ₀)).left ≫ p₂.left
    rw [Category.assoc, hφ_σ_p_left, ← Category.assoc,
      h1.pullSection_comp x, Category.assoc, h2.pullSection_comp (x ≫ φ₀)]; rfl
  obtain ⟨𝔞_j, hker_ideal⟩ :=
    exists_ker_ideal_of_orbit_moebius M 𝔫 c₁ c_q hγ' hu' hdecomp τ₁ hs₁ hM_ker hs₁_lat' φ₀ φd₀ hφd₀_add
      hφ₀_exp h_l₀
  have hx_inv : specMap σ.symm.toRingHom ≫ X₁.ηU τ₁ = X₁.ηU τ₁ := by
    have h1' := congrArg (fun f ↦ specMap σ.symm.toRingHom ≫ f) hx
    rw [← Category.assoc, show specMap σ.symm.toRingHom ≫ specMap σ.toRingHom = 𝟙 _ by
      rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      convert Spec.map_id (CommRingCat.of ℂ)
      apply CommRingCat.hom_ext; ext z; exact σ.symm_apply_apply z, Category.id_comp] at h1'
    exact h1'.symm
  have h1_inv := rmConcreteFamily_fiberMap_isGroupBaseChange X₁ hx_inv
  have h1_bij : Function.Bijective h1.pullSection := by
    have hcomp (σa σb : ℂ ≃+* ℂ) (ha : specMap σa.toRingHom ≫ X₁.ηU τ₁ = X₁.ηU τ₁)
        (hb : specMap σb.toRingHom ≫ X₁.ηU τ₁ = X₁.ηU τ₁) (hab : ∀ z, σa (σb z) = z)
        (pt : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A₁) :
        (rmConcreteFamily_fiberMap_isGroupBaseChange X₁ ha).pullSection
          ((rmConcreteFamily_fiberMap_isGroupBaseChange X₁ hb).pullSection pt) = pt := by
      apply (isGroupBaseChange_counit (O := 𝓞 F) (A := X₁.A_U) (X₁.ηU τ₁)).pointEquiv.injective
      apply OverMorphism.ext
      have hf (σ' : ℂ ≃+* ℂ) (hx' : specMap σ'.toRingHom ≫ X₁.ηU τ₁ = X₁.ηU τ₁) (q : 𝟙_ _ ⟶ A₁) :
          ((rmConcreteFamily_fiberMap_isGroupBaseChange X₁ hx').pullSection q).left ≫
            (X₁.toFamily (X₁.ηU τ₁)).left = specMap σ'.toRingHom ≫ q.left ≫ (X₁.toFamily (X₁.ηU τ₁)).left := by
        have hfm : (X₁.fiberMap hx').left ≫ (X₁.toFamily (X₁.ηU τ₁)).left = (X₁.toFamily (X₁.ηU τ₁)).left :=
          (isGroupBaseChange_counit (O := 𝓞 F) (A := X₁.A_U) (X₁.ηU τ₁)).isPullback.lift_fst _ _ _
        conv_lhs => rw [← hfm]
        rw [← Category.assoc, (rmConcreteFamily_fiberMap_isGroupBaseChange X₁ hx').pullSection_comp q,
          Category.assoc]
      change ((rmConcreteFamily_fiberMap_isGroupBaseChange X₁ ha).pullSection
          ((rmConcreteFamily_fiberMap_isGroupBaseChange X₁ hb).pullSection pt)).left ≫
          (X₁.toFamily (X₁.ηU τ₁)).left = pt.left ≫ (X₁.toFamily (X₁.ηU τ₁)).left
      rw [hf σa ha, hf σb hb, ← Category.assoc,
        show specMap σa.toRingHom ≫ specMap σb.toRingHom = 𝟙 _ by
          rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          convert Spec.map_id (CommRingCat.of ℂ)
          apply CommRingCat.hom_ext; ext z; exact hab z, Category.id_comp]
    exact Function.bijective_iff_has_inverse.mpr ⟨h1_inv.pullSection,
      hcomp σ.symm σ hx_inv hx σ.symm_apply_apply, hcomp σ σ.symm hx hx_inv σ.apply_symm_apply⟩
  have h2_inj : Function.Injective h2.pullSection := fun y₁ y₂ hy ↦ by
    have hcomp : specMap σ.toRingHom ≫ y₁.left = specMap σ.toRingHom ≫ y₂.left := by
      rw [← h2.pullSection_comp y₁, ← h2.pullSection_comp y₂, hy]
    have hcancel := congrArg (fun f ↦ specMap σ.symm.toRingHom ≫ f) hcomp
    rw [← Category.assoc, ← Category.assoc, show specMap σ.symm.toRingHom ≫ specMap σ.toRingHom = 𝟙 _ by
      rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      convert Spec.map_id (CommRingCat.of ℂ)
      apply CommRingCat.hom_ext; ext z; exact σ.symm_apply_apply z, Category.id_comp, Category.id_comp] at hcancel
    exact OverMorphism.ext hcancel
  have hker_eq (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A₁) : x ≫ φ₀ = 0 ↔ x ≫ φ_σ = 0 := by
    obtain ⟨x', rfl⟩ := h1_bij.2 x
    rw [hφ_σ_act x', show (0 : 𝟙_ _ ⟶ A₂σ) = h2.pullSection 0 from (map_zero _).symm,
      h2_inj.eq_iff, hker_ideal, hker_ideal]
    refine ⟨fun h α hα ↦ h1_bij.1 (by rw [map_smul, map_zero]; exact h α hα),
      fun h α hα ↦ by rw [← map_smul, h α hα, map_zero]⟩
  have hM_et : Etale (M_ker • 𝟙 A₁).left := rm_etale_nsmul_complex X₁ τ₁ hM_ker
  have hM_isog : IsIsogeny (M_ker • 𝟙 A₁) := rmConcreteFamily_isIsogeny_nsmul X₁ (X₁.ηU τ₁) hM_ker
  have hM_lqf : LocallyQuasiFinite (M_ker • 𝟙 A₁).left := inferInstance
  let : IsAdditive φ_σ := hφ_σ_add
  obtain ⟨ψ, hψ_add, hψ_comm⟩ :=
    exists_iso_of_same_kernel_points φ₀ φd₀ φ_σ φ_dual_σ hM_ker hM_et hM_lqf h_l₀ h_r₀ h_lσ h_rσ hker_eq
  have h_N1_pic : (X₁.fiberBundle (X₁.ηU τ₁)).picClass.pull p₁.left =
      (X₁.fiberBundle (X₁.ηU τ₁)).picClass := by
    rw [Pic.pull_picClass, RMConcreteFamily.fiberBundle, ← LineBundle.pull_comp]
    exact congrArg (fun f ↦ (X₁.N_U.pull f).picClass)
      ((isGroupBaseChange_counit (O := 𝓞 F) (A := X₁.A_U) (X₁.ηU τ₁)).isPullback.lift_fst _ _ _)
  have h_N2_pic : (X₂.fiberBundle (X₂.ηU (γ' • τ₁))).picClass.pull p₂.left =
      (X₂.fiberBundle (specMap σ.toRingHom ≫ X₂.ηU (γ' • τ₁))).picClass := by
    rw [Pic.pull_picClass, RMConcreteFamily.fiberBundle, ← LineBundle.pull_comp]
    exact congrArg (fun f ↦ (X₂.N_U.pull f).picClass)
      ((isGroupBaseChange_counit (O := 𝓞 F) (A := X₂.A_U) (X₂.ηU (γ' • τ₁))).isPullback.lift_fst _ _ _)
  have h_pic_σ : (4 * q) • (X₂.fiberBundle (specMap σ.toRingHom ≫ X₂.ηU (γ' • τ₁))).picClass.pull φ_σ.left +
      2 • (X₁.fiberBundle (X₁.ηU τ₁)).picClass.pull (a • 𝟙 A₁).left +
      2 • (X₁.fiberBundle (X₁.ηU τ₁)).picClass =
    2 • (X₁.fiberBundle (X₁.ηU τ₁)).picClass.pull ((a + 1) • 𝟙 A₁).left := by
    have hp := congrArg (Pic.pull p₁.left) h_pic₀
    simp only [map_add, map_nsmul, ← Pic.pull_comp] at hp
    have hsmul (d : 𝓞 F) : p₁.left ≫ (d • 𝟙 A₁).left = (d • 𝟙 A₁).left ≫ p₁.left :=
      (h1.smul_id_comp d).symm
    rw [← hφ_σ_p_left, Pic.pull_comp, h_N2_pic,
      hsmul a, Pic.pull_comp, hsmul (a + 1), Pic.pull_comp, h_N1_pic] at hp
    exact hp
  have h_eq4 : (4 * q) • ((X₂.fiberBundle (specMap σ.toRingHom ≫ X₂.ηU (γ' • τ₁))).pull ψ.hom.left).picClass.pull φ₀.left =
      (4 * q) • (X₂.fiberBundle (X₂.ηU (γ' • τ₁))).picClass.pull φ₀.left := by
    have h1' := add_right_cancel (add_right_cancel (h_pic_σ.trans h_pic₀.symm))
    rwa [← hψ_comm, Over.comp_left, Pic.pull_comp, Pic.pull_picClass] at h1'
  have h_pull_d := congrArg (Pic.pull φd₀.left) h_eq4
  simp only [map_nsmul, ← Pic.pull_comp] at h_pull_d
  have h_rhs : φd₀.left ≫ φ₀.left = (M_ker • 𝟙 A₂).left := by rw [← Over.comp_left, h_r₀]
  rw [h_rhs] at h_pull_d
  have h_par0 : (X₂.fiberBundle (X₂.ηU (γ' • τ₁))).picClass.ParallelogramLaw := fun _ u v ↦ by
    have h_gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X₂.A_U) (X₂.ηU (γ' • τ₁))
    simpa only [RMConcreteFamily.fiberBundle, h_gbc.atPoint_picClass_pull, map_add, map_sub,
      map_zero] using X₂.parallelogram (h_gbc.pointEquiv u) (h_gbc.pointEquiv v)
  have h_par1 : ((X₂.fiberBundle (specMap σ.toRingHom ≫ X₂.ηU (γ' • τ₁))).pull ψ.hom.left).picClass.ParallelogramLaw := by
    let : IsAdditive ψ.hom := hψ_add
    have h_gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X₂.A_U) (specMap σ.toRingHom ≫ X₂.ηU (γ' • τ₁))
    intro T u v
    have h_py : (X₂.fiberBundle (specMap σ.toRingHom ≫ X₂.ηU (γ' • τ₁))).picClass.ParallelogramLaw := fun _ x y ↦ by
      simpa only [RMConcreteFamily.fiberBundle, h_gbc.atPoint_picClass_pull, map_add, map_sub,
        map_zero] using X₂.parallelogram (h_gbc.pointEquiv x) (h_gbc.pointEquiv y)
    have h_at (w : T ⟶ A₂) :
        ((X₂.fiberBundle (specMap σ.toRingHom ≫ X₂.ηU (γ' • τ₁))).pull ψ.hom.left).picClass.atPoint w =
          (X₂.fiberBundle (specMap σ.toRingHom ≫ X₂.ηU (γ' • τ₁))).picClass.atPoint (w ≫ ψ.hom) := by
      simp only [Pic.atPoint, ← Pic.pull_picClass, Pic.pull_comp, Over.comp_left]
    simpa only [h_at, add_comp, AddGrpObj.sub_comp, AddMonObj.zero_comp] using h_py (u ≫ ψ.hom) (v ≫ ψ.hom)
  rw [pull_nsmul_eq_sq_smul h_par1 M_ker, pull_nsmul_eq_sq_smul h_par0 M_ker,
    ← mul_nsmul, ← mul_nsmul] at h_pull_d
  refine ⟨s₁, M_ker, q, u', s', φ₀, φd₀, ψ, hs₁, hM_ker, hq, hu', hdecomp, hs₁_lat', hφ₀_add,
    hφd₀_add, hψ_add, hφ₀_exp, h_l₀, h_r₀, fun x ↦ ?_, by rwa [mul_comm (M_ker ^ 2)] at h_pull_d⟩
  rw [Category.assoc, hψ_comm, hφ_σ_act x]

end OrbitIsoLift

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
