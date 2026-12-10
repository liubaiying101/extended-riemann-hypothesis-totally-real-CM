module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CompletedSplitPullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.PullbackAffineSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Stalk Localization of Base Change Along `Spec R' ⟶ Spec O`

Identifies the stalk `𝒪_{Y', y'}` of `Y' = Y ×_{Spec O} Spec R'` with the localization of
`𝒪_{Y, p y'} ⊗[O] R'` at the prime ideal corresponding to `y'`:

1. `stalkMapAlgebra_algebraMap_eq`: TauCeti's `stalkMapAlgebra p y'` has `algebraMap` equal to
   `(p.stalkMap y').hom`.
2. `stalkTensorHom s y' : 𝒪_{Y, p y'} ⊗[O] R' →ₐ[𝒪_{Y, p y'}] 𝒪_{Y', y'}` and compatibility
   `stalkTensorHom_germ_comp_pullbackTensorHom` with `pullbackTensorHom`.
3. `isLocalization_stalk_tensorProduct`: `𝒪_{Y', y'}` is `IsLocalization.AtPrime` of
   `𝒪_{Y, p y'} ⊗[O] R'` at `(maximalIdeal 𝒪_{Y', y'}).comap (stalkTensorHom s y')`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section StalkLocalization

variable {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
  {Y : Scheme.{0}} (s : Y ⟶ Spec (.of O))

/-- TauCeti's `stalkMapAlgebra p y'` has `algebraMap` equal to `(p.stalkMap y').hom`. -/
theorem stalkMapAlgebra_algebraMap_eq {Y' Y : Scheme.{0}} (p : Y' ⟶ Y) (y' : Y') :
    letI := stalkMapAlgebra p y'
    algebraMap (Y.presheaf.stalk (p.base y')) (Y'.presheaf.stalk y') = (p.stalkMap y').hom := by
  let _ := stalkMapAlgebra p y'
  change (TauCeti.SheafOfModules.ringStalkMap p.toRingCatSheafHom y').hom = (p.stalkMap y').hom
  rw [Scheme.Hom.ringStalkMap_toRingCatSheafHom]

theorem stalkMap_comp_toStalkO (y' : ↥(bcScheme s R')) (c : O) :
    ((bcFst s R').stalkMap y').hom (toStalkO s ((bcFst s R').base y') c) =
      toStalkR' s R' y' (algebraMap O R' c) := by
  have htop : toOpenO s ⊤ c = toGlobalO s c := by
    change Y.presheaf.map (𝟙 _) (toGlobalO s c) = toGlobalO s c; simp
  change ((bcFst s R').stalkMap y').hom
    ((Y.presheaf.germ ⊤ ((bcFst s R').base y') (Opens.mem_top _)).hom (toGlobalO s c)) = _
  rw [← htop, Scheme.Hom.germ_stalkMap_apply, bcFst_app_comp_toOpenO]
  exact (bcScheme s R').presheaf.germ_res_apply (homOfLE le_top) y' (Opens.mem_top _) _

/-- Canonical `𝒪_{Y, p y'}`-algebra map `𝒪_{Y, p y'} ⊗[O] R' →ₐ 𝒪_{Y', y'}`. -/
def stalkTensorHom (y' : ↥(bcScheme s R')) :
    letI := stalkAlgebraO s ((bcFst s R').base y')
    letI := stalkMapAlgebra (bcFst s R') y'
    (Y.presheaf.stalk ((bcFst s R').base y')) ⊗[O] R' →ₐ[Y.presheaf.stalk ((bcFst s R').base y')]
      (bcScheme s R').presheaf.stalk y' :=
  letI := stalkAlgebraO s ((bcFst s R').base y')
  letI := stalkMapAlgebra (bcFst s R') y'
  letI := bcStalkAlgebraO s R' y'
  haveI : IsScalarTower O (Y.presheaf.stalk ((bcFst s R').base y'))
      ((bcScheme s R').presheaf.stalk y') :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change toStalkR' s R' y' (algebraMap O R' c) =
        algebraMap (Y.presheaf.stalk ((bcFst s R').base y')) _
          (toStalkO s ((bcFst s R').base y') c)
      rw [stalkMapAlgebra_algebraMap_eq, stalkMap_comp_toStalkO]
  Algebra.TensorProduct.lift (Algebra.ofId _ _)
    { toRingHom := toStalkR' s R' y', commutes' := fun _ ↦ rfl } (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem stalkTensorHom_tmul (y' : ↥(bcScheme s R'))
    (a : Y.presheaf.stalk ((bcFst s R').base y')) (r : R') :
    letI := stalkAlgebraO s ((bcFst s R').base y')
    letI := stalkMapAlgebra (bcFst s R') y'
    stalkTensorHom s y' (a ⊗ₜ[O] r) =
      ((bcFst s R').stalkMap y').hom a * toStalkR' s R' y' r := by
  let _ := stalkAlgebraO s ((bcFst s R').base y')
  let _ := stalkMapAlgebra (bcFst s R') y'
  let _ := bcStalkAlgebraO s R' y'
  have : IsScalarTower O (Y.presheaf.stalk ((bcFst s R').base y'))
      ((bcScheme s R').presheaf.stalk y') :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change toStalkR' s R' y' (algebraMap O R' c) =
        algebraMap (Y.presheaf.stalk ((bcFst s R').base y')) _
          (toStalkO s ((bcFst s R').base y') c)
      rw [stalkMapAlgebra_algebraMap_eq, stalkMap_comp_toStalkO]
  change (Algebra.TensorProduct.lift _ _ _ (a ⊗ₜ[O] r)) = _
  rw [Algebra.TensorProduct.lift_tmul]
  simp only [Algebra.ofId_apply, AlgHom.coe_mk, stalkMapAlgebra_algebraMap_eq]

/-- Germ map `Γ(Y, U) →ₐ[O] 𝒪_{Y, y}` for `y ∈ U`. -/
def openGermAlgHom (U : Y.Opens) (y : Y) (hy : y ∈ U) :
    letI := openAlgebraO s U; letI := stalkAlgebraO s y; Γ(Y, U) →ₐ[O] Y.presheaf.stalk y :=
  letI := openAlgebraO s U; letI := stalkAlgebraO s y
  { toRingHom := (Y.presheaf.germ U y hy).hom
    commutes' := fun c ↦ by
      change (Y.presheaf.germ U y hy).hom (Y.presheaf.map (homOfLE le_top).op (toGlobalO s c)) =
        (Y.presheaf.germ ⊤ y (Opens.mem_top _)).hom (toGlobalO s c)
      exact Y.presheaf.germ_res_apply (homOfLE le_top) y hy _ }

/-- Compatibility of `stalkTensorHom` with `pullbackTensorHom` on any open `U ∋ p y'`. -/
theorem stalkTensorHom_germ_comp_pullbackTensorHom (y' : ↥(bcScheme s R'))
    (U : Y.Opens) (hy : (bcFst s R').base y' ∈ U)
    (x : letI := openAlgebraO s U; Γ(Y, U) ⊗[O] R') :
    letI := openAlgebraO s U; letI := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ U)
    letI := stalkAlgebraO s ((bcFst s R').base y'); letI := stalkMapAlgebra (bcFst s R') y'
    ((bcScheme s R').presheaf.germ (bcFst s R' ⁻¹ᵁ U) y' hy).hom (pullbackTensorHom s R' U x) =
      stalkTensorHom s y' (Algebra.TensorProduct.map
        (openGermAlgHom s U ((bcFst s R').base y') hy) (AlgHom.id O R') x) := by
  let _ := openAlgebraO s U; let _ := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ U)
  let _ := stalkAlgebraO s ((bcFst s R').base y'); let _ := stalkMapAlgebra (bcFst s R') y'
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | tmul a r =>
    simp only [pullbackTensorHom_tmul, map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      stalkTensorHom_tmul]
    congr 1
    · exact (Scheme.Hom.germ_stalkMap_apply (bcFst s R') U y' hy a).symm
    · exact (bcScheme s R').presheaf.germ_res_apply (homOfLE le_top) y' hy (toGlobalR' s R' r)

/-- **Main R1 theorem:** `𝒪_{Y', y'}` is the localization of `𝒪_{Y, p y'} ⊗[O] R'` at the prime
ideal `(maximalIdeal 𝒪_{Y', y'}).comap (stalkTensorHom s y')`. -/
theorem isLocalization_stalk_tensorProduct (y' : ↥(bcScheme s R')) :
    letI := stalkAlgebraO s ((bcFst s R').base y')
    letI := stalkMapAlgebra (bcFst s R') y'
    letI : Algebra ((Y.presheaf.stalk ((bcFst s R').base y')) ⊗[O] R')
        ((bcScheme s R').presheaf.stalk y') :=
      (stalkTensorHom s y').toRingHom.toAlgebra
    IsLocalization.AtPrime ((bcScheme s R').presheaf.stalk y')
      ((IsLocalRing.maximalIdeal ((bcScheme s R').presheaf.stalk y')).comap
        (stalkTensorHom s y').toRingHom) := by
  let _ := stalkAlgebraO s ((bcFst s R').base y'); let _ := stalkMapAlgebra (bcFst s R') y'
  let p := bcFst s R'; let Y' := bcScheme s R'
  let T := (Y.presheaf.stalk (p.base y')) ⊗[O] R'
  let τ : T →+* Y'.presheaf.stalk y' := (stalkTensorHom s y').toRingHom
  let _ : Algebra T (Y'.presheaf.stalk y') := τ.toAlgebra
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := p.base y') (by simp)
  let V := p ⁻¹ᵁ U; have hV : IsAffineOpen V := hU.preimage p
  let _ := openAlgebraO s U; let _ := bcOpenAlgebraO s R' V
  let eU := pullbackTensorEquivOfIsAffineOpen (R' := R') s hU
  let _ : Algebra Γ(Y, U) (Y.presheaf.stalk (p.base y')) :=
    Y.presheaf.algebra_section_stalk ⟨p.base y', hyU⟩
  have hLocY := hU.isLocalization_stalk ⟨p.base y', hyU⟩
  let _ : Algebra Γ(Y', V) (Y'.presheaf.stalk y') := Y'.presheaf.algebra_section_stalk ⟨y', hyU⟩
  have hLocY' := hV.isLocalization_stalk ⟨y', hyU⟩
  have : IsScalarTower O Γ(Y, U) (Y.presheaf.stalk (p.base y')) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change (Y.presheaf.germ ⊤ (p.base y') (Opens.mem_top _)).hom (toGlobalO s c) =
        (Y.presheaf.germ U (p.base y') hyU).hom (Y.presheaf.map (homOfLE le_top).op (toGlobalO s c))
      exact (Y.presheaf.germ_res_apply (homOfLE le_top) (p.base y') hyU _).symm
  let iAlg : Γ(Y, U) ⊗[O] R' →ₐ[O] T :=
    Algebra.TensorProduct.map (openGermAlgHom s U (p.base y') hyU) (AlgHom.id O R')
  let _ : Algebra (Γ(Y, U) ⊗[O] R') T := iAlg.toRingHom.toAlgebra
  have : IsScalarTower Γ(Y, U) (Γ(Y, U) ⊗[O] R') T :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      change (Y.presheaf.germ U (p.base y') hyU).hom a ⊗ₜ[O] (1 : R') = iAlg (a ⊗ₜ[O] 1); rfl
  let M : Submonoid (Γ(Y, U) ⊗[O] R') :=
    Algebra.algebraMapSubmonoid (Γ(Y, U) ⊗[O] R') (hU.primeIdealOf ⟨p.base y', hyU⟩).asIdeal.primeCompl
  have hLocT : IsLocalization M T :=
    IsLocalization.tensorProduct_tensorProduct O R' (A := Γ(Y, U))
      (hU.primeIdealOf ⟨p.base y', hyU⟩).asIdeal.primeCompl (Y.presheaf.stalk (p.base y'))
      (by ext r; change iAlg (1 ⊗ₜ[O] r) = 1 ⊗ₜ[O] r
          rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply])
  have hcomm (x : Γ(Y, U) ⊗[O] R') : τ (iAlg x) = (Y'.presheaf.germ V y' hyU).hom (eU x) :=
    (stalkTensorHom_germ_comp_pullbackTensorHom s y' U hyU x).symm
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, ht⟩; change IsUnit (τ t); rwa [← IsLocalRing.notMem_maximalIdeal]
  · intro z
    obtain ⟨⟨a', s'⟩, hz⟩ :=
      IsLocalization.surj (hV.primeIdealOf ⟨y', hyU⟩).asIdeal.primeCompl z
    refine ⟨(iAlg (eU.symm a'), ⟨iAlg (eU.symm s'), ?_⟩), ?_⟩
    · show τ (iAlg (eU.symm s')) ∉ IsLocalRing.maximalIdeal (Y'.presheaf.stalk y')
      rw [hcomm, eU.apply_symm_apply, IsLocalRing.notMem_maximalIdeal]
      exact IsLocalization.map_units (Y'.presheaf.stalk y') s'
    · change z * τ (iAlg (eU.symm s')) = τ (iAlg (eU.symm a'))
      rw [hcomm, hcomm, eU.apply_symm_apply, eU.apply_symm_apply]; exact hz
  · intro t₁ t₂ hEq
    have hEq' : τ t₁ = τ t₂ := hEq
    obtain ⟨⟨x₁, u₁⟩, hx₁⟩ := IsLocalization.surj M t₁
    obtain ⟨⟨x₂, u₂⟩, hx₂⟩ := IsLocalization.surj M t₂
    have hmul : (Y'.presheaf.germ V y' hyU).hom (eU (x₁ * u₂.1)) =
        (Y'.presheaf.germ V y' hyU).hom (eU (x₂ * u₁.1)) := by
      rw [← hcomm, ← hcomm, map_mul, map_mul, map_mul, map_mul]
      have h1 : t₁ * iAlg u₁.1 = iAlg x₁ := hx₁; have h2 : t₂ * iAlg u₂.1 = iAlg x₂ := hx₂
      rw [← h1, ← h2, map_mul, map_mul, hEq']; ring
    obtain ⟨v, hv⟩ := IsLocalization.exists_of_eq
      (M := (hV.primeIdealOf ⟨y', hyU⟩).asIdeal.primeCompl) hmul
    have hu_unit (u : M) : IsUnit (τ (iAlg u.1)) := by
      obtain ⟨a, ha, hau⟩ := u.2
      rw [← hau]
      have hval : τ (iAlg (algebraMap Γ(Y, U) (Γ(Y, U) ⊗[O] R') a)) =
          (p.stalkMap y').hom ((Y.presheaf.germ U (p.base y') hyU).hom a) := by
        change τ ((Y.presheaf.germ U (p.base y') hyU).hom a ⊗ₜ[O] 1) = _
        rw [show τ _ = stalkTensorHom s y' _ from rfl, stalkTensorHom_tmul, map_one, mul_one]
      rw [hval]
      exact (IsLocalization.map_units (Y.presheaf.stalk (p.base y'))
        (⟨a, ha⟩ : (hU.primeIdealOf ⟨p.base y', hyU⟩).asIdeal.primeCompl)).map (p.stalkMap y').hom
    have hv_unit : IsUnit (τ (iAlg (eU.symm v.1))) := by
      rw [hcomm, eU.apply_symm_apply]
      exact IsLocalization.map_units (Y'.presheaf.stalk y') v
    let c : T := iAlg (eU.symm v.1) * iAlg u₁.1 * iAlg u₂.1
    refine ⟨⟨c, ?_⟩, ?_⟩
    · show τ c ∉ IsLocalRing.maximalIdeal (Y'.presheaf.stalk y')
      rw [IsLocalRing.notMem_maximalIdeal]; simp only [c, map_mul]
      exact (hv_unit.mul (hu_unit u₁)).mul (hu_unit u₂)
    · have hv' : eU.symm v.1 * (x₁ * u₂.1) = eU.symm v.1 * (x₂ * u₁.1) := by
        apply eU.injective; simpa only [map_mul, eU.apply_symm_apply] using hv
      have hvT := congrArg iAlg hv'; simp only [map_mul] at hvT
      have h1 : t₁ * iAlg u₁.1 = iAlg x₁ := hx₁; have h2 : t₂ * iAlg u₂.1 = iAlg x₂ := hx₂
      calc c * t₁ = iAlg (eU.symm v.1) * ((t₁ * iAlg u₁.1) * iAlg u₂.1) := by simp only [c]; ring
        _ = iAlg (eU.symm v.1) * (iAlg x₁ * iAlg u₂.1) := by rw [h1]
        _ = iAlg (eU.symm v.1) * (iAlg x₂ * iAlg u₁.1) := hvT
        _ = iAlg (eU.symm v.1) * ((t₂ * iAlg u₂.1) * iAlg u₁.1) := by rw [h2]
        _ = c * t₂ := by simp only [c]; ring

end StalkLocalization

end Lib.HilbertModularForms.Silliman.ConstTerm
